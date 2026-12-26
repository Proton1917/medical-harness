"""对既有逐诊表、逐段表离线复算。全程保留案组及前后次序，不下载原页。"""

import re
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

from unified_cases import DISPUTED, Visit, adjacent, check_lean, completions, load_cases
from unified_external_cases import records


OPTIONS = {a+b: completions(a+b) for a, b in product("+.-", repeat=2)}


def visibility(rows):
    """本诊汗留有明文、下诊热留有明文。未知参与分母。"""
    counts = Counter((v.signs[1] != ".", w.signs[0] != ".") for _, _, v, w in rows)
    a, b, c, d = [counts[p] for p in product((True, False), repeat=2)]
    return (a, b, c, d), a*d - b*c


def panels(cases, doors, omit):
    """断边时保留两诊，末诊没有下诊。"""
    for key, (_, vs) in cases.items():
        if key[0] not in doors:
            continue
        block = []
        for v in vs:
            block.append(v)
            if v.ref in omit:
                yield key, block
                block = []
        if block:
            yield key, block


def improve(table, index, low, high):
    a, b = table.get(index, (low, high))
    table[index] = min(a, low), max(b, high)


def frontier(rows, fixed=False, track=True):
    """向前递推。按末诊完整热汗、新增起点数保存两端，可与 Lean 向后递推互查。"""
    dp = {(x, 0): (0, 0) for x in OPTIONS[rows[0]]}
    for current, nxt in zip(rows, rows[1:]):
        out = {}
        for (x, count), (low, high) in dp.items():
            active = (current if fixed else x) == "++"
            k = count + (track and active and current != "++")
            for y in OPTIONS[nxt]:
                d = (1 if y[0] == "+" else -1) if active else 0
                improve(out, (y, k), low+d, high+d)
        dp = out
    result = {}
    for (_, k), (lo, hi) in dp.items():
        improve(result, k, lo, hi)
    return result


def merge(blocks, fixed=False):
    combined = {0: (0, 0)}
    for _, vs in blocks:
        extra = frontier([v.signs for v in vs], fixed)
        tmp = {}
        for (a, (u, v)), (b, (x, y)) in product(combined.items(), extra.items()):
            improve(tmp, a+b, u+x, v+y)
        combined = tmp
    return combined


def ends(table):
    return min(a for a, _ in table.values()), max(b for _, b in table.values())


def exhaustive():
    """所有三诊符号串直接代入，以校验同一次补值、增量和方向。"""
    n = 0
    for reports in product(OPTIONS, repeat=3):
        for fixed in (False, True):
            result = {}
            for values in product(*(OPTIONS[r] for r in reports)):
                paid = [i for i in range(2) if (reports if fixed else values)[i] == "++"]
                k = sum(reports[i] != "++" for i in paid)
                d = sum(1 if values[i+1][0] == "+" else -1 for i in paid)
                improve(result, k, d, d)
            assert result == frontier(reports, fixed)
            n += 1
    print("三诊穷举通过", n)


def target_only(rows):
    known = defaultdict(lambda: defaultdict(list))
    for key, _, v, w in rows:
        if v.signs in ("++", "+-"):
            known[v.signs][w.signs[0]].append(w.ref)
    assert [known["++"][y] for y in "+-."] == [
        ["Z42", "Z57", "Z63", "Z65"], [], ["Z4", "Z126", "W76"]]
    assert [known["+-"][y] for y in "+-."] == [["Z18", "Z106", "W153"], ["W154"], ["Z20"]]
    print("两种输入的下诊", {x: dict(t) for x, t in known.items()})
    # 并列录入：按段、先在案内平均、先在作者内平均。缺失的下诊逐一赋值。
    votes = defaultdict(list)
    gaps = known["++"]["."] + known["+-"]["."]
    for outcome in product("+-", repeat=len(gaps)):
        fill = dict(zip(gaps, outcome))
        wet, dry = [], []
        for key, _, v, w in rows:
            if v.signs in ("++", "+-"):
                q = fill.get(w.ref, w.signs[0])
                (wet if v.signs == "++" else dry).append((key, 1 if q == "+" else -1))
        x, y = sum(fill[u] == "+" for u in gaps[:3]), int(fill[gaps[3]] == "+")
        diff = (Fraction(sum(n == 1 for _, n in wet), len(wet))
                - Fraction(sum(n == 1 for _, n in dry), len(dry)))
        assert (diff > 0) == (x > y) and diff != 0
        votes["有汗减无汗的下诊有热比例"].append(diff)
        # 两个固定边际不明时以交叉乘积检验“有热较常记”和“无热较常记”。
        # 若结局只有一个类别，约束按空缺一侧不施加。
        if 3*(2-y) >= 3+y:
            votes["有热较常记"].append(diff)
        if 3-x == 0 and 3*(2-y) <= 3+y:
            votes["无热较常记"].append(diff)
        for level, name in [(0, "诊对等权"), (1, "作者等权"), (3, "案组等权")]:
            buckets = defaultdict(list)
            for key, n in wet:
                buckets[key[:level]].append(n)
            votes[name].append(
                sum(Fraction(sum(a), len(a)) for a in buckets.values()) / len(buckets))
    for name, v in votes.items():
        print(name, str(min(v)), str(max(v)))
    assert min(votes["案组等权"]) == 0 and min(votes["作者等权"]) == Fraction(-1, 3)
    assert set(votes["无热较常记"]) == {Fraction(1, 5)}


def optional_queries(blocks):
    """逐项及逐对揭开未知槽。评估在所有可能答案下至少能缩短多少极差。"""
    singleton, pair = {}, {}
    cluster, width = {}, Counter()
    for key, vs in blocks:
        rows = [v.signs for v in vs]
        a, b = ends(frontier(rows))
        width[key] += b-a
        slots = [(i, j) for i, r in enumerate(rows) for j, s in enumerate(r) if s == "."]

        def gain(items):
            maxrange = 0
            for answer in product("+-", repeat=len(items)):
                changed = rows.copy()
                for (i, j), value in zip(items, answer):
                    changed[i] = changed[i][:j] + value + changed[i][j+1:]
                lo, hi = ends(frontier(changed, track=False))
                assert a <= lo <= hi <= b
                maxrange = max(maxrange, hi-lo)
            return b-a-maxrange

        def name(slot):
            i, j = slot
            return vs[i].ref + ("热" if j == 0 else "汗")

        for x in slots:
            singleton[name(x)] = gain([x])
            cluster[name(x)] = key
        for x, y in combinations(slots, 2):
            pair[name(x), name(y)] = gain([x, y])
    # 不同片段相加。即使是同一案中有据断开的片段，仍不把它记为独立案。
    for x, y in combinations(singleton, 2):
        if (x, y) not in pair:
            pair[x, y] = singleton[x] + singleton[y]
    best_one, best_two = max(singleton.values()), max(pair.values())
    top = sorted(k for k, v in singleton.items() if v == best_one)
    best = [k for k, v in pair.items() if v == best_two]
    assert top == ["W105热", "Z126热"] and best == [("Z126热", "W105热")]
    assert (best_one, best_two) == (2, 4)
    assert max(n for (i, j), n in pair.items() if cluster[i] == cluster[j]) == 3
    assert singleton["Z95热"] == singleton["Z97热"] == 0 and pair["Z95热", "Z97热"] == 2
    print("可核槽、保证缩短及最优处", len(singleton), Counter(singleton.values()), top)
    print("二项组合、保证缩短及最优处", len(pair), Counter(pair.values()), best)
    print("整案收窄前三", width.most_common(3))


def external():
    obs = records()
    assert len(obs) == 48 and len({k for k, *_ in obs}) == 47
    for books in ("SXY", "JD", "SXYJD"):
        rows = [(k, i, code) for k, i, _, code in obs if k[0] in books]
        actions = {m: [k for k, _, code in rows if m in code] for m in "PMR"}
        print("脉语", books, len(rows), actions)
    assert actions == {"P": ["S4", "S63"], "M": ["J7", "J8", "J92"], "R": ["S63"]}
    # 汗法正面明判为0，沿用前两轮主判。M和R不能直接填入汗法一栏。
    gaps = [(k, i) for k, i, code in rows if not set(code) & set("PMR")]
    assert len(gaps) == 43 and len({k for k, _ in gaps}) >= 6
    print("两栏皆未定", len(gaps), "段")
    for separate in (False, True):
        # s=+1本次许汗，f=-1本次拒方；0不增加判断。
        increments = [(s, f) for s, f in product((-1, 0, 1), repeat=2)
                      if not (separate and (s, f) == (1, -1))]
        reachable = {(-2, 2)}
        for k in range(7):
            if any(s > 0 and f < 0 for s, f in reachable):
                break
            reachable = {(s+a, f+b) for s, f in reachable for a, b in increments}
        assert k == (6 if separate else 3) and any(s > 0 and f < 0 for s, f in reachable)
        print("不许同段补许汗拒方", separate, "双反向最少段数", k)


# 另书按中医笈成电子本的本地纯文本行号定位，四门标题按原字形。
# 首诊全部列出。有复诊者另给同案连续诊次和热汗读法，单诊不进入预测。
YE_FIRST = {
    "風溫": """2580 2582 2584 2586 2588 2590 2593 2595 2597 2599""",
    "溫熱": """2602 2604 2606 2608 2610 2612 2614 2616 2618 2619 2620 2622 2624 2626
        2628 2633 2634 2636 2638 2639 2640 2641 2644 2646 2648 2649 2650 2653 2655 2657
        2659 2663 2665 2667 2669 2671 2673 2675 2677 2679 2681 2682 2683 2685 2687 2688
        2690 2701""",
    "暑": """2704 2706 2708 2712 2714 2717 2719 2721 2723 2725 2727 2728 2733 2735 2741
        2744 2746 2748 2751 2753 2755 2756 2758 2762 2764 2766 2768 2769 2771 2772 2775
        2776 2778 2780 2782 2784 2786 2791 2793 2795 2797 2799 2800 2804 2807 2818 2820
        2821 2823 2825 2827 2829 2831 2835""",
    "濕": """2841 2843 2846 2848 2850 2852 2854 2856 2859 2861 2864 2866 2868 2872 2880
        2883 2885 2887 2889 2890 2892 2894 2896 2898 2900 2902 2904 2906 2908 2910 2912
        2913 2914 2916 2918 2919 2920 2922 2924 2925 2927 2930 2932 2933 2937 2939 2941
        2943 2945 2947 2949 2951""",
}
YE_SERIES = """
2616..遂為寒熱 2617..氣分之熱稍平
2628..熱入膻中 2631..陽升風動
2641..舌胎灰黃 2643..目瞑舌縮
2659..心中熱焚 2660..略有轉機 2661..進甘藥頗安
2690+.晡刻自熱 2692..晡時而升 2694.+煩汗 2695..辰刻診脈濡小 2698++暮熱微汗
2708..伏暑阻其氣分 2710..痰多咳嘔
2714..暑濕傷氣 2716..酒客中虛
2728..暑必挾濕 2730.-當此無汗
2735..熱固在裡 2737..諸症雖然略減 2739..面垢色已減
2741..上熱 2743+.身熱喘咳
2758..今不飢痞悶 2760..過衛入營
2786-+熱止。津津汗出 2789..熱久。胃汁被劫
2800+.寒少熱多 2802..暑濕熱。皆氣也
2807.-從無汗泄 2809+.身體捫之。熱甚於早間 2814..數為餘熱 2816..脈症如昨
2872..目黃稍退 2874..身體稍稍轉動 2876..脾胃不醒 2878..仍不渴飲
2933..冷酒水濕傷中 2935..診脈微
"""
YE_EXTRA = {2592, 2630, 2697, 2700, 2806, 2811, 2813, 2833, 2834, 2870, 2871}


def ye_series(path):
    starts = {int(s): title for title, first in YE_FIRST.items() for s in first.split()}
    cases = {}
    for row in YE_SERIES.strip().splitlines():
        vs = [Visit("L", int(t[:4]), t[4:6], (t[6:],)) for t in row.split()]
        first = vs[0].paragraph
        assert first not in cases
        cases[first] = starts[first], vs
    rows = list(adjacent(cases))
    assert len(starts) == 164 and len(cases) == 16 and len(rows) == 25
    lean = Path(__file__).resolve().parents[1] / "MedicalHarness" / "Unified" / "Reporting.lean"
    source = lean.read_text(encoding="utf-8").split("def ye : Panel :=", 1)[1].split("]]", 1)[0]
    pairs = [[(int(i), s.translate(str.maketrans("pmx", "+-.")))
              for i, s in re.findall(r"yeRow (\d+) ([pmx]{2})", block)]
             for block in source.split("],")]
    assert pairs == [[(v.paragraph, v.signs) for v in vs] for _, vs in cases.values()]
    if path:
        text = [""] + path.read_text(encoding="utf-8").splitlines()
        assert text[6] == "底本乾隆丙戌31年刊本（香港中文大學圖書館掃描本）"
        bounds = [2579, 2601, 2703, 2840, 2956]
        assert [text[i] for i in bounds] == [*YE_FIRST, "燥"]
        assert [text[i] for i in (6103, 6113, 6119)] == ["春溫風溫", "暑熱", "痧疹"]
        # 此格式只核四门既有分段。方文、另起的说明及篇末评语逐段人工核过。
        marked = {i for i in range(bounds[0]+1, bounds[-1])
                  if re.match(r"^.(?:　|（.{1,4}）)", text[i])}
        assert marked == starts.keys() | YE_EXTRA | {w.paragraph for _, _, _, w in rows}
        assert all(not text[n].startswith("又") for n in starts)
        assert all(text[n].startswith("又　") for n in marked - starts.keys())
        for first, (_, vs) in cases.items():
            for v in vs:
                assert first == max(t for t in starts if t <= v.paragraph)
                assert v.quotes[0] in text[v.paragraph]
        print("叶案案首、承接、原句已按本地文本核对")
    for title in [*YE_FIRST, "合"]:
        sample = {k: x for k, x in cases.items() if title in (x[0], "合")}
        obs = list(adjacent(sample))
        count = sum(title in (t, "合") for t in starts.values())
        blocks = [(k, vs) for k, (_, vs) in sample.items()]
        hits = Counter(visibility(e for e in obs if e[0] != k)[1] for k in sample)
        print("叶案", title, count, "案", count+len(obs), "诊", len(obs), "对", visibility(obs),
              "当诊热未记", visibility(e for e in obs if e[2].signs[0] == "."),
              "逐撤有后诊的整案", hits, "固定和补全", ends(merge(blocks, True)), ends(merge(blocks)))
    assert visibility(rows) == ((1, 2, 2, 20), 16)
    assert not any(v.signs in ("++", "+-") for _, _, v, _ in rows)
    print("撤杨案", visibility(e for e in rows if e[0] != 2807))
    for n in (2694, 2807):
        changed = [(k, i, v._replace(signs="..") if v.paragraph == n else v, w)
                   for k, i, v, w in rows]
        print(n, "改汗未定", visibility(changed))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--ye", type=Path, help="另核已有的《臨證指南醫案》纯文本")
    args = parser.parse_args()
    cases = load_cases()
    check_lean(cases)
    assert len(cases) == 72 and len({v.ref for _, vs in cases.values() for v in vs}) == 216
    exhaustive()
    target_only(list(adjacent(cases)))
    for doors, omit in [("Z", ()), ("W", ()), ("ZW", ()), ("F", ()), ("C", ()),
                        ("C", DISPUTED), ("FC", DISPUTED), ("ZWFC", ()), ("ZWFC", DISPUTED)]:
        pairs = [e for e in adjacent(cases) if e[0][0] in doors and e[2].ref not in omit]
        blocks = list(panels(cases, doors, omit))
        assert sum(len(vs)-1 for _, vs in blocks) == len(pairs)
        assert [(v.ref, w.ref) for _, vs in blocks for v, w in zip(vs, vs[1:])] == [
            (v.ref, w.ref) for _, _, v, w in pairs]
        votes = [visibility([e for e in pairs if e[0] != k])[1]
                 for k in sorted({e[0] for e in pairs})]
        print(doors, "去疑" if omit else "原序", len(pairs), "记载", visibility(pairs),
              "本热未定", visibility(e for e in pairs if e[2].signs[0] == "."),
              "逐撤有相邻对的整案", Counter((n > 0)-(n < 0) for n in votes))
        whole = merge(blocks)
        # 故意把一诊拆成两份，核对该松弛在原题上的损失。
        loose = merge([(k, [v, w]) for k, _, v, w in pairs])
        print("固定起点、同诊补全、错误拆诊、无新增起点", ends(merge(blocks, True)),
              ends(whole), ends(loose), whole[0])
        if doors == "ZWFC" and omit:
            assert ends(whole) == (-66, 121) and ends(loose) == (-109, 122)
            assert whole[0] == (1, 5) and ends(merge(blocks, True)) == (1, 7)
            assert all(min(v for j, (v, _) in whole.items() if j <= k) == max(-66, 1-k)
                       for k in range(max(whole)+1))
            assert all(max(v for j, (_, v) in whole.items() if j <= k) == min(121, 5+3*k, 7+k)
                       for k in range(max(whole)+1))
            print("新增上限", max(whole), "最低值初次达到", min(k for k, (v, _) in whole.items()
                                                             if v == -66))
            optional_queries(blocks)
    external()
    ye_series(args.ye)


if __name__ == "__main__":
    main()
