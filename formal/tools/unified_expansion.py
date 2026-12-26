"""只读校对五味六列、旧表35条源律、扩充后的极小反证、全量输入计数及规定列。"""
from collections import defaultdict, deque
from itertools import combinations, product
from math import prod
from pathlib import Path
import re

from global_closure import accepted
from global_conflicts import legal, relevant
from global_document import load
from global_ledger import require
from global_named import joined
from global_solver_trials import _solve, _audit
from global_witness import expand
from unified_trees import replay

ROOT = Path(__file__).resolve().parents[2]
O, F, C = "肝心脾肺腎", "酸苦甘辛鹹", "青赤黃白黑"
ROW = (F, "辛鹹酸苦甘", "甘酸鹹苦辛", "甘酸苦苦辛", "辛鹹甘酸苦", "酸甘苦辛鹹")
SOURCES = (
    (19336, 19338, 19335, 19339, 19337),   # 五色所宜
    (19361, 19362, 19363, 19365, 19364),   # 灵枢五禁
    (19366, 19371, 19376, 19381, 19386),   # 灵枢脏色
    (2737, 2741, 2745, 2749, 2753),        # 所苦急食
    (2769, 2785, 2803, 2820, 2838),        # 所欲急食
    (2894, 2899, 2909, 2904, 2914),        # 素问脏色
    (34732, 34733, 34734, 34735, 34736),   # 金匮禁味
)
ROLE = (0, 1, 2, 3, 4, 2, 1)
PATIENT = 2503


def sources(doc):
    loc = {row["key"]: row for row in doc["research"]["locations"]}
    raw = {book: (ROOT / "corpus" / (book + ".txt")).read_text(encoding="utf-8").splitlines()
           for book in ("黄帝内经", "难经", "伤寒杂病论")}
    verified = set()

    def line(key):
        m = loc[key]
        book = {"NJ": "难经", "JG": "伤寒杂病论"}.get(key[:2], "黄帝内经")
        s = raw[book][m["line"] - 1]
        require(s == m["text"], ("原读改变", key))
        verified.add(key)
        return s

    for i, (o, f, c) in enumerate(zip(O, F, C)):
        for k, text in (
            ("SW08.46", o + "欲" + f), ("SW08.49", c + "當" + o + f),
            ("SW21.37", f + "入" + o), ("SW74D.25", f + "先入" + o),
            ("LS56.2", "穀味" + f + "，先走" + o), ("LS56.4", c + "色宜" + f),
            ("LS78.7", f + "入" + o), ("NJ48.14", ("自入" if i == 2 else "入" + o) + "為" + f),
            ("LS56.5", o + "病禁" + ROW[1][i]), ("JG24.3", o + "病禁" + ROW[1][i]),
            ("SW21.34", o + "色" + c + "，宜食" + ROW[2][i]),
            ("LS56.5", o + "色" + c + "，宜食" + ROW[2][i]),
            ("NJ53.3", ("心病" if i == 3 else O[(i + 3) % 5]) + "傳" + o),
        ):
            require(text in line(k), (k, text))
        require(re.search(o + r"色" + c + r"，其臭.，其味" + ("鹼" if i == 4 else f),
                          line("NJ30.16")), ("《十變》", o))
        require(re.search(o + "為.藏，[^。]+其味" + f, line("LS42.10")), ("五变", o))
        require(o + "，色" + c + "，味" + f in line("LS64.19") or
                o + "，色" + c + "味" + f in line("LS64.19"), ("五音五味", o))
        ail = ("急", "緩", "濕", "氣上逆", "燥")[i]
        z = line("SW21." + str((20, 21, 21, 22, 22)[i]))
        require(o + "苦" + ail + "，急食" + ROW[3][i] in z, ("所苦", o))
        z = line("SW21." + str(23 + i))
        require(o + "欲" + "散耎緩收堅"[i] + "，急食" + ROW[4][i] in z and
                ROW[4][i] + "補之" in z and ROW[5][i] + "寫之" in z, ("欲补泻", o))
        require("木火土金水"[i] + "位之主，其寫以" + ROW[5][i] + "，其補以" + ROW[4][i]
                in line("SW74C.21"), ("主位", o))
    require("淡入胃" in line("LS78.7") and "酸入肝，焦苦入心，甘入脾。" in line("JG01A.3")
            and "肝虛則用此法，實則不在用之。" in line("JG01A.3"), "限域")
    for f, s, t in zip(F, "筋骨肉氣血", "筋血肉氣骨"):
        require(f + "走" + s + "，" + s + "病無多食" + f in line("SW21.42")
                and f + "走" + s in line("LS60.18") and f + "走" + t in line("LS78.7")
                and "病在" + t + "，無食" + f in line("LS78.7"), ("五走五裁", f))
    print("逐句复核原始行", len(verified))


def subsets(n):
    for size in range(n + 1):
        for s in combinations(range(n), size):
            yield frozenset(s)


def table_space():
    pairs = [(i, j) for i, j in combinations(range(6), 2)]
    observations = {s for s in subsets(5) if all(any(ROW[i][o] != ROW[j][o] for o in s)
                                                 for i, j in pairs)}
    require(observations == {s for s in subsets(5) if 2 in s and len(s) >= 2}, "辨别位置")
    tables = [set(enumerate(r)) for r in ROW]
    base = set(product(range(5), F))
    good = set()
    for l, r in product(subsets(6), repeat=2):
        lo = set().union(*(tables[i] for i in l))
        hi = base.intersection(*(tables[i] for i in r))
        require((lo <= hi) == all(i == j for i in l for j in r), ("对应", l, r))
        if lo <= hi:
            good.add(l | {6 + i for i in r})
    largest = {s for s in good if all(s | {i} not in good for i in set(range(12)) - s)}
    require(len(good) == 133 and largest == {frozenset(range(6)), frozenset(range(6, 12))} |
            {frozenset((i, 6 + i)) for i in range(6)}, "极大范围")
    print("可辨列的检查组、极小组", len(observations), sum(len(s) == 2 for s in observations))
    print("双向开关可行数、极大数、并集格数", len(good), len(largest), len(set.union(*tables)))
    # 仅作代数表达力负对照。字母是表的下标，词是先后复合的程序。
    maps = [tuple(F.index(f) for f in r) for r in ROW]
    for rows, n in [([1], 5), ([1, 5], 120), ([1, 5, 3], 3125)]:
        seen = {maps[0]: ()}
        todo = deque(seen)
        while todo:
            a = todo.popleft()
            for r in rows:
                y = tuple(maps[r][i] for i in a)
                if y not in seen:
                    seen[y] = (*seen[a], r)
                    todo.append(y)
        for image, word in seen.items():
            for i, out in enumerate(image):
                for j in word:
                    i = maps[j][i]
                require(i == out, ("复合重放", word))
        require(len(seen) == n, "复合范围")
        if n == 3125:
            require(all(a in seen for a in product(range(5), repeat=5)), "缺少某张表")
        print("生成列、表数、最大最短长度", rows, n, max(map(len, seen.values())))



def validate(p, live, shared):
    atoms, laws = p["atoms"], p["laws"]
    require(atoms[PATIENT] == ["scope", "patient"], "受诊者")
    guards, heads = {}, {}
    names = "肝心脾肺肾"
    for r, ids in enumerate(SOURCES):
        for i, j in enumerate(ids):
            o, c, t = names[i], "青赤黄白黑"[i], ROW[ROLE[r]][i].replace("鹹", "咸")
            col, ill = o + "色" + c, o + "病"
            raw = (c + "色", ill, col, o, o, o, ill)[r]
            cond = (None, None, None, ("苦急", "苦缓", "苦湿", "苦气上逆", "苦燥")[i],
                    "欲" + "散耎缓收坚"[i], "色" + c, None)[r]
            source = ("LS56.4", "LS56.5", "LS56.5", "SW21." + str((20, 21, 21, 22, 22)[i]),
                      "SW21." + str(i + 23), "SW21.34", "JG24.3")[r]
            expect = (["advised", "宜味", raw, t, None], ["forbidden", "食", raw, t, None],
                      ["advised", "宜食", raw, t, None], ["advised", "act", t + "缓收燥泄润"[i]],
                      ["advised", "act", "急食" + t + "以" + "散耎缓收坚"[i] + "之"],
                      ["advised", "食味", o, t, None], ["forbidden", "味", raw, t, None])[r]
            b, h, kind, refs = laws[j]
            expected = [["scope", raw]] + ([["observed", cond]] if cond else [])
            require(j in live and kind == "direct" and sorted(atoms[x] for x in b) == sorted(expected)
                    and h > 0 and atoms[h] == expect and all(x > 0 for x in b) and
                    any(k.startswith(source + "@") and mask & 4 for k, mask in refs.items()),
                    ("前后件或归属", r, i, j))
            guards[r, i], heads[r, i] = frozenset(b), h
    coords = frozenset().union(*guards.values())
    require(len(coords) == len(set(heads.values())) == 35 and
            not (coords & (shared | {PATIENT})) and
            coords | {PATIENT} <= relevant(laws, live)[0] and legal(atoms, coords | {PATIENT}),
            "输入域")
    for j in live:
        b, h = laws[j][:2]
        require(abs(h) not in coords and all(-x not in coords for x in b), ("牵连旧律", j))
    for opt in p["options"]:
        require(abs(opt["trigger"] or 0) not in coords and
                all(abs(x or 0) not in coords for pair in opt["members"] for x in pair),
                ("牵连析取", opt["source"]))
    return guards, heads, coords


def positive(a):
    return ROLE[a[0]] != 1


def alteration(p, guards, heads, mode):
    atoms, laws = p["atoms"].copy(), p["laws"].copy()
    keys, signs = {}, {}
    for a, v in guards.items():
        r, o = a
        t = ROW[ROLE[r]][o]
        target = (t,) if mode == "同味" else (o, t)
        if mode == "分行动":
            target = (*target, positive(a))
        if target not in keys:
            keys[target] = len(atoms)
            atoms.append(["trial", "same_food_permission", *target])
        signs[a] = keys[target] * (1 if positive(a) else -1)
        # 只接同一受诊者、具足原前件且已经有该原结论的情形。
        b = sorted(v | {PATIENT, heads[a]})
        laws.append([b, signs[a], "bridge", {"trial/taste/" + str(SOURCES[r][o]): 4}])
    return dict(p, laws=laws, atoms=atoms), signs


def count(guards, signs, coords):
    # 每个建议有一项私有前件。所苦、所欲、素问脏色另与同脏其余建议共用脏名。
    demand = [a for a in guards if positive(a)]
    ban = [a for a in guards if not positive(a)]
    common = frozenset().union(*(guards[3, i] & guards[4, i] & guards[5, i] for i in range(5)))
    diseases = frozenset().union(*(guards[a] for a in ban))
    require(len(common) == len(diseases) == 5 and not (common & diseases) and
            all(len(guards[a] - common) == 1 for a in demand) and
            frozenset().union(*(guards[a] - common for a in demand)) == coords - diseases - common,
            "私有前件与共用条件")
    edges = {(a, b) for a in demand for b in ban if signs[a] == -signs[b]}
    cores = {guards[a] | guards[b] for a, b in edges}
    require(len(cores) * 2 == len(edges) and all(not any(c < d for d in cores) for c in cores),
            "同一输入的反证未合并或非极小")
    count_by_groups = {s for s in subsets(7)
                       if not any(a[0] in s and b[0] in s for a, b in edges)}
    largest = {s for s in count_by_groups if not any(s < v for v in count_by_groups)}
    # 每一行动只在本组产生正负要求。按完整二部图直接求35项开关的不可扩方案。
    by_action = defaultdict(lambda: [0, 0])
    for a, x in signs.items():
        by_action[abs(x)][int(positive(a))] += 1
    group_sizes = list(by_action.values())
    viable = prod(2**u + 2**v - 1 for u, v in group_sizes)
    maximal = 2**sum(bool(u and v) for u, v in group_sizes)
    print("相反源律对、极小输入，按7组可行数及极大选择", len(edges), len(cores),
          len(count_by_groups), sorted(''.join(map(str, sorted(s))) for s in largest))
    print("按35条独立转用，可行数及极大数", viable, maximal)
    # 固定10项公用条件的给证情况，余25项仅决定相应建议会否触发。
    selectors = sorted(common | diseases)
    totals = []
    for q in (2, 3):
        passed = total = 0
        for positions in subsets(len(selectors)):
            fixed = {selectors[i] for i in positions}
            forbidden = {-signs[b] for b in ban if guards[b] <= fixed}
            misses = sum(signs[a] in forbidden and (guards[a] & common) <= fixed for a in demand)
            blocked = set().union(*(c - fixed for c in cores if c & (common | diseases) <= fixed))
            require(len(blocked) == misses, "极小输入复计")
            w = (q - 1)**(10 - len(positions))
            passed += w * (q - 1)**misses * q**(25 - misses)
            total += w * q**25
        require(total == q**35, "输入覆盖")
        print(q, "种给证，可补、不可补、合计", passed, total - passed, total)
        totals.append(passed)
    return cores, totals


def check(p, active, inputs, common, shared, expected):
    run = dict(_solve(p, active, inputs), active=active, inputs=inputs)
    _audit(p, active, run)
    require({w["input"] for w in run["bad"]} == expected, "极小输入或逐撤检验")
    require(all(not m or set(m) & shared == common for m in run["model"]), "改变共同值")
    return dict(p, inputs=inputs), run, None


def local_fields(guards):
    """逐脏各有六个私有字段，另有五个病名。两个条件独立，合称另占一项。"""
    result = []
    for i in range(5):
        organ, = guards[3, i] & guards[4, i] & guards[5, i]
        plain, = guards[0, i]
        compound, = guards[2, i]
        color, = guards[5, i] - {organ}
        suffer, = guards[3, i] - {organ}
        want, = guards[4, i] - {organ}
        result.append((plain, compound, organ, color, suffer, want))
        require(guards[1, i] == guards[6, i] and len(guards[1, i]) == 1, ("脏病对读", i))
    return result


def link_colors(program, fields, left, right):
    """把分写及合称接到一个新判断，试验从新判断读回两个来源。"""
    atoms, laws = program["atoms"].copy(), program["laws"].copy()
    for i, (_, a, b, c, _, _) in enumerate(fields):
        x = len(atoms)
        atoms.append(["trial", "organ_color", i])
        bridges = [([a], x), ([b, c], x)]
        if left:
            bridges.append(([x], a))
        if right:
            bridges.extend((([x], b), ([x], c)))
        for k, (body, head) in enumerate(bridges):
            laws.append([sorted(body + [PATIENT]), head, "bridge", {f"trial/color/{i}/{k}": 4}])
    return dict(program, laws=laws, atoms=atoms)


def close_color(data, fields, left, right):
    out = set(data)
    for _, a, b, c, _, _ in fields:
        if left and b in data and c in data:
            out.add(a)
        if right and a in data:
            out.update((b, c))
    return out


def linked_cores(guards, signs, left, right):
    """依每条源律最小触发方式构造所需旧输入。脏病禁味前件不受合称回读影响。"""
    fields = local_fields(guards)
    options = {k: [v] for k, v in guards.items()}
    bad = set()
    for i, (_, a, b, c, u, v) in enumerate(fields):
        if left:
            options[2, i].append(frozenset([b, c]))
            bad.add(frozenset([b, c, -a]))
        if right:
            for r, condition in [(5, a), (3, u), (4, v)]:
                options[r, i].append(frozenset([a, condition]))
            bad.add(frozenset([a, -b]))
            bad.add(frozenset([a, -c]))
    for p, x in signs.items():
        if x <= 0:
            continue
        for n, y in signs.items():
            if x == -y:
                bad.update(s | guards[n] for s in options[p])
    return {s for s in bad if not any(t < s for t in bad)}


def linked_count(guards, signs, left, right, cores, q):
    """按五个禁味前件分组。独立用最小冲突和闭包逐一核对每个脏的局部组合。"""
    fields = local_fields(guards)
    diseases = [next(iter(guards[1, i])) for i in range(5)]
    seen = set()
    counters = []
    for i, f in enumerate(fields):
        # 每个冲突只涉及该组及至多一个脏病。将脏病视为参数。
        local = {(s - set(diseases), s & set(diseases)) for s in cores
                 if {abs(a) for a in s} <= set(f) | set(diseases)}
        seen.update(s | d for s, d in local)
        require(all(len(d) <= 1 and s for s, d in local), ("局部前件", i))
        counts = defaultdict(int)
        for values in product((0, 1, -1)[:q], repeat=6):
            data = {x * v for x, v in zip(f, values) if v}
            closed = close_color(data, [f], left, right)
            conflict = any(-x in closed for x in closed)
            advice = {signs[r, i] for r in (0, 2, 3, 4, 5) if guards[r, i] <= closed}
            opposed = frozenset(diseases[j] for j in range(5) if -signs[1, j] in advice)
            cover = {d for s, d in local if s <= data}
            require((frozenset() in cover) == conflict and
                    (conflict or opposed == frozenset().union(*cover)), ("最小冲突未覆盖", i, values))
            if not conflict:
                counts[opposed] += 1
        counters.append(counts)
    require(seen == cores, "存在未覆盖的跨组反证")
    total = 0
    for d in subsets(5):
        active = {diseases[j] for j in d}
        local = (sum(n for blocked, n in c.items() if blocked.isdisjoint(active)) for c in counters)
        total += (q - 1)**(5 - len(d)) * prod(local)
    return total


def alignment_trials(program, signs, guards, common, shared, model, original, blocks, mode, counts):
    fields = local_fields(guards)
    fixed = common | {PATIENT}
    for left, right in product((False, True), repeat=2):
        cores = linked_cores(guards, signs, left, right)
        sizes = [linked_count(guards, signs, left, right, cores, q) for q in (2, 3)]
        number = sum(all(x > 0 for x in c) for c in cores)
        print("合称回读、分写回读、正给极小、含明否极小、二值及三值可补",
              int(left), int(right), number, len(cores), *sizes)
        if not left and not right:
            require(sizes == counts, "两种分组计数不符")
            continue
        trial = link_colors(program, fields, left, right)
        active = list(accepted(trial["laws"], "joint"))
        require(len(active) == 53417 + 5 * (2 + left + 2 * right), "合称律范围")
        order = sorted(cores, key=lambda s: sorted(s))
        cases = [fixed | c for c in order] + [fixed | (c - {x}) for c in order for x in sorted(c)]
        inputs = [sorted(s) for s in cases]
        blocks.append(check(trial, active, inputs, common, shared, set(range(len(cores)))))
        if mode != "同味":
            continue
        # 最严同味下检验全部旧列。将同一许可解释复写给各脏即满足细分行动的试验。
        old_extended, lost = [], []
        for i, row in enumerate(original["model"]):
            before = set(row)
            added = set()
            if PATIENT in before:
                if close_color(before, fields, left, right) != before:
                    lost.append(i)
                for j, (_, a, b, c, _, _) in enumerate(fields):
                    if a in before or {b, c} <= before:
                        added.add(len(program["atoms"]) + j)
                added.update(signs[k] for k, b in guards.items() if b <= before)
            old_extended.append(sorted(before | added))
        require(lost == ([4785, 4790, 4795, 4800, 4805] if right else []), ("失去旧列", lost))
        if lost:
            # 只固定原输入和所有共用参数。核对旧见证与新见证在35个前件上的差异。
            rows = [sorted(fixed | set(model["inputs"][i])) for i in lost]
            _, result, _ = check(trial, active, rows, common, shared, set())
            coords = frozenset().union(*guards.values())
            for i, m in zip(lost, result["model"]):
                desired = close_color(set(original["model"][i]), fields, left, right)
                require(coords & desired == coords & set(m), ("新前件不符", i))
                old_extended[i] = m
        renewed = dict(inputs=model["inputs"], model=old_extended, bad=[], active=active)
        _audit(trial, active, renewed)
        require(all(set(m) & shared == common for m in old_extended), "新赋值改变共用量")
        print("旧见证不能原样保留、原输入另补成功", len(lost), len(lost))
        if left and right:
            blocks.append((dict(trial, inputs=model["inputs"]), renewed, None))


def main():
    doc = load(ROOT / "data" / "medical-harness.json")
    sources(doc)
    table_space()
    g = joined(doc["global"])
    p = g["program"]
    old = list(accepted(p["laws"], "joint"))
    prior, model, original = expand(g, "joint")
    require(len(old) == 53382 and len(prior) == 10134 and old == original["active"] and
            sum(PATIENT in row for row in original["model"]) == 3960, "旧表及受诊者列")
    _audit(p, old, dict(original, inputs=model["inputs"]))
    common = set(g["joint_witness"]["profiles"]["joint"]["common_model"]["common"])
    shared = set(g["instantiation"]["shared_atoms"])
    shared |= {-x for x in shared}
    require(len(common) == 34 and len(shared) == 80 and common == set(
        g["instantiation"]["profiles"]["joint"]["shared"]["forced_or_selected"]), "旧表共同值")
    guards, heads, coords = validate(p, old, shared)
    fixed = common | {PATIENT}
    full = check(p, old, [sorted(fixed | coords)], common, shared, set())
    print("全给旧见证有号值", len(full[1]["model"][0]))
    blocks = [full]
    for mode in ("分行动", "同脏同味", "同味"):
        print(mode)
        trial, signs = alteration(p, guards, heads, mode)
        active = list(accepted(trial["laws"], "joint"))
        require(len(active) == 53417 and active[:len(old)] == old, "生效律范围")
        cores, totals = count(guards, signs, coords)
        alignment_trials(trial, signs, guards, common, shared, model, original, blocks, mode, totals)
        old_extended, touched = [], []
        for i, row in enumerate(original["model"]):
            before = set(row)
            added = {signs[a] for a, v in guards.items() if PATIENT in before and v <= before}
            if added:
                touched.append(i)
            after = before | added
            require({x for x in after if abs(x) < len(p["atoms"])} == before and
                    after & shared == common, ("原值变化", i))
            old_extended.append(sorted(after))
        renewed = dict(inputs=model["inputs"], model=old_extended, bad=[], active=active)
        _audit(trial, active, renewed)
        require(len(touched) == 15, "原列触发数")
        blocks.append((dict(trial, inputs=model["inputs"]), renewed, None))
        # 原10,134列逐列保留。以下反证仅针对另给的一次同人输入。
        order = sorted(cores, key=lambda s: sorted(s))
        cases = [fixed | c for c in order]
        cases += [fixed | (c - {x}) for c in order for x in sorted(c)]
        cases += [fixed | guards[a] for a in guards]
        cases += [fixed | coords, fixed | {-x for x in coords}, fixed]
        for c in order:
            for x in sorted(c):
                cases.append(fixed | (c - {x}) | {-x})
        for x in coords:
            cases.append(fixed | {x})
            cases.append(fixed | {-x})
        inputs = [sorted(s) for s in cases]
        bad = {i for i, s in enumerate(cases) if any(c <= s for c in cores)}
        blocks.append(check(trial, active, inputs, common, shared, bad))
        print("旧列、触发列、附加列、无解列", len(prior), len(touched), len(cases), len(bad))
    replay(blocks)


if __name__ == "__main__":
    main()

