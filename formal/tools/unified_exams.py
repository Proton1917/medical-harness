"""只读有据联合表，在内存中比较十六难、经脉、论疾诊尺和青面预后。"""
import argparse
import os
from collections import Counter
from itertools import product
from pathlib import Path

from global_document import load
from global_named import joined
from global_ledger import require
from global_replay import emit, invoke
from global_solver_options import _options
from unified_classification import DATA, TOPIC, Tests, bridge, mapping, run


def subsets(xs):
    seq = sorted(xs)
    for take in product((False, True), repeat=len(seq)):
        yield {k for k, b in zip(seq, take) if b}


def check_text():
    root = Path(__file__).resolve().parents[2] / "corpus"
    huang, nan = [(root / (book + ".txt")).read_text().splitlines()
                  for book in ("黄帝内经", "难经")]
    for j, (organ, color, place) in enumerate(zip("肝心脾肺腎", "青赤黃白黑", "左上中右下")):
        s = nan[101+j]
        phrase = "當齊有動氣" if place == "中" else place+"有動氣"
        require(all(v in s for v in ("假令得"+organ+"脈", "面"+color, phrase,
                                     "按之牢若痛", "有是者"+organ+"也", "無是者非也")), s)
    for line, part in ((2177, "得其相生之脈，則病已矣。"),
                       (2244, "面赤，目黃，喜笑不休。是主脈所生病者，煩心，心痛，掌中熱。"),
                       (2464, "夫中熱消癉則便寒，寒中之屬則便熱"),
                       (2793, "目赤色者病在心，白在肺，青在肝，黃在脾，黑在腎"),
                       (226, "面青目赤，面赤目白，面青目黑，面黑目白，面赤目青，皆死也。")):
        require(part in huang[line-1], line)
    require(huang[2178].count("微小為消癉") == 5 and
            "病欲得寒，而欲見人者，病在府也" in nan[299], "消瘅与问病")
    require("掌中熱而啘" in nan[102] and "假令色青，其脈浮濇而短，若大而緩為相勝，浮大而散，若小而滑，為相生也。" in nan[62],
            "复合证或色脉异读")
    for j, (organ, color, tone, voice, flavor, pulse) in enumerate(zip(
            "肝心脾肺腎", "青赤黃白黑", "角徵宮商羽", "呼笑歌哭呻", "酸苦甘辛鹹", "弦鉤代毛石")):
        first = "蒼" if not j else color
        require("在藏為"+organ+"，在色為"+first+"，在音為"+tone+"，在聲為"+voice in huang[107+j]
                and "在味為"+flavor in huang[107+j] and organ+"脈"+pulse in huang[513]
                and color+"者，其脈"+pulse in huang[2176] and color+"為"+organ in huang[2613], organ)
        require(organ+"色"+color in nan[205] and "其聲"+("言" if j == 1 else voice) in nan[205]
                and "其味"+("鹼" if j == 4 else flavor) in nan[205], organ)


def build(g):
    p = g["program"]
    atoms = list(p["atoms"])
    laws = list(p["laws"])
    active = set(g["profiles"]["joint"]["active"])

    def extra(label):
        atoms.append(["trial", "FourExams", label])
        return len(atoms)-1

    def read(j, ref):
        a, b, _, refs = laws[j]
        require(j in active and refs.get(ref, 0) & 4, (j, ref))
        return set(a), b

    def check(j, ref, need, head):
        require(read(j, ref) == (need, head), (j, ref))

    # 各例按诊位置独立。每一条候选对应都有独立开关，须核准同病同次及所指。
    for j, ref, need, head in (
            (1982, "SW17.7@6", {3046, 3047, 3048}, 3045),
            (1983, "SW17.7@7", {3050, 3051}, 3049),
            (1984, "SW17.7@8", {3053, 3054}, 3052),
            (2585, "SW19.69@5", {1147}, 4076),
            (2640, "SW19.78@6", {2498}, 4185),
            (2641, "SW19.78@7", {2498}, 4186),
            (15195, "LS10.11@35", {21367, 21401}, 21407)):
        check(j, ref, need, head)
    eyes = {}
    for j, (organ, color, site, n, excluded_ref, offset) in enumerate(zip(
            "肝心脾肺肾", "青赤黄白黑", ("脐左", "脐上", "当脐", "脐右", "脐下"),
            (9, 8, 13, 8, 9), (13, 10, 15, 10, 13), (3, 1, 4, 2, 5))):
        pos, key = read(53314+j, "link/state.pulse."+organ)
        neg, excluded = read(22558+j, f"NJ16.{5+j}@{excluded_ref}")
        gate = pos & neg
        signs = pos - gate
        require(atoms[key] == ["class", "NJ16", organ] and excluded == -key and
                len(signs) == n and neg - gate == {-v for v in signs}, organ)
        require(len(gate) == 2 and ["case_domain", "obtained_pulse"] in [atoms[i] for i in gate]
                and ["observed", "得"+organ+"脉"] in [atoms[i] for i in gate]
                and ["exam", "pressure", site, "按之牢若痛"] in [atoms[i] for i in signs]
                and ["observed", "面"+color] in [atoms[i] for i in signs], organ)
        eye, place = read(20885+offset, f"LS74.3@{offset}")
        require([atoms[i] for i in eye] == [["observed", "目"+color]] and
                atoms[place] == ["actual", "located", "病位", "目"+color, organ, None], organ)
        cert = extra("目色病位转同次受病归属/"+organ)
        laws.append(bridge(gate | {place, cert}, key, "LS74.3/"+organ))
        eyes[organ] = (gate, signs, key, next(iter(eye)), place, cert)

    links = {}
    branch = "心主手厥阴心包络之脉"
    for ref, term, target in ((22, "面赤", 2445), (24, "喜笑不休", 32220),
                               (26, "烦心", 19997), (27, "心痛", 23922)):
        inputs, head = read(15160+ref, f"LS10.11@{ref}")
        kind = "是动病" if ref < 26 else "所生病"
        require(inputs == {21367, 21386 if ref < 26 else 21397} and
                atoms[head] == ["actual", "disease_sign", kind, branch, term, None] and
                atoms[target] == ["observed", term.removesuffix("不休")], term)
        links[target] = extra("经脉同诊对应/"+term)
        laws.append(bridge({head, links[target]}, target, "LS10.11/"+term))
    check(15188, "LS10.11@28", {21367, 21397}, 21399)
    require(atoms[21399][4] == "掌中热" and atoms[32223] == ["observed", "掌中热而啘"],
            "掌中热不补啘")

    check(1587, "SW08.58@8", {2439, 2443}, 2442)
    check(1589, "SW08.58@10", {2441, 2443}, 2442)
    check(13759, "LS04.5@7", {19430, 19431}, 19429)
    check(13760, "LS04.5@8", {19430, 19433}, 19432)
    align = extra("同一病程同一结局已死互斥")
    transfer = extra("十三难青面设例与灵枢得脉对齐")
    pulse = {s: extra("同一实测脉/"+s) for s in "浮涩短大缓散小滑"}
    for j, qualities in enumerate(("浮涩短", "大缓", "浮大散", "小滑")):
        laws.append(bridge({transfer, 2443} | {pulse[s] for s in qualities},
                           19431 if j < 2 else 19433, f"NJ08.20@{8+j}/LS04.5"))
    for death in (2442, 19429):
        laws.append(bridge({align, death, 19432}, 0, "death/"+str(death)))
    check(17325, "LS26.29@7", {24439}, 24438)
    check(23163, "NJ48.25@1", {2132, 33029, 33030}, 33028)
    check(23164, "NJ48.25@2", {2132, -33030, 33032}, 33031)
    require(atoms[25015] == ["observed", "中热"] and atoms[24439] == ["scope", "中热消瘅"],
            "中热不能单独补中热消瘅")
    combine = extra("同次中热与消瘅合读")
    preference = extra("同病便寒可供欲寒")
    variants, minor = [], []
    marks = set()
    for j in range(13779, 13841):
        ref, = p["laws"][j][3]
        need, head = read(j, ref)
        first, second, *after = sorted(need)
        label, grade = atoms[first][1], atoms[second][-1]
        require(ref.startswith("LS04.7@") and atoms[second] == ["observed_on", ["pulse", label], grade]
                and (after == [19546] if ref == "LS04.7@42" else not after), ref)
        marks.add((label, grade))
        variants.append((ref, need, head))
        if grade == "微小":
            require(atoms[head] == ["actual", "病候", label, "消瘅", None], ref)
            laws.append(bridge({combine, 25015, head}, 24439, ref+"/LS26.29"))
            minor.append((label, need))
    require(len(minor) == 5 and marks == {(s+"脉", g) for s in "心肺肝脾肾" for z in "急缓大小滑涩"
                                          for g in (z+"甚", "微"+z)}, "脉形与程度未覆盖")
    laws.append(bridge({24438, preference}, 33029, "LS26.29/NJ48.25"))
    return (dict(p, atoms=atoms), dict(p, atoms=atoms, laws=laws), eyes, links,
            (align, transfer, pulse), (variants, minor, combine, preference))


def cases(eyes, links, flags, inquiry):
    tests = Tests()
    expected = {}

    def ask(name, given, target, old, new):
        tests.ask(name, given | {TOPIC}, (target,) if target else ())
        expected[name] = (old, new)

    for organ, (gate, signs, key, eye, place, cert) in eyes.items():
        for side, facts in (("是", gate | signs), ("非", gate | {-i for i in signs})):
            ask((organ, side), facts, key, side, side)
            for i in sorted(facts):
                ask((organ, side, i), facts-{i}, key, "?", "?")
        denied = gate | {-i for i in signs}
        ask((organ, "目色单问病位"), {eye}, place, "是", "是")
        ask((organ, "目色与得脉"), gate | {eye, cert}, key, "?", "是")
        ask((organ, "目色异病"), denied | {eye}, key, "非", "非")
        for other, (_, _, _, color, _, _) in eyes.items():
            ask((organ, "对照", other), denied | {color, cert}, key, "非",
                "冲突" if other == organ else "非")
        full = denied | {eye, cert}
        for i in sorted(full):
            ask((organ, "撤", i), full-{i}, key, "非" if i in (eye, cert) else "?",
                "非" if i in (eye, cert) else "?" if i in gate else "是")
    gate, signs, heart, _, _, _ = eyes["心"]
    premise = gate | {21367, 21386, 21397}
    direct = signs - set(links)
    require(direct == {23639, 32221, 32222, 32223}, direct)
    full = premise | direct | set(links.values())
    for i in sorted(full):
        ask(("心包撤项", i), full-{i}, heart, "?", "?")
    for mask in subsets(set(links.values())):
        ask(("对应", tuple(sorted(mask))), premise | direct | mask, heart, "?",
            "是" if len(mask) == 4 else "?")
    for given in subsets(signs):
        ask(("心例全补证", tuple(sorted(given))), premise | given | set(links.values()), heart,
            "是" if signs == given else "?", "是" if direct <= given else "?")
    for mask in product((-1, 0, 1), repeat=4):
        given = {i*b for i, b in zip(sorted(direct), mask) if b}
        ask(("余四项", mask), premise | given | set(links.values()), heart, "?",
            "是" if direct == given else "?")
    for i, cert in links.items():
        ask(("证据冲突", i), premise | {cert, -i}, heart, "?", "冲突")
        ask(("各自补入", i), premise | (signs-{i}) | {cert}, heart, "?", "是")
    ask("不以掌热代合证", full - {32223}, 21399, "是", "是")
    ask("不以掌热补啘", full - {32223}, 32223, "?", "?")
    ask("不以喜笑反推不休", gate | {32220, links[32220]}, 21394, "?", "?")
    ask("两支不可互推", gate | {21367, 21386}, 21397, "?", "?")
    ask("支分竞争", (full - {links[2445]}) | {53130}, heart, "?", "是")
    for key, goal, need in (("声如室中言", 3045, {3046, 3047, 3048}),
                            ("言微", 3049, {3050, 3051}), ("衣被不敛", 3052, {3053, 3054}),
                            ("寸口大一倍", 21407, {21367, 21401})):
        for given in subsets(need):
            expected_value = "是" if given == need else "?"
            ask((key, tuple(sorted(given))), given, goal, expected_value, expected_value)
    ask("寸口人迎之比不补心脉", {21367, 21401}, 32219, "?", "?")
    for q in (4076, 4185, 4186):
        ask(("问病", q), {1147, 2498}, q, "是", "是")
    ask("应问不代口干", {1147, 2498}, 23639, "?", "?")
    variants, minor, combine, preference = inquiry
    for ref, need, head in variants:
        ask(("脉形", ref), need, head, "是", "是")
        for i in sorted(need):
            ask(("脉形撤项", ref, i), need-{i}, head, "?", "?")
    for organ, need in minor:
        cold = {2132, 25015, combine, preference} | need
        given = cold | {33030}
        ask(("切后问", organ), given, 33028, "?", "是")
        for i in sorted(given):
            ask(("切后问逐撤", organ, i), given-{i}, 33028, "?", "?")
        ask(("直接欲寒", organ), given-{preference} | {33029}, 33028, "是", "是")
        ask(("反证便寒", organ), given | {-33029}, 33028, "?", "冲突")
        # 欲温和便寒试作同次不同来源。未知、补肯、补否逐一核验两项联合判断。
        for report, fu, zang in product((0, 1, -1), (1, -1), (1, -1)):
            facts = cold | {33032, fu*33028, zang*33031}
            if report:
                facts.add(report*33030)
            old = report == -1 and zang == -1
            new = old or (report == 1 and fu == -1)
            ask(("问诊合答", organ, report, fu, zang), facts, None,
                "冲突" if old else "", "冲突" if new else "")

    align, transfer, pulse = flags
    for observed in subsets(pulse):
        win = set("浮涩短") <= observed or set("大缓") <= observed
        grow = set("浮大散") <= observed or set("小滑") <= observed
        terms = {pulse[v] for v in observed}
        for eye, miss in product((None, 2439, 2441), (False, True)):
            facts = {align, transfer, 2443} | terms | ({eye} if eye else set()) | ({19430} if miss else set())
            conflict = bool(miss and grow and (eye or win))
            ask(("色脉", "".join(sorted(observed)), eye, miss), facts, None, "", "冲突" if conflict else "")
    for eye, group in product((None, 2439, 2441), ("浮大散", "小滑")):
        for win in ("浮涩短", "大缓") if eye is None else ("",):
            facts = {align, transfer, 2443, 19430} | {pulse[v] for v in group+win}
            if eye:
                facts.add(eye)
            for i in sorted(facts):
                ask(("色脉逐撤", eye, group, win, i), facts-{i}, None, "", "")
    return tests, expected


def whole_vectors(eyes, program, fixed, shared):
    # 逐脏分别给足所有实际证候，另试两个归属值。给出的归属只用于检查补全。
    rows, predicted = [], []
    for gate, signs, key, _, _, _ in eyes.values():
        for positive in subsets(signs):
            evidence = {TOPIC} | gate | positive | {-s for s in signs-positive}
            for q in (key, -key):
                rows.append(evidence | {q})
                if (q == key and not positive) or (q != key and signs == positive):
                    predicted.append(len(rows)-1)
    block = run(program, fixed, shared, rows, "十六难完整向量")
    require(sorted(b["input"] for b in block[1]["bad"]) == predicted, "向量有额外限制或遗漏")
    return block


def pulse_counts(result):
    for eye in (None, 2439, 2441):
        rows = [set(k[1]) for k, a in result.items() if isinstance(k, tuple)
                and k[0] == "色脉" and k[2] == eye and k[3] and a == "冲突"]
        narrow = [r for r in rows if not set("滑涩") <= r]
        minimal = [r for r in rows if not any(t < r for t in rows)]
        require(len(minimal) == (2 if eye else 4), (eye, minimal))
        print("同次明失应脉", eye, "冲突", len(rows), "排滑涩后", len(narrow),
              "再排大小后", sum(not set("大小") <= r for r in narrow),
              "极小脉组", ["".join(sorted(r)) for r in minimal])


def replay(blocks):
    """所有列用索引回放。另按工程真析取格式送全规则、完整外给域及全部触发列。"""
    os.environ["MEDICAL_HARNESS_REPLAY"] = "interpreted"
    print(invoke(["--run", "Replay.lean"], emit(blocks), len(blocks)), flush=True)
    rows = [str(len(blocks))]
    for p, check, _ in blocks:
        active = check["active"]
        index = {v: i for i, v in enumerate(active)}
        choices = _options(p, "joint", active, None)[0]
        triggers = {opt["trigger"] for opt in choices.values()}
        cases = [(a, m) for a, m in zip(p["inputs"], check["model"]) if not triggers.isdisjoint(m)]
        rows.append(f"{len(active)} {len(choices)} {len(cases)}")
        for j in active:
            need, head = p["laws"][j][:2]
            rows.append(" ".join(map(str, [head, *need])))
        for opt in choices.values():
            rows.append(" ".join(map(str, [opt["trigger"], index[opt["denial"]],
                                           *(t for pair in opt["members"] for t in pair)])))
        rows.append(" ".join(map(str, sorted({x for given in p["inputs"] for x in given}))))
        for given, m in cases:
            rows.extend(" ".join(map(str, row)) for row in (given, m))
    print(invoke(["--run", "ReplayOptions.lean"], "\n".join(rows)+"\n", len(blocks)), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--detail", action="store_true")
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    check_text()
    g = joined(load(DATA)["global"])
    fixed, shared = mapping(g, False)
    base, trial, eyes, links, flags, inquiry = build(g)
    tests, expected = cases(eyes, links, flags, inquiry)
    blocks = [whole_vectors(eyes, base, fixed, shared)]
    for i, program in enumerate((base, trial)):
        block = run(program, fixed, shared, list(tests.index), ("有据联合", "四诊试设")[i])
        blocks.append(block)
        result = tests.read(block, args.detail)
        for name, pair in expected.items():
            require(result[name] == pair[i], (name, result[name], pair[i]))
        for section in ("对照", "心例全补证", "余四项", "脉形", "脉形撤项", "切后问", "切后问逐撤",
                        "问诊合答", "色脉", "色脉逐撤"):
            counts = Counter(a or "有模型" for k, a in result.items() if isinstance(k, tuple) and
                             (k[0] == section or (k[1] == section and section == "对照")))
            print(section, dict(counts))
        if i:
            pulse_counts(result)
    if args.replay:
        replay(blocks)


if __name__ == "__main__":
    main()
