"""在有据联合的同一套参数上检验候选合读。只建内存视图，原表仍作对照。"""
from argparse import ArgumentParser
from collections import ChainMap, defaultdict
from contextlib import redirect_stdout
from io import StringIO

from global_clinical import _eligible
from global_closure import accepted
from global_ledger import require
from global_named import joined
from global_program import ordered_codes
from global_pulse_terms import I
from global_regions import change
from lookup import read_document
import unified_classification as classification
import unified_reference as reference


# 只在原有受事已能确定的地方分开，不添从旧词到新词的推论。
TERMS = {40565, 30960, 42052, 6937}
CARE = {25168, 25169, 25170, 25171, 37041}


def _subjects(g, atoms, laws):
    # prepare 还列举其他异读。只取未加桥的受事表，按所选词重新连续编号。
    with redirect_stdout(StringIO()):
        separated, _, _, available, _, changes = reference.prepare(g)
    slots, rename = {}, {}
    for slot, idx in available.items():
        if slot[0] in TERMS:
            slots[slot] = rename[idx] = len(atoms)
            atoms.append(separated["atoms"][idx])
    mapping = {}
    for j, scope in changes.items():
        replace = {a: rename[t] for a, t in scope.items() if a in TERMS}
        if not replace:
            continue
        mapping[j] = replace
        def move(a):
            return replace.get(abs(a), abs(a)) * (-1 if a < 0 else 1)
        body, head, role, refs = laws[j]
        laws[j] = [list(ordered_codes(map(move, body))), move(head), role, refs]
    require(len(slots) == 9 and len(mapping) == 14, "四处所指的分组或涉及的律已变")
    return slots, mapping


def _instances(g, fixed, personal, topic, mapping):
    """原规定列按来源取受事，沿用同人延拓。其余同形的原分支各用各的律号。"""
    groups = defaultdict(list)
    for key, n in g["profiles"]["joint"]["mandatory"].items():
        groups[n].append(key)
    ids = sorted(groups)
    rows, moved = [], {}
    for n in ids:
        facts = set(g["program"]["inputs"][n]) | fixed
        if n in personal:
            facts.add(topic)
        for a in tuple(facts):
            if abs(a) not in TERMS:
                continue
            if a == -40565 and groups[n] == ["肝病脾旺例外"]:
                j = 28990
            elif a == 30960 and groups[n] == ["domain/" + str(n)]:
                j = 23915
                require(g["program"]["laws"][j][0] == [a], "病人行走的规定列错位")
            else:
                raise ValueError(("规定列缺受事依据", n, a, groups[n]))
            target = mapping[j][abs(a)] * (-1 if a < 0 else 1)
            moved[n] = (j, a, target)
            facts.remove(a)
            facts.add(target)
        rows.append(list(ordered_codes(facts)))
    require(len(rows) == 10134 and {j for j, _, _ in moved.values()} == {28990, 23915},
            "规定列范围变化")
    return ids, rows, moved


def build(g):
    """g 为 joined 后的原表。只覆盖程序、联合生效律号，旧见证不充作新见证。"""
    fixed, shared = classification.mapping(g, False)
    profile = g["profiles"]["joint"]
    clinical = g["clinical"]["profiles"]["joint"]
    columns, branches = _eligible(g, "joint")
    people = set().union(*branches.values())
    topic = clinical["topic"]
    require(topic == classification.TOPIC and columns == clinical["columns"] and
            (len(columns), len(people), len(shared)) == (10563, 18364, 40),
            "受诊者范围或共享量变化")
    old = g["program"]

    # 《金鉴》合注伤寒、无汗、表实只限两条的处置，〔51〕病在表照旧。
    # 《温病条辨》“最喜發汗”取一般建议，另存于仲景的可汗指征之外。
    p, codes, _, _ = change(g, "both_layered")
    qualified, _, _, _ = change(g, "qualified")
    atoms, laws = p["atoms"], p["laws"]
    indication, excess = codes[I], codes["observed", "表实"]
    general = laws[37041][1]
    require(atoms[:general] == qualified["atoms"] and
            atoms[general] == ["general_advice", "act", "induced_sweating"] and
            indication != general, "两项语气或表实错位")
    laws[25168:25172] = qualified["laws"][25168:25172]
    for j in range(25168, 25172):
        require(set(laws[j][0]) == set(old["laws"][j][0]) | {33836, -721, excess} and
                laws[j][1] == (indication if j in (25168, 25170) else old["laws"][j][1]),
                ("处置范围变化", j))
    slots, mapping = _subjects(g, atoms, laws)

    # 只接阳明温病到温病、当诊中焦的两个方向，不接复核和下焦试验。
    first = len(laws)
    extra = classification.extended(p)["laws"][first:first+2]
    require([r[:3] for r in extra] ==
            [[[classification.W], h, "bridge"] for h in (classification.WARM, classification.MID)],
            "阳明温病的两项对应变化")
    laws.extend(extra)
    active = list(accepted(laws, "joint"))
    changed = {j for j, row in enumerate(old["laws"]) if row != laws[j]}
    require(active == profile["active"] + [first, first+1] and
            changed == set(mapping) | CARE and changed <= set(profile["active"]) and
            all(laws[j][2:] == old["laws"][j][2:] for j in changed), "改动超过预定范围")
    require(27001 in active and 53384 in active and
            laws[53384][:2] == [[37778], 6434] and {37778, -6434} <= set(laws[27001][0]),
            "猪苓汤空支须按原号保留至重放后")
    ids, required, moved = _instances(g, fixed, set(columns), topic, mapping)
    profiles = ChainMap({"joint": ChainMap({"active": active}, profile)}, g["profiles"])
    table = ChainMap({"program": p, "profiles": profiles}, g)
    return dict(table=table, slots=slots, mapping=mapping, required=required,
                required_ids=ids, moved=moved, fixed=fixed, shared=shared, people=people,
                topic=topic, indication=indication, excess=excess, general=general,
                changed=sorted(changed), added=[first, first+1])


def scope(g, reading):
    """另试吴氏汗法的适用条件。缺记保留未定，不改变原候选及其规定输入。"""
    from global_conflicts import relevant
    table = reading["table"]
    p = table["program"]
    old = p["laws"]
    laws = old.copy()
    active = table["profiles"]["joint"]["active"]
    warm = classification.WARM
    # 第四条正文中每一个宜方分支的原词号和四项明排均须在场。
    shared = {6046, 21590, 36559, -49492, -49493, -49494, -49497}
    for j, label in enumerate((49490, 49219, 49491, 49496), 35966):
        require(old[j] == [list(ordered_codes(shared | {label})), 35114,
                           "direct", {"WB01A.12@1": 15}], ("上焦四宜桂枝汤前件有变", j))
    # 第二十五条注已将暑温、湿温另论。两个“忌汗”的后件仍分别检查。
    exclusions = {-49493, -49494}
    require(old[37047][:2] == [list(ordered_codes({warm} | exclusions)), 33957] and
            old[37047][3].get("WB01D.17@8", 0) & 4, "第二十五条注的适用范围变化")
    changes = {35980: ("WB01A.13@4", [warm], 16561, exclusions),
               36068: ("WB01A.20@1", [warm], 33957, exclusions),
               35987: ("WB01A.13@11", [6046, 36559, warm], 35214, shared)}
    for j, (source, needs, head, extra) in changes.items():
        require(old[j] == g["program"]["laws"][j] == [needs, head, "direct", {source: 15}]
                and j in active, ("候选原前件或语气有变", j))
        laws[j] = [list(ordered_codes(set(needs) | extra)), *old[j][1:]]
    # 许可未要求四类之一。保留它和正文宜方的差别。两处同一禁令不合并引文。
    require(laws[36068][:2] == laws[37047][:2] and laws[36068][3] != laws[37047][3] and
            laws[38736] == g["program"]["laws"][38736], "两处发汗禁令或中焦十三变动")
    require(list(accepted(laws, "joint")) == active and
            relevant(laws, active)[0] == relevant(old, active)[0], "限读改变了外给范围")
    altered = ChainMap({"program": dict(p, laws=laws)}, table)
    return dict(reading, table=altered, changed=sorted(set(reading["changed"]) | changes.keys()),
                scoped=True)


def scope_cases(doc, reading, limited):
    """用同一诊次的证据重放两读。补给的明否是检验条件，不填入医案。"""
    from global_closure import consequences
    from global_conflicts import relevant
    from unified_branches import check
    from unified_event_clock import sources
    from unified_reading_cases import bind, load_cases, EPIDEMIC, NOTES

    quotes = sources(doc, {"WB00A.9@7", "WB01A.12@1", "WB01A.12@4", "WB01A.13@4",
                           "WB01A.13@11", "WB01A.20@1", "WB01D.17@8", "WB01D.17@13",
                           "WB01C.1@1", "WB04A.3@23", "WB06C.6@10", "WB02B.19@2", "WB02B.20@10"})
    for key in sorted(quotes):
        print(key, quotes[key])
    _, views = bind(load_cases())
    require("溫熱自汗，脈浮" in EPIDEMIC[129] and "最忌足三陽表藥發汗" in EPIDEMIC[129]
            and "溫病脈浮自汗" in EPIDEMIC[131], "梁案两诊摘录有变")
    print("吴鞠通医案卷一风温F51", NOTES["F51"].words, NOTES["F51"].scope)
    print("梁案初四的足三阳表药禁语不作通禁输入。初六另试分读脉浮、自汗，不续给初四的温热。")
    print(EPIDEMIC[129], EPIDEMIC[131])
    # 另验同诊异读及撤项。规则 38736 保持下后、无汗及脉浮洪三项限制。
    warm = classification.WARM
    liang = {3289, 35505, warm}
    white = set(reading["table"]["program"]["laws"][38736][0])
    cases = {
        "风温F51": views["按本诊"]["F51"] - {reading["topic"]}, "梁初四": {3289, 35505, 49219},
        "梁初六": liang, "试补非暑": liang | {-49493}, "试补非湿": liang | {-49494},
        "试补两项明排": liang | {-49493, -49494}, "太阴温病": {49685},
        "脉浮咽喉干燥": {3289, 36411}, "溢饮兼阳明温病": {3191, 53140},
        "溢饮兼阳明温病明排暑湿": {3191, 53140, -49493, -49494},
        "下后无汗脉浮洪": white, "另给太阴温病": white | {49685},
        "温病初起恶风寒": {warm, 6046, 36559},
        "阳明温病试给手太阴和明排": {53140, 6046, 36559, 21590, -49492, -49493, -49494, -49497},
    }
    for j in range(35966, 35970):
        cases["上焦四正文" + str(j)] = set(reading["table"]["program"]["laws"][j][0])
    targets = {33957: "禁发汗", 35214: "许可桂枝汤", 35114: "宜桂枝汤"}
    questions = [s*q for q in targets for s in (1, -1)]
    for title, view in (("候选合读", reading), ("汗法限读", limited)):
        table = view["table"]
        p, active = table["program"], table["profiles"]["joint"]["active"]
        external = relevant(p["laws"], active)[0]
        inputs, fixed = [], view["fixed"] | {view["topic"]}
        for facts in cases.values():
            require(facts <= external, ("单诊资料超出原外给范围", facts - external))
            inputs.append(sorted(fixed | facts))
            inputs.extend(sorted(fixed | facts | {q}) for q in questions)
        models = check(p, active, inputs, view["shared"], view["fixed"])
        live, hits, bad = consequences(p["laws"], active, inputs)
        watch = {16561, 33957, 34667, 35114, 35214, 37777, 37952}
        paths = [j for j in active if p["laws"][j][1] in watch]
        print(title, "每诊另给受诊者与固定共同量。+、-、0 分别表示肯定、明否、两边都不取。")
        for n, (label, facts) in enumerate(cases.items()):
            i = (1 + len(questions))*n
            model = models[i]
            fired = [(j, p["laws"][j][1]) for j in paths if i in hits[j]]
            if not model:
                print(label, sorted(facts), "受阻", bad[i], fired)
                continue
            answers = {}
            for k, (q, name) in enumerate(targets.items()):
                neither = not {q, -q}.intersection(model)
                require(neither or i in live[q] or i in live[-q], ("未取值须另验", label, q))
                possible = (models[i+2*k+1], models[i+2*k+2], neither)
                answers[name] = "".join(s for s, ok in zip("+-0", possible) if ok)
            print(label, sorted(facts), "可补", fired, "各问分别可取", answers)


def describe(g, reading):
    table = reading["table"]
    p = table["program"]
    print("有据联合原表、" + ("汗法限读" if reading.get("scoped") else "候选合读") + "生效律",
          len(g["profiles"]["joint"]["active"]),
          len(table["profiles"]["joint"]["active"]), "原号保留", 27001)
    print("固定共同文字", sorted(reading["fixed"]), "其余未给的共同原子",
          sorted(reading["shared"] - set(map(abs, reading["fixed"]))))
    print("受诊者", reading["topic"], "同人分支", len(reading["people"]),
          "规定列", len(reading["required"]), "其中含受诊者",
          sum(reading["topic"] in row for row in reading["required"]))
    for (old, subject), i in reading["slots"].items():
        print("所指", old, p["atoms"][old][1], subject, i)
    for n, (j, a, b) in reading["moved"].items():
        print("规定列", n, "依据律", j, "原值", a, "现值", b)
    for key in ("excess","indication","general"):
        print("分开记录", reading[key], p["atoms"][reading[key]])
    for j in reading["changed"] + reading["added"]:
        body, head, _, refs = p["laws"][j]
        old = g["program"]["laws"][j][:2] if j in reading["changed"] else "单向试接"
        print("律", j, *refs, old, "→", body, head)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--models", action="store_true", help="验规定列、全部分支与同人延拓")
    parser.add_argument("--projections", action="store_true", help="验七分书投影")
    parser.add_argument("--inputs", action="store_true", help="验外给域极小禁组")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--examples", action="store_true", help="按原分项重放候选合读实例")
    mode.add_argument("--scope", action="store_true", help="另试汗法与桂枝汤许可限定，逐诊对照原候选")
    parser.add_argument("--lean", action="store_true", help="为规定列与实例另做 Lean 重放，投影自带重放")
    args = parser.parse_args()
    if args.lean and not (args.models or args.examples):
        parser.error("--lean 须配合 --models 或 --examples")
    doc = read_document()
    g = joined(doc["global"])
    research = doc["research"] if args.examples else None
    reading = build(g)
    selected = scope(g, reading) if args.scope else reading
    describe(g, selected)
    if args.scope:
        scope_cases(doc, reading, selected)
    del doc
    if args.examples:
        from unified_reading_examples import examples
        examples(g, research, reading, lean=args.lean)
        del research
    if args.models:
        from unified_reading_models import replay
        replay(g, selected, lean=args.lean)
    if args.projections:
        from unified_reading_projections import project
        project(g, reading, scoped=args.scope)
    if args.inputs:
        from unified_reading_inputs import boundary
        boundary(g, selected)


if __name__ == "__main__":
    main()
