"""应用入口的无遗漏核对、撤项、输入隔离和反证回读。"""
from copy import deepcopy
from itertools import product
import json
from .certificate import check_diagram, check_supplements, evaluate
from .diagram import atom, opposite, require, compile_spec, supplements, describe, at_index, unpack
from .engine import solve, verify, forward, volume
from .examples import cases, example, OPENING
from .paths import build, SEVEN
from .transmission import TRIALS, analyze


def rejected(action):
    try:
        action()
    except (ValueError, KeyError, TypeError, IndexError):
        return
    raise ValueError("应拒绝的变动得到接受")


def probes():
    """对每个布尔三元函数核所有部分报告，另用独立枚举求极小补证。"""
    keys = ["a", "b", "c"]
    cube = list(product((False, True), repeat=3))
    rows = [{k if b else opposite(k) for k, b in zip(keys, point)} for point in cube]
    tests = [frozenset(x for x in terms if x)
             for terms in product(*[(None, k, opposite(k)) for k in keys])]
    domain = [k for k, s in enumerate(rows) if "a" not in s or "b" in s]
    for table in range(256):
        yes = [i for i in range(8) if table & (1 << i)]
        spec = {"inputs": keys, "rules": {
            "bound": {"kind": "约束", "any": [["!a"], ["b"]]},
            "ask": {"kind": "提问", "any": [sorted(rows[i]) for i in yes]}}}
        cert = compile_spec(spec, set())
        check_diagram(spec, set(), cert)
        require(int(volume(cert)) == len(domain), "全域行数")
        sufficient = []
        for t in tests:
            compatible = [i for i in domain if t <= rows[i]]
            if compatible and all(i in yes for i in compatible):
                sufficient.append(t)
        for menu in (set(keys), {"a", "c"}):
            basis = supplements(cert, "ask", menu)
            check_supplements(cert, "ask", menu, basis)
            found = describe(keys, basis)["minimal"]
            expected = {t for t in sufficient if {atom(x) for x in t} <= menu
                        and not any(s < t for s in sufficient)}
            require(expected == {frozenset(s) for s in found}, ("极小集", table))
        for bits in rows:
            if rows.index(bits) in domain:
                value = evaluate(spec, set(), keys, sorted(bits & set(keys)))
                require(("ask" in value) == (rows.index(bits) in yes), "全行回代")
    chart = compile_spec(build(), set())
    basis = supplements(chart, "noAction", set(chart["order"]))
    check_supplements(chart, "noAction", set(chart["order"]), basis)
    listing = unpack(chart["order"], basis)
    n = listing.counts[listing.root]
    require(n == 627304 and len(listing.nodes) == 5093, "全菜单补证规模")
    for i in (0, n//2, n-1):
        terms = at_index(chart["order"], listing, i)
        check = compile_spec(build(), set(terms))
        _, yes, no = check["queries"]["noAction"]
        require(yes and not no, ("补证按序回代", i))
    return len(tests)*256


def direct():
    """直接按原条和本次释义写整行约束。与按环节所得的根号在全解释域上核相等。"""
    from .diagram import Diagram
    checks = 0
    for options in ((), ("辛温通禁",), ("初起兼限银翘", "始病不接本诊"),
                    ("反读第一条", "身热作发热", "汗出作自汗", "可汗作本次许可"),
                    ("形似只取明给", "独大亦须不缓不紧")):
        spec = build("初诊", options)
        cert = compile_spec(spec, set())
        check_diagram(spec, set(), cert)
        graph = Diagram(cert["order"])
        for j, node in enumerate(cert["nodes"], 2):
            require(graph.split(*node) == j, "图不规范")
        base = dict(zip(cert["order"], cert["roots"]))
        def read(t):
            if type(t) is int:
                return t
            return negate(base[t[1:]]) if t.startswith("!") else base[t]
        def both(*terms):
            return graph.gate("all", [read(t) for t in terms])
        def either(*terms):
            return graph.gate("any", [read(t) for t in terms])
        def negate(t):
            return graph.gate("not", [read(t)])
        def check(k, rhs):
            nonlocal checks
            require(both(cert["domain"], rhs) == cert["queries"][k][1], ("分步求解有误", k, options))
            checks += 1

        # 首两支在原始分项中重取条件。病类判断与补全中同次病类须相容。
        def rule(id, subject=True):
            origin = spec["sources"][id]
            keys = ([origin["subject"]] if subject else []) + origin["conditions"]
            return both(*keys)
        a = rule("SH05B.5@1")
        b = rule("SH05B.1@5")
        check("Z13", a)
        check("Z12", b)
        check("Z2", rule("SH05A.3@1"))
        check("Z95", rule("SH06C.29@1"))
        positive = either(a, b, rule("SH05B.10@1"), rule("SH06C.29@2"))
        barred = either(both("太阳病", "下后", "!气上冲"), "酒客病",
                        both("发热", "脉浮紧", "!汗出"), both("拟再行桂枝汤", either("下后", "已发汗")),
                        both("太阳病", "三日", "仍不解", either("已发汗", "已吐", "下后", "已温针")))
        check("SH195", both(positive, negate(barred)))
        check("SH751", rule("SH07C.26@3"))
        include = either("风温", "温热", "温疫", "冬温")
        scope = both("手太阴", include, *["!" + t for t in spec["sources"]["WB01A.12@1"]["exceptions"]])
        cinnamon = both(scope, "初起", "恶风寒")
        check("W4G", cinnamon)
        check("WB100", 0 if "辛温通禁" in options else cinnamon)
        check("WB103", both(scope, "但热", "!恶寒", "口渴", "初起" if "初起兼限银翘" in options else 1))
        check("WB111", both("手太阴", "风温", "但咳", "身不甚热", "微渴"))
        seven = rule("WB01B.9@1")
        check("W7", seven)
        other = list(spec["sources"]["WB01D.2@3"]["conditions"])
        if "形似只取明给" not in options:
            other[0] = either(other[0], both("头痛", "身痛", "发热", "恶寒"))
        check("W22", both(*other))
        # 一条独立的第七条路径仍在时，第二十二条的归例不撤销它。
        valid22 = both(*other, "!纯热不兼湿", "!脉芤甚")
        check("WB117", both(either(seven, valid22), "!脉浮弦而细", "!脉沉", "口渴", "汗出"))
    return checks


def change():
    """命名、给证、剂次和求解表若被改动，核对端应发现差异。"""
    case = example("first")
    output = solve(case)
    require(output["record"]["facts"] == OPENING, "给证")
    corrupted = 0
    def alter(path, value):
        nonlocal corrupted
        node = output
        for p in path[:-1]:
            node = node[p]
        old = node[path[-1]]
        node[path[-1]] = value
        rejected(lambda: verify(output))
        node[path[-1]] = old
        corrupted += 1
    main = ["readings", "主读"]
    joint = [*main, "views", "joint"]
    alter([*main, "scheme", "rules", "Z13", "any"], [["头痛"]])
    alter([*joint, "certificate", "nodes", 0, 1], 1)
    alter([*joint, "certificate", "queries", "Z13", 1], 0)
    alter([*joint, "answers", "Z13", "for"], [])
    alter([*joint, "common"], ["SH195"])
    alter([*joint, "supplements", "Z13", "minimal"], [])
    alter([*joint, "supplements", "W4G", "family"], {"nodes": [], "root": 0})
    alter(["case", "records", 0, "patient"], "P2")
    verify(output)
    first = example("first-stop")
    unlinked = deepcopy(first)
    unlinked["records"][-1]["dose"] = "another"
    missing = solve(unlinked)
    require(not missing["common"] and
            missing["readings"]["主读"]["as_of_first"] ==
            solve(first)["readings"]["主读"]["as_of_first"], "后诊改变已封存首诊")
    for k, edit in (("patient", "P3"), ("course", "C2"), ("episode", "A2"), ("visit", "V2")):
        wrong = deepcopy(first)
        wrong["prior"][k] = edit
        rejected(lambda: solve(wrong))
    for bad in ({"facts": ["W4G"]}, {"facts": ["初服"]}, {"facts": ["发热"], "scope": "SH"},
                {"facts": [], "options": ["错字"]}, {"facts": [], "together": [["未定义"]]},
                {"facts": ["!"]}, {"decision": {}, "records": []}):
        rejected(lambda: solve(bad))
    # 同号原方与改药、改量、改制法、改方后要求分开。
    rx = solve(example("zhang"))["review"]["versions"]["SH195"]["candidate"]
    for section, i, item, new in (("slots", 0, "material", "甘遂"),
                                 ("slots", 0, "quantity", None),
                                 ("slots", 0, "process", []),
                                 ("post", 13, "object", "继续")):
        candidate = deepcopy(rx)
        candidate[section][i][item] = new
        res = solve({**example("zhang"), "trace": False, "supplement": [], "review": {"SH195": candidate}})
        row = res["review"]["versions"]["SH195"]
        require(not row["matches"] and row["differences"], ("审方漏项", item))
        if new == "甘遂":
            require(row["flagged"], "药对未识别")
        verify(res)
    return corrupted


def check():
    trials, checked = cases(), 0
    for name, case in trials.items():
        packet = solve(case)
        verify(json.loads(json.dumps(packet, ensure_ascii=False)))
        def view(read="主读", who="joint"):
            return packet["readings"][read]["views"][who]
        joint = view()
        if name == "first":
            require(not joint["positive"] and joint["supplements"]["Z13"]["size"] == 3 and
                    joint["supplements"]["W4G"]["size"] == 7, "首例错误")
        elif name == "pulse":
            require([bool(view(k)["positive"]) for k in packet["readings"]] == [False]*3 + [True], name)
        elif name == "zhang":
            require("Z95" in joint["proof"] and "Z2" not in joint["proof"] and
                    joint["supplements"]["SH195"]["size"] == 4, name)
        elif name == "zhang12":
            require(all(k in joint["proof"] for k in ("Z2", "Z12", "Z13")), name)
        elif name == "barred":
            require(joint["blocked"] == {"SH195": ["Z17"]}, name)
        elif name == "wu3":
            require("W3" in joint["proof"] and view("或只分末项")["answers"]["W3"]["status"] == "排除", name)
        elif name == "wu":
            require(joint["common"] == ["WB100"] and view("通禁")["blocked"] == {"WB100": ["W25same"]}
                    and not view("不接始病位置")["positive"] and not packet["common"], name)
        elif name == "wu-open":
            require(not joint["positive"] and joint["supplements"]["W4G"]["size"] == 4, name)
        elif name == "wu-excluded":
            require("W4out" in joint["proof"] and "W4G" not in joint["proof"], name)
        elif name == "both":
            require(packet["readings"]["主读"]["across_sources"] == {"names": ["桂枝汤"], "common": []}
                    and joint["common"] == ["SH195", "WB100"], name)
        elif name == "sweat":
            require(set(view("许可同指")["conflict"]["core"]) == {"脉浮", "温病"}, name)
        elif name == "cool":
            require(joint["common"] == ["WB103"] and "WY4" in joint["proof"] and "WY5" in joint["proof"]
                    and joint["answers"]["WYbase"]["status"] == "排除" and not view("时限同用")["common"], name)
        elif name == "six":
            require(not joint["positive"] and "W7m3" not in joint["proof"]
                    and "W7m3" in view("放宽注文")["proof"], name)
        elif name == "white":
            require("W7" in joint["proof"] and joint["supplements"]["WB117"]["size"] == 2, name)
            for i, s in enumerate(SEVEN, 1):
                changed = joint["withdraw"][s]
                require("W7" in changed and [j for j in range(1, 7) if f"W7m{j}" in changed] == [i], s)
        elif name == "white-other":
            require("WBH" in joint["proof"] and "WBHref" not in joint["proof"], name)
        elif name == "white-conflict":
            require(set(joint["conflict"]["core"]) == {"渴甚", "!口渴"} and
                    "WB117" in view("撤程度对应")["blocked"], name)
        elif name == "nine":
            require("W22" in joint["proof"] and "W22" not in view("撤自注")["proof"], name)
            s = build()
            for x in packet["record"]["facts"]:
                require("W22" not in forward(s, set(packet["record"]["facts"]) - {x}), x)
        elif name == "summer":
            require("W22cause" in joint["proof"] and joint["common"] == ["WB117"], name)
        elif name == "switch-unsure":
            require(joint["status"] == "逐份有据，不能共选" and joint["names"] == ["银翘散"], name)
        elif name == "borrow":
            require(view("转停续")["blocked"] == {"moreW": ["W5ban"]}, name)
        elif name == "first-missing":
            require(not joint["positive"] and joint["answers"]["stopZ"]["status"] == "未定", name)
        elif name in ("first-stop", "switch", "reduce", "white-end"):
            target = dict(zip(("first-stop", "switch", "reduce", "white-end"),
                              ("stopZ", "nextY", "lessY", "lessB")))[name]
            require(joint["common"] == [target] and "through_" + target in joint["proof"], name)
        elif name == "white22":
            require("W22" in joint["proof"] and "W7" not in joint["proof"], name)
        elif name == "batch":
            current, = packet["exposure"]["batches"]
            require(current["observed"] == {"升": "1"} and len(current["events"]) == 1, "同服重复或借后诊")
            changed = deepcopy(case)
            changed["decision"]["at"] = 6
            later = changed["records"][-1]
            later["amount"] = {"unit": "升", "value": "5/2"}
            batch, = solve(changed)["exposure"]["batches"]
            require(batch["observed"] == {"升": "7/2"} and len(batch["conflicts"]) == 2, "单次及累计量")
            changed["records"][-2]["ordinal"] = 3
            require(solve(changed)["exposure"]["conflicts"], "同次异录")
        else:
            raise ValueError("缺少检查 " + name)
        checked += 1
    comparison = [analyze(*settings)["least"] for settings in TRIALS.values()]
    require(comparison == [2, 5, 1, 4, 3, 4, 0, 0, 7, 1, 0, 3, 2, 6, 1], "补传下界")
    return {"入口回代": checked, "有向补传": len(comparison), "完整与分步比较": direct(),
            "三元函数与部分报告": probes(), "拒绝篡改": change()}
