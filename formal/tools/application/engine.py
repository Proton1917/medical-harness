"""临床文字的条件试验。先核解释域，再查决定。保留不能提出方案的解释。"""
from functools import lru_cache
from itertools import chain
from . import records
from .certificate import check_diagram, evaluate, check_supplements
from .diagram import atom, opposite, compile_spec, supplements, describe, require, witness
from .paths import AFTER, START, OPTIONS, VERSIONS, build, domain_kind

SCHOOLS = ("SH", "WB", "joint")
FIELDS = {"decision", "records", "phase", "facts", "options", "supplement", "menu", "together",
          "compare", "review", "trace", "prior"}
CONDITIONS = {"原属第四条例内": "W4scope", "原属太阴温病": "Wty", "原见恶风寒": "恶风寒"}
PREVIOUS = {"stopZ": "SH195", "moreZ": "SH195", "stopW": "WB100", "moreW": "WB100",
            "nextY": "WB100", "lessY": "WB100", "lessB": "WB117", "moreB": "WB117"}


def strings(data, name):
    require(isinstance(data, list) and all(isinstance(t, str) and t for t in data),
            name + " 须为非空字符串组成的列表")
    require(len(set(data)) == len(data), name + " 有重复项")
    return data


def take(case):
    """只从决定当时可得的记录生成输入。未覆盖的原话可保留在 raw，不能静默改词。"""
    require(isinstance(case, dict) and not case.keys() - FIELDS, "输入字段不合约定")
    if "decision" in case:
        require("records" in case and not ("phase" in case or "facts" in case), "不得混用原记录与简式")
        row = records.collect(case)
        phase = row["decision"]["phase"]
        for r in row["records"]:
            if row["by_record"][r["id"]]:
                term, kind = atom(r["fact"]), r["kind"]
                group = domain_kind(term)
                if group == "四诊":
                    require(kind in records.EXAMS, f"{term} 需明确诊察来源")
                else:
                    require(kind == group, f"{term} 必须来自{group}")
    else:
        require("facts" in case and "records" not in case and "prior" not in case, "须给 facts 或原记录")
        phase = case.get("phase", "初诊")
        facts = strings(case["facts"], "facts")
        row = {"facts": facts, "type": "同一患者、发作、时点与决定的条件设例",
               "by_fact": {x: [f"e{i}"] for i, x in enumerate(facts, 1)}}
    require(phase in ("初诊", "复察"), "首题时相须为初诊或复察")
    valid = START if phase == "初诊" else AFTER
    outside = [x for x in row["facts"] if atom(x) not in valid]
    require(not outside, f"不在本时相的可给域 {outside}")
    return phase, row


def join_visits(before, after, school):
    """用同一初诊解释支撑前后阶段。方后要求已服，已服不自动补出前次指征。"""
    # 初诊与复察的输入名、判断号分立。只有列出的原病史前提跨诊相接。
    common = CONDITIONS if school != "SH" else {}
    rules = {k: v for k, v in before["rules"].items()
             if v["kind"] != "决定投影" and k != "noAction"}
    for k, r in after["rules"].items():
        require(k not in rules, f"未分诊的条件 {k}")
        rules[k] = dict(r, any=[[common.get(t, t) for t in b] for b in r["any"]])
    for key in after["plans"]:
        rules["through_" + key] = dict(
            kind="完整路径", title=before["plans"][PREVIOUS[key]]["title"] + "至" + after["plans"][key]["title"],
            any=[[PREVIOUS[key], key]], sources=[], note="前诊通过所列审查，本方案有实服记录，复察有据")
    return dict(inputs=before["inputs"] + [x for x in AFTER if x not in common],
                rules=rules, plans=after["plans"], sources={**before["sources"], **after["sources"]},
                links=before["links"])


def prepare(case):
    phase, row = take(case)
    prior = None
    if "prior" in case:
        require(phase == "复察" and "decision" in case, "跨诊求解须以复察决定及原记录为准")
        first = case["prior"]
        d = case["decision"]
        require(first["phase"] == "初诊" and all(first[k] == d[k] for k in records.SCOPE[:3])
                and first["visit"] != d["visit"], "前诊须同人、同病程、同发作，另有诊次")
        a = [r for r in row["records"] if r["id"] == d.get("dose") and row["by_record"][r["id"]]]
        require(len(a) == 1 and a[0]["kind"] == "实服" and a[0]["fact"] in records.DOSES
                and a[0]["visit"] == first["visit"], "全程要求有前诊所指的实际服药，单诊可另查")
        earlier = records._order(d)
        require(earlier(first["at"], a[0]["occurred"]) and first["at"] != a[0]["occurred"],
                "须有初诊决定、实服、复察的顺序")
        require(not set(map(atom, row["facts"])) & CONDITIONS.keys(),
                "联合病史从前诊提取既往前提，不能在后诊另给一次")
        prior = {"decision": first, "records": case["records"]}
        _, earlier_row = take(prior)
        current = {k: v for k, v in row.items() if k != "records"}
        merged = {j: earlier_row["by_record"][j] + local for j, local in row["by_record"].items()}
        row = dict(row, prior={k: v for k, v in earlier_row.items() if k != "records"}, current=current,
                   facts=earlier_row["facts"] + row["facts"], by_record=merged,
                   excluded=[r for r in row["excluded"] if not merged[r["id"]]],
                   by_fact={**earlier_row["by_fact"], **row["by_fact"]})
    return phase, row, prior


def specification(case, phase, option_keys, school):
    spec = build(phase, option_keys, school)
    if "prior" in case:
        spec = join_visits(build("初诊", option_keys, school), spec, school)
    if "together" in case and school == "joint":
        rules = spec["rules"].copy()
        require(isinstance(case["together"], list), "together 须为分组列表")
        for i, terms in enumerate(case["together"]):
            require(strings(terms, "together") and all(atom(s) in spec["rules"] or
                    atom(s) in spec["inputs"] for s in terms), "联合问题不在本题")
            rules[f"together{i}"] = dict(kind="合问", title="、".join(terms), any=[terms],
                                          sources=[], note="必须有同一份解释，同时满足所列条件")
        spec = dict(spec, rules=rules)
    return spec


def forward(spec, given):
    """只从明给和已成立的依据出发。反面仅表示本路径被明确挡住。"""
    feet = {t: [t] for t in given}
    for x, y in spec["links"]:
        if x in feet and y not in feet:
            feet[y] = [x]
    for k, rule in spec["rules"].items():
        for body in rule["any"]:
            if all(t in feet for t in body):
                feet[k] = body
                break
        else:
            blocked = [next((opposite(t) for t in b if opposite(t) in feet), None) for b in rule["any"]]
            if None not in blocked:
                feet["!" + k] = list(dict.fromkeys(blocked))
    return feet


def difference(spec, given, result, grounded):
    """逐项撤下给证。区分正向理由变化与所有补全上的判定变化。"""
    base = compile_spec(spec, set())
    check_diagram(spec, set(), base)
    nodes = base["nodes"]
    rev = {}
    for f in sorted(given):
        sub = given - {f}
        labels = forward(spec, sub)

        @lru_cache(None)
        def reaches(u):
            if u < 2:
                return bool(u)
            j, lo, hi = nodes[u-2]
            x = base["order"][j]
            return (x not in sub and reaches(lo)) or ("!" + x not in sub and reaches(hi))

        changed = {}
        for k, (_, yes, no) in base["queries"].items():
            if spec["rules"][k]["kind"] == "约束":
                continue
            old = result[k]["status"]
            new = status(reaches(yes), reaches(no))
            if new != old or ((k in labels) != (k in grounded)):
                changed[k] = [old, new, k in grounded, k in labels]
        reaches.cache_clear()
        rev[f] = changed
    return rev


def status(yes, no):
    if yes:
        return "未定" if no else "必然"
    return "排除" if no else "相抵"


def report(spec, given, cert, trace):
    queries = cert["queries"]
    if not cert["domain"]:
        return {"status": "相抵"}
    facts = forward(spec, given)
    answers = {}
    for k, (_, yes, no) in queries.items():
        if spec["rules"][k]["kind"] == "约束":
            continue
        state = status(yes, no)
        require((k not in facts or state == "必然") and ("!" + k not in facts or state == "排除"),
                "有据解与全体补全不符 " + k)
        answers[k] = {"status": state, "derived": k in facts,
                      "for": witness(cert, yes), "against": witness(cert, no)}
    plans = spec["plans"]
    picked = [k for k in plans if answers[k]["status"] == "必然"]
    possible = [k for k in plans if answers[k]["for"] is not None]
    empty = answers["noAction"]["status"]
    if picked:
        verdict = "有共同决定"
    elif empty == "必然":
        verdict = "各解释均无通过所列审查的决定"
    elif empty == "排除":
        verdict = "逐份有据，不能共选"
    else:
        verdict = "部分解释无据或受阻"
    result = dict(status=verdict, proof=facts, answers=answers,
                  common=picked, possible=possible,
                  names=[r["title"] for k, r in spec["rules"].items()
                         if r["kind"] == "决定投影" and answers[k]["status"] == "必然"],
                  positive=[k for k in plans if plans[k]["positive"] in facts],
                  blocked={k: [b for b in p["blocks"] if b in facts] for k, p in plans.items()
                           if p["positive"] in facts and any(b in facts for b in p["blocks"])})
    if trace:
        result["withdraw"] = difference(spec, given, answers, facts)
    return result


def conflict(spec, given, replay=None):
    """先查直接相反。否则逐项撤证并给回代；只称包含极小。"""
    direct = sorted(t for t in given if not t.startswith("!") and opposite(t) in given)
    if direct:
        return {"kind": "同一坐标肯否相抵", "core": [direct[0], opposite(direct[0])]}
    base = replay["base"] if replay else compile_spec(spec, set())
    check_diagram(spec, set(), base)

    def find(part):
        @lru_cache(None)
        def walk(u):
            if u < 2:
                return () if u else None
            j, lo, hi = base["nodes"][u-2]
            x = base["order"][j]
            for t, child in ((x, hi), ("!" + x, lo)):
                if opposite(t) not in part:
                    tail = walk(child)
                    if tail is not None:
                        return (t,) + tail
            return None
        path = walk(base["domain"])
        walk.cache_clear()
        if path is not None:
            return sorted({x for x in (*part, *path) if not x.startswith("!")})
        return None

    core = given.copy()
    for t in sorted(given):
        if find(core - {t}) is None:
            core.remove(t)
    drops = {x: find(core - {x}) for x in sorted(core)}
    require(find(core) is None and all(q is not None for q in drops.values()), "失去最小冲突证据")
    for removed, row in drops.items():
        model = evaluate(spec, set(), base["order"], row)
        require(all((atom(t) in model) != t.startswith("!") for t in core - {removed}), "撤项见证遗漏")
    return {"kind": "读法与输入相抵", "core": sorted(core), "deletion": drops, "base": base}


def verify_witnesses(spec, given, cert, rows):
    """每个非空分支由输入、原律回代，不以读图得到的标签作前提。"""
    checked = {}
    for k, row in rows.items():
        _, yes, no = cert["queries"][k]
        for direction, root, value in (("for", yes, True), ("against", no, False)):
            filling = row[direction]
            require((filling is not None) == bool(root), "结论缺见证 " + k)
            if filling is not None:
                key = tuple(filling)
                if key not in checked:
                    checked[key] = evaluate(spec, given, cert["order"], filling)
                require((k in checked[key]) == value, "原条件回代未通过 " + k)


def volume(cert):
    """统计完整赋值数。同一医学意义可以对应多行，这个数只说明计算范围。"""
    total = len(cert["order"])
    rank = [total, total]
    count = [0, 1]
    for i, a, b in cert["nodes"]:
        rank.append(i)
        count.append(sum(count[j] << (rank[j] - i - 1) for j in (a, b)))
    u = cert["domain"]
    return str(count[u] << rank[u])


def trial(spec, case, school, given, replay=None):
    cert = compile_spec(spec, given) if replay is None else replay["certificate"]
    check_diagram(spec, given, cert)
    r = report(spec, given, cert, case.get("trace", False) and school == "joint")
    r.update(certificate=cert, models=volume(cert))
    if not cert["domain"]:
        r["conflict"] = conflict(spec, given, None if replay is None else replay["conflict"])
        return r
    verify_witnesses(spec, given, cert, r["answers"])
    if school == "joint":
        requested = strings(case.get("supplement", []), "supplement")
        menu = set(strings(case.get("menu", spec["inputs"]), "menu"))
        require(menu <= set(spec["inputs"]), "菜单超出本次提问范围")
        r["supplements"] = {}
        for k in requested:
            require(k in r["answers"], "未列的补证目标 " + k)
            basis = (supplements(cert, k, menu) if replay is None else
                     replay["supplements"][k]["family"])
            check_supplements(cert, k, menu, basis)
            r["supplements"][k] = describe(cert["order"], basis)
    return r


def stamp(question, options, school, flow):
    """在报告中保留引用关系，既能查一条推论的每个前件，也能逆查原材料。"""
    spec = specification(question, flow, options, school)
    used = {}
    for k, rule in spec["rules"].items():
        for s in chain.from_iterable(rule["any"]):
            used.setdefault(atom(s), []).append(k)
        for source in rule["sources"]:
            used.setdefault(source, []).append(k)
    return dict(options={x: OPTIONS[x] for x in options}, inputs={x: domain_kind(x) for x in spec["inputs"]},
                rules=spec["rules"], plans=spec["plans"], sources=spec["sources"], links=spec["links"],
                uses={k: list(dict.fromkeys(v)) for k, v in used.items()})


def readings(case):
    defaults = tuple(sorted(strings(case.get("options", []), "options")))
    clauses = case.get("compare", {})
    require(isinstance(clauses, dict) and "主读" not in clauses, "compare 以不同名称列各套完整读法")
    out = {"主读": defaults}
    for name, opts in clauses.items():
        require(isinstance(name, str) and name.strip(), "读法名称为空")
        out[name] = tuple(sorted(strings(opts, "compare")))
    require(len(set(out.values())) == len(out), "重复读法")
    require(all(set(opts) <= OPTIONS.keys() for opts in out.values()), "存在未登记的读法")
    return out


def solve(case, replay=None):
    phase, row, first = prepare(case)
    require(type(case.get("trace", False)) is bool, "trace 只能取布尔值")
    given = set(row["facts"])
    families = {}
    sides = []
    versions = set()
    for name, opts in readings(case).items():
        views = {}
        old = None if replay is None else replay["readings"][name]
        scheme = stamp(case, opts, "joint", phase)
        for school in SCHOOLS:
            spec = specification(case, phase, opts, school)
            v = trial(spec, case, school, given, None if old is None else old["views"][school])
            if school != "joint":
                v["local_rules"] = {k: rule for k, rule in spec["rules"].items()
                                    if rule != scheme["rules"].get(k)}
            views[school] = v
            if v["status"] != "相抵":
                versions.update(k for k in v["positive"] if k in VERSIONS)
        family = {"scheme": scheme, "views": views}
        if all(views[b]["status"] != "相抵" for b in ("SH", "WB")):
            family["across_sources"] = {field: sorted(set(views["SH"][field]) & set(views["WB"][field]))
                                        for field in ("names", "common")}
        if first is not None:
            # 单独重取初诊，不给后诊资料缩小当时的答案集。
            _, original = take(first)
            base = build("初诊", opts, "joint")
            family["as_of_first"] = trial(base, first, "joint", set(original["facts"]),
                                          None if old is None else old["as_of_first"])
            versions.update(family["as_of_first"].get("positive", []))
        if views["joint"]["status"] != "相抵":
            sides.append(name)
            if "W5name" in views["joint"]["proof"]:
                versions.add("WB103")
        families[name] = family
    out = {"format": "medical-harness.application/1", "case": case, "record": row,
           "readings": families, "feasible": sides, "inconsistent": [n for n in families if n not in sides]}
    if sides:
        valid = [families[n]["views"]["joint"] for n in sides]
        out.update(common=sorted(set.intersection(*(set(t["common"]) for t in valid))),
                   possible=sorted(set.union(*(set(t["possible"]) for t in valid))),
                   shared_names=sorted(set.intersection(*(set(t["names"]) for t in valid))))
    if versions or "review" in case:
        from .review import attach
        out["review"] = attach(out, versions)
    if "records" in row and phase == "复察":
        from .review import amounts
        out["exposure"] = amounts(row)
    return out


def verify(data):
    """核对实际声称的答案，包括证据、定位、所有补全、极小集和候选审查。"""
    import json
    def canonical(x):
        return json.dumps(x, sort_keys=True, allow_nan=False, ensure_ascii=False, separators=(",", ":"))
    require(isinstance(data, dict) and "case" in data and "readings" in data, "需完整查询结果")
    require(canonical(solve(data["case"], data)) == canonical(data), "核对未通过，结论或证据有差异")
