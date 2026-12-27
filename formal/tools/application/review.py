"""将候选接回本次已核的判断，不从方名推定给药、药效或安全性。"""
from .diagram import require
from .materia import candidates, screening, WARM, COOL
from .paths import VERSIONS
from .versions import get_version, review_version


def _roles(key, result):
    if key not in ("WB100", "WB103"):
        return []
    proof = result.get("proof", {})
    pos = set(proof)
    if "Wsite" in pos:
        pos.add("太阴")
    if "!恶寒" in pos:
        pos.add("不恶寒")
    if "口渴" in pos:
        pos.add("渴")
    neg = {x[1:] for x in pos if x.startswith("!")}
    return candidates(WARM if key == "WB100" else COOL, pos, neg)


def _indication(view, rules, key, exact):
    if key not in rules["plans"] or view["status"] == "相抵":
        return dict(status="不在本次决定域" if key not in rules["plans"] else "相抵")
    answers = view["answers"]
    reasons = rules["plans"][key]
    blocked = {s: answers[s]["status"] for s in reasons["blocks"]}
    trigger = reasons["positive"]
    if not exact:
        status = "与指定制本不符，原方依据不能直接转用"
    elif trigger not in view["proof"]:
        status = "本条已排除" if answers[trigger]["status"] == "排除" else "未取得完整指征"
    elif key in view["blocked"]:
        status = "有正据且触及禁令或例外"
    elif key not in view["common"]:
        status = "有正据，仍有受阻补全"
    else:
        status = "全部解释均通过列明条件"
    report = dict(status=status, reason=trigger, screening=blocked, roles_on_original=_roles(key, view))
    if key == "WB103" and "W4Y" in view["proof"]:
        branches = {k: answers[k]["status"] for k, r in rules["rules"].items() if r["kind"] == "加减"}
        report.update(changes=branches, unaltered=answers["WYbase"]["status"])
        if exact and report["unaltered"] != "必然":
            report["status"] = ("方名有据，原列须按所见另查加减" if report["unaltered"] == "排除"
                                else "方名有据，是否照原列未定")
    return report


def attach(out, active):
    requests = out["case"].get("review", {})
    require(isinstance(requests, dict) and requests.keys() <= VERSIONS.keys(), "须按已登记的制本号审查")
    relevant = set(active) | requests.keys()
    reviewed = {}
    for key in sorted(relevant):
        book, line, title = VERSIONS[key]
        v = get_version(book, line)
        require(v["name"] == title, "制本位置变化 " + key)
        proposal = requests.get(key, v["candidate"])
        review = review_version(book, line, proposal)
        names = [x.get("material") for x in proposal["slots"] if x.get("role") != "removed"]
        require(all(isinstance(x, str) and x for x in names), "候选药物缺名")
        gate = {}
        for name, family in out["readings"].items():
            # 联合复察仍以当时的首诊作审查，不能借反应倒推。
            base = family.get("as_of_first", family["views"]["joint"])
            if "as_of_first" in family:
                from .paths import build
                program = build("初诊", tuple(family["scheme"]["options"]))
            else:
                program = family["scheme"]
            gate[name] = _indication(base, program, key, review["matches"])
            current = family["views"]["joint"]
            if key == "WB103" and "W5name" in current.get("proof", {}):
                report = gate[name]
                report["prior_status"] = report["status"]
                report["fifth"] = {k: current["answers"][k]["status"] for k in ("W5Y", "W5less")}
                if review["matches"]:
                    report["status"] = ("第五条有减制依据，幅度未定" if "lessY" in current["common"]
                                        else "第五条有转方依据，仍须另核制法与加减" if "nextY" in current["common"]
                                        else "第五条指向银翘散，减制与否未定")
        reviewed[key] = dict(id=v["id"], book=book, line=line, title=title, gates=gate,
                             slots=v["slots"], post=[{s: t[s] for s in (
                                 "id", "quote", "mode", "object", "relation", "conditions",
                                 "exceptions", "time")} for t in v["post"]],
                             source={l: v["sources"][l]["text"] for l in v["locations"]},
                             reference=v.get("reference"), same_name=v["same_name"],
                             matches=review["matches"], differences=review["differences"],
                             candidate=proposal, ratios=review["ratios"], repeated=review["repeated"],
                             flagged=screening(names), gaps=review["gaps"],
                             untested=review["unchecked"])
    return dict(versions=reviewed, limits="制本比对、主列重复和甘草四对检索。药物所指、累计实服、风险与疗效未由此确定。")


def amounts(row):
    """只在可见实服内按同一剂、同一事件和同单位计算。没有给药量时不借方文补数。"""
    from fractions import Fraction
    from .records import _order, SCOPE, DOSES
    from .paths import source_refs

    d = row["decision"]
    le = _order(d)
    grouped = {}
    for r in row["records"]:
        if r["kind"] != "实服" or r.get("status", "明确") != "明确" or r.get("fact") not in DOSES:
            continue
        if any(r.get(k) != d[k] for k in SCOPE[:3]) or not (
                le(r.get("occurred"), r.get("known")) and le(r["known"], d["at"])):
            continue
        grouped.setdefault(r["event"], []).append(r)
    batches, unknown, conflicts = {}, [], []
    for event, members in grouped.items():
        ids = [r["id"] for r in members]
        versions = {r["fact"] for r in members}
        times = {r["occurred"] for r in members}
        lots = {r["batch"] for r in members if r.get("batch")}
        steps = {r["ordinal"] for r in members if r.get("ordinal") is not None}
        volumes = set()
        for r in members:
            if r.get("amount") is None:
                continue
            a = r["amount"]
            require(isinstance(a, dict) and set(a) == {"value", "unit"} and isinstance(a["unit"], str)
                    and a["unit"].strip() and type(a["value"]) in (int, str), "实服量须为正有理数并带单位")
            try:
                value = Fraction(a["value"])
            except (ValueError, ZeroDivisionError) as ex:
                raise ValueError("实服量不合法") from ex
            require(value > 0, "实服量须为正")
            volumes.add((a["unit"], value))
        require(all(type(n) is int and n > 0 for n in steps), "实服次序须为正整数")
        require(all(isinstance(t, str) and t.strip() for t in lots), "一剂标识无效")
        if max(map(len, (versions, times, lots, steps, volumes))) > 1:
            conflicts.append(dict(reason="同一实服的制本、时点、药剂、序号或用量不一致", ids=ids))
            continue
        if not lots:
            unknown.append(dict(reason="尚不能归入一剂", ids=ids))
            continue
        lot, = lots
        batches.setdefault(lot, []).append(dict(event=event, ids=ids, medicine=next(iter(versions)),
                 time=next(iter(times)), ordinal=next(iter(steps), None), amount=next(iter(volumes), None)))
    results = []
    refs = source_refs("S196.4,7,14 W118.4,5")
    for lot, events in batches.items():
        names = {r["medicine"] for r in events}
        order = [r["ordinal"] for r in events if r["ordinal"] is not None]
        if len(names) > 1 or len(order) != len(set(order)):
            conflicts.append(dict(reason="一剂内有不同制本或同序异次", batch=lot))
            continue
        medicine, = names
        raw, problems, missing = {}, [], []
        for r in events:
            if r["amount"] is None:
                missing.append("实服量未给 " + r["event"])
            else:
                unit, q = r["amount"]
                raw[unit] = raw.get(unit, Fraction()) + q
                r["amount"] = {"unit": unit, "value": str(q)}
                if medicine == "已服仲景桂枝汤" and unit == "升" and q != 1:
                    problems.append("非原文一升 " + r["event"])
            if r["ordinal"] is None:
                missing.append("服次未给 " + r["event"])
            else:
                for t in events:
                    if t["ordinal"] and t["ordinal"] > r["ordinal"] and le(t["time"], r["time"]):
                        problems.append("服次与事件先后相抵 " + t["event"])
                if d.get("dose") in r["ids"] and (("初服" in row["facts"] and r["ordinal"] != 1)
                                                 or ("!初服" in row["facts"] and r["ordinal"] == 1)):
                    problems.append("初服记录与序号相抵 " + r["event"])
        reference = {"已服仲景桂枝汤": ("升", "SH05B.4@4"), "已服吴氏白虎汤": ("杯", "WB01B.13@4")}
        if medicine in reference:
            unit, ref = reference[medicine]
            require(refs[ref]["object"] == "三" + unit, "原煎取量变动")
            if raw.get(unit, 0) > 3:
                problems.append("所记实服量超过同剂煮取三" + unit)
            if set(raw) - {unit}:
                missing.append("与原煮取量单位不同，未换算")
            if medicine == "已服吴氏白虎汤" and (len(events) > 3 or any(i > 3 for i in order)):
                problems.append("同一剂超出三服")
        else:
            missing.append("吴氏桂枝汤未据回指假定绝对煮取量")
        results.append(dict(batch=lot, medicine=medicine, events=events, observed={u: str(q) for u, q in raw.items()},
                            conflicts=problems, missing=missing))
    return dict(batches=results, unresolved=unknown, conflicts=conflicts, sources=refs,
                limit="单剂指同一份煮成液，以原单位核所记录的实服。无额外兑入才比较煮取上限。未推整疗程或成分摄入。")
