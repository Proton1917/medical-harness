"""固定原段、读法和观察前缀后，穷举有限真假补全。只读资料，输出文献判断。"""
import argparse
from itertools import permutations, product
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[3]
STUDIES = ROOT / "formal/MedicalHarness/Studies"
TEXT = (ROOT / "corpus/伤寒杂病论.txt").read_text(encoding="utf-8").splitlines()
LINES = {"49": (335, 339, 454), "51": (339, 454), "91": (471,), "100": (492, 495),
         "152-entry": (655, 2217), "152": (655, 656, 657, 658, 2217, 2218, 2219, 2220)}


def require(condition, problem):
    if not condition:
        raise ValueError(problem)


def branches():
    """原有单项组按原顺序读取。只在已核过的行内置换时间角色。"""
    rows = {}
    renamed = {"浮数": "下前浮数", "先下利清谷不止": "下利清谷不止", "有身痛": "身痛"}
    for module in ("SH06A", "SH06C", "SH07B", "JG12B"):
        source = (STUDIES / (module + ".lean")).read_text(encoding="utf-8")
        for num, groups, claim in re.findall(r'⟨(q?\d+), (\[.*?\]), "([^"]+)"', source):
            line = int(num.lstrip("q"))
            if line not in (335, 339, 454, 471, 492, 495, 655, 2217):
                continue
            if num.startswith("q"):
                if num != "q2217":
                    continue
                groups = [json.loads(groups)]
            else:
                groups = json.loads(groups)
            require(all(len(g) == 1 for g in groups), (module, groups))
            fields = tuple(renamed.get(g[0], g[0]) for g in groups)
            rows[(line, claim)] = (module, fields)
    return rows


ROWS = branches()


def rules(case, narrow=False, split=False):
    """三元组为依据、全须为真项、全须为假项。"""
    if case == "152":
        return {"伤寒再服": (658, ("伤寒适用", "伤寒已服", "已下", "病未除") +
                              (("下少",) if narrow else ()), ()),
                "金匮再服": (2220, ("金匮适用", "金匮已服"), ("金匮已下" if split else "已下",))}
    result = {}
    for (line, claim), (_, terms) in ROWS.items():
        if line not in LINES[case]:
            continue
        extra = {335: ("同一下前脉",), 471: ("同发作后诊",) if "救表" in claim else (),
                 492: ("同剂后察",) if claim == "小柴胡汤" else ()}
        result[str(line) + "·" + claim] = (line, terms + extra.get(line, ()), ())
    return result


def fields(case, rows):
    keys = {k for _, yes, no in rows.values() for k in yes + no}
    if case == "49":
        keys.add("复诊浮数")
    if case == "152":
        keys.add("下少")
    return sorted(keys)


def identify(case, events):
    """按原事件的完整身份和日内次序生成同指事实，所指事件须明确列出。"""
    names = {"49": ("脉诊", "下法", "复诊", "所指脉诊", "所指下法"),
             "91": ("前诊", "后诊"), "100": ("服药", "复察", "所指给药")}
    require(case in names and isinstance(events, dict) and set(events) == set(names[case]),
            f"所需事件为 {names.get(case)}")
    seen = {}
    for e in events.values():
        require(isinstance(e, list) and len(e) == 6 and all(type(k) is str and k for k in e[:4])
                and all(type(k) is int for k in e[4:]), "事件依次为人、病程、发作、事件号、日位、日内序")
        require(seen.setdefault(tuple(e[:4]), e[4:]) == e[4:], "同一事件出现相抵时间")
    def earlier(a, b):
        return a[:3] == b[:3] and a[4:] < b[4:]
    a, b, *refs = (events[k] for k in names[case])
    if case == "49":
        c, pulse, purge = refs
        return {"同一下前脉": a == pulse and b == purge and earlier(a, b) and earlier(b, c)}
    if case == "91":
        return {"同发作后诊": earlier(a, b)}
    return {"同剂后察": a == refs[0] and earlier(a, b)}


def schedules(nodes, before, slots=None):
    """仅计不同事件、单槽单事件的线性安排。"""
    require(len(set(nodes)) == len(nodes) and len(nodes) <= 7 and
            all(len(pair) == 2 and set(pair) <= set(nodes) for pair in before), "事件名或边有误")
    orders = [p for p in permutations(nodes) if all(p.index(a) < p.index(b) for a, b in before)]
    if not orders:
        return {"failure": "严格先后成环"}
    if slots is not None and slots < len(nodes):
        return {"failure": "槽位不足"}
    return {"orders": orders, "forced": [(a, b) for a, b in permutations(nodes, 2)
                                         if all(p.index(a) < p.index(b) for p in orders)]}


def assess(case, hit, facts, final, aligned):
    """只列本题能支持的判断。保留会受阻的指征及其出处。"""
    actions, issue, sequence = set(), [], []
    if case in ("49", "51"):
        ban = {k for k in hit if k.endswith("·不可发汗")}
        if ban:
            actions.add("禁汗")
        if "339·可发汗，宜麻黄汤" in hit:
            actions.update(("病在表", "宜麻黄汤", "汗法指征"))
            if final:
                actions.add("许可发汗")
                if ban and aligned:
                    issue.append("同次同法许可与禁止相抵")
        if case == "49":
            actions.add("复诊浮数" if facts["复诊浮数"] else "复诊非浮数")
    elif case == "91":
        for ident, name in (("471·急救里宜四逆汤", "救里"), ("471·急救表宜桂枝汤", "救表")):
            if ident in hit:
                sequence.append(name)
        actions.update(sequence)
    elif case == "100":
        if "492·先小建中" in hit:
            actions.add("先小建中")
            sequence.append("先小建中")
        if "495·不可用建中汤" in hit:
            actions.add("禁建中")
            if aligned and "先小建中" in actions:
                issue.append("所拟首方受禁")
        if "492·小柴胡汤" in hit:
            actions.add("后支小柴胡")
            sequence.extend(("前支已服", "同剂不差", "后支小柴胡"))
    elif case == "152-entry":
        actions.update(hit)
    elif case == "152":
        actions.update(("次日加半钱" if aligned else k + "·次日加半钱") for k in hit)
        if hit:
            sequence = ["已服", "复察", "次日要求"] if aligned else []
    return tuple(sorted(actions)), tuple(issue), tuple(sequence)


def solve(case, facts, *, narrow=False, split=False, final=False, aligned=True):
    rows = rules(case, narrow, split)
    keys = fields(case, rows)
    require(isinstance(facts, dict) and set(facts) <= set(keys) and
            all(type(v) is bool for v in facts.values()), f"给证须为布尔值，范围为 {keys}")
    missing = [k for k in keys if k not in facts]
    groups = {}
    # 未记逐项开放，未触发不加逆向禁令。
    for bits in product((False, True), repeat=len(missing)):
        x = {**facts, **dict(zip(missing, bits))}
        if case == "152" and ((x["下少"] and not x["已下"]) or
                              (not split and x["伤寒已服"] != x["金匮已服"])):
            continue
        hit = tuple(k for k, (_, yes, no) in rows.items()
                    if all(x[i] for i in yes) and not any(x[i] for i in no))
        actions, issue, sequence = assess(case, hit, x, final, aligned)
        key = (hit, actions, issue, sequence, x.get("已下"))
        if key not in groups:
            group = dict(hit=hit, answers=actions, issues=issue, witness=x, count=0)
            if sequence:
                group["schedule"] = schedules(sequence, list(zip(sequence, sequence[1:])))
                if case == "91":
                    group["latest_indication"] = sequence[-1]
            groups[key] = group
        groups[key]["count"] += 1
    grounded = [k for k, (_, yes, no) in rows.items()
                if all(facts.get(i) is True for i in yes) and all(facts.get(i) is False for i in no)]
    result = dict(case=case, facts=facts, narrow=narrow, split=split, final=final, aligned=aligned,
                  sources={i: TEXT[i - 1] for i in LINES[case]}, rules=rows, missing=missing,
                  groups=list(groups.values()))
    if not groups:
        return dict(result, status="给证相抵")
    answer_sets = [set(g["answers"]) for g in groups.values()]
    feasible = [set(g["answers"]) for g in groups.values() if not g["issues"]]
    return dict(result, grounded=grounded, possible=sorted(set.union(*answer_sets)),
                common=sorted(set.intersection(*answer_sets)), status="有补全" if feasible else "各补全均受阻",
                common_unblocked=sorted(set.intersection(*feasible)) if feasible else None,
                all_have_answers=all(answer_sets), blocked=sum(g["count"] for g in groups.values() if g["issues"]))


def policy(depth, states, terminal, edges, read, required):
    """保留每个可行首步和各可见分支的全部续策。未出现的读数无需安排。"""
    if not states:
        return {}
    if all(x in terminal for x in states):
        return {"终点": True}
    if not depth or any(x in terminal for x in states):
        return {}
    out = {}
    for a in sorted({act for x, act in edges if x in states}):
        following = [edges.get((x, a), ()) for x in states]
        if not all(targets and set(required.get((x, a), ())) <= {read[y] for y in targets}
                   for x, targets in zip(states, following)):
            continue
        reach = set().union(*following)
        plans = {o: policy(depth - 1, {y for y in reach if read[y] == o}, terminal, edges, read, required)
                 for o in sorted({read[y] for y in reach})}
        if all(plans.values()):
            out[a] = plans
    return out


def date_policy(result, reveal):
    """已确定存在既往给药，比较现在能否按来源作答。登记完所问要求即终点。"""
    edges, read = {("起", "复察"): []}, {"终": "已登记"}
    for i, g in enumerate(result["groups"]):
        edges["起", "复察"].append(i)
        read[i] = ("已下" if g["witness"]["已下"] else "未下") if reveal else "未报下否"
        for a in g["answers"]:
            edges[i, a] = ["终"]
    return policy(2, {"起"}, {"终"}, edges, read, {})


def check():
    anchors = {335: "若下之，身重心悸者，不可發汗", 339: "脈浮者，病在表，可發汗，宜麻黃湯。",
               454: "咽喉乾燥者，不可發汗。", 471: "後身疼痛，清便自調者，急當救表。",
               492: "先與小建中湯，不差者，與小柴胡湯主之。", 495: "嘔家不可用建中湯",
               655: "此表解裏未和也，十棗湯主之。", 658: "若下後病不除者，明日更服加半錢",
               2217: "病懸飲者，十棗湯主之。", 2220: "不下者，明日更加半錢。"}
    require(all(s in TEXT[i-1] for i, s in anchors.items()), "原典定位")
    require(TEXT[656].split() == TEXT[2218].removesuffix("（各等分）").split() ==
            ["芫花（熬）", "甘遂", "大戟"] and "右三味，等分" in TEXT[657], "药列")
    require(len(ROWS) == 11, ROWS)
    a, b, c = (["甲", "一", "初", str(i), 1, i] for i in range(3))
    events = dict(脉诊=a, 下法=b, 复诊=c, 所指脉诊=a, 所指下法=b)
    require(identify("49", events)["同一下前脉"], events)
    for i in range(4):
        other = list(a)
        other[i] = "另"
        require(not identify("49", dict(events, 所指脉诊=other))["同一下前脉"], i)
    require(not identify("91", dict(前诊=c, 后诊=a))["同发作后诊"] and
            not identify("100", dict(服药=a, 复察=c, 所指给药=b))["同剂后察"], "时序和剂次")
    trials = 0
    for case in LINES:
        row = rules(case)
        keys = fields(case, row)
        for bits in product((False, True), repeat=len(keys)):
            x = dict(zip(keys, bits))
            answer = solve(case, x)
            trials += 1
            if case == "152":
                if (x["下少"] and not x["已下"]) or x["伤寒已服"] != x["金匮已服"]:
                    require(not answer["groups"], x)
                    continue
                expected = [x["伤寒适用"] and x["伤寒已服"] and x["已下"] and x["病未除"],
                            x["金匮适用"] and x["金匮已服"] and not x["已下"]]
            elif case == "91":
                early = x["伤寒"] and x["医下"] and x["下利清谷不止"] and x["身痛"]
                expected = [early, early and x["后身痛"] and x["清便自调"] and x["同发作后诊"]]
            elif case == "100":
                expected = [x["伤寒"] and x["阳脉涩"] and x["阴脉弦"],
                            x["前支已服"] and x["不差"] and x["同剂后察"], x["呕家"]]
            elif case == "152-entry":
                base = x["太阳中风"] and x["下利"] and x["呕逆"]
                expected = [base and x["表解"], base and x["汗出有时"] and x["头痛"] and
                            x["痞硬满"] and x["引胁下痛"] and x["干呕"] and x["短气"] and
                            x["汗出不恶寒"], x["悬饮"]]
            else:
                expected = [x["脉浮"], x["咽喉干燥"]]
                if case == "49":
                    expected.insert(0, x["下前浮数"] and x["同一下前脉"] and x["下后"]
                                    and x["身重"] and x["心悸"])
            require(len(answer["groups"]) == 1 and
                    [k in answer["groups"][0]["hit"] for k in row] == expected, (case, x))
    for case, base in (("51", ["脉浮", "咽喉干燥"]),
                       ("49", ["下前浮数", "同一下前脉", "下后", "身重", "心悸", "脉浮"])):
        x = dict.fromkeys(base, True)
        total = lambda r: sum(g["count"] for g in r["groups"])
        require(solve(case, x, final=True)["blocked"] == total(solve(case, x)), case)
        require(not solve(case, x)["blocked"] and not solve(case, x, final=True, aligned=False)["blocked"], case)
        for key in base:
            r = solve(case, {k: v for k, v in x.items() if k != key}, final=True)
            require(0 < r["blocked"] < total(r), (case, key))
    x = dict.fromkeys(("伤寒适用", "金匮适用", "伤寒已服", "金匮已服", "病未除"), True)
    aligned = solve("152", x)
    distinct = solve("152", x, aligned=False)
    require(aligned["common"] == ["次日加半钱"] and not aligned["grounded"] and
            not distinct["common"] and distinct["all_have_answers"], "投影")
    require(date_policy(aligned, False) and not date_policy(distinct, False)
            and date_policy(distinct, True), "可见史")
    for opt in (dict(narrow=True), dict(split=True)):
        r = solve("152", x, **opt)
        require(not r["all_have_answers"] and not date_policy(r, True), opt)
    for key in ("病未除", "伤寒适用", "金匮适用"):
        require(not solve("152", {k: v for k, v in x.items() if k != key})["common"], key)
    # 按原始观察生成全部反应。独立比较触发、策略和每个可见值能否共选。
    doses = {k: v for k, v in x.items() if k != "病未除"}
    for split, narrow, same in product((False, True), repeat=3):
        for known in product((None, False, True), repeat=3 + split):
            partial = {k: v for k, v in zip(("已下", "下少", "病未除", "金匮已下"), known)
                       if v is not None}
            worlds = []
            for e, l, p, j in product((False, True), repeat=4):
                if (l and not e) or (not split and j != e):
                    continue
                if any(a is not None and a != b for a, b in zip(known, (e, l, p, j))):
                    continue
                hits = (e and p and (not narrow or l), not j)
                choices = {i if not same else 0 for i, h in enumerate(hits) if h}
                worlds.append((e, hits, choices))
            r = solve("152", {**doses, **partial}, narrow=narrow, split=split, aligned=same)
            require(len(worlds) == sum(g["count"] for g in r["groups"]), known)
            actual = {(g["witness"]["已下"], ("伤寒再服" in g["hit"], "金匮再服" in g["hit"]))
                      for g in r["groups"]}
            require(actual == {(e, h) for e, h, _ in worlds}, (known, actual))
            if worlds:
                for reveal in (False, True):
                    expected = all(set.intersection(*(c for b, _, c in worlds if not reveal or e == b))
                                   for e, _, _ in worlds)
                    require(bool(date_policy(r, reveal)) == expected, (known, reveal, r))
    require(not policy(1, {0}, set(), {}, {}, {}) and policy(0, {0}, {0}, {}, {}, {}), "无据与终点")
    require(not policy(1, {0}, {1}, {(0, "复察"): [1]}, {1: "甲"}, {(0, "复察"): ["乙"]}), "必达")
    require(len(schedules("甲乙丙", ["甲丙"])["orders"]) == 3 and
            schedules("甲乙", ["甲乙", "乙甲"])["failure"] == "严格先后成环" and
            schedules("甲乙", ["甲乙"], 1)["failure"] == "槽位不足", "次序")
    return dict(complete_inputs=trials, old_branches=len(ROWS), shared=date_policy(aligned, False),
                separate=date_policy(distinct, False), revealed=date_policy(distinct, True))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--case", choices=LINES)
    p.add_argument("--facts", default="{}", type=json.loads)
    p.add_argument("--events", type=json.loads, help="按完整事件身份及次序计算跨诊对应")
    p.add_argument("--final", action="store_true", help="可取本次最终许可")
    p.add_argument("--separate", action="store_true", help="不对齐两项行动")
    p.add_argument("--split", action="store_true", help="分开两次复察")
    p.add_argument("--narrow", action="store_true", help="按下少读")
    p.add_argument("--check", action="store_true")
    a = p.parse_args()
    if a.check:
        result = check()
    else:
        if not a.case or a.final and a.case not in ("49", "51") or (a.split or a.narrow) and a.case != "152":
            p.error("请指定题号和适用于该题的读法")
        if a.events is not None:
            links = identify(a.case, a.events)
            require(all(a.facts.get(k, v) == v for k, v in links.items()), "给定对应与事件身份相抵")
            a.facts.update(links)
        result = solve(a.case, a.facts, narrow=a.narrow, split=a.split, final=a.final, aligned=not a.separate)
        if a.events is not None:
            result["events"] = a.events
        if a.case == "152" and result["groups"]:
            result["policies"] = {k: date_policy(result, v) for k, v in (("原报告", False), ("加问下否", True))}
    print(json.dumps(result, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
