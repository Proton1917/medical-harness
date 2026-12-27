"""从带号原记录读取一次决定可用的证据。每条事实的释义由录入者明给。"""

import argparse
from collections import defaultdict
from copy import deepcopy
import json
from itertools import product
from pathlib import Path

SCOPE = ("patient", "course", "episode", "visit", "phase")
EXAMS = {"望", "闻", "问", "切"}
EXTERNAL = {"病类", "治法"}
KINDS = EXAMS | EXTERNAL | {"时相", "医嘱", "实服", "复察"}
REVIEWS = {"初服", "服后汗出", "病差", "恶寒解", "余病不解", "余证悉减", "病退", "不知"}
DOSES = {"已服仲景桂枝汤", "已服吴氏桂枝汤", "已服吴氏白虎汤"}
CLASSES = {"太阳病", "太阳中风", "太阴病", "太阴温病", "温病", "伤寒", "风温", "温热",
           "温疫", "冬温", "温毒", "暑温", "湿温", "温疟", "秋燥", "形似伤寒", "酒客病",
           "手太阴", "手太阴暑温", "纯热不兼湿", "太阳头痛", "太阴头痛"}
PHASES = {"初起", "三日", "下后", "已发汗", "已吐", "已温针", "仍不解", "原见恶风寒",
          "原属第四条例内", "原属太阴温病"}
PULSE = {"脉浮", "脉缓", "脉紧", "脉动数", "两寸独大", "阳浮", "阴弱", "脉浮紧", "脉浮洪",
         "脉浮弦而细", "脉沉", "脉浮大而芤", "脉浮滑", "脉洪大有力", "脉芤甚", "脉散大", "右脉洪大而数", "左脉小于右"}
RESERVED = {"病类": CLASSES, "时相": PHASES, "实服": DOSES, "复察": REVIEWS, "切": PULSE}


def entry(decision, id, kind, fact, **overrides):
    """为示例生成带时点和来源的记录。"""
    return {**{k: decision[k] for k in SCOPE}, "id": id, "kind": kind, "fact": fact,
            "raw": fact, "event": id, "source": "示例记录",
            "occurred": decision["at"], "known": decision["at"], **overrides}


def example():
    d = dict(patient="P1", course="C1", episode="A1", visit="V1", phase="初诊", at=2)
    return {"decision": d, "records": [
        entry(d, "Q1", "问", "头痛", raw="自述头痛"),
        entry(d, "Q2", "问", "身热", raw="自觉身热"),
        entry(d, "O1", "望", "汗出", raw="可见汗出"),
        entry(d, "Q3", "问", "恶风", occurred=1, known=3),
        entry(d, "Q4", "问", "口渴", patient="P2"),
        entry(d, "Q5", "问", "发热", visit="V2", phase="复诊", occurred=4, known=4),
        entry(d, "C1", "病类", "太阳病", source="设例中医者所断"),
        entry(d, "A1", "医嘱", None, raw="拟用桂枝汤"),
    ]}


def example_review():
    case = example()
    d = dict(case["decision"], visit="V2", phase="复察", at=4, dose="D1")
    return {"decision": d, "records": case["records"] + [
        entry(case["decision"], "D1", "实服", "已服仲景桂枝汤", occurred=3, known=3,
              phase="服药", raw="已按仲景桂枝汤方服下"),
        entry(d, "R1", "复察", "初服", dose="D1", raw="本方第一服"),
        entry(d, "R2", "复察", "服后汗出", dose="D1"),
        entry(d, "R3", "复察", "病差", dose="D1"),
        entry(d, "R4", "复察", "不知", dose="D0", raw="前次他方服后不知"),
    ]}


def example_sides():
    d = example()["decision"]
    pulse = dict(report="M", site="未详", pressure="未详", side="右", mode="原称")
    return {"decision": d, "records": [
        entry(d, "M1", "切", "右脉洪大而数", raw="右脈洪大而數", pulse=pulse),
        entry(d, "M2", "切", "左脉小于右", raw="左脈反小於右",
              pulse=dict(pulse, side="左", mode="比较", reference="右")),
    ]}


def example_numbered():
    """《伤寒论》〔276〕〔277〕同次给证。后知和异人两项不得进入本诊。"""
    d = example()["decision"]
    pulse = dict(report="R", site="未详", pressure="未详", side="未详", mode="原称")
    return {"decision": d, "records": [
        entry(d, "Q1", "问", "自利", atom=38743),
        entry(d, "Q2", "问", "!口渴", raw="不渴", atom=-6434),
        entry(d, "P1", "切", "脉浮", raw="脈浮", pulse=pulse, atom=3289),
        entry(d, "Q3", "问", "发热", atom=34120, known=4),
        entry(d, "Q4", "问", "头痛", atom=23872, patient="P2"),
    ]}


def _require(ok, message):
    if not ok:
        raise ValueError(message)


def _text(s):
    return isinstance(s, str) and bool(s.strip())


def _order(d):
    """自然数只计顺序。符号时标仅取明给先后关系的传递闭包。"""
    at = d.get("at")
    if type(at) is int and at >= 0:
        _require("before" not in d, "离散序号与符号时标不能混用")
        return lambda a, b: type(a) is int and type(b) is int and 0 <= a <= b
    _require(_text(at), "决定时点须为非负序号或符号时标")
    edges = defaultdict(set)
    for pair in d.get("before", []):
        _require(isinstance(pair, list) and len(pair) == 2 and all(map(_text, pair)), "时序须为时标对")
        edges[pair[0]].add(pair[1])
    for via in list(edges):
        for targets in edges.values():
            if via in targets:
                targets.update(edges[via])
    _require(all(k not in v for k, v in edges.items()), "时序成环")
    return lambda a, b: _text(a) and _text(b) and (a == b or b in edges.get(a, ()))


def _ordinary(r, d, le):
    if any(r.get(k) != d[k] for k in SCOPE[:3]):
        return "患者、病程或发作未对齐"
    if r["kind"] != "实服" and any(r.get(k) != d[k] for k in SCOPE[3:]):
        return "诊次或时相未对齐"
    if not le(r.get("occurred"), d["at"]):
        return "尚未发生或发生先后未定"
    if not le(r.get("known"), d["at"]):
        return "尚未获知或获知先后未定"
    if not le(r["occurred"], r["known"]):
        return "发生与获知次序不明或相抵"
    if r["kind"] == "医嘱":
        return "只有医嘱"
    if r["kind"] in EXTERNAL and r["kind"] not in d.get("reveal", []):
        return "未揭示外给" + r["kind"]
    if r.get("status", "明确") != "明确":
        return r["status"]
    if not r.get("fact"):
        return "未编码"
    term = r["fact"].removeprefix("!")
    if term in {"原属第四条例内", "原属太阴温病"} and "病类" not in d.get("reveal", []):
        return "未揭示既往病类"
    for kind, terms in RESERVED.items():
        if term in terms and r["kind"] != kind:
            return "所给条件与记录类别不符"
    if r["kind"] == "实服":
        if r["id"] != d.get("dose") or r["fact"].startswith("!"):
            return "未经指定的肯定实服"
    if (term in PULSE or term == "得心脉") and not r.get("pulse"):
        return "缺取脉报告"
    if "pulse" in r:
        p = r["pulse"]
        if r["kind"] != "切" or not isinstance(p, dict) or not all(
            _text(p.get(k)) for k in ("side", "site", "pressure", "report")
        ) or p.get("mode") not in {"原称", "分项", "比较"}:
            return "取脉坐标或读法不全"
        if p["mode"] == "比较" and (not _text(p.get("reference")) or p["reference"] == p["side"]):
            return "脉象比较缺少参照"
        if term == "右脉洪大而数" and (p["side"], p["mode"]) != ("右", "原称"):
            return "右脉原称未对齐"
        if term == "左脉小于右" and (p["side"], p["mode"], p.get("reference")) != ("左", "比较", "右"):
            return "左、右比较未对齐"
        if term == "两寸独大" and (p["side"] != "双" or p["site"] not in {"寸", "两寸"}):
            return "未对齐两寸"
        if "report" in d and p["report"] != d["report"]:
            return "非所选脉诊报告"
    return None


def _pulse_key(r):
    p = r["pulse"]
    return (p["report"], r["source"], r["occurred"], p["site"], p["pressure"], r.get("method"))


def _coordinate(r):
    p = r.get("pulse", {})
    return (r["event"], r["occurred"], r.get("site"), r.get("method"), r.get("dose"), r.get("review"),
            p.get("report"), p.get("site"), p.get("side"), p.get("pressure"), p.get("mode"),
            p.get("reference"), r["source"] if p else None)


def collect(case):
    """只把 facts 交给单次求解。records 和 excluded 是核对用的完整材料。"""
    d, records = deepcopy(case["decision"]), deepcopy(case["records"])
    _require(all(_text(d.get(k)) for k in SCOPE), "须指明本次决定的身份、诊次及时相")
    _require(isinstance(d.get("reveal", []), list) and set(d.get("reveal", [])) <= EXTERNAL,
             "另给的判断限病类与治法")
    le = _order(d)
    rows, skip = {}, {}
    for r in records:
        _require(all(_text(r.get(k)) for k in ("id", "kind", "raw", "event", "source")), "原记录不全")
        i, f = r["id"], r.get("fact")
        _require(_text(r.get("status", "明确")), f"{i} 记录状态不明")
        _require(i not in rows and r["kind"] in KINDS, f"{i} 记录号重复或类别不明")
        _require(f is None or (_text(f) and f.strip() == f and _text(f.removeprefix("!"))
                               and "!" not in f.removeprefix("!")), f"{i} 有号条件格式有误")
        rows[i] = r
        reason = _ordinary(r, d, le)
        if reason:
            skip[i] = reason

    dose = rows.get(d.get("dose"))
    pulses, reviews = [], []
    for i, r in rows.items():
        if i in skip:
            continue
        if r["kind"] == "复察":
            if not dose or dose["id"] in skip or dose["kind"] != "实服" or r.get("dose") != dose["id"]:
                skip[i] = "未连到本次指定的可见实服"
            elif not le(dose["occurred"], r["occurred"]) or dose["occurred"] == r["occurred"]:
                skip[i] = "未证实先服后察"
            elif "review" in d and r.get("review") != d["review"]:
                skip[i] = "非所选复察"
            else:
                reviews.append(r)
        if "pulse" in r:
            pulses.append(r)

    groups = defaultdict(list)
    for i, r in rows.items():
        if i not in skip:
            groups[r["fact"].removeprefix("!")].append(r)
    disputes = []
    for term, reports in groups.items():
        if len({r["fact"] for r in reports}) == 1:
            continue
        aligned = all(_coordinate(x) == _coordinate(reports[0]) for x in reports)
        ids = [r["id"] for r in reports]
        disputes.append(dict(term=term, ids=ids, aligned=aligned))
        if not aligned:
            skip.update(dict.fromkeys(ids, "异议记录尚未对齐"))
    # 除带方向的显式比较外，单列脉读数只能代表同一报告、部位、手法和读法。
    if len({_pulse_key(r) for r in pulses}) > 1 or len({
        (r["pulse"]["side"], r["pulse"]["mode"]) for r in pulses if r["pulse"]["mode"] != "比较"
    }) > 1:
        for r in pulses:
            skip[r["id"]] = "脉诊来源、时点、部位、压力或读法有别，须分查"
    if len({(r.get("review"), r["occurred"]) for r in reviews}) > 1:
        for r in reviews:
            skip[r["id"]] = "同剂不同复察，须分查"
    by_fact, by_record = {}, {}
    for i, r in rows.items():
        by_record[i] = []
        if i not in skip:
            by_record[i].append(r["fact"])
            by_fact.setdefault(r["fact"], []).append(i)
    excluded = [{"id": i, "reason": skip[i]} for i in rows if i in skip]
    return dict(decision=d, facts=list(by_fact), by_fact=by_fact, by_record=by_record,
                records=records, excluded=excluded, disputes=disputes)


HEART = (
    ("望", "面赤", "面赤"), ("问", "口乾", "口干"), ("问", "喜笑", "喜笑"),
    ("切", "齊上有動氣", "脐上动气"), ("切", "按之牢若痛", "脐上按之牢若痛"),
    ("问", "煩心", "烦心"), ("问", "心痛", "心痛"), ("问", "掌中熱而啘", "掌中热而啘"),
)


def example_heart():
    """《难经》十六难假令心例。诊法分派为设例，原条没有逐处说明。"""
    d = example()["decision"]
    pulse = dict(report="N", site="未详", pressure="未详", side="未详", mode="原称")
    rows = [entry(d, "N0", "切", "得心脉", raw="假令得心脈", pulse=pulse)]
    for n, (method, raw, term) in enumerate(HEART, 1):
        context = {"site": "脐上", "method": "按"} if method == "切" else {}
        rows.append(entry(d, f"N{n}", method, term, raw=raw, **context))
    return dict(decision=d, records=rows)


def _heart_check():
    # 把三种录入分别交给入口，另按原八个位置穷举全部相容取值。
    case = example_heart()
    rows = case["records"]
    terms = [h[2] for h in HEART]

    def attribution(read):
        if "得心脉" in read:
            if all(t in read for t in terms):
                return {True}
            if all("!" + t in read for t in terms):
                return {False}
        return {False, True}

    result = defaultdict(int)
    for state in product((None, False, True), repeat=8):
        sample = [rows[0]]
        for r, s in zip(rows[1:], state):
            if s is not None:
                sample.append(r if s else dict(r, raw="设例明确否认" + r["raw"], fact="!" + r["fact"]))
        read = collect(dict(case, records=sample))["facts"]
        _require("得心脉" in read, "十六难心例前提")
        predicted = attribution(read)
        expected = set()
        for x in product(*[(False, True) if s is None else [s] for s in state]):
            if any(x):
                expected.add(True)
            if not all(x):
                expected.add(False)
        _require(predicted == expected, ("十六难", state))
        result["两可" if len(expected) == 2 else "是" if True in expected else "非"] += 1
    for i in range(9):
        moved = [dict(r, patient="P2") if n == i else r for n, r in enumerate(rows)]
        _require(attribution(collect(dict(case, records=moved))["facts"]) == {True, False}, i)
    return dict(result)


def check():
    corpus = Path(__file__).resolve().parents[3] / "corpus"

    def line(book, no):
        return (corpus / (book + ".txt")).read_text(encoding="utf-8").splitlines()[no - 1]

    _require(all(q in line("难经", 352) for q in
                 ("望見其五色", "聞其五音", "問其所欲五味", "診其寸口，視其虛實")), "六十一难")
    _require(all(r["raw"] in line("难经", 103) for r in example_heart()["records"]), "十六难")
    _require(all(r["raw"] in line("温病条辨", 209) for r in example_sides()["records"]), "左右脉")
    _require("若一服汗出病差，停後服" in line("伤寒杂病论", 196)
             and "服桂枝湯已，惡寒解，余病不解" in line("温病条辨", 106)
             and "病退，減後服，不知，再作服" in line("温病条辨", 118), "复察出处")

    d = example()["decision"]

    def test(c, expected):
        o = collect(c)
        _require(json.loads(json.dumps({"decision": o["decision"], "records": o["records"]})) == c,
                 "原记录回读")
        _require(o["facts"] == expected, (expected, o))
        excluded = {r["id"] for r in o["excluded"]}
        for r in c["records"]:
            fs = [] if r["id"] in excluded else [r["fact"]]
            _require(fs == o["by_record"][r["id"]] ==
                     [f for f, ids in o["by_fact"].items() if r["id"] in ids], r["id"])
        return o

    start = ["头痛", "身热", "汗出"]
    test(example(), start)
    shown = example()
    shown["decision"]["reveal"] = ["病类"]
    test(shown, start + ["太阳病"])
    test(example_review(), ["已服仲景桂枝汤", "初服", "服后汗出", "病差"])
    for edit in [dict(kind="医嘱"), dict(known=5), dict(patient="P2"), dict(episode="A2")]:
        case = example_review()
        next(r for r in case["records"] if r["id"] == "D1").update(edit)
        test(case, [])
    case = example_review()
    case["records"][-2]["occurred"] = 3
    test(case, ["已服仲景桂枝汤", "初服", "服后汗出"])
    case = example_review()
    case["records"][-2]["review"] = "另一次"
    test(case, ["已服仲景桂枝汤"])
    test(example_sides(), ["右脉洪大而数", "左脉小于右"])
    for field, value in [("report", "M2"), ("pressure", "按"), ("site", "关")]:
        case = example_sides()
        case["records"][1]["pulse"][field] = value
        test(case, [])
    pulse = example_sides()["records"][0]["pulse"]
    rows = [entry(d, "a", "切", "脉浮", pulse=pulse), entry(d, "b", "切", "脉缓", pulse=pulse)]
    test(dict(decision=d, records=rows), ["脉浮", "脉缓"])
    for field, value in [("side", "左"), ("mode", "分项"), ("report", "M2")]:
        test(dict(decision=d, records=[rows[0], dict(rows[1], pulse=dict(pulse, **{field: value}))]), [])
    for key in SCOPE:
        test(dict(decision=d, records=[rows[0], dict(rows[1], **{key: "另一"})]), ["脉浮"])
    test(dict(decision=d, records=[
        entry(d, "a", "望", "目赤", site="目"), entry(d, "b", "闻", "笑声", raw="闻其笑声"),
        entry(d, "c", "问", "欲苦"), entry(d, "e", "切", "寸口虚", pulse=dict(pulse, site="寸口")),
        entry(d, "f", "问", "渴", raw="未问渴否", status="未问"),
        entry(d, "g", "问", "渴", phase="既往"), entry(d, "h", "问", "!渴", raw="今明确不渴"),
        entry(d, "i", "切", "脉浮洪", pulse=dict(pulse, report="另次"), known=3),
        entry(d, "j", "问", "已服吴氏桂枝汤"), entry(d, "k", "问", "病退"),
        entry(d, "l", "望", "暑温"), entry(d, "m", "时相", "原属太阴温病"),
    ]), ["目赤", "笑声", "欲苦", "寸口虚", "!渴"])
    yes = entry(d, "a", "问", "渴", source="甲", event="问渴")
    no = entry(d, "b", "问", "!渴", source="乙", event="问渴")
    for r, aligned in [(no, True), (dict(no, event="另一次问渴"), False)]:
        o = test(dict(decision=d, records=[yes, r]), ["渴", "!渴"] if aligned else [])
        _require(o["disputes"] == [dict(term="渴", ids=["a", "b"], aligned=aligned)], "异议归属")
    o = test(dict(decision=d, records=[yes, dict(yes, id="转录")]), ["渴"])
    _require(o["by_fact"]["渴"] == ["a", "转录"], "同一报告重录")
    partial = dict(d, at="决定", before=[["知", "决定"], ["见", "知"]])
    test(dict(decision=partial, records=[
        dict(yes, occurred="见", known="知"), dict(no, occurred="见", known="未对齐")
    ]), ["渴"])
    for bad in (dict(decision=d, records=[yes, yes]),
                dict(decision=dict(partial, before=[["甲", "乙"], ["乙", "甲"]]), records=[])):
        try:
            collect(bad)
        except ValueError:
            continue
        raise AssertionError("无效病历未拒绝")
    return {"初诊": start, "十六难心例": _heart_check(), "逐项移给他人": 9}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--check", action="store_true")
    group.add_argument("--example", choices=("first", "review", "sides", "heart", "numbered"), default="first")
    group.add_argument("--case", type=Path)
    args = parser.parse_args()
    examples = {"first": example, "review": example_review, "sides": example_sides, "heart": example_heart}
    if args.check:
        report = check()
    elif not args.case and args.example == "numbered":
        report = example_numbered()
    else:
        case = json.loads(args.case.read_text(encoding="utf-8")) if args.case else examples[args.example]()
        report = collect(case)
    print(json.dumps(report, ensure_ascii=False, indent=2))
