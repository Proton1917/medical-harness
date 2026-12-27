"""按原题行独立复算包含极大重合、整列恢复及已见项的极小支持。"""
import argparse
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]


def require(ok, why):
    if not ok:
        raise ValueError(why)


def terms(values):
    require(isinstance(values, list) and all(type(s) is str and s.strip() for s in values), "文字列")
    return frozenset(values)


def identifier(i):
    return (type(i) is int and 0 <= i < 2**64) or (type(i) is str and bool(i.strip()))


def split(values):
    yes = frozenset(s for s in values if not s.startswith("!"))
    no = frozenset(s[1:] for s in values if s.startswith("!"))
    require(all(s.strip() and not s.startswith("!") for s in no), "否定标记")
    return yes, no


def normalize(row):
    require(set(row) == {"id", "signs", "answers"} and identifier(row["id"]), "同诊行或题号")
    signs = terms(row["signs"])
    yes, no = split(signs)
    require(not yes & no, "同诊行肯否相抵")
    answers = {k: terms(v) for k, v in row["answers"].items()}
    require(answers and all(k.strip() for k in answers), "后件缺列")
    return dict(id=row["id"], signs=signs, answers=answers)


@lru_cache(None)
def textbook():
    cfg = json.loads((ROOT / "solver/data/recover.json").read_text(encoding="utf-8"))
    book = json.loads((ROOT / cfg["path"]).read_text(encoding="utf-8"))
    rows = []
    for r in book["rows"]:
        answers = {}
        for key, col in cfg["columns"].items():
            value = r[col["field"]]
            if "split" in col:
                for sep in col["split"]:
                    value = value.replace(sep, "\n")
                value = value.split("\n")
            elif isinstance(value, str):
                value = [value]
            answers[key] = [s for s in value if s.strip()]
        rows.append(normalize(dict(id=r["id"], signs=r["signs"], answers=answers)))
    return rows, book["source"], book["license"]


def project(pool, yes, no):
    opposed, groups = [], defaultdict(list)
    if not yes & no:
        for r in pool:
            positive, negative = split(r["signs"])
            if no & positive or yes & negative:
                opposed.append(r["id"])
            elif yes & positive:
                groups[yes & positive].append(r)
    return opposed, [(m, groups[m]) for m in sorted(groups, key=sorted) if not any(m < n for n in groups)]


def summary(group):
    if not group:
        return {}
    out = {}
    for col in group[0]["answers"]:
        values = [r["answers"][col] for r in group]
        possible, common = frozenset.union(*values), frozenset.intersection(*values)
        pair = next(([group[0]["id"], r["id"]] for r, v in zip(group, values) if v != values[0]), None)
        different = {v: [next(r["id"] for r in group if (v in r["answers"][col]) == b)
                         for b in (True, False)] for v in possible - common}
        out[col] = dict(possible=sorted(possible), common=sorted(common),
                        fixed=pair is None, obstruction=pair, split=different)
    return out


def supports(pool, matched, group, answers):
    """按每份反例所缺的已见项求极小集，再由原表逐个回代撤项。"""
    out = {}
    absent = [matched - row["signs"] for row in pool]
    for col, view in answers.items():
        out[col] = {}
        for v in view["common"]:
            bad = [i for i, r in enumerate(pool) if v not in r["answers"][col]]
            blocked = next((pool[i]["id"] for i in bad if not absent[i]), None)
            edges = sorted({absent[i] for i in bad}, key=lambda s: (len(s), sorted(s)))
            minimal = [e for j, e in enumerate(edges) if not any(f < e for f in edges[:j])]
            # 固定最早尚未排除的反例，按本组所选的第一个区别项分情况。
            def visit(take, avoid):
                edge = next((e for e in minimal if not e & take), None)
                if edge is None:
                    if all(any(take & e == {x} for e in minimal) for x in take):
                        yield take
                    return
                for x in sorted(edge - avoid):
                    yield from visit(take | {x}, avoid)
                    avoid = avoid | {x}

            certs = []
            for s in sorted(visit(frozenset(), frozenset()), key=lambda s: (len(s), sorted(s))):
                require(s <= group[0]["signs"] and not any(s <= pool[i]["signs"] for i in bad),
                        "未排除反例")
                drops = {x: next(pool[i]["id"] for i in bad if s - {x} <= pool[i]["signs"]) for x in s}
                certs.append(dict(needs=sorted(s), withdraw=drops))
            out[col][v] = dict(minimal=certs, positive=group[0]["id"], blocked=blocked)
    return out


def unpack(r):
    return dict(id=r["id"], signs=sorted(r["signs"]),
                answers={k: sorted(v) for k, v in r["answers"].items()})


def query(req):
    require(isinstance(req, dict) and set(req) <= {"facts", "omit", "table"}, "输入字段")
    facts = terms(req["facts"])
    require(len(facts) == len(req["facts"]), "给证重复")
    yes, no = split(facts)
    if "table" in req:
        require(isinstance(req["table"], list), "自带表须为行数组")
        rows, source, license = [normalize(r) for r in req["table"]], None, None
    else:
        rows, source, license = textbook()
    ids = {r["id"] for r in rows}
    require(len(ids) == len(rows) and all(r["answers"].keys() == rows[0]["answers"].keys()
                                        for r in rows), "题号重复或列不齐")
    omit = req.get("omit", [])
    require(isinstance(omit, list) and all(identifier(i) for i in omit)
            and len(set(omit)) == len(omit) and set(omit) <= ids, "遮挡题号")
    pool = [r for r in rows if r["id"] not in omit]
    opposed, selected = project(pool, yes, no)
    visible, branches, recovery = [], [], {}
    for m, group in selected:
        data = summary(group)
        for col, view in data.items():
            if col not in recovery or recovery[col]["determined"]:
                recovery[col] = dict(determined=view["fixed"], obstruction=view["obstruction"])
        branches.append(dict(matched=sorted(m), unmatched=sorted(yes - m),
                             ids=[r["id"] for r in group], rows=list(map(unpack, group)),
                             answers=data, supports=supports(pool, m, group, data)))
        visible.extend(group)
    status = "相抵" if yes & no else "有同证" if visible else "无同证"
    return dict(status=status, source=source, license=license, positive=sorted(yes), negative=sorted(no),
                contradictions=sorted(yes & no), omit=omit, pool=len(pool), opposed=opposed,
                branches=branches, answers=summary(visible), recovery=recovery)


def evaluate():
    """只把当前题的表现交给其余题。选完全部极大分支才看被遮住的答案。"""
    rows = textbook()[0]
    counts = defaultdict(int)
    counts["rows"] = len(rows)
    for row in rows:
        signs = row["signs"]
        removed = {r["id"] for r in rows if r["signs"] == signs}
        counts["same_as_single"] += removed == {row["id"]}
        rest = [r for r in rows if r["id"] not in removed]
        _, groups = project(rest, *split(signs))
        selected = [r for m, group in groups for r in group]
        counts["branches"] += len(groups)
        counts["answered"] += bool(selected)
        counts["multiple_rows"] += len(selected) > 1
        for col, target in row["answers"].items():
            answers = [r["answers"][col] for r in selected]
            common = frozenset.intersection(*answers) if answers else set()
            counts[col + "_any"] += target in answers
            counts[col + "_all"] += bool(answers) and all(v == target for v in answers)
            counts[col + "_common"] += bool(common)
            counts[col + "_sound"] += bool(common) and common <= target
            counts[col + "_fixed"] += bool(answers) and len(set(answers)) == 1
            counts[col + "_determined"] += bool(groups) and all(
                len({r["answers"][col] for r in group}) == 1 for _, group in groups)
    return dict(counts)


def check():
    # 在三项表现的八种记录上穷尽二值后件，逐子集对照极小支持及撤项反例。
    names = "abc"
    subsets = [frozenset(s) for k in range(4) for s in combinations(names, k)]
    for flags in product((False, True), repeat=len(subsets)):
        table = [dict(id=i, signs=sorted(s), answers={"q": ["v"] if yes else []})
                 for i, (s, yes) in enumerate(zip(subsets, flags))]
        b = query({"facts": list(names), "table": table})["branches"][0]
        candidates = [m for m in subsets if all(yes for s, yes in zip(subsets, flags) if m <= s)]
        expected = {m for m in candidates if not any(t < m for t in candidates)}
        certs = b["supports"]["q"].get("v", {}).get("minimal", [])
        require({frozenset(c["needs"]) for c in certs} == expected, "极小支持遗漏")
        for c in certs:
            for x, i in c["withdraw"].items():
                require(not flags[i] and set(c["needs"]) - {x} <= subsets[i], "撤项核验")
    sample = ["头晕", "目眩", "失眠", "心悸", "纳差", "倦怠", "面色淡白", "脉细", "脉弱"]
    c = query({"facts": sample})
    b = c["branches"][0]
    require(b["ids"] == [5, 22] and c["answers"]["formula"]["common"] == ["归脾汤"]
            and not c["answers"]["method"]["common"]
            and len(b["supports"]["formula"]["归脾汤"]["minimal"]) == 13, "教材同证例")
    require(query({"facts": sample, "omit": [5]})["branches"][0]["ids"] == [22], "遮本题")
    require(not query({"facts": sample, "omit": [5, 22]})["answers"]["formula"]["fixed"], "遮同组")
    rows = {r["id"]: r for r in textbook()[0]}
    trial = sorted(rows[167]["signs"])
    strict = query({"facts": trial, "omit": [167]})
    require(strict["answers"]["method"]["common"] == ["疏风清热"]
            and len(strict["answers"]["members"]["common"]) == 10, "共同治法与药名")
    broad = query({"facts": trial + ["咽痛", "咳嗽"], "omit": [167]})
    require(broad["answers"]["formula"]["possible"] == ["桑菊饮", "银翘散", "银翘散合小蓟饮子"],
            "放宽对应")
    require(not query({"facts": sorted(rows[183]["signs"]), "omit": [183]})["branches"],
            "离开语境的数字")
    old = [unpack(r) for r in rows.values()]
    for i, text in ((183, "一般 2～3 日逐渐消退"), (189, "2～3 天后")):
        signs = next(r for r in old if r["id"] == i)["signs"]
        signs.remove(text)
        signs.extend(text.split())
    former = query({"facts": next(r for r in old if r["id"] == 183)["signs"], "omit": [183], "table": old})
    require([(b["ids"], b["matched"]) for b in former["branches"]] == [([189], ["2～3"])],
            "数字分离反例")
    summary = evaluate()
    require(summary["rows"] == summary["same_as_single"] == 200 and summary["branches"] == 1575
            and summary["answered"] == 199 and summary["multiple_rows"] == 198, "留组数量")
    for field, expected in (("method", (59, 1, 5, 0, 3, 1)), ("formula", (62, 1, 39, 0, 1, 0)),
                            ("members", (60, 1, 26, 0, 12, 5))):
        got = tuple(summary[field + "_" + k] for k in ("determined", "fixed", "any", "all", "common", "sound"))
        require(got == expected, (field, got))
    return summary


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    opts = parser.add_mutually_exclusive_group(required=True)
    opts.add_argument("--case", type=json.loads)
    opts.add_argument("--check", action="store_true")
    opts.add_argument("--evaluate", action="store_true")
    args = parser.parse_args()
    result = check() if args.check else evaluate() if args.evaluate else query(args.case)
    print(json.dumps(result, ensure_ascii=False, indent=2))
