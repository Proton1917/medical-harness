"""教材整题核对、近案并列及按表现集合留一。"""
import argparse
import json
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]


@lru_cache(None)
def load():
    settings = json.loads((ROOT / "solver/data/textbook.json").read_text(encoding="utf-8"))
    data = json.loads((ROOT / settings["path"]).read_text(encoding="utf-8"))
    return settings, data


def kind_of(text):
    cfg, _ = load()
    if text not in cfg["single_names"]:
        for kind in ("alternative", "combined"):
            if cfg[kind] in text:
                return kind, text.split(cfg[kind])
    return "single", [text]


def counts(members):
    return Counter(x for x in members if x.strip())


def empty_positions(members):
    return [i for i, x in enumerate(members, 1) if not x.strip()]


def composition(row, pool):
    kind, parts = kind_of(row["formula"])
    out = dict(kind=kind, parts=parts, members=row["members"], counts=dict(counts(row["members"])),
               empty_positions=empty_positions(row["members"]))
    if kind == "combined":
        left, right = [[x for x in pool if x["formula"] == name] for name in parts]
        out.update(part_references=[[x["id"] for x in half] for half in (left, right)], comparisons=[])
        for a in left:
            for b in right:
                joined = a["members"] + b["members"]
                out["comparisons"].append(dict(ids=[a["id"], b["id"]],
                    extra=dict(counts(row["members"]) - counts(joined)),
                    absent=dict(counts(joined) - counts(row["members"])), ordered=row["members"] == joined,
                    joined_empty_positions=empty_positions(joined)))
    return out


def rank(pool, positive, negative):
    buckets = dict(full=[], near=[], opposed=[])
    cfg, _ = load()
    conflicts = {}
    for row in pool:
        signs = set(row["signs"])
        common = len(positive & signs)
        score = Fraction(common, len(signs | positive))
        if signs & negative:
            groups = "opposed"
            conflicts[str(row["id"])] = sorted(signs & negative)
        elif signs <= positive:
            groups = "full"
        elif common >= cfg["minimum_shared"]:
            groups = "near"
        else:
            continue
        buckets[groups].append((score, row))
    for k in ("near", "opposed"):
        best = max((s for s, _ in buckets[k]), default=None)
        buckets[k] = [(s, row) for s, row in buckets[k] if s == best]
    return buckets, conflicts


def result(row, pool, positive, negative):
    signs = set(row["signs"])
    return dict(id=row["id"], matched=sorted(signs & positive),
                missing=sorted(signs - positive - negative), opposed=sorted(signs & negative),
                extra=sorted(positive - signs), score=[len(signs & positive), len(signs | positive)],
                treatment=row["method"], formula=row["formula"], **composition(row, pool))


def tests(target, row):
    a, b = target["members"], row["members"]
    method = target["method"] == row["method"]
    formula = target["formula"] == row["formula"]
    return dict(treatment=method, formula=formula, members=a == b,
                multiset=counts(a) == counts(b), distinct=set(counts(a)) == set(counts(b)),
                joint=method and formula and a == b)


def exclude(rows, held):
    return [x for x in rows if set(x["signs"]) != set(held["signs"])]


def evaluate(rows):
    folds = []
    metrics = {k: {"any":0,"all":0} for k in tests(rows[0], rows[0])}
    for target in rows:
        pool = exclude(rows, target)
        groups, _ = rank(pool, set(target["signs"]), set())
        chosen = groups["full"] or groups["near"]
        checks = [tests(target, x) for _, x in chosen]
        fold = dict(id=target["id"], excluded=len(rows)-len(pool),
                    full=[x["id"] for _, x in groups["full"]], near=[x["id"] for _, x in groups["near"]])
        for label, fun in (("any", any), ("all", all)):
            fold[label] = [k for k in metrics if checks and fun(c[k] for c in checks)]
            for k in fold[label]:
                metrics[k][label] += 1
        folds.append(fold)
    return dict(total=len(rows), answered=sum(bool(f["full"] or f["near"]) for f in folds),
                full=sum(bool(f["full"]) for f in folds),
                ties=sum(len(f["full"] or f["near"])>1 for f in folds),
                metrics=metrics, folds=folds)


def query(req, rows=None):
    cfg, data = load()
    if rows is None:
        rows = data["rows"]
    op = req.get("op", "query")
    out = dict(source=data["source"], license=data["license"], minimum_shared=cfg["minimum_shared"])
    if op == "evaluate":
        return {**out, **evaluate(rows)}
    if op == "holdout":
        target, = [x for x in rows if x["id"] == req["id"]]
        pool = exclude(rows, target)
        facts = set(target["signs"])
        out.update(held_out=req["id"], excluded=len(rows)-len(pool))
    elif op == "query":
        pool = rows
        facts = set(req["facts"])
    else:
        raise ValueError("未知操作")
    positive = {s for s in facts if not s.startswith("!")}
    negative = {s[1:] for s in facts if s.startswith("!")}
    if positive & negative:
        return dict(out, status="相抵", contradictions=sorted(positive & negative), full=[], near=[], opposed=[])
    groups, conflicts = rank(pool, positive, negative)
    out.update(status="已核", positive=sorted(positive), negative=sorted(negative), conflicts=conflicts)
    for k, candidates in groups.items():
        out[k] = [result(row, pool, positive, negative) for _, row in candidates]
    return out


def split_on_spaces(rows):
    """复原按空白再切分的旧读法。只改表现，保留题号、治法、方名和药列。"""
    return [dict(r, signs=list(dict.fromkeys(k for s in r["signs"] for k in s.split())))
            for r in rows]


def segmentation():
    """两边均从全部题重新取近案，另查最高分未换人但分母已变的情形。"""
    _, data = load()
    new = data["rows"]
    old = split_on_spaces(new)
    edits = {r["id"]: [{"phrase": s, "pieces": s.split()} for s in r["signs"] if len(s.split()) > 1]
             for r in new if any(len(s.split()) > 1 for s in r["signs"])}

    def analyze(rows):
        signs = {r["id"]: set(r["signs"]) for r in rows}
        if len(signs) != len(rows):
            raise ValueError("题号重复")
        e = evaluate(rows)
        folds = e.pop("folds")
        tops = {f["id"]: (f["full"] or f["near"]) for f in folds}
        e.update(terms=sum(map(len, signs.values())), vocabulary=len(set.union(*signs.values())),
                 signatures=len(set(map(frozenset, signs.values()))),
                 pairs=sum(bool(a & b) for a,b in combinations(signs.values(), 2)),
                 candidates=sum(map(len, tops.values())),
                 multiplicity=dict(sorted(Counter(map(len, tops.values())).items())))
        return e, signs, tops, folds

    before, first, heads, folds = analyze(old)
    after, last, revised, new_folds = analyze(new)

    def pair(signs, i, j):
        a, b = signs[i], signs[j]
        return dict(score=[len(a & b), len(a | b)], shared=sorted(a & b))

    changed = []
    for i in heads:
        scores = []
        for j in sorted(set(heads[i] + revised[i])):
            a, b = pair(first, i, j), pair(last, i, j)
            scores.append(dict(peer=j, before=a, after=b))
        if heads[i] != revised[i] or any(s["before"] != s["after"] for s in scores):
            changed.append(dict(id=i, before=heads[i], after=revised[i], scores=scores))
    judgments = [a["id"] for a,b in zip(folds, new_folds)
                 if any(a[k] != b[k] for k in ("any", "all"))]
    return dict(edits=edits, before=before, after=after, changed=changed, changed_judgments=judgments)


def check():
    _, data = load()
    rows = data["rows"]
    checked = 0
    for row in rows:
        answer = query(dict(facts=row["signs"]))
        original, = [x for x in answer["full"] if x["id"] == row["id"]]
        if original["members"] != row["members"] or original["score"][0] != original["score"][1]:
            raise ValueError("整案回读")
        for key in ("full","near","opposed"):
            for x in answer[key]:
                if set(x["matched"]) & set(x["missing"]):
                    raise ValueError("未问与已见混同")
        other = query(dict(op="holdout", id=row["id"]))
        for x in other["full"] + other["near"]:
            held, = [v for v in rows if v["id"] == x["id"]]
            if set(held["signs"]) == set(row["signs"]):
                raise ValueError("留一泄露")
        checked += 1
    comparisons = [composition(row, rows)["comparisons"] for row in rows if kind_of(row["formula"])[0]=="combined"]
    pairs = [p for group in comparisons for p in group]
    e = query(dict(op="evaluate"))
    return dict(count=checked, comparisons=dict(covered=sum(bool(g) for g in comparisons), pairs=len(pairs),
                equal=sum(not (p["absent"] or p["extra"]) for p in pairs),
                incomplete=sum(bool(p["joined_empty_positions"]) for p in pairs)),
                blanks={x["id"]:empty_positions(x["members"]) for x in rows if empty_positions(x["members"])},
                kinds=dict(Counter(kind_of(x["formula"])[0] for x in rows)),
                duplicates=[x["id"] for x in rows if len(set(x["members"])) < len(x["members"])],
                **{k:v for k,v in e.items() if k != "folds"})


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--query", type=json.loads)
    parser.add_argument("--segmentation", action="store_true", help="比较空白切分与保留原短语的留一结果")
    args = parser.parse_args()
    result = segmentation() if args.segmentation else check() if args.check else query(args.query)
    print(json.dumps(result, ensure_ascii=False))
