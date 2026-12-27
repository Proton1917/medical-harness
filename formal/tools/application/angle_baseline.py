"""按药名计次比较整列。夹角只在最后显示，排序和分位点用有理数比较。"""
from __future__ import annotations

import argparse
import gzip
import json
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import atan2, degrees, sqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
DATA = ROOT / "solver/data"
SCOPES = ("all", "textbook", "versions", "cross")


@dataclass
class Column:
    key: str
    name: str
    members: tuple
    parts: tuple = ()
    kind: str = "single"
    item: int | None = None
    signs: frozenset = frozenset()
    title: str = ""

    def __post_init__(self):
        self.counts = Counter(x for x in self.members if x.strip())
        self.vector = tuple(sorted(self.counts.items()))
        self.norm2 = sum(v * v for v in self.counts.values())
        self.complete = sum(self.counts.values()) == len(self.members)
        if not self.norm2:
            raise ValueError(f"{self.key} 没有已知药名，夹角未定义")


@lru_cache(None)
def columns():
    cfg = json.loads((DATA / "textbook.json").read_text(encoding="utf8"))
    book = json.loads((ROOT / cfg["path"]).read_text(encoding="utf8"))
    modern = []
    for r in book["rows"]:
        name = r["formula"]
        kind, parts = "single", ()
        if name not in cfg["single_names"]:
            for k in ("alternative", "combined"):
                if cfg[k] in name:
                    kind, parts = k, tuple(name.split(cfg[k]))
                    break
        modern.append(Column("T" + str(r["id"]), name, tuple(r["members"]), parts, kind,
                             r["id"], frozenset(r["signs"])))

    rules = json.loads((DATA / "versions.rules.json").read_text(encoding="utf8"))
    with gzip.open(DATA / "versions.json.gz") as f:
        d = json.load(f)
    branch = d["profiles"][rules["profile"]]["branch"]
    corpus = {k: (ROOT / path).read_text(encoding="utf8").splitlines() for k, path in rules["books"].items()}
    old, roles = [], Counter()
    if len(d["recipes"]) != len(d["slots"]):
        raise ValueError("制本数与位置表长度不同")
    for i, (r, slots) in enumerate(zip(d["recipes"], d["slots"])):
        occurrence, = r["occurrences"]
        loc = occurrence["locations"]
        book = loc[0][:2]
        line = d["locations"][loc[1]]["line"]
        for k in loc:
            entry = d["locations"][k]
            if corpus[book][entry["line"]-1] != entry["text"]:
                raise ValueError(f"底本不合 {k}")
        labels, members = set(), []
        if len(slots) != len(r["members"]):
            raise ValueError(f"原列长度不合 {i}")
        for pos, group in enumerate(slots, 1):
            key, = (k for k in group if d["citations"][k]["role"] in rules["roots"])
            f = d["parameters"].get(key, {}).get(branch, d["formulae"][str(d["citations"][key]["formula"])])
            a = f["args"]
            if f["recipe"] != i or a["position"] != pos:
                raise ValueError(f"药位错接 {key}")
            labels.add(a["prescription"])
            role = a.get("role", rules["member"])
            roles[role] += 1
            if role == "member":
                members.append(a["material"])
        name, = labels
        # 限两处方题明说合用。百合诸方中的“合”是药名的一部分。
        parts = {"承气合小陷胸汤": ("承气", "小陷胸汤"), "四苓合芩芍汤": ("四苓", "芩芍汤")}.get(name, ())
        old.append(Column(book + str(line), name, tuple(members), parts,
                          "combined" if parts else "single", title=r["name"]))
    if len({x.key for x in modern + old}) != len(modern) + len(old):
        raise ValueError("原列号重复")
    return modern, old, roles


def pair_score(a, b):
    """精确的余弦平方。药名次数非负，按此值降序即为夹角升序。"""
    if len(a.counts) > len(b.counts):
        a, b = b, a
    dot = sum(v * b.counts[k] for k, v in a.counts.items())
    return Fraction(dot * dot, a.norm2 * b.norm2)


def angle(score):
    return degrees(atan2(sqrt(score.denominator - score.numerator), sqrt(score.numerator)))


def witness(a, b):
    shared = sorted(a.counts.keys() & b.counts.keys())
    return dict(keys=[a.key, b.key], names=[a.name, b.name],
                shared=[[s, a.counts[s], b.counts[s]] for s in shared],
                dot=sum(a.counts[s]*b.counts[s] for s in shared),
                norm2=[a.norm2, b.norm2], degrees=angle(pair_score(a, b)))


def relation(a, b):
    if a.name == b.name:
        return "same_" + a.kind
    if "alternative" in (a.kind, b.kind):
        if a.name in b.parts or b.name in a.parts:
            return "alternative_part"
        return "alternative"
    if a.parts and b.parts:
        if sorted(a.parts) == sorted(b.parts):
            return "reversed"
        if set(a.parts) & set(b.parts):
            return "shared_part"
    if a.name in b.parts or b.name in a.parts:
        return "component"
    return "combined_other" if a.parts or b.parts else "other"


def distinct(rows):
    seen = set()
    for x in rows:
        key = x.name, x.vector
        if key not in seen:
            seen.add(key)
            yield x


def groups(held_id, complete, dedup, scope):
    modern, old, _ = columns()
    excluded = []
    if held_id is not None:
        target, = [x for x in modern if x.item == held_id]
        excluded = [x.item for x in modern if x.signs == target.signs]
        modern = [x for x in modern if x.item not in excluded]
    if complete:
        modern = [x for x in modern if x.complete]
        old = [x for x in old if x.complete]
    sides = {"all": (modern + old,), "textbook": (modern,), "versions": (old,), "cross": (modern, old)}[scope]
    if dedup:
        sides = tuple(list(distinct(s)) for s in sides)
    return sides, excluded


def pairs(sides):
    return product(*sides) if len(sides) == 2 else combinations(sides[0], 2)


def same_pairs(sides):
    grouped = []
    for side in sides:
        names = defaultdict(list)
        for x in side:
            names[x.name].append(x)
        grouped.append(names)
    for name, first in grouped[0].items():
        if len(grouped) == 1:
            yield from combinations(first, 2)
        else:
            yield from product(first, grouped[1].get(name, ()))


def order_statistic(histogram, percent):
    """取升序第 ceil(n * percent/100) 个角。所有同分均保留。"""
    n = sum(histogram.values())
    if not n:
        return None
    rank = (n * percent + 99) // 100
    total = 0
    for score in sorted(histogram, reverse=True):
        count = histogram[score]
        if total + count >= rank:
            return dict(degrees=angle(score), rank=rank, below=total, equal=count,
                        cos2=[score.numerator, score.denominator])
        total += count
    raise ValueError(percent)


def describe(hist):
    out = dict(n=sum(hist.values()), zero=hist[1], orthogonal=hist[0])
    if hist:
        out.update(min=angle(max(hist)), max=angle(min(hist)))
    for p in (10, 25, 50, 75, 90):
        q = order_statistic(hist, p)
        out[f"p{p}"] = q["degrees"] if q else None
    return out


def training_quantiles(held_id, *, complete=False, dedup=False, scope="all"):
    """先排目标及同表现集合的全部教材题，再由剩余整列配对。返回的角以度计。"""
    if held_id is None:
        raise ValueError("折内参照须指定待答教材题号")
    sides, excluded = groups(held_id, complete, dedup, scope)
    hist = Counter(pair_score(a,b) for a,b in same_pairs(sides))
    out = dict(excluded=excluded, scope=scope, complete=complete, dedup=dedup,
               columns=sum(map(len, sides)), n=sum(hist.values()), bounds={})
    for p in (50, 90):
        q = order_statistic(hist, p)
        out[f"p{p}"] = q["degrees"] if q else None
        out["bounds"][f"p{p}"] = q
    return out


def compare(first, second):
    by_key = {x.key: x for side in columns()[:2] for x in side}
    a, b = by_key[first], by_key[second]
    return dict(witness(a, b), kind=relation(a,b), members=[a.members, b.members])


def distribution(complete=False, dedup=False, audit=False):
    """按出处和名称关系作两种独立分组，分开列同名与其余各对。"""
    sides, _ = groups(None, complete, dedup, "all")
    hist = defaultdict(Counter)
    kinds = defaultdict(Counter)
    intersections = defaultdict(Counter)
    same_names = Counter()
    name_order = Counter()
    books = defaultdict(Counter)
    for a, b in pairs(sides):
        same = a.name == b.name
        which = "same" if same else "different"
        common = a.counts.keys() & b.counts.keys()
        score = pair_score(a, b)
        if audit:
            # 直接在原药位上计数，一项可与对方每个同名位置配对。
            dot = sum(b.members.count(k) for k in a.members if k.strip())
            if not (0 <= score <= 1 and score * a.norm2 * b.norm2 == dot ** 2):
                raise ValueError((a.key,b.key))
        left, right = a.item is not None, b.item is not None
        domain = "cross" if left != right else "textbook" if left else "versions"
        for label in ("all",domain):
            hist[label,which][score] += 1
        kinds[relation(a,b)][score] += 1
        intersections[which][len(common)] += 1
        if same:
            same_names[a.name] += 1
            if a.members == b.members:
                name_order["ordered"] += 1
            elif a.vector == b.vector:
                name_order["same_counts"] += 1
            else:
                name_order["different_counts"] += 1
            book_pair = sorted("T" if v.item is not None else v.key[:2] for v in (a,b))
            books["/".join(book_pair)][score] += 1
    m = len(sides[0])
    if sum(sum(row.values()) for row in kinds.values()) != m * (m-1)//2:
        raise ValueError("无序配对未覆盖")
    if Counter(pair_score(a,b) for a,b in same_pairs(sides)) != hist["all","same"]:
        raise ValueError("同名配对数不合")
    labels = {f"{source}_{which}": describe(h) for (source,which),h in hist.items()}
    return dict(columns=m, name_count=len(same_names), pairs=labels,
                relations={k:describe(h) for k,h in kinds.items()}, intersections=dict(intersections),
                most_common=same_names.most_common(5), order=dict(name_order),
                same_books={k:describe(h) for k,h in books.items()})


def folds(complete=False, dedup=False):
    modern, _, _ = columns()
    counts = Counter()
    for row in modern:
        trial = training_quantiles(row.item, complete=complete, dedup=dedup)
        if row.item not in trial["excluded"]:
            raise ValueError("留一未排本题")
        for key in ("p50", "p90"):
            b = trial["bounds"][key]
            if not (b["below"] < b["rank"] <= b["below"] + b["equal"] <= trial["n"]):
                raise ValueError("次序统计量越界")
        counts[(trial["n"], trial["p50"], trial["p90"])] += 1
    return [dict(n=n,p50=low,p90=high,folds=freq)
            for (n,low,high),freq in sorted(counts.items())]


def check():
    modern, old, roles = columns()
    if (len(modern),len(old)) != (200,524):
        raise ValueError("题域变化")
    if any(sum(x.members.count(k) for k in x.members if k.strip()) != x.norm2 for x in modern+old):
        raise ValueError("药位自配数不合")
    levels = {}
    for complete,dedup in product((False,True), repeat=2):
        name = ("complete" if complete else "known") + ("_distinct" if dedup else "")
        table = distribution(complete, dedup, audit=not (complete or dedup))
        if complete or dedup:
            table = dict(columns=table["columns"], pairs={k:v for k,v in table["pairs"].items() if k.startswith("all_")})
        levels[name] = dict(table, folds=folds(complete,dedup))
    return dict(roles=roles, counted=sum(sum(x.counts.values()) for x in modern),
                incomplete=[x.key for x in modern+old if not x.complete],
                repeated=[x.key for x in modern+old if max(x.counts.values())>1],
                kinds=Counter(x.kind for x in modern + old), levels=levels)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    choice = p.add_mutually_exclusive_group(required=True)
    choice.add_argument("--check", action="store_true")
    choice.add_argument("--pair", nargs=2)
    choice.add_argument("--same", action="store_true")
    choice.add_argument("--relation", choices=("same_single","same_combined","component","shared_part",
                                               "reversed","alternative_part"))
    choice.add_argument("--held-id", type=int)
    choice.add_argument("--distribution", action="store_true")
    p.add_argument("--scope", choices=SCOPES, default="all")
    p.add_argument("--dedup", action="store_true")
    p.add_argument("--complete", action="store_true")
    args = p.parse_args()
    if args.check:
        value = check()
    elif args.held_id is not None:
        value = training_quantiles(args.held_id, scope=args.scope, complete=args.complete, dedup=args.dedup)
    elif args.same:
        sides, _ = groups(None, args.complete, args.dedup, args.scope)
        value = [witness(a,b) for a,b in same_pairs(sides)]
    elif args.relation:
        sides, _ = groups(None, args.complete, args.dedup, args.scope)
        value = [witness(a,b) for a,b in pairs(sides) if relation(a,b) == args.relation]
    elif args.pair:
        value = compare(*args.pair)
    else:
        value = distribution(args.complete, args.dedup)
    print(json.dumps(value, ensure_ascii=False))


if __name__ == "__main__":
    main()
