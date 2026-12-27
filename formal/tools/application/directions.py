"""给定完整候选图与参照原列，按入选数和点积复算方向分布。"""
import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
import json
import math
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[3]
DATA = ROOT / "formal/application"


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def describe(hist, norm, witness):
    """直方图为整数，分数严格排序；角度只作显示。"""
    defined = {k: Fraction(b*b, a*norm) for k in hist for a, b in [k] if a and norm}

    def edge(op):
        if not defined:
            return None
        value = op(defined.values())
        keys = [k for k, ratio in defined.items() if ratio == value]
        a, b = min(keys)
        return dict(a=a, b=b, cos2=[value.numerator, value.denominator],
                    degrees=math.degrees(math.acos(math.sqrt(float(value)))),
                    count=str(sum(hist[k] for k in keys)), witness=witness(a, b))

    return dict(count=str(sum(hist.values())),
                undefined=str(sum(n for k, n in hist.items() if k not in defined)),
                distribution=[[a, b, str(hist[a, b])] for a, b in sorted(hist)],
                best=edge(max), worst=edge(min))


def profile(keys, graph, freq, norm, minimal):
    """子树多项式从后往前相加。每个高支另乘一项，跳位按图种类处理。"""
    n, root = len(keys), graph["root"]
    slots = [n, n]
    rows = [(0, 0), (1, 1)]
    for i, lo, hi in graph["nodes"]:
        require(all(type(j) is int for j in (i, lo, hi)), "分叉须为整数")
        if minimal:
            require(i % 2 and hi > 0, "极小族取值支错误")
            i //= 2
        else:
            require(lo != hi, "重复分支")
        require(0 <= lo < len(rows) and 0 <= hi < len(rows)
                and 0 <= i < min(slots[lo], slots[hi]), "分叉次序")
        slots.append(i)
        rows.append((lo, hi))
    require(type(root) is int and 0 <= root < len(rows), "根号越界")
    weights = [freq[k] for k in keys]

    def children(r, k):
        if slots[r] == k:
            return rows[r]
        return (r, 0) if minimal else (r, r)

    @lru_cache(None)
    def suffix(r, k):
        if r == 0 or k == n:
            return Counter({(0, 0): 1}) if r == 1 else Counter()
        if minimal and slots[r] > k:
            return suffix(r, slots[r])
        lo, hi = children(r, k)
        poly = suffix(lo, k + 1).copy()
        for (a, b), count in suffix(hi, k + 1).items():
            poly[a + 1, b + weights[k]] += count
        return poly

    def witness(a, b):
        r, items = root, []
        for k, name in enumerate(keys):
            lo, hi = children(r, k)
            if suffix(lo, k + 1)[a, b]:
                r = lo
            else:
                a -= 1
                b -= weights[k]
                items.append(name)
                r = hi
        require((r, a, b) == (1, 0, 0), "见证未能回代")
        return items

    result = describe(suffix(root, 0), norm, witness)
    suffix.cache_clear()
    return result


def query(req):
    family, ref = req["family"], req["reference"]
    keys = family["order"]
    require(all(type(k) is str and k.strip() for k in [*keys, *ref]) and len(set(keys)) == len(keys),
            "名称空缺或候选药位重名")
    freq = Counter(ref)
    norm = sum(n*n for n in freq.values())
    all_rows = profile(keys, family, freq, norm, False)
    small = profile(keys, family["minimal"], freq, norm, True) if "minimal" in family else None
    if "count" in family:
        require(str(family["count"]) == all_rows["count"], "完整计数")
    if "min_count" in family:
        require(small and str(family["min_count"]) == small["count"], "极小族计数")
    return dict(reference_norm2=norm, all=all_rows, minimal=small)


def cases():
    def read(name):
        return json.loads((DATA / name).read_text(encoding="utf8"))

    original = {r["id"]: r["members"] for r in read("history_reference.json")}
    book = {r["id"]: r["members"] for r in read("modern_textbook.json")["rows"]}
    rows = read("angle_predictions.json")
    require(len(rows) == len({(r["cohort"], r["id"]) for r in rows}) == 320, "H8 记录数")
    for row in rows:
        ref = (book if row["cohort"] == "教材" else original)[row["id"]]
        for label, family in row["candidates"].items():
            if isinstance(family, dict):
                yield row["cohort"], row["id"], label, dict(
                    family=family, reference=[x for x in ref if x.strip()])


def compare(expected, actual):
    for group in ("all", "minimal"):
        if expected[group] is not None:
            for which in ("best", "worst"):
                edge = expected[group][which]
                if edge is not None:
                    shown = actual[group][which]["degrees"]
                    require(abs(shown - edge["degrees"]) <= 1e-10, "显示角度")
                    edge["degrees"] = shown
    require(expected == actual, "分布或极值不合")


def toy_tables():
    """三项的全部布尔关系。直接按真值行与真子集得到完整解、极小解和频数。"""
    names = ["丙", "甲", "乙"]
    rows = [tuple(i for i, bit in enumerate(bits) if bit) for bits in product((False, True), repeat=3)]
    for mask in range(256):
        solutions = [r for j, r in enumerate(rows) if mask & (1 << j)]
        minimal = [r for r in solutions if not any(set(s) < set(r) for s in solutions)]

        def graph(entries, small):
            ids, nodes = {}, []

            def build(group, k):
                if not group or k == len(names):
                    return int(bool(group))
                l = build([r for r in group if k not in r], k+1)
                h = build([r for r in group if k in r], k+1)
                if (small and not h) or (not small and l == h):
                    return l
                node = (2*k+1 if small else k, l, h)
                if node not in ids:
                    ids[node] = len(nodes) + 2
                    nodes.append(list(node))
                return ids[node]
            return dict(root=build(entries, 0), nodes=nodes)

        family = dict(order=names, **graph(solutions, False), minimal=graph(minimal, True))
        for original in ([], ["甲", "甲", "丙", "丁"], ["乙", "丙"], ["丁"]):
            norm = sum(v*v for v in Counter(original).values())

            def direct(group):
                hist, first = Counter(), {}
                for row in group:
                    items = [names[k] for k in row]
                    key = len(row), sum(x in items for x in original)
                    hist[key] += 1
                    first.setdefault(key, items)
                return describe(hist, norm, lambda a, b: first[a, b])

            req = dict(family=family, reference=original)
            expected = dict(reference_norm2=norm, all=direct(solutions), minimal=direct(minimal))
            yield req, expected


def check(pipe=None):
    def run(req):
        answer = query(req)
        if pipe is not None:
            rust = pipe.call("directions", req)
            compare(answer, rust)
            require(pipe.call("directions", req, verify=rust) == {"verified": True}, "Rust 回读")
        return answer

    n = 0
    for req, expected in toy_tables():
        compare(expected, run(req))
        n += 1
    counts, all_rows, minimal, covered = Counter(), Counter(), Counter(), set()
    for cohort, i, name, req in cases():
        answer = run(req)
        counts[name] += 1
        all_rows[name] += int(answer["all"]["count"])
        minimal[name] += int(answer["minimal"]["count"])
        covered.add((cohort, i))
    return dict(small_tables=n, cases=320, with_diagram=len(covered), families=sum(counts.values()),
                by_kind=dict(counts), all_counts=dict(all_rows), minimal_counts=dict(minimal))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--case", type=json.loads)
    group.add_argument("--check", action="store_true")
    group.add_argument("--rust", action="store_true", help="与 Rust 的 directions 入口逐项对照并回读")
    args = parser.parse_args()
    if args.rust:
        sys.path.insert(0, str(ROOT / "formal/tools"))
        from verify_solver import Pipe
        with Pipe() as runner:
            result = check(runner)
    elif args.check:
        result = check()
    else:
        result = query(args.case)
    print(json.dumps(result, ensure_ascii=False, indent=2))
