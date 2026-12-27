"""在小表上逐个赋值核对最优解图，在大自由域上用有序权重与组合数核对。"""
import argparse
from collections import defaultdict
from fractions import Fraction
from itertools import product
import math
from pathlib import Path
import random
import sys

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "formal/tools"))
from verify_solver import Pipe, check


def graph(order, answers):
    """真值表按输入顺序相邻配对，最末一项先消去。"""
    layer = list(map(int, answers))
    check(len(layer) == 1 << len(order), "真值表行数")
    nodes, seen = [], {}
    for k in reversed(range(len(order))):
        parent = []
        for lo, hi in zip(layer[::2], layer[1::2]):
            if lo == hi:
                parent.append(lo)
                continue
            node = k, lo, hi
            if node not in seen:
                seen[node] = len(nodes) + 2
                nodes.append(list(node))
            parent.append(seen[node])
        layer = parent
    return dict(order=order, nodes=nodes, root=layer[0])


def accepts(d, r, bits):
    while r > 1:
        i, lo, hi = d["nodes"][r-2]
        r = hi if bits[i] else lo
    return r == 1


def exact_angle(answer, ratio):
    if ratio is None:
        check(answer["cos2"] is None and answer["degrees"] is None, "零方向不可给角度")
        return
    check(answer["cos2"] == [str(ratio.numerator), str(ratio.denominator)], "余弦平方", ratio)
    theta = math.degrees(math.atan2(math.sqrt(ratio.denominator - ratio.numerator),
                                    math.sqrt(ratio.numerator)))
    check(abs(theta - answer["degrees"]) < 1e-10, "角度显示", ratio, theta)


def check_rows(pipe, order, values, weights):
    req = dict(family=graph(order, values), weights=weights)
    out = pipe.call("optimum", req)
    d = out["graph"]
    norm = sum(w*w for w in weights.values())
    check(d["order"] == order and out["empty"] == values[0] and out["norm2"] == str(norm), "表头")
    universe = list(product((False, True), repeat=len(order)))
    scores = defaultdict(dict)
    for bits, valid in zip(universe, values):
        if valid and any(bits):
            k = sum(bits)
            dot = sum(weights.get(key, 0) for key, take in zip(order, bits) if take)
            scores[k][bits] = dot

    def check_group(row, members, ratio):
        listed = [b for b in universe if accepts(d, row["root"], b)]
        check(listed == members, "并列解遗漏或多列", req, row)
        check(row["count"] == str(len(listed)), "并列数")
        first = [name for name, take in zip(order, listed[0]) if take]
        check(row["witness"] == first, "首个见证")
        exact_angle(row, ratio)

    check([s["k"] for s in out["by_size"]] == sorted(scores), "味数未覆盖")
    ratios, optimal = {}, {}
    for row in out["by_size"]:
        k = row["k"]
        best = max(scores[k].values())
        check(row["dot"] == str(best), "最大点积")
        ratios[k] = Fraction(best**2, k*norm) if norm else None
        optimal[k] = [b for b, value in scores[k].items() if value == best]
        check_group(row, optimal[k], ratios[k])
    if ratios and norm:
        best = max(ratios.values())
        sizes = [k for k in ratios if ratios[k] == best]
        check(out["best"]["sizes"] == sizes, "全局最优味数")
        check_group(out["best"], sorted(b for k in sizes for b in optimal[k]), best)
    else:
        check(out["best"] is None, "无已定义方向")
    check(pipe.call("optimum", req, verify=out) == {"verified": True}, "回读")
    return len(universe)


def free_space(pipe, order, weights):
    """可任取时，所有严格高于分界的项必须取。其余在同权项里任选。"""
    req = dict(family=dict(order=order, nodes=[], root=1), weights=weights)
    out = pipe.call("optimum", req)
    n = len(order)
    check(out["empty"] and len(out["by_size"]) == n, "自由域味数")
    levels = [n, n]
    counts = [0, 1]
    for i, l, h in out["graph"]["nodes"]:
        levels.append(i)
        counts.append(sum(counts[t] << (levels[t]-i-1) for t in (l, h)))

    def ways(row):
        r = row["root"]
        return counts[r] << levels[r]

    rank = sorted((weights.get(k, 0) for k in order), reverse=True)
    norm = sum(w*w for w in weights.values())
    ratios, sizes = {}, {}
    for k, row in enumerate(out["by_size"], 1):
        boundary = rank[k-1]
        needed = k - rank.index(boundary)
        sizes[k] = math.comb(rank.count(boundary), needed)
        dot = sum(rank[:k])
        ratios[k] = Fraction(dot*dot, k*norm)
        check(row["k"] == k and row["dot"] == str(dot), "前缀最大点积", k)
        check(ways(row) == int(row["count"]) == sizes[k], "组合数", k)
        check(len(set(row["witness"])) == k and
              sum(weights.get(x, 0) for x in row["witness"]) == dot, "最大点积见证", k)
        exact_angle(row, ratios[k])
    optimum = max(ratios.values())
    best = [k for k in ratios if optimum == ratios[k]]
    check(out["best"]["sizes"] == best, "自由域全局最优")
    check(ways(out["best"]) == int(out["best"]["count"]) == sum(sizes[k] for k in best), "全局并列数")
    exact_angle(out["best"], optimum)
    check(pipe.call("optimum", req, verify=out) == {"verified": True}, "自由域回读")


def checks(pipe):
    total = 0
    maximum = (1 << 64) - 1
    for relation in range(256):
        flags = [bool(relation & (1 << i)) for i in range(8)]
        for weights in ({}, {"外": 1}, {"甲": 2, "丙": 2}, {"甲": maximum, "乙": maximum-1, "外": maximum}):
            total += check_rows(pipe, ["丙", "甲", "乙"], flags, weights)

    rng = random.Random(130)
    for _ in range(256):
        width = rng.randrange(11)
        names = [f"x{k}" for k in range(width)]
        rng.shuffle(names)
        flags = [rng.random() < 0.4 for _ in range(1 << width)]
        weights = {k: rng.choice([0, 1, 2, 2, 3, 7, rng.getrandbits(64)])
                   for k in names + ["外"] if rng.random() < 0.8}
        total += check_rows(pipe, names, flags, weights)
    names = [f"v{i}" for i in range(250)]
    for direction in ({"外": maximum}, {k: 1 for k in names},
                      {k: rng.randrange(8) for k in names}, {k: rng.getrandbits(64) for k in names}):
        free_space(pipe, names, direction)
    print(f"真值表 1024 组，随机关系 256 组，共 {total} 行。250 个自由位的 4 组方向均通过。")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", required=True, action="store_true")
    parser.parse_args()
    with Pipe() as solver:
        checks(solver)
