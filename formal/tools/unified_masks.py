"""等分缺录位置。重建局部筛选表，逐列复核能否混配，三列时穷举全部点权与偏移。"""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import comb

from global_ledger import require


def sphere(mod):
    """在每个可装入模数的奇进制整数盒中取同平方和的一层。"""
    best = ()
    dim = 2
    while 3**dim <= mod:
        side = 2
        while (2*side-1)**dim <= mod:
            base = 2*side-1
            layers = defaultdict(list)
            for v in product(range(side), repeat=dim):
                radius = sum(x*x for x in v)
                layers[radius].append(sum(x * base**i for i, x in enumerate(v)))
            layer = max(layers.values(), key=len)
            if len(layer) > len(best):
                best = tuple(sorted(layer))
            side += 1
        dim += 1
    require(best and len(set(best)) == len(best) and 2*max(best) < mod, ("数位范围", mod, best))
    require(all(a == b == c for a, b, c in product(best, repeat=3)
                if (a + b - 2*c) % mod == 0), ("等差数列", mod, best))
    return best


def isolated(edges):
    degrees = [Counter(e[i] for e in edges) for i in range(3)]
    return {e for e in edges if all(degrees[i][e[i]] == 1 for i in range(3))}


def finite(m):
    n, degree = 3*m, comb(2*m, m)
    mod = 6*degree + 1
    keep = sphere(mod)
    # 用位置集合确定行。每行都查三次出现次数与三块的大小。
    masks = [sum(1 << i for i in group) for group in combinations(range(n), m)]
    full = (1 << n)-1
    edges = [(s,t,full ^ (s|t)) for s in masks for t in masks if not s & t]
    require(len(set(edges)) == len(edges) == comb(n,m)*degree and
            all(Counter(e[i] for e in edges) == Counter(dict.fromkeys(masks, degree))
                for i in range(3)), ("分割表与三处度数", m))
    weights = tuple(pow(2, i, mod) for i in range(n))
    values = {s: sum(w for i, w in enumerate(weights) if s >> i & 1) % mod for s in masks}
    # 先查点权碰撞，不使用偏移。
    def keys(e):
        return [(i, e[i], values[e[0]], values[e[1]]) for i in range(3)]
    counts = Counter(k for e in edges for k in keys(e))
    good = [e for e in edges if all(counts[k] == 1 for k in keys(e))]
    require(2*len(good) >= len(edges), ("本组点权未达到平均界", m))
    # 每个未碰撞分割各给 |B| 组偏移。检查全部 M² 种偏移的总重。
    scores = Counter(((u-values[s]) % mod, (u-values[t]) % mod) for s,t,_ in good for u in keep)
    (a,b), peak = scores.most_common(1)[0]
    require(sum(scores.values()) == len(good)*len(keep) <= mod*mod*peak and a != b, ("偏移", m))
    # 另从三张本地表出发。第三方只知道总权及自己的掩码。
    half = pow(2, -1, mod)
    left = {s for s in masks if (values[s]+a) % mod in keep}
    mid = {t for t in masks if (values[t]+b) % mod in keep}
    right = {v for v in masks if ((sum(weights)-values[v]+a+b)*half) % mod in keep}
    raw = {(s,t,v) for s,t,v in edges if s in left and t in mid and v in right}
    chosen = isolated(raw)
    require(len(chosen) == peak and chosen == raw.intersection(good), ("孤立边", m))
    local = [{e[i] for e in chosen} for i in range(3)]
    joined = {e for e in edges if all(e[i] in local[i] for i in range(3))}
    require(all(len(row) == peak for row in local) and joined == chosen and
            2*mod*mod*peak >= len(edges)*len(keep), ("重配或未达界", m))
    print(f"{n} 列，{len(edges)} 分割，度 {degree}，模 {mod}，B={keep}，"
          f"无碰撞 {len(good)}，偏移 {(a,b)}，初筛 {len(raw)}，保留 {len(chosen)}，混配 0")


def exhaustive():
    """三列、模 13。直接穷举，按共用第一、第二、第三端分别检查每对分割。"""
    mod, keep = 13, {1, 2}
    edges = tuple(permutations(range(3)))
    pairs = {(e,f) for e in edges for f in edges if e != f and any(x == y for x,y in zip(e,f))}
    trials, hits, both, hist = 0, Counter(), Counter(), Counter()
    half = pow(2, -1, mod)
    def filter_three(w, a, b, marks):
        return {(i,j,k) for i,j,k in edges if (w[i]+a) % mod in marks and
                (w[j]+b) % mod in marks and ((sum(w)-w[k]+a+b)*half) % mod in marks}
    require(filter_three((0,1,2), 1, 0, keep) == {(0,1,2),(1,2,0)}, "与 Lean 的三列实例不符")
    example = filter_three((0,1,2), 0, 0, {0,1,2})
    require(example == {(0,2,1),(2,0,1)} and not isolated(example), "撤去等差限制")
    # 每端各保留三种位置，将使六个分割全部通过。另查全部局部表。
    menus = [set(x) for k in range(4) for x in combinations(range(3), k)]
    feasible = Counter()
    for rows in product(menus,repeat=3):
        chosen = {e for e in edges if all(e[i] in rows[i] for i in range(3))}
        if isolated(chosen) == chosen:
            feasible[len(chosen)] += 1
    require(max(feasible) == 2, ("三列最优数", feasible))
    for w in product(range(mod), repeat=3):
        for a,b in product(range(mod),repeat=2):
            raw = filter_three(w, a, b, keep)
            trials += 1
            if not raw:
                hist[0] += 1
                continue
            hits.update(raw)
            both.update((e,f) for e in raw for f in raw if (e,f) in pairs)
            chosen = isolated(raw)
            hist[len(chosen)] += 1
            if a == b:
                require(not chosen, ("相同偏移仍能保留", w, a))
    require(trials == mod**5 and sum(hist.values()) == trials and hist[2] > 0 and max(hist) == 2,
            ("穷举数量", hist))
    require(hits == Counter(dict.fromkeys(edges, len(keep)*mod**3)), ("单边计数", hits))
    require(len(pairs) == 18 and both == Counter(dict.fromkeys(pairs, len(keep)*mod**2)),
            ("相邻有序边对计数", both))
    print(f"模 13 穷举 {trials} 组，六边各通过 {hits[edges[0]]} 次，18 组邻边各同过 "
          f"{min(both.values())} 次，保留条数及频数 {sorted(hist.items())}")
    print(f"三列全部 {len(menus)**3} 套局部表，满足唯一性的保留条数及频数 {sorted(feasible.items())}")


if __name__ == "__main__":
    for width in range(1,5):
        finite(width)
    exhaustive()
