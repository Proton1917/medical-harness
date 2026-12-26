"""三套分类在同一患者上的联合支持。独立从原表及附加的有向对应求解，不读目标答案表。"""
import argparse
from itertools import combinations, product

import unified_classification as uc
from global_ledger import require

Q = (uc.J, uc.W, uc.H)
BITS = (False, True)
TRIPLES = set(product(BITS, repeat=3))


def indices(model, groups):
    return {tuple(word[i] for i in groups) for word in model}


def pair_join(model, groups):
    """保留每两个完整分量的投影，同时要求索引对应。"""
    pair = [a + b for a, b in combinations(groups, 2)]
    required = {ix: indices(model, ix) for ix in pair}
    return {word for word in product(BITS, repeat=12)
            if all(tuple(word[i] for i in ix) in rows for ix, rows in required.items())}


def common(model, groups):
    """同一个局部分量在两个可行词中相同时，逐家可读的公共值必须相同。"""
    sets = [{w} for w in model]
    for cols in groups:
        for v in indices(model, cols):
            rows = {w for w in model if tuple(w[i] for i in cols) == v}
            rest = [s for s in sets if not s.isdisjoint(rows)]
            sets = [s for s in sets if s.isdisjoint(rows)] + [set.union(*rest)]
    return len(sets)


SCHEMES = [tuple(range(k, 12, 3)) for k in range(3)]
VISITS = [tuple(range(k, k+3)) for k in range(0, 12, 3)]


def summary(name, model, expected):
    out = []
    for axis in (SCHEMES, VISITS):
        marginal = [len(indices(model, k)) for k in axis]
        pairs = pair_join(model, axis)
        out.append((marginal, len(pairs), common(model, axis)))
    menus = [c for k in range(13) for c in combinations(range(12), k)
             if len(indices(model, c)) == len(model)]
    least = [c for c in menus if len(c) == len(menus[0])]
    best = max(len(indices(model, c)) for c in product(*VISITS))
    require((out, least, best) == expected, (name, out, least, best))
    print(name, "支持数", len(model), "按家、按诊各自的单项像/两两重建/公共值数", out,
          "最小固定位置", least, "每诊只取一项的最大像", best)


def recover_old(block, at, links):
    """从实送八项试加中取结果。H 在每诊均须可由原正证取得，不能来自试加。"""
    p, run, _ = block
    rows = set()
    by_history = {k: set() for k in BITS}
    queries = [at(n, q) for n in range(4) for q in Q]
    complete = 0
    for given, model in zip(p["inputs"], run["model"]):
        raw = set(given)
        if not set(links) <= raw or not all(x in raw or -x in raw for x in queries if x not in queries[2::3]):
            continue
        complete += 1
        if not model:
            continue
        require(all(x not in raw and -x not in raw and x in model for x in queries[2::3]), "心例预填")
        first_w = at(0, 3759) in raw
        require(first_w != (at(0, 34973) in raw), "发汗时间未指定")
        word = tuple(x in model for x in queries)
        by_history[first_w].add(word)
        rows.add(word)
    require(complete == 512 and all(len(part) == 4 for part in by_history.values()), "旧轨迹数量")
    digits = set()
    for d, part in by_history.items():
        for w in part:
            a, b, c = w[0], w[3], w[6]
            free = b if d else c
            reconstructed = (a, False, True, free if d else True, d, True,
                             True if d else free, True, True, False, True, True)
            require(w == reconstructed, "按发汗记录定位自由位失败")
            digits.add((a, d, free))
    require(digits == TRIPLES, "八种取值未全实现")
    summary("原有两种时序合看", rows,
            ([([6, 2, 1], 8, 1), ([2, 3, 2, 1], 8, 1)], [(0, 3, 4, 6)], 6))
    require(common(rows, SCHEMES[:2]) == 1, "J、W 共同值")
    # 任一时点只保留两家的记录，按同一时间索引回看全部序列。
    require(len(indices(rows, SCHEMES[0] + SCHEMES[1])) == len(rows), "两家不足")
    # 从完整记录抹去日期，问每种观察安排允许哪些答案。日期必须独立来自原记录。
    require(len(set.intersection(*(indices(x, SCHEMES[0]) for x in by_history.values()))) == 2,
            "两种经过下共有的仲景随访词改变")
    return rows


def dated_note(ext, fixed, shared, detail):
    """一个同人、同病程、同发作的观察单。日期可落在三次复诊中的一次。
    取号对应第一诊和三次复诊。对照组以第零槽存另一个人的记录，撤去第一条跨诊边。"""
    p, at, links = uc.replicate(ext, shared)
    note = (38037, uc.BOTH, uc.PRESS)
    visits = [
        uc.GRAIN | uc.HEART | {uc.WARM, -uc.MID, uc.UP},
        (uc.TRIAD - {note[0]}) | uc.WU | uc.HEART,
        uc.GRAIN | (uc.WU - {note[1]}) | uc.HEART,
        uc.GRAIN | uc.WU | (uc.HEART - {note[2]})]
    base = {at(n, x) for n, row in enumerate(visits) for x in row | {uc.TOPIC}}
    queries = tuple(at(n, q) for n in range(4) for q in Q)
    require(not any(x in base or -x in base for x in queries), "预填分类")
    target = (at(1, uc.J), at(2, uc.W), at(3, uc.H))
    fixed_signs = [-x if i == 1 else x for i, x in enumerate(queries) if x not in target]
    tests = uc.Tests()
    probes = {}
    dates = [(n, n, n) for n in (1, 2, 3)]
    displaced = (0, 0, 0)
    split = (2, 3, 1)
    for placement in [*dates, displaced, split]:
        facts = base | set(links[1:] if placement == displaced else links)
        facts |= {at(n, sign) for n, sign in zip(placement, note)}
        tests.ask(placement, facts, (*fixed_signs, *target))
        probes[placement] = {bits: tests.add(facts | set(fixed_signs) | {x if b else -x for x, b in zip(target, bits)})
                             for bits in product(BITS, repeat=3)}
    block = uc.run(p, fixed, shared, list(tests.index), "同一张复诊单")
    answers = tests.read(block, detail)
    columns = {}
    for slot, case in probes.items():
        require(answers[slot][:9] == "是" * 9, ("未恢复整段随访", slot, answers[slot]))
        rows = set()
        for bits, index in case.items():
            model = set(block[1]["model"][index])
            if model:
                require(set(fixed_signs) <= model, "固定标签脱落")
                rows.add(tuple(x in model for x in queries))
        observed = indices(rows, (3, 7, 11))
        required = {b for b in TRIPLES if slot not in dates or b[dates.index(slot)]}
        require(observed == required, (slot, observed))
        columns[slot] = rows
        print("取证位置", slot, "完整随访词数", len(rows), "三处试加",
              sorted("".join(str(int(x)) for x in row) for row in observed))
    together = set.union(*(columns[k] for k in dates))
    require(len(together) == 7 and columns[displaced] == columns[split] and
            pair_join(together, SCHEMES) == pair_join(together, VISITS) == columns[split],
            "两两投影未核实")
    summary("单据日期未定", together,
            ([([2, 2, 2], 8, 1), ([1, 2, 2, 2], 8, 1)], [(3, 7, 11)], 7))
    return block


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--replay", action="store_true")
    args.add_argument("--detail", action="store_true")
    options = args.parse_args()
    g = uc.joined(uc.load(uc.DATA)["global"])
    fixed, shared = uc.mapping(g, options.detail)
    ext = uc.extended(g["program"])
    old = uc.trajectories(ext, fixed, shared, options.detail)
    stride = len(ext["atoms"])
    def at(n, x):
        require(abs(x) not in shared, "不能移动公共量")
        return x + n*stride
    recover_old(old, at, range(4*stride, 4*stride+3))
    # 分两次重放防止同时持有两份四诊约束。
    if options.replay:
        uc.replay([old])
    del old
    new = dated_note(ext, fixed, shared, options.detail)
    if options.replay:
        uc.replay([new])


if __name__ == "__main__":
    main()
