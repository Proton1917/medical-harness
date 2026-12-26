"""逐型核验第49、50、51、52、83条的局部解释。只用标准库，不改全局表。
命令行的正负号按 H1 至 H8 排列，点号为不预设。关系次序沿用 BC、AB、AC。
"""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import product


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def index(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length() - 1
        bits ^= low


def count(bits):
    return bin(bits).count("1")


def mask(indices):
    return sum(1 << j for j in indices)


# 每个整数的第 j 位表示第 j 个完整型。列次序同 Unified.Pulse.Cell。
COLUMNS = "ABCFNTDEIPX"
SIZE = 1 << len(COLUMNS)
ALL = (1 << SIZE) - 1
A, B, C, F, N, T, D, E, I, P, X = [
    mask(z for z in range(SIZE) if z >> j & 1) for j in range(len(COLUMNS))]
CORE = ALL & ~((D | E) & ~I | X & P | D & ~F | A & ~F)
H = (ALL & ~(B & ~A), ALL & ~(C & ~A), ALL & ~(B & C),
     ALL ^ B ^ (F & N), ALL ^ C ^ (F & T), ALL ^ D ^ F, ALL ^ D ^ F, ALL ^ I ^ P)
# H7 与 H6 互否，只有 D 非空且 D 包含于 F 的背景可用。
TRUTHS = tuple(h for h in range(256) if (h ^ (h >> 1)) & 32)
POST = {"none": ALL, "B": B, "FN": F & N, "BFN": B & F & N, "F": F, "N": N}
CASES = tuple(product(("A", "K", "F"), ("FN", "B"), range(4),
                      (False, True), POST, (False, True)))
# 仅逐项比对旧答案的两个计数，不把局部核验替代旧五书全表。
PRIOR = {
    "open": (("A", "FN", 0, True, "none", False), 136, 1612),
    "projection": (("A", "FN", 3, True, "none", False), 128, 1464),
    "retained": (("A", "FN", 0, True, "B", False), 106, 1300),
    "reexamined": (("A", "FN", 0, True, "BFN", False), 96, 1142),
    "same_label": (("A", "B", 0, True, "B", False), 96, 1142),
    "qualified": (("K", "FN", 3, True, "BFN", False), 160, 2000),
    "without_alignment": (("A", "FN", 0, False, "none", False), 192, 2284),
    "dry_float": (("A", "FN", 0, True, "none", True), 96, 1142),
    "rapid_only": (("A", "FN", 0, True, "FN", False), 96, 1142),
}


def background(case):
    d, e, forward, aligned, post, dry = case
    # K 在同一点控制两条，未知时只许“一同启用”或“一同关闭”的结果。
    local = CORE & ~(D ^ (F if d == "F" else A)) & ~(E ^ (B if e == "B" else F & N))
    if d == "K":
        local |= CORE & ~(D | E)
    if forward & 1:
        local &= ~(B & ~(F & N))
    if forward & 2:
        local &= ~(C & ~(F & T))
    needs = {"A": A, "B_FN": B & F & N, "C_FT": C & F & T, "51": D, "52": E,
             "49": X & POST[post], "50": X & C if aligned else X, "83": X & A if dry else X}
    return local, needs


# 项为 + 时只留满足条件的型，为 - 时需要一个违反条件的型。
def signed(local, needs, signs):
    req = dict(needs)
    for j, choice in enumerate(signs):
        if choice == ".":
            continue
        if (choice == "+") != (j == 6):
            local &= H[j]
        else:
            req["counter_H" + str(j + 1)] = ALL ^ H[j]
    return local, req


# 三对关系的编码同 global_region_relations，三列依次为交、左差、右差。
ZONES = (1, 5, 3, 7, 6)
SHAPES = tuple(product(range(5), repeat=3))


def relation(shape):
    local, req = ALL, {}
    for (name, l, r), kind in zip((("BC", B, C), ("AB", A, B), ("AC", A, C)), shape):
        for j, zone in enumerate((l & r, l & ~r, r & ~l)):
            if ZONES[kind] >> j & 1:
                req[name + str(j)] = zone
            else:
                local &= ~zone
    return local, req


def legal_shapes():
    # H1、H2、H3 在指定三对关系后已有确切真值。先排掉内部矛盾的三元组。
    by_low = [[] for _ in range(8)]
    for r, shape in enumerate(SHAPES):
        local, req = relation(shape)
        if all(local & w for w in req.values()):
            implied = mask(i for i in range(3) if local & ~H[i] == 0)
            by_low[implied].append((r, local, tuple(req.values())))
    return by_low


GROUPS = legal_shapes()
FULL = {h: "".join("+" if h >> i & 1 else "-" for i in range(8)) for h in TRUTHS}
TESTS = {s: mask(h for h, word in FULL.items() if all(a in (b, ".") for a, b in zip(s, word)))
         for s in map("".join, product(".+-", repeat=8))}
POS = tuple(s for s in TESTS if "-" not in s)


def exact_table(case, injection=None):
    """给出每项完整真假向量的全部可行三对关系，另用直接无关系试验核对非空。"""
    local, req = background(case) if injection is None else injection
    out = []
    for h in TRUTHS:
        base, needs = signed(local, req, FULL[h])
        if not all(base & w for w in needs.values()):
            continue
        hits = 0
        for r, within, zones in GROUPS[h & 7]:
            pool = base & within
            if all(pool & w for w in needs.values()) and all(pool & w for w in zones):
                hits |= 1 << r
        check(hits, ("缺少外延关系", case, h))
        out.append((h, hits))
    return tuple(out)


@lru_cache(None)
def summarize(rows):
    # 未指定项任取两侧。按完整真假向量合并，用位集并集去掉同一个关系的重复见证。
    live = mask(h for h, _ in rows)
    table = dict(rows)
    compatible = {s: live & hs for s, hs in TESTS.items()}

    @lru_cache(None)
    def alternatives(hs):
        if not hs:
            return 0
        low = hs & -hs
        return table[low.bit_length() - 1] | alternatives(hs ^ low)

    def stats(ss):
        return (sum(bool(compatible[s]) for s in ss),
                sum(count(alternatives(compatible[s])) for s in ss))

    cores = [s for s, hs in compatible.items() if not hs and
             all(compatible[s[:i] + "." + s[i+1:]] for i, v in enumerate(s) if v != ".")]
    return (*stats(POS), *stats(TESTS), len(rows), tuple(cores))


def choose(pool, needs):
    """每个非空要求取一型。不同要求允许共用一个型，不强迫共用同一个患者。"""
    return {name: (bits & pool & -(bits & pool)).bit_length() - 1 for name, bits in needs.items()}


def validate(case, signs, shape, selected):
    """独立用逐项布尔代入检查正例，不复用按位解算器的列或掩码。"""
    d, e, forward, aligned, post, dry = case
    points = {}
    for z in set(selected.values()):
        a,b,c,f,n,t,u,v,i,p,x = (bool(z & 1 << j) for j in range(11))
        antecedent = b if e == "B" else f and n
        check((not a or f) and (not (u or v) or i) and not (x and p), z)
        check((u == (f if d == "F" else a) and v == antecedent) or
              (d == "K" and not (u or v)), z)
        check((not (forward & 1 and b) or (f and n)) and (not (forward & 2 and c) or (f and t)), z)
        points[z] = {letter for j, letter in enumerate(COLUMNS) if z & 1 << j}
    for name, word in (("A", "A"), ("B_FN", "BFN"), ("C_FT", "CFT"), ("51", "D"), ("52", "E"),
                       ("49", "X" + (post if post != "none" else "")),
                       ("50", "XC" if aligned else "X"), ("83", "XA" if dry else "X")):
        check(set(word) <= points[selected[name]], (name, word))
    a,b,c,f,n,t,u,_,i,p,_ = ({z for z in points if j in points[z]} for j in COLUMNS)
    values = (b <= a, c <= a, not b & c, b == f & n, c == f & t, u == f, bool(u) and u < f, i == p)
    check(all(s == "." or (s == "+") == value for s, value in zip(signs, values)), (case, signs))
    if shape is not None:
        for (l, r), kind in zip(((b, c), (a, b), (a, c)), shape):
            actual = 0 if l == r else 1 if l < r else 2 if r < l else 3 if l & r else 4
            check(actual == kind, (shape, selected, actual))
    return "".join("+" if y else "-" for y in values)


def run(case, signs, shape=None, show=False):
    base, needs = signed(*background(case), signs)
    if shape is not None:
        limit, req = relation(shape)
        base &= limit
        needs.update(req)
    missing = [name for name, zone in needs.items() if not base & zone]
    if missing:
        if show:
            print(signs, "无法满足", missing)
        return False
    selected = choose(base, needs)
    values = validate(case, signs, shape, selected)
    if show:
        print(signs, "可行", "实际真值", values, "各项所取的型", selected)
        for z in sorted(set(selected.values())):
            print(z, "".join(letter if z & 1 << j else "." for j, letter in enumerate(COLUMNS)))
    return True


def discriminators():
    # 第201条只允许补给同次 F、N、T 的肯定观察，背景为 H3、H4 以及 C 正向分解。
    base, req = signed(*background(("A", "FN", 2, True, "none", False)), "..++....")
    check(all(base & w for w in req.values()), "对举背景无模型")
    difference = F & (T ^ C)
    for j in range(8):
        pool = base
        for k, feature in enumerate((F, N, T)):
            if j >> k & 1:
                pool &= feature
        check(pool and (not pool & ~difference) == (j == 7), ("最小观察", j))
    # 两种解读同值并不要求整个 F 与 C 平行变化。只问本句的阳明点。
    check(not base & difference & ~T, "正向分解时方向出错")
    print("第201条的同位阳明点逐撤：8 组，强制两种读法分歧的只有 FNT")


def report():
    discriminators()
    for name, (case, positive, triples) in PRIOR.items():
        stats = summarize(exact_table(case))
        check(stats[:2] == (positive, triples), ("旧计数不符", name, stats))
        print(name, *stats[:5], len(stats[-1]))
    totals = Counter()
    for case in CASES:
        rows = exact_table(case)
        live = mask(h for h, _ in rows)
        # 每一部分指定的符号，另从其自身正项过滤、反项求见证，核对完整真值合并。
        local, req = background(case)
        for signs, completions in TESTS.items():
            base, request = signed(local, req, signs)
            check(all(base & w for w in request.values()) == bool(live & completions), (case, signs))
        # 每个可行完整真值与外延形状重新抽取并逐列检查一组实际见证。
        for h, hits in rows:
            for r in index(hits):
                check(run(case, FULL[h], SHAPES[r]), (case, h, r))
                totals["完整真值与关系见证"] += 1
        positive, _, partial, combined, full, cores = summarize(rows)
        totals.update({"背景": 1, "正或空可行": positive, "有符号可行": partial,
                       "有符号联立三对关系可行": combined, "完整真值可行": full,
                       "各背景极小矛盾之和": len(cores)})
        for core in cores:
            for j, v in enumerate(core):
                if v != ".":
                    check(run(case, core[:j] + "." + core[j+1:]), ("撤项失败", case, core, j))
                    totals["逐撤"] += 1
    print(dict(totals), "不同的完整真值与外延关系答案表", summarize.cache_info().currsize)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", choices=list(PRIOR) + [str(i) for i in range(len(CASES))])
    parser.add_argument("--signs", default="........")
    parser.add_argument("--shape")
    args = parser.parse_args()
    if args.case is None:
        if args.signs != "........" or args.shape:
            parser.error("指定开关或外延关系时须给 --case")
        report()
        return
    case = PRIOR[args.case][0] if args.case in PRIOR else CASES[int(args.case)]
    check(args.signs in TESTS, "开关须为八位 +、- 或 .")
    shape = None if args.shape is None else tuple(map(int, args.shape))
    check(shape is None or shape in SHAPES, "外延关系须为 0 至 4 的三位编码")
    rows = exact_table(case)
    possible = mask(h for h, hits in rows if shape is None or hits >> SHAPES.index(shape) & 1)
    print("背景", CASES.index(case), case, "关系", shape)
    direct = run(case, args.signs, shape, True)
    hs = possible & TESTS[args.signs]
    check(bool(hs) == direct, "直接法与真值表不符")
    if hs:
        print("可行真值向量数", count(hs), "必然为正、反或未定",
              "".join("+" if all(h >> j & 1 for h in index(hs)) else
                      "-" if all(not h >> j & 1 for h in index(hs)) else "." for j in range(8)))
    else:
        for core, choices in TESTS.items():
            if possible & choices or any(a not in (".", b) for a, b in zip(core, args.signs)):
                continue
            drops = [core[:j] + "." + core[j+1:] for j, v in enumerate(core) if v != "."]
            if all(TESTS[s] & possible for s in drops):
                print("极小矛盾", core)
                check(not run(case, core, shape, True), core)
                for drop in drops:
                    check(run(case, drop, shape, True), drop)


if __name__ == "__main__":
    main()
