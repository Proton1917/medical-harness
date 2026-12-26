"""从医案短引表重建切割，直接用主列读出其余列和更新矩阵。全程精确有理数。"""

from collections import Counter
from fractions import Fraction
from itertools import product

from unified_cases import DISPUTED, check_lean, load_cases
from unified_progression import linear_machine, require, segments


def cuts(data, separate):
    """病史作行键，保留门类和后缀。只从已见前缀向下延伸。"""
    table = {}

    def expand(history, row):
        table[history] = row
        heads = dict.fromkeys(u[0] for _, u in reversed(row) if u)
        for a in reversed(heads):
            expand(history + (a,), tuple((i, u[1:]) for i, u in row if u and u[0] == a))

    expand((), tuple((k[0] if separate else "", w) for k, w, _ in data))
    return table


def choose(table):
    """逐次取只差一列的行，再取每种余行独占的列。顺序与 Lean select 一致。"""
    rows = list(table.values())
    pivots = {}
    for r in rows + rows:
        extra = set(r).difference(pivots)
        if len(extra) == 1:
            pivots[extra.pop()] = r
    singles = len(pivots)
    mixed = [r for r in rows if set(r).difference(pivots)]
    for r in mixed:
        c = next((c for c in r if all(c not in s or r == s for s in rows)), None)
        require(c is not None and c not in pivots, "剩余行没有可用独占列，当前证书不能决定")
        pivots[c] = r
    cols = list(pivots)
    for j, c in enumerate(cols):
        r = pivots[c]
        require(r in rows and c in r and set(r).isdisjoint(cols[j+1:]), "三角性失败")
    private = {}
    for r in rows:
        if set(r).difference(pivots):
            private[r] = next(c for c in r if c in pivots and all(c not in s or s == r for s in rows))
    return cols, private, singles


def machine(table, cols, private, weighted):
    """每个未选后缀按行用各自独占列恢复。每诊更新只读上一向量，起点为全库次数。"""
    freq = {r: Counter(r) for r in table.values()}
    keys = sorted({i for i, _ in table[()]})
    symbols = tuple(map("".join, product(".+-", repeat=2)))

    def value(r, c):
        return freq[r][c] if weighted else int(c in freq[r])

    def law(c):
        if c in cols:
            return {c: Fraction(1)}
        return {private[r]: Fraction(value(r, c), value(r, private[r])) for r in freq if c in freq[r]}

    def read(x, coefficients):
        return sum(x[c] * k for c, k in coefficients.items())

    def vector(r):
        return {c: value(r, c) for c in cols} if r else dict.fromkeys(cols, 0)

    columns = sorted({c for r in freq for c in r})
    decode = {c: law(c) for c in columns}
    output = {i: law((i, ())) for i in keys}
    steps = {a: {(i, u): law((i, (a,) + u)) for i, u in cols} for a in symbols}
    for matrix in (decode, output, *steps.values()):
        require(all(k >= 0 for row in matrix.values() for k in row.values()), "有负读数或负更新")
    start = vector(table[()])
    states = set()
    restored = {}
    for h, r in table.items():
        x = start if not h else restored[h]
        require(x == vector(r), "从空病史到达的向量有误")
        require(all(read(x, row) == value(r, c) for c, row in decode.items()), "整行读回失败")
        require(all(read(x, row) == value(r, (i, ())) for i, row in output.items()), "末端读回失败")
        for a, mat in steps.items():
            y = {c: read(x, row) for c, row in mat.items()}
            h_next = h + (a,)
            require(y == vector(table.get(h_next)), "一步更新错误")
            if h_next in table:
                restored[h_next] = y
        totals = Counter(i for i, _ in r)
        states.add(tuple((i, u, Fraction(n, totals[i]) if weighted else 1)
                         for (i, u), n in sorted(freq[r].items())))
    return len(columns), len(states)


def verify():
    cases = load_cases()
    check_lean(cases)
    for title, books, split, separate in (
        ("原两门", "ZW", DISPUTED, False),
        ("去疑合查", "ZWFC", DISPUTED, False),
        ("去疑分门", "ZWFC", DISPUTED, True),
        ("四门原序", "ZWFC", set(), False),
    ):
        data = list(segments(cases, books, split))
        t = cuts(data, separate)
        cols, private, k = choose(t)
        if separate:
            # 分门例中，C 的一个查询在全支集上均由 Z、W 两列恢复。
            other = cuts(list(segments(cases, books, set())), True)
            query = ("C", ("+.",))
            z = ("Z", ("++",) + ("..",) * 6)
            w = ("W", ("+.",) + ("..",) * 4)
            require(query not in cols and z in cols and w in cols, "实际选列已变动")
            require(all(r.count(query) == 2*r.count(z) + r.count(w) for r in t.values()),
                    "分门恢复失败")
            require(other[()].count(query) == 0 != 2*other[()].count(z) + other[()].count(w),
                    "原序反例失效")
        states = []
        for weighted in (False, True):
            width, n = machine(t, cols, private, weighted)
            states.append(n)
            require(len(cols) == linear_machine(data, separate, weighted), "与独立消元的维数不一致")
        print(f"{title}　{len(data)} 段，{len(t)} 行，{width} 列，"
              f"{k} + {len(private)} = {len(cols)} 维，支持、频率状态 {states[0]}、{states[1]}，"
              f"每种计数核 {len(t)*9} 次一步更新")


if __name__ == "__main__":
    verify()
