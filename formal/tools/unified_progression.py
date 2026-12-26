"""病史按初诊至当前两项记录构造。案号只作分组，后续只作查询和评价。"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import gcd
from unified_cases import DISPUTED, check_lean, load_cases


def require(condition, note):
    if not condition:
        raise ValueError(note)


def segments(cases, books, cuts):
    for case, (_, visits) in cases.items():
        if case[0] not in books:
            continue
        first = 0
        for i, visit in enumerate(visits):
            if visit.ref in cuts or i + 1 == len(visits):
                part = visits[first:i + 1]
                yield case, tuple(x.signs for x in part), tuple(x.ref for x in part)
                first = i + 1


def residual(data):
    """每条完整后缀包括空后缀，仅表示登记在此中止。"""
    result = defaultdict(Counter)
    for _, seq, _ in data:
        for i in range(len(seq) + 1):
            result[seq[:i]][seq[i:]] += 1
    return result


def key(row, weighted=True):
    scale = gcd(*row.values())
    return tuple(sorted((u, n // scale if weighted else 1) for u, n in row.items()))


def truncate(row, k):
    """保留前 k 步，达到 k 步恰终止和仍有后续在这一步不区分。"""
    short = Counter()
    for u, n in row.items():
        short[u[:k]] += n
    return short


def signature(rows, weighted=True, depth=None):
    return {h: key(r if depth is None else truncate(r, depth), weighted) for h, r in rows.items()}


def coarsens(labels, encoding):
    seen = {}
    for h, label in labels.items():
        x = encoding(h)
        if seen.setdefault(x, label) != label:
            return False
    return True


def cut_rank(rows, weighted=True):
    """对所有非零历史行消元。保留每次主元，不取浮点近似。"""
    pivots = {}
    for h, row in rows.items():
        v = {u: Fraction(n if weighted else 1) for u, n in row.items()}
        while v:
            pivot = min(v)
            if pivot not in pivots:
                pivots[pivot] = {u: x / v[pivot] for u, x in v.items()}
                break
            factor = v[pivot]
            for u, a in pivots[pivot].items():
                v[u] = v.get(u, 0) - factor * a
                if not v[u]:
                    del v[u]
    return len(pivots)


def automaton(rows, weighted=True):
    """构造全续诊等价类，重放从起点到过去及所有合法未来。"""
    labels = signature(rows, weighted)
    edges, end = {}, {}
    for h, row in rows.items():
        state = labels[h]
        total = sum(row.values())
        counts = Counter()
        for u, n in row.items():
            if u:
                counts[u[0]] += n
        step = {a: (labels[h + (a,)], Fraction(n, total) if weighted else 1)
                for a, n in counts.items()}
        stop = Fraction(row[()], total) if weighted else int(() in row)
        require(edges.setdefault(state, step) == step and end.setdefault(state, stop) == stop,
                "代表改变了可见后继")
    root = labels[()]
    for h in rows:
        state = root
        for a in h:
            state = edges[state][a][0]
        require(state == labels[h], "当次以前的信息不足以到达指定状态")
    memo = {}

    def read(q):
        if q not in memo:
            answer = {(): end[q]} if end[q] else {}
            for a, (target, factor) in edges[q].items():
                for u, p in read(target).items():
                    answer[(a,) + u] = p * factor
            memo[q] = answer
        return memo[q]

    for h, row in rows.items():
        require(read(labels[h]) == {u: Fraction(n, sum(row.values())) if weighted else 1
                                    for u, n in row.items()}, "有续诊记录未复原")
    return len(edges)


def distinguish(rows, weighted):
    maxlen = max(map(len, rows))
    past = signature(rows, weighted)
    depth = [len(set(signature(rows, weighted, i).values())) for i in range(maxlen + 1)]
    k = next(i for i, n in enumerate(depth) if n == depth[-1])
    width = next(i for i in range(1, maxlen + 1) if coarsens(past, lambda h: h[-i:]))
    short = signature(rows, weighted, k - 1)
    l, r = next((x, y) for x, y in combinations(rows, 2)
                if short[x] == short[y] and past[x] != past[y])
    return k, width, depth[:k+1], (l, r)


def survey(data):
    rows = residual(data)
    nonempty = {h: v for h, v in rows.items() if h}
    prefixes = {}
    for h, row in rows.items():
        prefix = Counter()
        for u, count in row.items():
            for i in range(len(u)+1):
                prefix[u[:i]] += count
        prefixes[h] = prefix
    print("段数、诊数、包含起点的历史数", len(data), sum(len(s) for _, s, _ in data), len(rows))
    for weighted in (False, True):
        labels = signature(rows, weighted)
        print("频率" if weighted else "支持", "秩、状态、非空病史状态",
              cut_rank(rows, weighted), automaton(rows, weighted), len(set(signature(nonempty, weighted).values())))
        print("所需未来步数、回看诊数、逐深度状态数、一对病史", distinguish(rows, weighted))
        prefix_labels = signature(prefixes, weighted)
        print("不追问恰在哪次中止", len(set(prefix_labels.values())))
        if weighted:
            require(coarsens(labels, prefix_labels.__getitem__) and
                    coarsens(prefix_labels, labels.__getitem__), "前缀频率不能双向恢复")
    for x, y in combinations(rows, 2):
        if key(rows[x], False) == key(rows[y], False) and key(rows[x]) != key(rows[y]):
            print("同支持异频率", x, y, rows[x], rows[y])
            break


def minimal(sets):
    kept = []
    for a in sorted(set(sets), key=lambda x: (len(x), sorted(x))):
        if not any(b <= a for b in kept):
            kept.append(a)
    return kept


def fieldsets(rows, weighted=True):
    """枚举全部回看字段的包含极小充分组，每个不同回答对至少取一个可见差异。"""
    labels = signature(rows, weighted)
    fields = [(lag, axis) for lag in range(max(map(len, labels))) for axis in range(2)]
    symbols = {h: tuple(h[-1-i][axis] if i < len(h) else '#' for i, axis in fields) for h in rows}
    diffs = minimal(frozenset(i for i in range(len(fields)) if symbols[x][i] != symbols[y][i])
                    for x, y in combinations(rows, 2) if labels[x] != labels[y])
    candidates = [frozenset()]
    for edge in diffs:
        updated = []
        for a in candidates:
            if a & edge:
                updated.append(a)
            else:
                updated.extend(a | {p} for p in edge)
        candidates = minimal(updated)
    for a in candidates:
        check = lambda kept: coarsens(labels, lambda h: tuple(symbols[h][i] for i in kept))
        require(check(a) and all(not check(a - {i}) for i in a), "回看字段撤项失败")
    first = min(candidates, key=lambda a: (len(a), sorted(a)))
    print("最小差异集数、极小字段组数、按字段数分布", len(diffs), len(candidates),
          sorted(Counter(map(len, candidates)).items()))
    print("最少字段示例", [(fields[i][0], "热汗"[fields[i][1]]) for i in sorted(first)])
    return candidates


def joint_contexts(data):
    """出处只限定检索的子语料，所有问题共用同一病史。"""
    pool = residual(data)
    groups = {b: residual([s for s in data if s[0][0] == b]) for b in "ZWFC"}
    for weighted in (False, True):
        sub = {b: {h: key(rows[h], weighted) if h in rows else None for h in pool}
               for b, rows in groups.items()}
        answers = {h: tuple(s[h] for s in sub.values()) for h in pool}
        stacked = {h: {(b, u): n for b, rows in groups.items() if h in rows
                       for u, n in rows[h].items()} for h in pool}
        raw = signature(pool, weighted)
        both = {h: (raw[h], answers[h]) for h in pool}
        require(len(set(answers.values())) == len(set(both.values())) == 67,
                "共同历史状态数改变")
        print("分门问题", "频率" if weighted else "支持",
              [len(set(s.values())) for s in sub.values()], "合用", len(set(answers.values())),
              "带总表", len(set(both.values())), "分门原计数矩阵秩", cut_rank(stacked, weighted))
        for x, y in combinations(pool, 2):
            if raw[x] == raw[y] and answers[x] != answers[y]:
                print("合并后遗漏", x, y,
                      [b for b, a in sub.items() if a[x] != a[y]])
                break


def check_transfer(train, test, width=None):
    """训练与留出案组须不交。当前报告只取历史前缀，测试段的后续仅用于评分。"""
    require({x[0] for x in train}.isdisjoint(x[0] for x in test), "同一案进入训练和测试")
    observed = defaultdict(set)
    index = lambda h: h[-width:] if width else h
    for _, seq, _ in train:
        for i in range(1, len(seq)+1):
            observed[index(seq[:i])].add(seq[i:])
    counts, fail = Counter(), []
    for _, seq, ref in test:
        for i in range(1, len(seq)+1):
            past = index(seq[:i])
            forecasts = observed.get(past)
            truth = seq[i:]
            status = "未见" if not forecasts else ("命中" if truth in forecasts else "未涵盖")
            counts["后段", status] += 1
            if i == len(seq):
                continue
            nexts = {t[0] for t in forecasts if t} if forecasts else set()
            status = "未见" if not forecasts else (
                "无续诊" if not nexts else ("命中" if truth[0] in nexts else "未涵盖"))
            counts["下一诊", status] += 1
            if status == "未涵盖":
                fail.append((ref[i-1], past, sorted(nexts), truth[0]))
    return counts, fail


def heldout(train, test):
    for width in (1, 2, None):
        result = Counter()
        for case in sorted({x[0] for x in train}):
            result += check_transfer([x for x in train if x[0] != case],
                                     [x for x in train if x[0] == case], width)[0]
        print("逐案留出", width, sorted(result.items()))
        for b in ("F", "C"):
            counts, failed = check_transfer(train, [x for x in test if x[0][0] == b], width)
            print("另书", b, width, sorted(counts.items()), "首个反例", failed[:1])


def calibration(train, groups):
    """每个案组只贡献一个分数。同案分段不拆成不同患者。"""
    tables = {}
    for width in (None, 2, 1):
        table = defaultdict(set)
        for _, seq, _ in train:
            for i in range(1, len(seq)):
                past = seq[:i]
                table[past[-width:] if width else past].add(seq[i])
        tables[width] = table

    def prediction(past, level):
        if level == 3:
            return set(map("".join, product(".+-", repeat=2)))
        width = (None, 2, 1)[level]
        return tables[width].get(past[-width:] if width else past, set())

    def score(data):
        case_max = {}
        for case, seq, _ in data:
            case_max.setdefault(case, 0)
            for i in range(1, len(seq)):
                layers = [prediction(seq[:i], level) for level in range(4)]
                require(all(a <= b for a, b in zip(layers, layers[1:])), "预测集不嵌套")
                hit = next(j for j, layer in enumerate(layers) if seq[i] in layer)
                case_max[case] = max(case_max[case], hit)
        return case_max

    fit, test = ([s for s in groups if s[0][0] == b] for b in ("F", "C"))
    scores = score(fit)
    cutoff = max(scores.values())
    result = score(test)
    print("校准和外门分数", scores, result)
    print("以校准最大值为界", cutoff, "未涵盖",
          [k for k, v in result.items() if v > cutoff])
    for level in range(4):
        sizes = [prediction(seq[:i], level) for _, seq, _ in test for i in range(1, len(seq))]
        print("层次、下一诊评价数、总宽度、空集数", level, len(sizes),
              sum(map(len, sizes)), sum(not t for t in sizes))
    return scores, result



def linear_machine(data, separate=False, weighted=True):
    """有理线性表示。行的每个坐标由检索门类和后缀同时标记，不将出处作为输入。"""
    tables = ([(b, residual([x for x in data if x[0][0] == b])) for b in "ZWFC"]
              if separate else [("", residual(data))])
    rows = {h: {(b, u): Fraction(n if weighted else 1) for b, t in tables if h in t
                for u, n in t[h].items()} for h in residual(data)}
    basis = {}

    def add(y, k, x):
        for j, n in x.items():
            y[j] = y.get(j, 0) + k * n
            if not y[j]:
                del y[j]

    def reduce_row(vector):
        weights, remainder = {}, vector.copy()
        for pivot, r in basis.items():
            if pivot in remainder:
                weights[pivot] = remainder[pivot]
                add(remainder, -weights[pivot], r)
        return weights, remainder

    for r in rows.values():
        _, v = reduce_row(r)
        if v:
            pivot = min(v)
            basis[pivot] = {j: n / v[pivot] for j, n in v.items()}

    def express(v):
        weights, rest = reduce_row(v)
        require(not rest, "移位后超出原行空间")
        return weights

    def shift(v, a):
        return {(b, u[1:]): n for (b, u), n in v.items() if u and u[0] == a}

    def combine(weights, columns):
        out = {}
        for i, t in weights.items():
            add(out, t, columns[i])
        return out

    alphabet = list(map("".join, product(".+-", repeat=2)))
    step = {a: {p: express(shift(r, a)) for p, r in basis.items()} for a in alphabet}
    compressed = {h: express(v) for h, v in rows.items()}
    for h, weights in compressed.items():
        require(combine(weights, basis) == rows[h], "行复原错误")
        for a in alphabet:
            require(combine(weights, step[a]) == compressed.get(h + (a,), {}),
                    "移位矩阵不适用于所有前缀")
    require(cut_rank(rows) == len(basis), "两种消元次序结果不同")
    return len(basis)



def alternate(data, weighted=True):
    """直接从当前一诊统计及子树编号向上合并，独立核对后缀表的答案等价。"""
    prefixes = Counter()
    stops = Counter()
    for _, seq, _ in data:
        for i in range(len(seq)+1):
            prefixes[seq[:i]] += 1
        stops[seq] += 1
    numbering, state = {}, {}
    alphabet = sorted(set(a for seq in prefixes for a in seq))
    for h, size in sorted(prefixes.items(), key=lambda kv: -len(kv[0])):
        def probability(n):
            return Fraction(n, size) if weighted else int(n > 0)
        children = tuple((a, probability(prefixes[h + (a,)]), state[h + (a,)])
                         for a in alphabet if h + (a,) in state)
        token = (probability(stops[h]), children)
        state[h] = numbering.setdefault(token, len(numbering))
    expected = signature(residual(data), weighted)
    require(coarsens(expected, state.__getitem__) and coarsens(state, expected.__getitem__),
            "两种状态合并方法不符")
    return len(numbering)


def verify_sample():
    cases = load_cases()
    check_lean(cases)
    require(len(cases) == 72, "案数改变，请复检")
    split = list(segments(cases, "ZWFC", DISPUTED))
    train = list(segments(cases, "ZW", DISPUTED))
    held = list(segments(cases, "FC", DISPUTED))
    full = list(segments(cases, "ZWFC", set()))
    for title, data, expected in (
            ("原两门", train, (46, 47, 47, 11, 18)),
            ("去疑", split, (48, 54, 55, 15, 1)),
            ("全原序", full, (53, 58, 58, 16, 3))):
        print(title)
        survey(data)
        subset = fieldsets(residual(data))
        fields = min(map(len, subset))
        serial = (linear_machine(data), alternate(data, False), alternate(data),
                  fields, sum(len(x) == fields for x in subset))
        require(serial == expected and linear_machine(data, False, False) == serial[0], serial)
    joint_contexts(split)
    require(linear_machine(split, True) == linear_machine(split, True, False) == 63,
            "分门共用历史的秩改变")
    heldout(train, held)
    print("伤寒门按原序")
    raw = list(segments(cases, "FC", set()))
    for width in (None, 2, 1):
        summary = check_transfer(train, [x for x in raw if x[0][0] == "C"], width)[0]
        print(width, sorted(summary.items()))
    scores, test = calibration(train, held)
    require(max(scores.values()) == 2 and [k for k in test if test[k] > 2] == ["C03"],
            "校准或检验有变")


if __name__ == "__main__":
    verify_sample()
