"""不预给受诊者。每份本家合法整行只添不撤，求按包含极小的可见补集最多有几种。"""
from collections import defaultdict
from itertools import combinations, product
from math import prod

from global_ledger import require
from global_math import BOOKS
from unified_projection import Complete, check_record, encode, package, var
from unified_question_keys import clause, fresh_choices, local_inputs, source_projection, supplements
from unified_reading_family import LOSSES, projected_table


def paths(home, extra, coarse):
    """沿首次补入次序倒查。返回各简单路径、必须提前已有的后项和同一行的正反冲突。"""
    producers = defaultdict(list)
    for c in home | extra:
        if any(x > 0 for x in c):
            body, heads = encode(c)
            for y in heads:
                producers[y].append((set(body), c in extra))

    def back(y, later, need, early):
        for body, added in producers[y]:
            required = need | body
            # 本步生效时自己的后件和更晚才首次补入的键，不能已经在前件中。
            premature = early | body.intersection(later)
            if added:
                both = {x for x in required if x > 0 and -x in required}
                yield (tuple(sorted(body)), tuple(reversed(later)),
                       tuple(sorted(premature)), tuple(sorted(both)))
            else:
                # 若无前件为新，本家原行已满足这一句，无需新补任何成员。
                for x in body.difference(later):
                    yield from back(x, later + (x,), required, premature)

    return {y: tuple(sorted(back(y, (y,), {y}, set()))) for y in sorted(coarse)}


def upper_bound(home, extra):
    """每个仍可能启动的析取至多作一次选择，同一条析取的多条来路不相乘。"""
    coarse = fresh_choices(home, extra)
    if not coarse:
        return 1, {}
    proof = paths(home, extra, coarse)
    live = {y for y, ways in proof.items() if any(not e and not n for _, _, e, n in ways)}
    counts = []
    for c in home:
        if sum(x > 0 for x in c) > 1:
            (y,), heads = encode(c)
            if y in live:
                counts.append(len(heads))
    return prod(counts), proof


JG_TAGS = (36412, 36414, 36417)
JG_SIGNS = {34120, 34988, 41039}
JG_COMMON = {2503, 41038, 41040, 41043}
JG_CAUSES = (41041, 41042)


def jingui(atoms, home, extra, fixed):
    """查全产生式与成员用途，再验证三类前件的七种非空组合。"""
    rows = home | extra
    relevant = {var(x) for x in [2503, 41040, *JG_SIGNS, *JG_TAGS]}
    members = {var(x) for b in JG_CAUSES for x in (b, -b)}
    got = {c for c in rows if c & relevant or any(abs(z) in members for z in c)}
    expected = {clause(([x], [2503])) for x in JG_TAGS}
    expected.update(clause(([x, -x], [])) for x in JG_CAUSES)
    expected.update((clause(([2503, *JG_SIGNS], [41040])),
                     clause(([41040], JG_CAUSES)),
                     clause(([41040, -41041, -41042], []))))
    require(got == expected and all(atoms[x][0] == "actual" for x in JG_CAUSES),
            "受诊者、病因或正反约束的用途改变，须重验二分判据")
    require(all(clause(([2503, *JG_SIGNS], [x])) in rows for x in (41038, 41043)),
            "金匮的同前件结论改变")
    horn = Complete(atoms, {c for c in rows if sum(x > 0 for x in c) <= 1})
    for k in range(1, len(JG_TAGS) + 1):
        for tags in combinations(JG_TAGS, k):
            start = set(map(var, fixed | JG_SIGNS | {33957, *tags}))
            check_record(atoms, home, start)
            core = horn.solve(start)
            require(core == start | set(map(var, JG_COMMON)), ("四项共同增补改变", tags))
            for x in JG_CAUSES:
                check_record(atoms, rows, core | {var(x)})
                check_record(atoms, home, start | {var(x)})
                other, = (y for y in JG_CAUSES if y != x)
                check_record(atoms, rows, core | {var(x), var(-other)})
            require(horn.solve(start | {var(-x) for x in JG_CAUSES}) is None,
                    ("病因两支均被阻挡后仍有解", tags))


def warm_pair(atoms, home, extra, fixed):
    """两条真析取本来都已成立。逐次先在本家填成整行，再查只补不撤的闭包。"""
    old = Complete(atoms, home)
    all_rows = home | extra
    horn = Complete(atoms, {c for c in all_rows if sum(x > 0 for x in c) <= 1})
    seed = fixed | {53140, -3848, 3961, 38393, 54280, 54281, 49494, 59243, 53130}
    expected = {2445}
    if clause(([53140], [71933])) in extra:
        expected.add(71933)
    for x, y in product((54282, 54284), (59352, 59354)):
        start = old.solve(set(map(var, seed | {x, y})))
        check_record(atoms, home, start)
        require({var(54279), var(59353)} <= start and
                start & set(map(var, (54282, 54284, 59352, 59354))) == {var(x), var(y)},
                ("温病两处析取的本家赋值改变", x, y))
        core = horn.solve(start)
        check_record(atoms, all_rows, core)
        require(core - start == set(map(var, expected)), ("温病两处已取后的新增项改变", x, y))
    return sorted(expected)


def book_maximum(table, b, home, extra, fixed):
    """一份表的上界和达到上界的非空补集。fixed 只含该分书可见的同参固定项。"""
    bound, proof = upper_bound(home, extra)
    if b == "JG":
        jingui(table["program"]["atoms"], home, extra, fixed)
        record = fixed | JG_SIGNS | {33957, JG_TAGS[0]}
        expected = [sorted(JG_COMMON | {x}) for x in JG_CAUSES]
    else:
        x, y, other, _ = LOSSES[b]
        record = fixed | {x, *other}
        expected = [[y]]
    answer = supplements(table, b, extra, record)
    require(answer == expected and len(answer) == bound, ("未达到上界", b, answer, bound))
    result = dict(maximum=bound, record=sorted(record - fixed), answers=answer, paths=proof)
    if b == "WB":
        result["both_active"] = warm_pair(table["program"]["atoms"], home, extra, fixed)
    return result


def maxima(g, reading, results, *, detail=False):
    """直接接 projection_family 的 results。-1 是 G4，缺项时仅现算 G4 七书。"""
    require(set(range(32)) <= results.keys(), "需要 32 份已核投影")
    tables = {-1: g, **{n: projected_table(g, reading, n) for n in range(32)}}
    base = package(g, "joint", None, True)[3] if -1 not in results else None
    atoms = tables[31]["program"]["atoms"]
    out = {}
    for b in BOOKS:
        # 本家表、附加表、词表、共同量都相同才复用一次验算。
        cache, per_reading = {}, {}
        for n, table in tables.items():
            if n < 0 and base is not None:
                rows = source_projection(g, base, b)
            else:
                item = results[n]["books"][b]
                rows = frozenset(map(clause, item["clauses"]))
                require(len(rows) == item["minimum"] and sum(map(len, rows)) == item["literals"],
                        ("附加表计数不符", b, n))
            v, home, extra = local_inputs(b, table, rows, False)
            require(all(atoms[x] == table["program"]["atoms"][x] for x in v), ("词义漂移", b, n))
            fixed = frozenset(x for x in reading["fixed"] if abs(x) in v)
            key = frozenset(v), frozenset(home), extra, fixed
            if key not in cache:
                cache[key] = book_maximum(table, b, home, extra, fixed)
            per_reading[n] = cache[key]
        top = per_reading[-1]
        require(all((r["maximum"], r["record"], r["answers"]) ==
                    (top["maximum"], top["record"], top["answers"]) for r in per_reading.values()),
                (b, "不同读法的最大值或见证有别"))
        out[b] = per_reading
        print(b, "G4及32种读法的极小补集最多", top["maximum"], "除固定项外给",
              top["record"], "极小补集", top["answers"], flush=True)
        if detail:
            groups = defaultdict(list)
            for n, item in per_reading.items():
                groups[tuple(item["paths"].items())].append(n)
            for paths_by_trigger, indices in groups.items():
                if paths_by_trigger:
                    print("读法", indices, "路径按起始条件、首次补入次序、先后矛盾、正反相斥列出")
                    for trigger, ways in paths_by_trigger:
                        for way in ways:
                            print("潜在触发", trigger, *way)
            if b == "WB":
                activations = defaultdict(list)
                for n, item in per_reading.items():
                    activations[tuple(item["both_active"])].append(n)
                print("温病两处原已启动的四种本家行，各唯一补集及相应读法", dict(activations))
    return out
