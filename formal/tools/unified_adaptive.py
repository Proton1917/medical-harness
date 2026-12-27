"""判定一份本家整行能否原样扩充。合读 31，允许用此前答案选择下一问。"""
from collections import Counter
from functools import lru_cache

from global_ledger import require
from global_conflicts import legal
from global_math import BOOKS
from unified_projection import Complete, atom, check_record, var
from unified_question_keys import clause, local_inputs, positions
from unified_reading_family import projected_table


def restrict(rows, literal):
    """该文字已真，删去整条已满足的句子，再从其余句子删掉已假的文字。"""
    return frozenset(c - {-literal} for c in rows if literal not in c)


@lru_cache(4096)
def odd(rows):
    """只在当前剩余位置上数可扩行，返回模二的值。"""
    if not rows:
        return True
    if frozenset() in rows:
        return False
    # 无交叠的分量独立相乘。
    left = {next(iter(rows))}
    while True:
        keys = positions(left)
        new = {c for c in rows - left if any(abs(x) in keys for x in c)}
        if not new:
            break
        left.update(new)
    if len(left) < len(rows):
        return odd(frozenset(left)) and odd(rows - left)
    pivot = Counter(abs(x) for c in rows for x in c).most_common(1)[0][0]
    bit = False
    for answer in (pivot, -pivot):
        part = restrict(rows, answer)
        # 除已问位置外若又消失一位，这一支的可扩行可按该位成对。
        if len(positions(part)) == len(keys) - 1:
            bit ^= odd(part)
    return bit


def cube(home, extra, atoms, taken, absent):
    """一组独立变化的位置，其余所有位置固定。absent 表示该带号键未取。"""
    yes = set(map(var, taken))
    no = set(map(var, absent))
    keys = positions(extra)
    free = keys - yes - no
    require(yes.isdisjoint(no) and yes | no <= keys, "固定项不在菜单中或自相矛盾")
    require(len({abs(atom(x)) for x in free}) == len(free), "合读一问会泄露两个自由位")
    # 每条本家子句必须在自由位之外就有真文字，保证全部开关同时任意选择。
    stripped = {frozenset(x for x in c if abs(x) not in free) for c in home}
    frame = Complete(atoms, stripped).solve(yes, no)
    check_record(atoms, stripped, frame)
    require(yes <= frame and not frame & (free | no), "固定见证改变指定位置")
    # 正反相斥、时间、方本相容都向下封闭。
    check_record(atoms, home, frame | free)
    reduced = extra
    for x in keys - free:
        reduced = restrict(reduced, x if x in frame else -x)
    require(positions(reduced) == free and odd(reduced), "可扩行数不是奇数")
    return sorted(map(atom, free)), sorted(map(atom, frame))


def propagate(rows):
    """单文字行强制其唯一文字为真。遇到空行时已知该组条件不能成立。"""
    forced = set()
    while frozenset() not in rows:
        unit = next((c for c in rows if len(c) == 1), None)
        if unit is None:
            return rows, frozenset(forced)
        forced.add(unit)
        rows = restrict(rows, next(iter(unit)))
    return None, None


def policy(home, extra, order):
    """本家所迫可直接使用。合表才强制的值必须留作待问项。"""
    home, known = propagate(home)
    if home is None:
        return 0
    for c in known:
        extra = restrict(extra, next(iter(c)))
    joint, needed = propagate(home | extra)
    if joint is None:
        return 0
    # 同一组条件下，已有较短子句足以满足较长子句。
    rest = needed | frozenset(c for c in joint - home if not any(d < c for d in joint))
    keys = positions(rest)
    for j, item in enumerate(order):
        # 末项可指定两种回答的不同后续次序。
        if isinstance(item, tuple):
            k, yes, no = item
        else:
            k, yes, no = item, order[j+1:], order[j+1:]
        if var(k) in keys:
            return 1 + max(policy(restrict(home, q), restrict(rest, q), follow)
                           for q, follow in ((var(k), yes), (-var(k), no)))
    return len(keys)


def schedule(b, patient):
    """依次给出上界的查询次序及下界的固定取有、固定未取。未取只约束这个带号键。"""
    if b == "SH":
        if patient:
            return [36416, 33957], [], [33957]
        return [33957, 36412, 36414, 36417, 2503], [], [2503]
    if b == "JG":
        order = [3289, 721, 35114, 34178, 33854]
        absent = [34667, 33957]
        if not patient:
            order.append(33957)
            absent.extend([36412, 36414, 36417])
        return order, [31898, 34008, 38162], absent
    if b == "WB":
        absent = [721, 3289, 16562, 26891, 35114]
        if patient:
            return [33957, -721, 37037, (38745, [3289], [16562])], [6045, 41571], absent
        return ([-721, 53140, 48727, 33957, 1469, 24128, 37037, 16562],
                [33957], absent + [1478, 24082, 37224])
    return [], [], []


def small_block(home, extra):
    """对 12 个位置的全部局部真值行编号。每个整数的第 i 位代表第 i 行。"""
    keys = sorted(positions(home | extra))
    require(len(keys) == 12, "伤寒小块范围改变")
    size = 1 << len(keys)
    columns = {v: sum(1 << i for i in range(size) if i & (1 << j)) for j, v in enumerate(keys)}

    def satisfying(rows):
        live = (1 << size) - 1
        for c in rows:
            yes = 0
            for x in c:
                yes |= columns[x] if x > 0 else ~columns[-x]
            live &= yes
        return live

    valid = satisfying(home)
    target = valid & satisfying(extra)
    require(target and valid & ~target, "小块缺少可扩或不可扩解释")

    @lru_cache(20000)
    def fits(rows, steps):
        if not (rows & target and rows & ~target):
            return True
        if not steps:
            return False
        for column in columns.values():
            a, b = rows & column, rows & ~column
            if a and b and fits(a, steps-1) and fits(b, steps-1):
                return True
        return False

    require(not fits(valid, 8) and fits(valid, 9), "小块最坏深度改变")
    fits.cache_clear()
    return 9


def sh_lower(home, extra, atoms):
    """取受诊者键未取的一族合法解释。菜单外位置全固定，剩余 37 位只受内部条件约束。"""
    person = var(2503)
    free = positions(extra) - {person}
    h, e = restrict(home, -person), restrict(extra, -person)
    internal = frozenset(c for c in h if all(abs(x) in free for x in c))
    stripped = {frozenset(x for x in c if abs(x) not in free) for c in h - internal}
    frame = Complete(atoms, stripped).solve((), [person])
    check_record(atoms, stripped, frame)
    require(not frame & (free | {person}) and legal(atoms, set(map(atom, frame | free)))
            and len(set(abs(atom(v)) for v in free)) == len(free) == 37, "自由位不能独立解释")
    # 取本家内部约束所在的整个连通块，其余位置与它没有交叠。
    keys = positions(internal)
    while True:
        part = frozenset(c for c in e if any(abs(x) in keys for x in c))
        new = positions(part) - keys
        if not new:
            break
        keys.update(new)
    rest = e - part
    require(positions(rest) == free - keys and odd(rest), "其余 25 位缺少奇偶下界")
    depth = small_block(internal, part) + len(free - keys)
    return depth, sorted(map(atom, keys)), sorted(map(atom, frame))


def adaptive(g, reading, results, *, detail=False):
    """接 projection_family 返回的逐份投影。两种计价各自的上下界必须相等。"""
    table = projected_table(g, reading, 31)
    atoms = table["program"]["atoms"]
    data = results[31]["books"]
    report = {}
    for patient in (False, True):
        print("已移入本家并固定受诊者" if patient else "未预给受诊者")
        print("分书、带号预选、合读预选、两种问法最优追问深度")
        counts = {}
        for b in BOOKS:
            item = data[b]
            cs = frozenset(map(clause, item["clauses"]))
            require(item["lean"].startswith(f"已回放 reading31-{b} ") and len(cs) == item["minimum"]
                    and sum(map(len, cs)) == item["literals"], ("投影记录不符", b))
            _, home, extra = local_inputs(b, table, cs, patient)
            keys = positions(extra)
            inside = frozenset(c for c in home if all(abs(x) in keys for x in c))
            order, taken, absent = schedule(b, patient)
            upper = policy(inside, extra, order)
            if b == "SH" and not patient:
                lower, block, frame = sh_lower(home, extra, atoms)
                if detail:
                    print("极小极大递推的 12 位", block)
            else:
                free, frame = cube(home, extra, atoms, taken, absent)
                lower = len(free)
            require(lower == upper, ("完整追问界未相遇", b, patient, lower, upper))
            counts[b] = (len(keys), len({abs(atom(x)) for x in keys}), upper)
            print(b, *counts[b])
            if detail:
                print("先问", order, "下界固定未取", absent, "其余固定取有", frame)
        total = tuple(map(sum, zip(*counts.values())))
        require(total == ((170, 169, 157) if patient else (198, 197, 177)), ("合计改变", total))
        print("逐书最坏次数之和", *total)
        report[patient] = counts
    return report
