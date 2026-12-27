"""原外给域的计数。只在内存中重建冲突谓词，不枚举或导出巨大的输入表。"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache, reduce
from itertools import combinations, product
from math import prod
import sys

from global_conflicts import legal
from global_family_check import _erase
from global_ledger import require
from global_solver_families import _ZDD
from unified_constellation import Scope, read
from unified_max_inputs import family
from unified_norms import schema


# 仅为控制消元宽度选定的外给项。置空不会禁止该谓词由规则推出。
CUT = {-33774, 31900, 33836, 35651, -6434, 36475, 34120, -24082}


def blocks(atoms, domain):
    """各独立组直接列出所有合法记录。在日次上先按可取的日子找子集，再去重。"""
    time = defaultdict(dict)
    formula, before = [], {}
    for x in sorted(domain):
        a = atoms[abs(x)]
        if x > 0 and a[0] == 'formulation':
            formula.append(x)
        if x > 0 and a[0] == 'before':
            require(tuple(a[1:]) not in before and a[1] != a[2], '事件次序重复或自指')
            before[tuple(a[1:])] = x
        if x > 0 and a[0] == 'time' and a[1] and isinstance(a[1][0], (tuple, list)):
            t = dict(a[1])
            if t.get('op') in ('day_in', 'day_number', 'day_index', 'course_day', 'day_choice'):
                ds = t.get('days', t.get('choices', [t.get('value', t.get('day'))]))
                require(ds and all(type(k) is int for k in ds), '病日不是有限整数集')
                time[t.get('anchor', 'illness_onset')][x] = set(ds)
    require(len(formula) == len({atoms[x][1] for x in formula}) == 524, '方本选择已变')
    pairs = [(x, -x) for x in domain if x > 0 and -x in domain]
    order = [(x, before[b, a]) for (a, b), x in before.items()
             if (b, a) in before and x < before[b, a]]
    require((len(pairs), len(order)) == (227, 7), '肯否或先后项数已变')
    groups = []
    for r in [formula, *pairs, *order]:
        groups.append((set(r), [frozenset(), *(frozenset([x]) for x in r)]))
    for origin, mapping in time.items():
        words = set()
        for day in set.union(*mapping.values()):
            live = sorted(x for x, ds in mapping.items() if day in ds)
            for n in range(len(live)+1):
                words.update(map(frozenset, combinations(live, n)))
        print('日次', origin, len(mapping), len(words))
        groups.append((set(mapping), sorted(words, key=sorted)))
    seen = set()
    for xs, words in groups:
        require(not seen.intersection(xs) and all(legal(atoms, w) for w in words),
                '合法性组交叉或不合法')
        seen |= xs
    for x in sorted(domain - seen):
        groups.append(({x}, [frozenset(), frozenset([x])]))
    require(seen <= domain and sum(len(k) for k, _ in groups) == len(domain), '外给域遗漏')
    return groups


class Circuit:
    """有向规则的最小闭包展开成合取、析取共享子式。0、1 只作数值常量。"""
    def __init__(self, domain):
        self.domain = domain
        self.nodes = {}
        self.codes = {}
        self.start = max(map(abs, domain)) + 1
        require(not domain.intersection({0, 1}), '常量与外给编号相撞')

    def gate(self, op, children):
        # op 是吸收元，合取为 0，析取为 1。
        cs = set(children)
        if op in cs:
            return op
        cs.discard(1-op)
        for c in list(cs):
            if c in self.nodes and self.nodes[c][0] == op:
                cs.remove(c)
                cs.update(self.nodes[c][1])
        cs -= {c for c in cs if c in self.nodes and not cs.isdisjoint(self.nodes[c][1])}
        if not cs:
            return 1-op
        if len(cs) == 1:
            return next(iter(cs))
        key = (op, tuple(sorted(cs)))
        if key not in self.codes:
            i = self.start + len(self.nodes)
            self.codes[key] = i
            self.nodes[i] = key
        return self.codes[key]

    def compile(self, s, omit):
        src = defaultdict(list)
        for j in s.cone:
            b, h = s.laws[j][:2]
            if j not in omit:
                src[h].append(b)
        src[0].extend([[x, -x] for x in s.signed])
        # 见证树可删去同一路径上的重复结论。只对可能处在环上的项记路径。
        pred = {k: {x for row in rows for x in row if x in src} for k, rows in src.items()}
        changed = True
        while changed:
            changed = False
            for row in pred.values():
                old = len(row)
                row.update(*(pred[x] for x in list(row)))
                changed |= old != len(row)

        @lru_cache(None)
        def expand(x, avoid):
            if x in avoid:
                return 0
            if x in pred.get(x, ()):
                avoid = avoid | {x}
            options = [x] if x in self.domain else []
            for row in src.get(x, ()):
                options.append(self.gate(0, (expand(a, avoid) for a in row)))
            return self.gate(1, options)
        return expand(0, frozenset())

    def used(self, root):
        used = {root}
        for k in reversed(self.nodes):
            if k in used:
                used.update(self.nodes[k][1])
        return used

    def restrict(self, root, pins):
        t = Circuit(self.domain)
        code = dict(pins)
        for x, (op, terms) in self.nodes.items():
            code[x] = t.gate(op, (code.get(k, k) for k in terms))
        return t, code[root]

    def verify(self, root, raw, base, total, original=False):
        """用原证书的变量次序还原极小支持。原表逐结点比对，改读另核极小数。"""
        d = _ZDD(raw['order'])
        invalid = 0
        for a, b in raw['invalid']:
            invalid = d.union(invalid, d.product(d.single(a), d.single(b)))
        used = self.used(root)
        lab = {k: d.single(k) for k in used & self.domain}
        for i, (op, terms) in self.nodes.items():
            if i in used:
                lab[i] = d.without(reduce(d.union if op else d.product,
                                          (lab[k] for k in terms)), invalid)
        n = [0, 1]
        for i in range(2, len(d.var)):
            n.append(n[d.lo[i]]+n[d.hi[i]])
        require(n[lab[root]] == total, '极小输入数不合')
        if original:
            prior = _erase(raw, base, None)
            m = [0, 1]
            for k, l, h in prior.nodes:
                m.append(d.node(k, m[l], m[h]))
            require(lab[root] == m[prior.root], '重建的冲突族与原表不等')
        print('极小合法输入', total, '冲突子式', len(used-self.domain))

    def factors(self, root):
        """将每个非根析取写为选择位、读值位之间的带符号表。"""
        used = self.used(root)
        clauses, tables = set(), []
        require(root in self.nodes and self.nodes[root][0] == 1, '冲突根不是析取')
        for i in sorted(used-self.domain):
            op, terms = self.nodes[i]
            if not op:
                continue
            tag = i + self.start + len(self.nodes)
            if i != root:
                tables.append(((i, tag), [0, 1, 1, -1]))
            for c in terms:
                row = self.nodes[c][1] if c in self.nodes else (c,)
                clauses.add(tuple(sorted(row if i == root else (*row, tag))))
        for row in sorted(clauses):
            require(len(row) <= 21, '单条宽度超出本次重放范围')
            tables.append((row, [1]*((1 << len(row))-1) + [0]))
        return used & self.domain, tables


def schedule(tables, reverse):
    """确定性的最少补边次序。每个标签只求和一次。"""
    g = defaultdict(set)
    for keys, _ in tables:
        for a in keys:
            g[a].update(set(keys) - {a})
    order, width = [], 0
    while g:
        def weight(x):
            v = g[x]
            return sum(len(v-g[y])-1 for y in v), len(v), -x if reverse else x
        k = min(g, key=lambda x: (len(g[x]), -x if reverse else x))
        if len(g[k]) > 2:
            k = min(g, key=weight)
        v = g.pop(k)
        width = max(width, len(v))
        order.append(k)
        for y in v:
            g[y].remove(k)
            g[y].update(v-{y})
    return order, width


def contract(tables, reverse=False):
    order, width = schedule(tables, reverse)
    require(width <= 21, ('中间表宽度超限', width))
    factors = list(tables)
    for x in order:
        bucket = [(k, t) for k, t in factors if x in k]
        factors = [(k, t) for k, t in factors if x not in k]
        union = set().union(*(set(k) for k, _ in bucket))
        keys = (x, *sorted(union-{x}))
        values = [1]*(1 << len(keys))
        for seq, table in bucket:
            # 对齐同一标签后逐项相乘。第一个坐标是待求和的位。
            shifts = {k: 1 << i for i, k in enumerate(seq)}
            indices = [0]
            for k in keys:
                step = shifts.get(k, 0)
                indices += [a+step for a in indices] if step else indices
            values = [v*table[k] for k, v in zip(indices, values)]
            del indices
        factors.append((keys[1:], [a+b for a, b in zip(values[::2], values[1::2])]))
    return prod(val[0] for _, val in factors), width


def volume(t, root, groups, patient, cut, lower):
    useful, tables = t.factors(root)
    free = 1
    for xs, words in groups:
        if patient in xs:
            require(xs == {patient} and patient not in useful, '受诊者固定不全')
            continue
        keys = sorted(xs & useful)
        choices = [w for w in words if not lower or cut.isdisjoint(w)]
        if not keys:
            free *= len(choices)
        else:
            counts = Counter(sum(1 << j for j, x in enumerate(keys) if x in w) for w in choices)
            vals = [counts[i] for i in range(1 << len(keys))]
            if any(v != 1 for v in vals):
                tables.append((tuple(keys), vals))
    n, width = contract(tables)
    check, width2 = contract(tables, reverse=True)
    require(check == n, "反向破同分的次序改变了整数结果")
    return n * free, max(width, width2)


def small_test():
    # 两个处处共用的输入、一个析取门和一条互斥。第二个输入有两种不取方式。
    for k in range(1, 5):
        g = Circuit(set(range(2, 2+k)) | {9, 10})
        c = g.gate(1, range(2, 2+k))
        bad = g.gate(1, [g.gate(0, [c, 9]), g.gate(0, [9, 10])])
        _, tables = g.factors(bad)
        tables += [((2,), [2, 1])]
        direct = sum((2-row[0]) for row in product((0, 1), repeat=k+2)
                     if not (row[-2] and (any(row[:k]) or row[-1])))
        for rev in [False, True]:
            require(contract(tables, rev)[0] == direct, '穷举对照不合')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--exact", action="store_true", help="打印精确分数")
    exact = parser.parse_args().exact
    small_test()
    p, links, meta, pages = read()
    del pages
    s = Scope(p, links, meta)
    groups = blocks(s.atoms, s.domain)
    total = prod(len(w) for _, w in groups)
    print('各组(位数,选法数)', sorted(Counter((len(k), len(w)) for k, w in groups).items()))
    require(CUT <= s.domain and s.person not in CUT, '试验限制越界')
    ratio = Fraction(prod(sum(CUT.isdisjoint(a) for a in w) for _, w in groups), total)
    require(ratio == Fraction(16, 729) and total == 2**19423 * 3**235 * 570 * 525, '合法分母变化')
    print('限定域占比', ratio)
    raw = family()
    norms, choices = schema(p, 'joint')
    require(set(s.laws[53688][0]) == {33957, 34667} and
            s.laws[25168][:2] == [[2503, 3289], 34667] and
            s.laws[25543][:2] == [[2503, 36411], 33957], '汗法例有变')
    require(choices[11759] == {53680, 53682}, '汗下选择改变')
    result = {}
    for label, off, expected, omit in [('原表', set(), 208983, CUT),
                                        ('撤二元', norms, 21240, set()),
                                        ('同步放宽', norms | set(choices), 4816, set())]:
        g = Circuit(s.domain)
        bad = g.compile(s, off)
        g.verify(bad, raw, len(s.atoms), expected, not off)
        for patient in (0, 1):
            t, root = g.restrict(bad, {s.person: patient, **dict.fromkeys(omit, 0)})
            for lower in ([True, False] if omit else [False]):
                n, width = volume(t, root, groups, s.person, omit, lower)
                require(0 < n < total//2, '可补数越界')
                result[label, lower, patient] = n
                print(label, patient, '下界' if lower else '上界' if omit else '精确',
                      '宽度', width, '比率', '%.12g' % (2*n/total), flush=True)
    for patient in (None, 1):
        def readout(key, lo=False):
            if patient is None:
                return Fraction(sum(result[key, lo, i] for i in (0, 1)), total)
            return Fraction(2*result[key, lo, 1], total)
        lo, hi = readout('原表', True), readout('原表')
        m, f = readout('撤二元'), readout('同步放宽')
        require(0 < lo <= hi < m < f < 1, '比较边界不合')
        for key, value in [('下界', lo), ('上界', hi), ('子域', lo/ratio),
                           ('撤二元', m), ('同步放宽', f), ('差', f-m)]:
            print('固定受诊者' if patient else '原域', key, '%.12g' % float(value), value if exact else "")


if __name__ == '__main__':
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 12000))
    main()
