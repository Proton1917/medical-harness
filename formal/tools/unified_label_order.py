"""有据联合的病类外延、原表可推出的归类和全部活跃项的联合取值。只读。"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import combinations, product
from mmap import ACCESS_READ, mmap
from pathlib import Path

from global_conflicts import legal, relevant
from global_document import MARK, Sections
from global_ledger import require
from global_named import joined
from global_solver_options import _options, _structure
from unified_projection import (Complete, atom, check_record, eliminate, encode,
                                lift, package, satisfied, var)

DATA = Path(__file__).resolve().parents[2] / "data" / "medical-harness.json"
TOPIC = 2503
SIGNS = (0, 1, -1)
# 按原算子取一张便于核查的宽表。药名、篇目、症候等列不按病名计数。
NAMES = set(("assessment diagnosis attribution classification listed_subclass called named_as "
             "type_relation member listed_member includes correspondence reported_naming "
             "primary_name alias prescription_name catalogue_member 归属").split())


def signed(xs):
    return {v for x in xs for v in (x, -x)}


def size(n):
    return n * (n - 1) // 2


def inspect(g):
    p = g["program"]
    atoms, laws = p["atoms"], p["laws"]
    scope, active, opts, full = package(g, "joint")
    full[frozenset([var(TOPIC)])].append("patient")
    shared = set(g["instantiation"]["profiles"]["joint"]["shared"]["forced_or_selected"])
    fixed = shared | {TOPIC}
    require(len(active) == 53382 and len(opts) == 111 and len(shared) == 34 and
            atoms[TOPIC] == ["scope", "patient"] and len(scope) == 71617 and
            {abs(x) for x in shared} == scope.intersection(g["instantiation"]["shared_atoms"]),
            "生效表或共同量改变")
    typed = {x for x in scope if atoms[x][0] in ("class", "patient_class")}
    contexts = typed | {x for x in scope if atoms[x][0] == "scope" and x != TOPIC}
    links = [r["law"] for r in g["correspondences"] if r["configs"] & 4]
    require(set(links) <= set(active) and len(g["links"]) == 28, "对应与原表不合")
    wide = contexts | {x for x in scope if atoms[x][0] in ("assessment", "reported_label")
                       or isinstance(atoms[x][1], str) and atoms[x][1] in NAMES}
    for j in set(links):
        b, h = laws[j][:2]
        both = {abs(t) for t in [*b, h] if t}
        if both & contexts:
            wide.update(both - {TOPIC})
    require((len(typed), len(contexts), len(wide), len(links), len(set(links))) ==
            (50, 10384, 15523, 213, 208), "列范围有变")
    print("同诊", len(scope), "有向律", len(active), "析取", len(opts), "对应", len(links),
          "合计不同律", len(set(links)), "未生效列", len(atoms) - 1 - len(scope))
    return scope, active, fixed, full, dict(classes=typed, contexts=contexts, names=wide)


def simplify(full, fixed):
    """代入同参和受诊者。每个正、负证据各有一位，未取某位不自动取反面。"""
    yes = {var(t) for t in fixed}
    no = {var(-t) for t in fixed}
    require(all(frozenset([v]) in full and frozenset([-v, -var(-atom(v))]) in full
                for v in yes), "不可代入常量")
    residual = {frozenset(t for t in c if t not in no and -t not in yes)
                for c in full if c.isdisjoint(yes) and not any(-t in no for t in c)}
    require(all(any(t < 0 for t in c) for c in residual), "剩余表须有空记录")
    return residual


class Cells:
    """非空格给模型，空格给有向推导。未逐对求解的格由两个单列见证直接合成。"""

    def __init__(self, atoms, table):
        self.atoms = atoms
        self.solver = Complete(atoms, table)
        self.single = {0: frozenset()}
        self.origins = defaultdict(list)
        for c in table:
            neg = frozenset(-t for t in c if t < 0)
            pos = [t for t in c if t > 0]
            if len(pos) <= 1:
                for t in neg:
                    self.origins[t].append((neg, pos[0] if pos else 0))

    def valid(self, m):
        # 每个剩余子句都有前件。若违反，必由至少一个已取的前件检出。
        return legal(self.atoms, {atom(t) for t in m}) and all(
            not b <= m or not m.isdisjoint(h) for x in m for b, h in self.solver.fan[x])

    def conflict(self, given, absent):
        """只用单后件及空后件。失败不靠析取中任意挑出的一项。"""
        yes, todo = set(given), list(given)
        trace = []
        while todo:
            x = todo.pop()
            if not x or x in absent:
                return trace
            for b, h in self.origins[x]:
                if h not in yes and b <= yes:
                    trace.append((sorted(map(atom, b)), atom(h)))
                    yes.add(h)
                    todo.append(h)
        require(not legal(self.atoms, {atom(v) for v in yes}), "该空格没有反证")
        return trace + ["方本、时间或肯否不相容"]

    def lookup(self, x, y, detail=False):
        mask = 0
        for i, (u, v) in enumerate(product(SIGNS, repeat=2)):
            given = [var(z) for z in (x*u, y*v) if z]
            absent = {var(t) for z, k in ((x, u), (y, v)) if not k for t in (z, -z)}
            witness = self.solver.solve(given, absent)
            if witness is None:
                trace = self.conflict(given, absent)
                if detail:
                    print((u, v), "阻断", trace)
            else:
                require(self.valid(witness) and witness.issuperset(given) and
                        witness.isdisjoint(absent), ("两列见证不合", x, y, u, v))
                mask |= 1 << i
                if detail:
                    print((u, v), "同参以外的见证", sorted(map(atom, witness)))
        return mask

    def exceptions(self, free, table, constants):
        inverse = defaultdict(list)
        suspects = set()
        for x in sorted(free):
            for t in (var(x), var(-x)):
                m = self.solver.solve([t])
                require(m and t in m and self.valid(m), ("单列缺例", atom(t)))
                self.single[t] = m
                for u in m:
                    inverse[u].append(x)
                    if x != u // 2:
                        suspects.add(tuple(sorted((x, u // 2))))
        # 两个单列闭包合并，只有共有同一子句前件的两列可能另启新律。
        for c in table:
            needs = [-t for t in c if t < 0]
            if len(needs) >= 2:
                pool = {x for t in needs for x in inverse[t]}
                suspects.update(combinations(sorted(pool), 2))
        del inverse
        miss = {}
        for x, y in sorted(suspects):
            m = self.lookup(x, y)
            if m != 511:
                miss[x, y] = m
        # 先后反序已在子句内。日次和方本只可能来自单列给定，再查它们的二元结构。
        sensitive = sorted(x for x in free if self.atoms[x][0] in ("time", "formulation"))
        require(not any(t > 0 and t % 2 == 0 and self.atoms[t//2][0] in ("time", "formulation")
                        for c in table for t in c), "时间或方本由他列强制")
        require(all(self.atoms[x][0] not in ("time", "formulation", "before")
                    for x in constants), "公共量触及时间或方本")
        for x, y in combinations(sensitive, 2):
            if not legal(self.atoms, {x, y}):
                if (x, y) not in suspects:
                    miss[x, y] = 511 ^ (1 << 4)
                else:
                    require(not miss[x, y] & (1 << 4), ("结构限制失效", x, y))
        # 同一份其余原子，试换本列三个状态。两个见肝病只在肯定时互相决定。
        failed = set()
        for x in free:
            a, b = var(x), var(-x)
            other = (self.single[a] | self.single[b]) - {a, b}
            if not all(self.valid(other | add) for add in (set(), {a}, {b})):
                failed.add(x)
                require(self.valid(set()) and self.valid({b}), ("负证据也被捆绑", x))
        require(failed == {33496, 40559} and miss[33496, 40559] == 341, "可读性条件变动")
        print("原子对专项复核", len(suspects), "不可独立取三值", len(miss),
              "单项替换成功", len(free)-len(failed))
        return miss


def pair_report(groups, miss, show, atoms):
    for name, group in groups.items():
        result = Counter()
        for (a, b), v in sorted(miss.items()):
            if a in group and b in group:
                result[v] += 1
                if show == name:
                    print(a, atoms[a], b, atoms[b], v)
        result[511] = size(len(group)) - sum(result.values())
        print(name, len(group), size(len(group)), dict(sorted(result.items())))
    require(set(miss.values()) <= {319, 341, 381, 383, 471, 475, 487, 493, 495}, "有新的格形")


def count(flags, implies, disjoint):
    """对二值选择分支。已不牵涉剩余条件的列整批计入。"""
    # 带号结论也可独立选择，先各配一个正整数。
    codes = {x: i for i, x in enumerate(sorted(flags), 1)}
    rows = [(-codes[a], codes[b]) for a, b in implies]
    rows.extend((-codes[a], -codes[b]) for a, b in disjoint)

    def part(n, cs):
        if () in cs:
            return 0
        if not cs:
            return 2**n
        freq = Counter(abs(v) for c in cs for v in c)
        x = max(freq, key=lambda k: (freq[k], -k))
        near = {x}
        while True:
            old = len(near)
            for c in cs:
                if any(abs(v) in near for v in c):
                    near.update(map(abs, c))
            if len(near) == old:
                break
        if len(near) < len(freq):
            return (part(len(near), [c for c in cs if abs(c[0]) in near]) *
                    part(n-len(near), [c for c in cs if abs(c[0]) not in near]))
        return sum(part(n-1, [tuple(t for t in c if t != -s) for c in cs if s not in c])
                   for s in (x, -x))
    return part(len(flags), rows)


def width(table, active, full, atoms, laws, groups, proof, detail):
    """先投影，再查最少联合列数。原表中同诊的日取值至多两个，空交至多三项可见。"""
    days = []
    for x in active:
        if atoms[x][0] != "time":
            continue
        y = atoms[x][1]
        d = dict(y) if y and isinstance(y[0], list) else {}
        if d.get("op") in ("day_in", "day_number", "day_index", "course_day", "day_choice"):
            days.append(set(d.get("days", d.get("choices", [d.get("value", d.get("day"))]))))
    require(days and max(map(len, days)) == 2 and min(map(len, days)) == 1, "日次上界改变")
    solver = Complete(atoms, full)
    for name, group in groups.items():
        if name == "all":
            projected, plan, pairs = table, [], 0
        else:
            projected, plan, pairs = eliminate(full, group)
            if proof == name:
                for c in sorted(projected, key=sorted):
                    body, head = encode(c)
                    if not (len(body) == 2 and not head and body[0] == -body[1]):
                        print(body, "→", head)
            # 空投影也回填，并且逐句核对原表。
            m = lift(plan, set())
            check_record(atoms, full, m)
            require(all(x//2 not in group for x in m), "逆填改动保留项")
        if name in ("classes", "contexts"):
            short = {c for c in projected if len(c) <= 2}
            require(all(any(r <= c for r in short) for c in projected if len(c) > 2),
                    "有不可删的多项关系")
            k, j = 2, 35797
            if name == "classes":
                edges = [encode(c) for c in short]
                up = [(b[0], h[0]) for b, h in edges if h]
                apart = [(b[0], b[1]) for b, h in edges if not h and b[0] != -b[1]]
                require(all(x > 0 and y > 0 for x, y in up + apart), "非正条件影响简计数")
                signs = sorted(group)
                print("50 类，肯定集合", count(signs, up, apart),
                      "三值", count(signed(group), up, apart + [(x, -x) for x in signs]))
        else:
            k, j = (16, 53316) if name == "names" else (19, 27035)
            require(max(len({abs(t)//2 for t in c}) for c in projected) == k, "子句宽度改变")
        # 选一条最长有效律。坏表除了该律外不再需要任何其他违例。
        b, h = laws[j][:2]
        holes = {abs(z) for z in [*b, h]}
        clause = frozenset([-var(z) for z in b] + [var(h)])
        require(holes <= group and len(holes) == k and clause in projected, "下界投影不合")
        m = solver.solve(map(var, b))
        check_record(atoms, full, m)
        invalid = m - {var(h)}
        require(not satisfied(clause, invalid), "下界见证没有违例")
        # 改动头项，或单独去掉任何一个前件，均可在原表补全。
        for z in b:
            valid = invalid - {var(z)}
            require((valid ^ invalid) == {var(z)}, "改动了其他原子")
            check_record(atoms, full, valid)
        print(name, "消元", len(plan), "配对", pairs, "余行", len(projected),
              "最少同看", k, "下界律", j)
        if detail:
            print("坏表所取各项", sorted(map(atom, invalid)))


def saturate(seed, laws, ids, admissible):
    """单调有向闭包。标记一个结论所需的所有极小输入，或所需的极小生成元集。"""
    lab = defaultdict(set)
    for x, options in seed.items():
        lab[x].update(options)
    while True:
        changed = False
        for j in ids:
            body, head = laws[j][:2]
            if not all(lab.get(x) for x in body):
                continue
            for items in product(*(lab[x] for x in body)):
                s = frozenset().union(*items)
                if not any(old <= s for old in lab[head]) and admissible(s):
                    lab[head] = {old for old in lab[head] if not s < old} | {s}
                    changed = True
        if not changed:
            return lab


def generate(laws, active, atoms, choices, labels, fixed, paths, up, apart, detail):
    """对每个允许签名一次给出见证生成规则，按全部原律复核。"""
    def allowed(keys):
        required = set().union(*(up[x] for x in keys))
        return all(a not in required or b not in required for a, b in apart)

    def hit(e):
        return {x for x, ps in paths.items() if any(t <= e for t in ps)}

    base = defaultdict(set)
    for z in fixed:
        base[z].add(frozenset())
    for x in sorted(up):
        s = next(t for t in paths[x] if hit(t) == up[x])
        if detail:
            print("取", x, "用", sorted(s), "全部极小支持", [sorted(t) for t in paths[x]])
        for z in s:
            base[z].add(frozenset([x]))
    lab = saturate(base, laws, active, allowed)
    # 同一张表选同一析取项。末尾重新回查每条生效律和每项析取。
    for o in choices.values():
        if lab.get(o["trigger"]):
            candidate, _ = o["members"][0]
            lab[candidate].update(lab[o["trigger"]])
    require(not lab.get(0), "生成了拒绝条件")
    for x in list(lab):
        require(not any(allowed(s | t) for s in lab[x] for t in lab.get(-x, ())), ("相反", x))
    require(legal(atoms, {x for x in lab if x > 0 and lab[x] and
                          atoms[x][0] in ("time", "before", "formulation")}), "时标或方本")
    for j in active:
        body, head = laws[j][:2]
        if not all(lab.get(x) for x in body):
            continue
        for terms in product(*(lab[x] for x in body)):
            s = frozenset().union(*terms)
            require(not allowed(s) or head and any(t <= s for t in lab[head]),
                    ("回填违反原律", j, s))
    for o in choices.values():
        for s in lab.get(o["trigger"], ()):
            require(any(t <= s for a, _ in o["members"] for t in lab.get(a, ())), "析取未补")
    # 每一被指定的结论有原始推导，模型恰取这些归类，不会偷偷加上其他项。
    for z in signed(labels):
        require(all(any(z in up[x] for x in t) for t in lab.get(z, ())), ("额外归类", z))
        if z in up:
            require(frozenset([z]) in lab[z], ("未得指定归类", z))
    return base, lab


def forced(p, active, fixed, full, typed, detail, answer, cells):
    atoms, laws = p["atoms"], p["laws"]
    domain = relevant(laws, active)[0]
    options, _, blockers = _options(p, "joint", active, None)
    _structure(p, active, options, blockers)
    back = signed(typed)
    while True:
        n = len(back)
        for j in active:
            b, h = laws[j][:2]
            if h in back:
                back.update(b)
        if n == len(back):
            break
    require(not back.intersection(blockers) and len(back) == 314 and
            not any(abs(v) in {abs(x) for x in fixed - {TOPIC}} for v in blockers),
            "补进的析取会改变分类或共用量")
    cone = [j for j in active if laws[j][1] in back]
    solver = Complete(atoms, full)
    cache = {}
    if answer is not None:
        require(answer <= signed(typed), "答案仅用 50 类的有号编号")
        m = solver.solve(map(var, answer), map(var, signed(typed) - answer))
        if m is not None:
            check_record(atoms, full, m)
            print("恰取该组状态的一个模型", sorted(map(atom, m)))
        else:
            print("该组状态不能在同一模型中出现")

    def possible(s):
        if s not in cache:
            model = solver.solve(map(var, s))
            cache[s] = model is not None
            if model is not None:
                require(model.issuperset(map(var, s)) and
                        {v for v in signed(fixed) if var(v) in model} == fixed, "共用量不符")
                require(cells.valid(model - set(map(var, fixed))), "支持回填失败")
            else:
                trace = cells.conflict(list(map(var, s-fixed)), set())
                if detail:
                    print("舍去相冲的支持组合", sorted(s), trace)
        return cache[s]

    def bounds(paths):
        up = {x: {x} for x, ps in paths.items() if ps}
        apart = []
        for x, y in combinations(sorted(up), 2):
            if not any(possible(a | b) for a in paths[x] for b in paths[y]):
                apart.append((x, y))
            else:
                for a, b in ((x, y), (y, x)):
                    if all(any(t <= s for t in paths[b]) for s in paths[a]):
                        up[a].add(b)
        return up, apart

    def realize(name, base, lab, up, apart):
        if answer is None:
            return
        if not (answer <= up.keys() and all(up[x] <= answer for x in answer)
                and all(x not in answer or y not in answer for x, y in apart)):
            print(name, "无恰好推出此组的外给资料")
            return
        def take(table):
            return {x for x in table if any(s <= answer for s in table[x])}
        givens, model = take(base), take(lab)
        require(givens <= model and model & signed(typed) == answer, "回读结果不符")
        check_record(atoms, full, set(map(var, model)))
        print(name, "外给资料，不重复同参和受诊者", sorted(givens-fixed), "联合模型", sorted(model))

    free = domain - signed(typed)
    selectors = {x for x in free if atoms[abs(x)][0] == "scope"}
    for name, menu in (("原域", domain), ("不预填类", free), ("另不预填作用域", free-selectors)):
        seed = {z: [frozenset([z])] for z in menu & back}
        seed.update({z: [frozenset()] for z in fixed & back})
        support = saturate(seed, laws, cone, lambda s: legal(atoms, s))
        paths = {x: sorted((s for s in support[x] if possible(s)), key=lambda s: (len(s), sorted(s)))
                 for x in signed(typed)}
        if menu == free:
            largest = paths
        up, apart = bounds(paths)
        base, lab = generate(laws, active, atoms, options, typed, fixed, paths, up, apart, detail)
        realize(name, base, lab, up, apart)
        incl = [(x, y) for x in sorted(up) for y in sorted(up[x] - {x})]
        positive = sorted(x for x in up if x > 0)
        arrows = [(x, y) for x, y in incl if min(x, y) > 0]
        splits = [(x, y) for x, y in apart if min(x, y) > 0]
        require(all(y > 0 for x, y in incl)
                and not any((y, x) in incl for x, y in incl), "只看正侧须重新投影")
        print(name, "域", len(menu), "极小支持", sum(len(support[x]) for x in paths),
              "可行", sum(map(len, paths.values())), "生成条件", sum(map(len, lab.values())))
        print("有正例", len(positive), "有明否", len(up)-len(positive),
              "肯定组合", count(positive, arrows, splits), "带号组合", count(up, incl, apart))
        print("包含", len(arrows), "相斥", len(splits), "四格齐",
              size(len(positive))-len(arrows)-len(splits),
              "单空", len(positive)*(len(typed)-len(positive)), "双空", size(len(typed)-len(positive)))
        if detail:
            print("可推出", sorted(up), "包含", incl, "互斥", apart)

    # 允许外给任意作用域子集。最大菜单得必要条件，最小菜单造回全部答案。
    # 夹在两者之间的菜单也适用同一生成法。TOPIC 始终固定。
    controls = (5673, 51042, 30935)
    require([atoms[x] for x in controls] == [["scope", s] for s in ("暑", "纯热不兼湿", "疟病")]
            and len(selectors - {TOPIC}) == 10340, "作用域表有变")
    for bits in product((0, 1), repeat=3):
        on = {x for x, b in zip(controls, bits) if b}
        def remove(off):
            return {x: [s for s in ps if s.isdisjoint(off)] for x, ps in largest.items()}
        upper, exclusions = bounds(remove(set(controls) - on))
        lower = remove(selectors - on)
        base, lab = generate(laws, active, atoms, options, typed, fixed, lower, upper, exclusions, False)
        arrows = [(x, y) for x in upper for y in upper[x] if x != y]
        n = count(upper, arrows, exclusions)
        k = sum(bits[1:])
        require(n == (512*(1 + 2**(2+k)) if bits[0] else 256*(2 + 6*2**k)),
                ("恢复范围有变", bits))
        print("三个作用域", bits, n, "带号答案", "禁配", exclusions)
        realize(str(bits), base, lab, upper, exclusions)


def main(g, args):
    scope, ids, fixed, full, groups = inspect(g)
    p = g["program"]
    atoms = p["atoms"]
    constants = {abs(x) for x in fixed}
    table = simplify(full, fixed)
    require(not constants & groups["names"] and
            all(abs(t)//2 not in constants for c in table for t in c), "常量保留错误")
    groups["all"] = scope - constants
    if args.pair:
        x, y = args.pair
        require(x != y and {x, y} <= groups["all"], "请输入两个不同的活动非常量原子号")
        print("同参公共项含受诊者", sorted(fixed), x, atoms[x], y, atoms[y])
        print("九格", Cells(atoms, table).lookup(x, y, True))
        return
    cells = Cells(atoms, table)
    forced(p, ids, fixed, full, groups["classes"], args.detail,
           None if args.answer is None else set(args.answer), cells)
    width(table, scope, full, atoms, p["laws"], groups, args.rows, args.detail)
    if not args.compact:
        result = cells.exceptions(groups["all"], table, constants)
        pair_report(groups, result, args.list, atoms)


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--pair", type=int, nargs=2, help="单查任意两个非常量的原表取值，含模型或反证")
    ap.add_argument("--answer", type=int, nargs="*", help="给定 50 类中恰好成立的正负项，逆求输入与模型")
    ap.add_argument("--detail", action="store_true", help="列出全部可推出项、极小支持和下界反例")
    ap.add_argument("--compact", action="store_true", help="只复算可推出域及投影，跳过全表逐对关系")
    ap.add_argument("--list", choices=["classes", "contexts", "names", "all"],
                    help="逐对列出有取值限制的原子")
    ap.add_argument("--rows", choices=["classes", "contexts", "names"], help="打印投影后全部非肯否约束")
    with DATA.open("rb") as f, mmap(f.fileno(), 0, access=ACCESS_READ) as data:
        start = data.find(MARK)
        require(start >= 0, "正式数据没有全局分区")
        main(joined(Sections(data, (), start+len(MARK), len(data)-2)), ap.parse_args())
