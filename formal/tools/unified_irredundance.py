"""有据联合完整表。只读核对原律、单层共用关系与输入可补性的最小表示。"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import combinations, product
from mmap import ACCESS_READ, mmap
from pathlib import Path

from global_conflicts import legal, relevant
from global_document import MARK, Sections
from global_ledger import require
from global_math import CONFIGS
from global_solver_archive import Rows

DATA = Path(__file__).resolve().parents[2] / "data" / "medical-harness.json"
MASK = 1 << CONFIGS.index("joint")


def conflict(values):
    if 0 in values:
        return 0
    return next((x for x in values if x > 0 and -x in values), None)


class Table:
    """律号与分项、反证组号分开。保留零号律，空后件另以原子 0 表示。"""

    def __init__(self, g):
        program, named = g["program"], g["naming"]
        self.atoms = program["atoms"]
        self.origin = program["laws"] + named["laws"]
        self.profile = named["profiles"]["joint"]
        self.record = g["label_boundaries"]["profiles"]["joint"]
        self.fixed = set(self.record["fixed"])
        self.shared = set(g["instantiation"]["shared_atoms"])
        self.topic = self.record["topic"]
        self.inputs = program["inputs"]
        clinical = named["clinical"]["profiles"]["joint"]
        self.personal = set(clinical["columns"])
        require(clinical["topic"] == self.topic and self.fixed == set(clinical["common"]) ==
                set(g["instantiation"]["profiles"]["joint"]["shared"]["forced_or_selected"]),
                "规定输入、受诊者或共同量有变")
        self.body = [tuple(b) for b, *_ in self.origin]
        self.head = [h for _, h, *_ in self.origin]
        active = [j for j, (_, _, _, refs) in enumerate(self.origin)
                  if any(v & MASK for v in refs.values())]
        self.all = set(active)
        require(len(active) == 53382 and active == self.profile["active"] and
                len(program["laws"]) == named["offset"] and len(named["laws"]) == 27,
                "表版本或有据联合配置有变")
        self.domain, _, _, cone = relevant(self.origin, active)
        self.cone = set(cone)
        self.order = {j for j in active if "strict_order" in self.origin[j][3]}
        self.common = {j for j in active if self.head[j] in self.fixed}
        self.choices = {o["denial"]: o for o in program["options"]
                        if o["operator"] == "any" and o["mask"] & MASK}
        self.triggers = defaultdict(list)
        for j, o in self.choices.items():
            require(j in self.all and not self.head[j] and
                    set(self.body[j]) == {o["trigger"], *(y for _, y in o["members"])},
                    ("析取拒绝律改变", j))
            self.triggers[o["trigger"]].append(o["members"])
        require((len(self.fixed), len(self.common), len(self.choices), len(self.order)) ==
                (34, 46, 111, 7) and all(not legal(self.atoms, set(self.body[j])) for j in self.order),
                "背景改变")
        self.fan, self.partial, self.anchor, self.producer = (defaultdict(list) for _ in range(4))
        degree = Counter(x for j in active for x in self.body[j])
        for j in active:
            require(self.body[j] and 0 not in self.body[j], ("空前件", j))
            self.producer[self.head[j]].append(j)
            for x in self.body[j]:
                self.fan[x].append(j)
                if j in self.cone:
                    self.partial[x].append(j)
            # 与推导队列独立，每条律只在最少出现的前件下回查一次。
            self.anchor[min(self.body[j], key=degree.get)].append(j)
        for o in self.choices.values():
            for x, y in o["members"]:
                require(x not in self.triggers and all(y in self.body[j] for j in self.fan.get(x, ())),
                        ("补入成员可能改变其余判断", x))

    def close(self, seeds, skip=(), keep=None, small=False):
        fan = self.partial if small else self.fan
        todo, values, trail = list(seeds), set(seeds), []
        while todo:
            for j in fan.get(todo.pop(), ()):
                h = self.head[j]
                if h in values or j in skip or (keep is not None and j not in keep):
                    continue
                if values.issuperset(self.body[j]):
                    values.add(h)
                    todo.append(h)
                    trail.append(j)
        return values, trail

    def reason(self, seeds, skip=(), keep=None, target=None):
        """只保留反证或所求后件所必需的有向步骤。返回 None 表示没有推得。"""
        val, path = self.close(seeds, skip, keep, small=target is None)
        bad = conflict(val)
        if bad is None and target not in val:
            return None
        goals = {bad, -bad} if bad is not None else {target}
        steps = []
        for j in reversed(path):
            if self.head[j] in goals:
                goals.remove(self.head[j])
                goals.update(self.body[j])
                steps.append(j)
        require(set(seeds) >= goals, "证明溯源失败")
        steps.reverse()
        self.replay(seeds, steps, target)
        return tuple(steps)

    def replay(self, seeds, steps, target=None):
        val = set(seeds)
        for j in steps:
            require(j in self.all and val.issuperset(self.body[j]) and 0 not in val,
                    ("路径越界、缺前件或拒绝后继续", j))
            val.add(self.head[j])
        require(target in val or conflict(val) is not None, ("未得所求", steps))

    def check(self, values, skip=(), background=False, choices=False):
        """回代全部生效律。既未赋正也未赋负仍是允许的。"""
        require(conflict(values) is None, "同项相反或空后件")
        for x in values:
            for j in self.anchor.get(x, ()):
                if self.head[j] not in values and j not in skip and values.issuperset(self.body[j]):
                    raise ValueError(("反模型违反其他律", j))
            if choices:
                for pairs in self.triggers.get(x, ()):
                    require(any(a in values and b not in values for a, b in pairs), ("析取无见证", x))
        if background:
            require(legal(self.atoms, values) and
                    {x for x in values if abs(x) in self.shared} == self.fixed,
                    "时点、先后、方本或共同量不符")

    def realize(self, values, skip=(), avoid=None, background=True):
        val = values | self.fixed if background else values.copy()
        for t in sorted(val.intersection(self.triggers)):
            for pairs in self.triggers[t]:
                if not any(a in val and b not in val for a, b in pairs):
                    choices = [a for a, b in pairs if b not in val and -a not in val and a != avoid]
                    require(choices, ("无法补入析取成员", t))
                    val.add(choices[0])
        require(avoid not in val, ("反例意外满足后件", avoid))
        self.check(val, skip, background, True)
        return val

    def model(self, xs, skip=()):
        val, _ = self.close(xs, skip)
        require(set(xs) <= val, "丢失外给项")
        if set(skip) & self.choices.keys():
            val |= self.fixed
            self.check(val, skip, True)
            return val
        return self.realize(val, skip)

    def prescribed(self, args):
        ids = set(self.profile["mandatory"].values())
        require(len(ids) == 10134, "规定列有变")
        columns, sources, unique = [], {}, set()
        extra = 0
        for i in sorted(ids):
            xs = set(self.inputs[i])
            if i in self.personal:
                xs.add(self.topic)
            require(xs <= self.domain and legal(self.atoms, xs), ("规定列越界", i))
            seed = xs | self.fixed
            v, _ = self.close(seed)
            first = self.realize(v)
            second = v.copy()
            for tr in v.intersection(self.triggers):
                for pairs in self.triggers[tr]:
                    second.add(next(x for x, y in pairs if y not in v and x not in first - v))
            self.check(second, background=True, choices=True)
            require(first & second == v, ("另有闭包外必取项", i))
            columns.append((seed, v))
            extra += len(v - seed)
            for h in v - seed:
                ways = tuple(j for j in self.producer[h] if v.issuperset(self.body[j]))
                if ways not in sources:
                    # 同时撤掉能直接提供该项的各律，保住其余全部给定和其余生效律。
                    witness = self.realize(v - {h}, ways, h)
                    if args.law in ways:
                        print("规定列", i, "撤", ways, "可以缺", h, "见证", sorted(witness))
                    sources[ways] = i
                if len(ways) == 1:
                    unique.add(ways[0])
        pairs = sorted(ways for ways in sources if unique.isdisjoint(ways))
        require((extra, len(unique), pairs) ==
                (39607, 38879, [(23488, 28980), (35800, 53757), (53416, 53417)]),
                "规定列给证与后件改变")
        variants = [frozenset(group) for group in product(*pairs)]
        for pick in variants:
            keep = unique | pick
            require(all(self.close(seed, keep=keep)[0] == v for seed, v in columns),
                    "保留一组给证后发生环依赖或漏推")
        print("同一组共同量下重新补全规定列", len(ids), "非给定必然后件位置", extra,
              "必取", len(unique), "另各留一", pairs, "共", len(variants), "种最少表")
        if args.list:
            print("规定列必取律及原输入号", [(j, sources[(j,)]) for j in sorted(unique)])
        return unique, variants


def original(t, args):
    """先在全表逐撤，再对每种保留方案同时重放全部被省律。"""
    optional, examples = set(), {}
    for j in sorted(t.all):
        v, _ = t.close(t.body[j], (j,))
        if conflict(v) is not None or t.head[j] in v:
            optional.add(j)
            continue
        t.check(v, (j,))
        if j not in t.choices:
            t.realize(v, (j,), t.head[j], background=False)
            if j not in t.order and j not in t.common:
                t.realize(v, (j,), t.head[j])
        if j == args.law:
            print("仅违该律的有号赋值", sorted(v))
    def proof(j, drop):
        return t.reason(t.body[j], skip=drop, target=t.head[j])
    pair = {j for j in optional if proof(j, optional) is None}
    require(pair == {23488, 28980} and len(optional) == 134, "互换范围改变")
    for keep in sorted(pair):
        drop = optional - {keep}
        examples = {j: proof(j, drop) for j in sorted(drop)}
        require(all(steps and not set(steps) & drop for steps in examples.values()),
                "删律后推论没有共同保留")
        j, = pair - {keep}
        print("互换", j, examples[j])
        if j == args.law:
            print("该律可由", examples[j], "恢复")
    witness, _ = t.close(t.body[min(pair)], pair)
    require(all(witness.issuperset(t.body[j]) and t.head[j] not in witness for j in pair),
            "双撤反模型不符")
    t.check(witness, pair)
    t.realize(witness, pair, t.head[min(pair)])
    require(not optional.intersection(t.order | t.common | t.choices.keys()) and
            len(t.order | t.common | t.choices.keys()) == 164, "背景与个别可撤项交叠")
    vacuous = [j for j, path in examples.items() if t.head[j] not in {t.head[k] for k in path}]
    require(vacuous == [27001], "空前件结论有变")
    print("个别可撤", len(optional), "共同可撤", len(examples), "前件自相抵触", vacuous,
          "证明长度", sorted(Counter(map(len, examples.values())).items()))
    for j, path in examples.items():
        if args.list or j == args.law:
            print("重放", j, t.origin[j], "所用律", path)
    return t.all - examples.keys()


def test_family(t, base):
    """可满足前件取最小模型并只挖去一项。无解前件另取单撤模型。"""
    by_body, cells, dead = defaultdict(dict), defaultdict(dict), {}
    for j in sorted(base):
        b, h = t.body[j], t.head[j]
        require(h not in by_body[b], ("重复边", j))
        by_body[b][h] = j
    drop = t.all - base
    for b, heads in by_body.items():
        c, _ = t.close(b)
        if conflict(c) is not None:
            for j in heads.values():
                w, _ = t.close(b, skip=drop | {j})
                require(t.head[j] not in w, ("无解支撤律失败", j))
                t.check(w, drop | {j})
                dead[j] = w
            continue
        t.check(c)
        row = cells[frozenset(c)]
        for h, j in heads.items():
            w = c - {h}
            require(w.issuperset(b) and h in c and h not in row, ("挖去后件未隔离", j))
            t.check(w, drop | {j})
            row[h] = j
    for i, v in dead.items():
        require(all(not v.issuperset(t.body[j]) for j in dead if i != j),
                ("两条无解支反例的交集不满足全表", i))
    n = sum(map(len, cells.values()))
    require((len(base), n, len(dead)) == (53249, 53060, 189), "分离反例数改变")
    print("任意同词表单后件重写的下界", len(base), "可补反例", n, "无解前件", len(dead),
          "不同后件", len({h for r in cells.values() for h in r}))
    return by_body, cells, dead


def rectangles(support):
    """至少两行两列。两列的共同行集取交，得到任意多列的共同行集。"""
    pairs = defaultdict(set)
    for b, hs in support.items():
        for pair in combinations(sorted(hs), 2):
            pairs[pair].add(b)
    rows = {frozenset(bs) for bs in pairs.values() if len(bs) >= 2}
    todo, seen = list(rows), defaultdict(list)
    while todo:
        r = todo.pop()
        for b in r:
            for q in seen[b]:
                z = r & q
                if len(z) >= 2 and z not in rows:
                    rows.add(z)
                    todo.append(z)
            seen[b].append(r)
    for bs in rows:
        yield bs, frozenset.intersection(*(support[b] for b in bs))


def match(cells):
    """每格只能使用本行或本列，增广路给出互不重复的分配。"""
    owner = {}
    def seat(edge, seen):
        for place in enumerate(edge):
            if place not in seen:
                seen.add(place)
                if place not in owner or seat(owner[place], seen):
                    owner[place] = edge
                    return True
        return False
    ok = all(seat(e, set()) for e in cells)
    if ok:
        require(set(owner.values()) == set(cells) and len(owner) == len(cells) and
                all(v == edge[k] for (k, v), edge in owner.items()), "行列分配有误")
    return ok


def factor(t, rows, cells, dead, args):
    """上界只用实际同前件同后件的格。下界容许任意重写和重叠。"""
    counts = Counter(h for cols in rows.values() for h in cols)
    support = {b: frozenset(h for h in cols if counts[h] > 1) for b, cols in rows.items()}
    blocks = []
    for bs, hs in rectangles(support):
        gain = len(bs) * len(hs) - len(bs) - len(hs)
        if gain > 0:
            js = frozenset(rows[b][h] for b, h in product(bs, hs))
            blocks.append((gain, tuple(sorted(bs)), tuple(sorted(hs)), js))
    usage = Counter(j for _, _, _, js in blocks for j in js)
    selected, used, discount = [], set(), set()
    for gain, bs, hs, js in sorted(blocks, reverse=True):
        if used.intersection(js):
            continue
        selected.append((bs, hs))
        used |= js
        # 先试把不重叠的格分给其端点。余下格不计入下界，随后独立核对。
        paid = []
        for edge in sorted(product(bs, hs), key=lambda e: (usage[rows[e[0]][e[1]]], e)):
            if match(paid + [edge]):
                paid.append(edge)
            else:
                discount.add(rows[edge[0]][edge[1]])
        if args.list or args.law in js:
            print("共用", sorted(js), bs, "推出", hs, "省", gain)
    require(used == {rows[b][h] for bs, hs in selected for b, h in product(bs, hs)},
            "共用层未恢复原边")
    left, right = sum(len(bs) for bs, _ in selected), sum(len(hs) for _, hs in selected)
    direct = sum(map(len, rows.values())) - len(used)
    cost = direct + left + right
    paid = {v: {h for h, j in cols.items() if j not in discount} for v, cols in cells.items()}
    # 与上界分开。只按完整赋值 v 是否含有某个后件决定是否可以同用。
    # 单出现端点可以分配给自身。剩余任意块都是某个下列最大块的子图。
    freq = Counter(h for cols in paid.values() for h in cols)
    repeat = {h for h, n in freq.items() if n > 1}
    allowed = {v: v & repeat for v, cols in paid.items() if len(cols & repeat) >= 2}
    checks = 0
    for vs, hs in rectangles(allowed):
        edges = [(v, h) for v in vs for h in paid[v] & hs]
        require(match(edges), ("语义下界的行列分配失败", sorted(hs)))
        checks += 1
    require(cost == len(dead) + sum(map(len, paid.values())) == 53015, "上下界未合")
    print("正节省候选", len(blocks), "取用", len(selected), "覆盖格", len(used),
          "直写", direct, "输入", left, "输出", right, "最少", cost, "下界核对最大块", checks)


def split_rows(t, base):
    """把原前件无重复地分在入口和出口。相同出口出现两次才可能节省。"""
    index, rows = defaultdict(list), defaultdict(dict)
    for j in sorted(base):
        index[t.head[j]].append(j)
    require(len(index[33495]) == 1, "互换律的后件还可另用")
    for h, ids in index.items():
        for j, k in combinations(ids, 2):
            same = sorted(set(t.body[j]).intersection(t.body[k]))
            for n in range(len(same) + 1):
                for z in combinations(same, n):
                    for i in (j, k):
                        b = tuple(x for x in t.body[i] if x not in z)
                        rows[b][z, h] = i
    return rows


def components(blocks):
    groups = []
    for cells in blocks:
        here, rest = {cells}, []
        for group in groups:
            if any(cells & ids for ids in group):
                here |= group
            else:
                rest.append(group)
        groups = rest + [here]
    return [sorted(group, key=sorted) for group in groups]


def discounts(orders, group, gain):
    """试排计数格。顺序只用于找证书，成功后另核该组件的每种分拆。"""
    ids = sorted(frozenset.union(*group))
    shapes = [order for order in orders if set(order).intersection(ids)]
    index = {j: [e for e in shapes if j in e] for j in ids}
    def fits(paid, family):
        return all(match([edge[j] for j in edge.keys() & paid]) for edge in family)
    for step in range(len(ids)):
        seq = sorted(ids, key=lambda j: len(index[j])) if step == 0 else [
            ids[i] for i in sorted(range(len(ids)), key=lambda k: k * step % len(ids))]
        paid = set()
        for j in seq:
            if fits(paid | {j}, index[j]):
                paid.add(j)
        if len(ids) - len(paid) == gain and fits(paid, shapes):
            return set(ids) - paid
    raise ValueError(("条件共用上界与下界未合", ids))


def conditioned(t, base, args):
    rows = split_rows(t, base)
    support = {b: frozenset(terms) for b, terms in rows.items() if len(terms) > 1}
    blocks, orders, n = {}, {}, 0
    for bs, hs in rectangles(support):
        if len(bs) * len(hs) <= len(bs) + len(hs):
            continue
        n += 1
        edges = {rows[b][h]: (b, h) for b, h in product(bs, hs)}
        require(len(edges) == len(bs) * len(hs), "同一格重复计费")
        shape = (frozenset(frozenset(rows[b][h] for h in hs) for b in bs),
                 frozenset(frozenset(rows[b][h] for b in bs) for h in hs))
        orders[shape] = edges
        # 相同格可有不同拆法，取用入口和出口总数最少者。下界仍查每种形状。
        ids = frozenset(edges)
        plan = len(bs) + len(hs), tuple(sorted(bs)), tuple(sorted(hs))
        blocks[ids] = min(blocks.get(ids, plan), plan)
    selected, discount = [], set()
    for group in components(blocks):
        def saving(chosen):
            return len(set().union(*chosen)) - sum(blocks[k][0] for k in chosen)
        # 只在构造上界时先试最大块。下界也覆盖任意裁小、重复及交叠。
        take = max((ls for m in range(len(group) + 1) for ls in combinations(group, m)), key=saving)
        selected.extend(take)
        discount |= discounts(orders.values(), group, saving(take))
    covered, starts, ends = set(), 0, 0
    for ids in selected:
        _, bs, hs = blocks[ids]
        starts += len(bs)
        ends += len(hs)
        for b, (z, h) in product(bs, hs):
            j = rows[b][z, h]
            require(j in base and set(b).isdisjoint(z) and set(b).union(z) == set(t.body[j])
                    and t.head[j] == h, ("条件共用不能恢复原支", j))
            covered.add(j)
        if args.list or args.law in ids:
            print("条件共用", sorted(ids), bs, "接局部条件与后件", hs)
    direct = len(base - covered)
    require(direct + starts + ends == len(base - discount) == 52913, "条件共用未达到下界")
    print("条件共用候选", n, "形状", len(orders), "格集", len(blocks), "取用", len(selected),
          "覆盖格", len(covered), "直写", direct, "输入", starts, "输出", ends,
          "按原支分拆最少", direct + starts + ends)


def minimal_paths(t, xs, required):
    """已知必取律的代价记零。找到一条证明后，另一极小解至少漏掉其中一律。"""
    seen, found = set(), set()
    def visit(skip):
        if skip in seen:
            return
        seen.add(skip)
        path = t.reason(xs, skip)
        if path is None:
            return
        need = set(path) - required
        for j in sorted(need):
            if t.reason(xs, (j,), need | required) is not None:
                need.remove(j)
        proof = t.reason(xs, keep=need | required)
        require(proof is not None and set(proof) - required == need, "未得到余下证明")
        found.add(tuple(sorted(need)))
        for j in need:
            visit(skip | {j})
    visit(frozenset())
    return tuple(sorted(found))


class Projection:
    """沿用已验收的极小输入覆盖，不拿原先选取的某一证明当成唯一证明。"""

    def __init__(self, t, patient):
        self.t, self.patient = t, patient
        self.mandatory, self.pending = {}, []
        self.n = 0

    def visit(self, k, inputs, path):
        t = self.t
        xs = inputs | {t.topic} if self.patient else inputs
        self.n += 1
        for j in path:
            if j in self.mandatory or t.reason(xs, skip=(j,)) is not None:
                continue
            # 小表只用来搜索。每个不可省结论都回代完整表，包括所有与冲突无关的律。
            t.model(xs, (j,))
            self.mandatory[j] = (k, xs)
        if any(j not in self.mandatory for j in path):
            self.pending.append((k, xs, path))

    def finish(self, args):
        t, must = self.t, set(self.mandatory)
        groups, cases = Counter(), {}
        for k, xs, path in self.pending:
            if must.issuperset(path) or t.reason(xs, keep=must) is not None:
                continue
            ways = minimal_paths(t, xs, must)
            require(ways and () not in ways, ("没有覆盖余下反证", k))
            groups[ways] += 1
            cases.setdefault(ways, (k, xs))
        # 每组代表输入逐个打断全部方案。完整余表相容，故不可能另有未列的替代。
        occupied = must.copy()
        count = Counter({len(must): 1})
        for ways, n in sorted(groups.items()):
            k, xs = cases[ways]
            for cut in product(*ways):
                t.model(xs, cut)
            for package in ways:
                require(occupied.isdisjoint(package), "交叠时不能相乘")
                occupied.update(package)
            next_count = Counter()
            for size, number in count.items():
                for package in ways:
                    next_count[size + len(package)] += number
            count = next_count
            print("保留其一", ways, "涉及输入", n, "代表原号", k)
        require(must & t.choices.keys() == {11759} and
                not (occupied - must) & t.choices.keys(), "真析取与投影阻碍交叠改变")
        expected = ((67682, 668, {674: 16, 675: 32, 676: 16}) if self.patient
                    else (208983, 680, {682: 1, 683: 2, 684: 1}))
        require((self.n, len(must), dict(count)) == expected, "边界、必取或极小子表改变")
        print("固定受诊者" if self.patient else "原外给域", self.n, "必取律", len(must),
              "极小表条数及表数", sorted(count.items()), "另保真析取时最少", min(count) - 1)
        if args.list:
            print("逐律单撤相容的原号", sorted((j, k) for j, (k, _) in self.mandatory.items()))
        j = args.law
        if j in must:
            k, xs = self.mandatory[j]
            print("必取律", j, "原号", k, "输入", sorted(xs), "单撤赋值", sorted(t.model(xs, (j,))))
        elif j is not None:
            print("可替换" if j in occupied else "不在任何极小表中", j)
        return must - self.t.choices.keys(), list(groups)


def join_required(t, prescribed, must, groups):
    required, choices = prescribed
    common = required | must
    leftovers = {frozenset.union(pick, *map(frozenset, packages)) - common
                 for pick in choices for packages in product(*groups)}
    keep = [s for s in leftovers if not any(v < s for v in leftovers)]
    sizes = Counter(len(common) + len(s) for s in keep)
    require(dict(sizes) in ({39457: 4}, {39449: 64}) and common <= t.all,
            "规定列与可补性合用的范围有变")
    print("再保规定列全部正向必然后果，条数及表数", sorted(sizes.items()))


def positive(t, base, projection, groups, patient, args):
    """在已保可补性的基础上保留所有正向问题。明否原子也能参加正向组合。"""
    common = t.fixed | ({t.topic} if patient else set())
    mandatory = set(projection)
    def verify_target(j, skip):
        h = t.head[j]
        # 直接给前件，或给它的一个产生式。仅用于找证据，不由搜索失败判可省。
        seeds = [[(x,)] if x in t.domain or x in common else
                 [t.body[k] for k in t.producer.get(x, ())] for x in t.body[j]]
        for terms in product(*seeds):
            xs = set().union(*terms) | common
            if not xs - common <= t.domain or not legal(t.atoms, xs):
                continue
            v, _ = t.close(xs, skip)
            if h in v or not v.issuperset(t.body[j]) or conflict(v) is not None:
                continue
            full, _ = t.close(xs)
            if conflict(full) is not None:
                continue
            t.realize(full)
            counter = t.realize(v, skip, h)
            require(h in full and xs <= counter, ("未见原表与省表的差别", j))
            if args.law in skip:
                print("正向区别", sorted(xs - t.fixed), "所需", h, "撤律", skip, "见证", sorted(counter))
            return True
        return False
    for j in sorted(base - t.common - mandatory):
        if t.head[j] and verify_target(j, (j,)):
            mandatory.add(j)
    liver = (23488, 28980)
    require(verify_target(liver[0], liver), "肝传脾双撤例不符")
    pairs = [liver]
    for ways in groups:
        options = [set(a) - mandatory for a in ways]
        if all(options):
            require(len(options) == 2 and all(len(z) == 1 for z in options), "需复核择一组")
            pairs.append(tuple(sorted(set.union(*options))))
    require(len(set().union(*pairs) - mandatory) == 2 * len(pairs) and
            (len(mandatory), len(pairs)) == ((53043, 6) if patient else (53055, 2)),
            "不可替代见证数改变")
    # 可补时原拒绝律已在完整模型中成立，因而在它的任一子集也成立。
    # 对各条未保留的正向律，从最小闭包中的前件来源重新证明其后件。
    dormant = set()
    for pick in product(*pairs):
        keep = mandatory | set(pick)
        require(projection <= keep and all(any(set(a) <= keep for a in w) for w in groups),
                "可补性没有保住")
        for j in t.all - keep:
            h = t.head[j]
            if not h or h in common:
                continue
            b = set(t.body[j]) | common
            if t.reason(b, keep=keep, target=h) is not None:
                continue
            # 非外给亦非固定的项只能从本次的已选推论取得。
            for x in set(t.body[j]) - t.domain - common:
                parents = [k for k in t.producer.get(x, ()) if k in keep]
                if all(t.reason(b.union(t.body[k]), keep=keep, target=h) is not None for k in parents):
                    if not parents:
                        dormant.add(j)
                    break
            else:
                raise ValueError(("未证给定域内可省", j))
    require(dormant == set(range(53314, 53319)), "难经假例触发范围改变")
    print("正向问题必取", len(mandatory), "最少", len(mandatory) + len(pairs),
          "另各留一", pairs, "无入口", sorted(dormant))
    if args.list:
        print("不属正向必取", sorted(t.all - mandatory))


def projections(t, base, prescribed, args):
    full, person = Projection(t, False), Projection(t, True)
    chosen = set(t.record["patient"])
    for k, (row, path, _) in enumerate(Rows(t.record["cores"], ("facts", "laws", "witnesses"))):
        xs = set(row)
        require(xs <= t.domain and legal(t.atoms, xs) and set(path) <= t.cone, ("外给或路径越界", k))
        t.replay(xs, path)
        full.visit(k, xs, path)
        if k in chosen:
            person.visit(k, xs, path)
    for case in (full, person):
        must, groups = case.finish(args)
        join_required(t, prescribed, must, groups)
        positive(t, base, must, groups, case.patient, args)


def examples(t):
    """合用的输出只在完整前件下同取。另核下法的两个旧键对同次禁令的影响。"""
    for x in (36412, 36414, 36417):
        require(t.model({x}) == t.fixed | {x, 2503, 33957}, ("三家没有分开", x))
    for xs, yes, no in [({5556}, 5555, 5553), ({48727}, 33957, 49497),
                        ({1469, 38623}, 40696, 37037), ({5533, 35651}, 38162, 38622)]:
        v = t.model(xs)
        require(xs <= t.domain and yes in v and no not in v, ("区分例改变", xs))
    require(t.body[53681] == (16562, 37037) and not t.head[53681] and
            t.atoms[40696] == ["advised", "act", "下之"] and
            t.atoms[37037] == ["advised", "act", "下"] and
            t.atoms[16562] == ["forbidden", "act", "下"], "下法语气改变")
    for patient, expected in ((False, (2, 6, 136)), (True, (2, 70, 72))):
        counts = Counter()
        for i, j in product(t.producer[40696], t.producer[16562]):
            xs = set(t.body[i] + t.body[j])
            if patient:
                xs.add(t.topic)
            if not xs <= t.domain or not legal(t.atoms, xs):
                counts[0] += 1
                continue
            v, _ = t.close(xs)
            if conflict(v) is not None:
                t.reason(xs, target=0)
                counts[1] += 1
                continue
            t.realize(v)
            require({40696, 16562} <= v and 37037 not in v and
                    (v | {37037}).issuperset(t.body[53681]), ("下法对应试验失败", i, j))
            counts[2] += 1
        require(tuple(counts[i] for i in range(3)) == expected, "下法对照改变")
        print("下法前件对照，固定受诊者", patient, "越域、原冲突、同次对齐后新增冲突", expected)


def run(g, args):
    t = Table(g)
    if args.law is not None:
        require(args.law in t.all, "给出有据联合完整表中的生效律号")
        print("原律", args.law, t.origin[args.law])
    examples(t)
    prescribed = t.prescribed(args)
    base = original(t, args)
    factor(t, *test_family(t, base), args)
    conditioned(t, base, args)
    projections(t, base, prescribed, args)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--law", type=int, help="显示指定律号的反模型、重放或输入证据")
    parser.add_argument("--list", action="store_true", help="逐列可省律、共用格及必取律的证据索引")
    args = parser.parse_args()
    with DATA.open("rb") as f, mmap(f.fileno(), 0, access=ACCESS_READ) as doc:
        start = doc.find(MARK)
        require(start >= 0 and doc[-3:] == b'}}\n', "统一导出分区改变")
        run(Sections(doc, (), start + len(MARK), len(doc) - 2), args)


if __name__ == "__main__":
    main()
