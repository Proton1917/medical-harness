"""从有据联合表重建全部分书闭包。每个二进制位只代表同一列。
按有号原子传递时求紧界，另验把阳明四候的共同前件放到首次汇合时的构造。
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict, deque
from itertools import product
from pathlib import Path
import mmap

from global_closure import accepted
from global_conflicts import legal, relevant
from global_document import MARK, Sections
from global_instantiation import _boundary
from global_ledger import require
from global_math import BOOKS
from global_named import joined
from global_solver_options import _fan, _options, _structure
from global_witness import expand
from unified_projection import package

DATA = Path(__file__).resolve().parents[2] / 'data' / 'medical-harness.json'
CUE = (721, 31900, -33774, 38031)
SIGNS = (33721, 23592, 1469, 3515)
COMMON = 33495
COUNT = getattr(int, 'bit_count', lambda n: bin(n).count('1'))


def read():
    """按交付分区读取，不展开冲突档案。不在原文件写入任何内容。"""
    with DATA.open('rb') as f, mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as m:
        g = joined(Sections(m, (), m.find(MARK) + len(MARK), len(m) - 2))
        p = g['program']
        cols, prog, archived = expand(g, 'joint')
        shared = g['instantiation']['profiles']['joint']['shared']
        fixed = set(shared['forced_or_selected'])
        require(shared['extension'] and _boundary(p) == set(g['instantiation']['shared_atoms']),
                '共同量边界或原见证有变')
        cells = {}
        for b in BOOKS:
            require(list(accepted(p['laws'], 'joint', {b})) == g['local'][b]['active'],
                    ('分书生效表', b))
            cells[b] = package(g, 'joint', b)[:3]
        return p, fixed, cells, cols, prog['inputs'], archived


def mask_union(bits):
    out = 0
    for item in bits:
        out |= item
    return out


def fired(d, keys):
    it = iter(keys)
    value = d.get(next(it), 0)
    for x in it:
        if not value:
            return 0
        value &= d.get(x, 0)
    return value


def columns(rows, fixed=()):
    out = defaultdict(int)
    for i, xs in enumerate(rows):
        for x in xs:
            out[x] |= 1 << i
    out.update(dict.fromkeys(fixed, (1 << len(rows)) - 1))
    return dict(out)


def add(to, data):
    for x, bits in data.items():
        if bits:
            to[x] = to.get(x, 0) | bits


def missing(left, right):
    return mask_union(bits & ~right.get(x, 0) for x, bits in left.items())


def weight(data):
    return sum(map(COUNT, data.values()))


def restrict(data, scope):
    return {x: bits for x, bits in data.items() if abs(x) in scope}


class Audit:
    def __init__(self):
        self.p, self.fixed, cells, self.cols, self.inputs, self.archive = read()
        self.laws, self.atoms = laws, atoms = self.p['laws'], self.p['atoms']
        self.active = ids = self.archive['active']
        self.external = relevant(laws, ids)[0]
        self.shared = _boundary(self.p)
        options, _, blocks = _options(self.p, 'joint', ids, None)
        _structure(self.p, ids, options, blocks)
        self.options = list(options.values())
        require((len(ids), len(self.external), len(self.cols), len(self.fixed), len(self.shared),
                 len(self.options)) == (53382, 20456, 10134, 34, 40, 111) and
                ids == list(accepted(laws, 'joint')), '基线改变')
        require(all(laws[j][0] and all(laws[j][0]) for j in ids), '空前件或拒绝充当前件')
        require(not {abs(x) for x in self.external} & self.shared and
                not set(blocks) & self.shared and
                not any(-x in blocks for x in self.fixed) and
                all(atoms[x][0] not in ('time', 'before', 'formulation') for x in blocks),
                '共同量、时间或方本受可选项干扰')
        self.scopes, self.owners, self.tables = {}, defaultdict(set), {}
        for b, (scope, here, opts) in cells.items():
            self.scopes[b] = scope
            self.tables[b] = _fan(laws, [j for j in here if laws[j][1]])
            require(opts == [o for o in self.options if o['source'].startswith(b)],
                    ('析取归属', b))
            for j in here:
                body, h = laws[j][:2]
                require(all(abs(x) in scope for x in body) and (not h or abs(h) in scope),
                        ('规则越出可见范围', b, j))
                self.owners[j].add(b)
        visible = set.union(*self.scopes.values())
        require(len(visible) == 71594 and {abs(x) for x in self.external} <= visible and
                self.owners.keys() <= set(ids), '分书语言或采纳范围改变')
        self.producers = defaultdict(list)
        self.denials = []
        positive = []
        before = {x for x in visible if atoms[x][0] == 'before'}
        for j in ids:
            body, h = laws[j][:2]
            if h:
                positive.append(j)
                self.producers[h].append(j)
            else:
                self.denials.append(j)
            require(abs(h) not in self.shared or h in self.fixed, ('新共同量', j))
            if h > 0 and atoms[h][0] in ('time', 'before', 'formulation'):
                require(h in before and all(legal(atoms, {h, y}) for y in before),
                        ('派生值破坏绑定', j))
        self.full = _fan(laws, positive)
        self.local = {j for j in positive if self.owners[j]}
        self.before = {j for j in positive if not self.owners[j] and laws[j][1] in self.full}
        self.after = set(positive) - self.local - self.before
        self.enter, self.exit = (_fan(laws, sorted(js)) for js in (self.before, self.after))
        require((len(self.local), len(self.before), len(self.after), len(self.denials)) ==
                (53150, 10, 34, 188) and
                all(laws[j][2] == 'bridge' for j in self.before | self.after) and
                not (set(self.enter) & {laws[j][1] for j in self.local | self.after}) and
                all(abs(laws[j][1]) not in visible for j in self.after), '联合前后两组不能分离')
        self.fan = _fan(laws, sorted(self.local))
        self.wires = {x for x in self.fan for j in self.fan[x] for k in self.producers[x]
                      if k in self.local and not self.owners[j] <= self.owners[k]}
        self.last = set(SIGNS)
        self.first = self.wires - self.last - {COMMON}
        require(len(self.first) == 26 and self.wires == self.first | self.last | {COMMON},
                '待交换列改变')

    def certificate(self, targets, delivered, removed=frozenset()):
        """构造 Cover 的逐律证书。每棵逆查树先求整组 k，再逐前驱核对闭合。"""
        checked = deps = 0
        for j in sorted(self.local - removed):
            body, y = self.laws[j][:2]
            if targets is not None and y not in targets:
                continue
            for b in sorted(self.owners[j]):
                stop = delivered - ({COMMON} if b not in ('NJ', 'JG') else set())
                seen, todo, needs = set(body), list(body), set()
                while todo:
                    x = todo.pop()
                    if x not in stop:
                        for k in self.producers[x]:
                            if k in self.local and k not in removed:
                                needs.add(k)
                                todo.extend(v for v in self.laws[k][0] if v not in seen)
                                seen.update(self.laws[k][0])
                if not all(b in self.owners[k] for k in needs):
                    continue
                require(set(body) <= seen and all(
                    k in needs and b in self.owners[k] and set(self.laws[k][0]) <= seen
                    for x in seen - stop for k in self.producers[x]
                    if k in self.local and k not in removed), ('前驱未覆盖', j))
                checked += 1
                deps += len(needs)
                break
            else:
                raise ValueError(('找不到可复现末律的分书', j))
        return checked, deps

    def prove(self):
        # 预见传脾两条直接律在两书各自可用，且三项前件均已在分书启动前决定。
        r, d = self.laws, self.producers
        require(d[33496] == [53432] and d[40559] == [53431] and not d[5039] and
                r[53431][:2] == [[33496], 40559] and r[53432][:2] == [[40559], 33496] and
                {53431, 53432} <= self.before and d[COMMON] == [23488, 28980] and
                all(b in self.owners[j] and r[j][:2] == [[5039, x], COMMON]
                    for b, j, x in [('NJ', 23488, 33496), ('JG', 28980, 40559)]),
                '预见不能在接收书复现')
        # 逐个检查 {本项, 原表现} 的全部入口。外给本项保持独立。
        incoming = {r[j][1] for j in self.before} | self.external | self.fixed
        for i, x in enumerate(SIGNS):
            y = 38153 + i
            require(y not in incoming and d[x] == [53442 + i] and r[53442 + i][:2] == [[y], x]
                    and 26849 + i in d[y] and tuple(r[26849 + i][0]) == CUE and
                    all(x in r[j][0] for j in d[y] if j != 26849 + i) and
                    all(self.owners[j] == {'SH'} for j in d[x] + d[y]), ('第208条入口改变', x))
        require(set(CUE) <= self.first | {x for x in CUE if not d[x]}, '共同前件未能提前')
        a = self.certificate(self.first, set())
        b = self.certificate(self.last, self.first)
        c = self.certificate(None, self.wires)
        # 另试四项都只在本书作为观察时的上界。无一项可另从外书送回。
        cut = set(range(53442, 53446))
        h = self.certificate(None, self.first | {COMMON}, cut)
        require(h[0] + len(cut) == c[0], '撤去四项投影的对照不全')
        print('前置、分书正向、收尾、拒绝', len(self.before), len(self.local),
              len(self.after), len(self.denials))
        print('跨书候选、可省、首批、次批', len(self.wires), COMMON,
              sorted(self.first), sorted(self.last))
        print('证书（末律、逆查前驱次数）', a, b, c, '撤四项投影', h)

    def simultaneous(self):
        """让44条联合对应与各书同时启动。选定一处合法执行，逐边核验层数。"""
        ids = sorted(self.local | self.before | self.after)
        who = {j: next((b for b in BOOKS if b in self.owners[j]), '联合') for j in ids}
        rank = dict.fromkeys(ids, 0)
        edges = [(k, j) for j in ids for x in self.laws[j][0] for k in self.producers[x]]
        while True:
            changed = False
            for k, j in edges:
                cost = rank[k] + (who[k] != who[j])
                if cost > rank[j]:
                    require(cost <= 2, ('超过两次', k, j))
                    rank[j] = cost
                    changed = True
            if not changed:
                break
        law = {}
        for j in ids:
            body, out = self.laws[j][:2]
            h = (who[j], rank[j])
            require(law.setdefault((tuple(body), out), h) == h, '同一律分配不一致')
            require(who[j] in self.owners[j] if j in self.local else who[j] == '联合',
                    ('执行处不符', j))
        require(all(rank[k] < rank[j] or rank[k] <= rank[j] and who[k] == who[j]
                    for k, j in edges), '分层证书不闭合')
        print('与联合对应同时启动，依赖数、层数', len(edges), sorted(Counter(rank.values()).items()))

    def close(self, fan, seed, ignore=frozenset()):
        facts = seed.copy()
        todo, queued = deque(facts), set(facts)
        while todo:
            x = todo.popleft()
            queued.remove(x)
            for j in fan.get(x, ()):
                if j in ignore:
                    continue
                body, h = self.laws[j][:2]
                new = facts[x] & ~facts.get(h, 0)
                if new:
                    new &= fired(facts, body)
                if new:
                    facts[h] = facts.get(h, 0) | new
                    if h not in queued:
                        todo.append(h)
                        queued.add(h)
        return facts

    def step(self, seed, expected=None, ignore=frozenset()):
        out = seed.copy()
        late = {}
        for b, table in self.tables.items():
            scope = self.scopes[b]
            got = self.close(table, restrict(seed, scope), ignore)
            if expected is not None:
                goal = restrict(expected, scope)
                require(not missing(got, goal), ('局部外溢', b))
                late[b] = missing(goal, got)
            add(out, got)
        return out, late

    def verify(self, model, mask, ignore=frozenset()):
        """独立回验所有前后件、拒绝、肯否、共用量和真析取。"""
        require(not model.get(0) and all(not (bits & model.get(-x, 0)) and not bits & ~mask
                for x, bits in model.items()), '正反相抵或列号越界')
        for x in self.shared:
            for a in (x, -x):
                require(model.get(a, 0) == (mask if a in self.fixed else 0), ('参数改变', a))
        for j in self.active:
            if j not in ignore:
                body, h = self.laws[j][:2]
                require(not fired(model, body) & ~model.get(h, 0), ('规则违反', j))
        for o in self.options:
            require(not model.get(o['trigger'], 0) & ~mask_union(
                model.get(x, 0) & ~model.get(block, 0) for x, block in o['members']),
                ('无析取见证', o['source']))

    def choices(self, model):
        trigger, possible, forced = 0, {}, {}
        for o in self.options:
            live = model.get(o['trigger'], 0)
            trigger += COUNT(live)
            if live:
                free = {x: live & ~model.get(block, 0) for x, block in o['members']}
                require(mask_union(free.values()) == live, '有全阻挡列')
                for x, w in free.items():
                    add(possible, {x: w})
                    add(forced, {x: w & ~mask_union(z for y, z in free.items() if y != x)})
        return trigger, possible, forced

    def prescribed(self, detail):
        counts, per_book, late = Counter(), defaultdict(Counter), defaultdict(list)
        for pos in range(0, len(self.cols), 1024):
            rows = self.inputs[pos:pos + 1024]
            stored = self.archive['model'][pos:pos + 1024]
            names = self.cols[pos:pos + 1024]
            mask = (1 << len(rows)) - 1
            require(all(set(x) - self.fixed <= self.external and legal(self.atoms, x)
                        for x in rows) and all(legal(self.atoms, x) for x in stored),
                    '规定列原始输入或补全不合法')
            given, archived = columns(rows, self.fixed), columns(stored)
            full = self.close(self.full, given)
            base = self.close(self.enter, given)
            x0, miss0 = self.step(base, full)
            x1, miss1 = self.step(x0, full)
            x2, miss2 = self.step(x1, full)
            x3, miss3 = self.step(x2, full)
            require(x2 == x3 and self.close(self.exit, x2) == full and not any(miss3.values()),
                    '两次推理或三次分发未完成')
            # 规定列另求原子直送的最小集合。去掉某项时允许无限轮发送所有余项。
            chosen = {22932, 25157}
            reduced = base.copy()
            add(reduced, {x: x0.get(x, 0) for x in chosen})
            require(self.step(reduced)[0] == x2, '规定列还需别的转交项')
            for x in sorted(chosen):
                upper = base.copy()
                while True:
                    pooled = self.step(upper)[0]
                    nxt = pooled.copy()
                    nxt.pop(x, None)
                    add(nxt, base)
                    if nxt == upper:
                        break
                    upper = nxt
                counts['omit' + str(x)] += COUNT(missing(x2, pooled))
            # 只送首批，再送四项。单独从首轮汇合值计算共同位，复查合并算法。
            m1 = base.copy()
            add(m1, {x: x0.get(x, 0) for x in self.first})
            y, _ = self.step(m1)
            m2 = m1.copy()
            add(m2, {x: y.get(x, 0) for x in self.last})
            z = fired(x0, CUE)
            gate = m1.copy()
            add(gate, dict.fromkeys(self.last, z))
            require(gate == m2 and self.step(gate)[0] == x2, '压缩通信改变结果')
            hits, may, must = self.choices(full)
            top = full.copy()
            add(top, may)
            require(not missing(full, archived) and not missing(archived, top) and
                    not missing(must, archived), '原析取选择超出有据范围')
            self.verify(top, mask)
            self.verify(archived, mask)
            counts.update(inputs=len(rows), facts=weight(full), archived=weight(archived),
                          options=hits, possible=weight(top)-weight(full),
                          forced=sum(COUNT(w & ~full.get(x, 0)) for x, w in must.items()),
                          gate=COUNT(z), prefix=weight(base)-weight(given),
                          suffix=weight(full)-weight(x2))
            for k, d in enumerate((x0, x1, x2)):
                lacks = missing(x2, d)
                counts['closure' + str(k)] += COUNT(lacks)
                counts['literals' + str(k)] += weight(x2) - weight(d)
                if detail:
                    late['推理' + str(k)].extend(n for i, n in enumerate(names) if (lacks >> i) & 1)
            for k, items in enumerate((miss0, miss1, miss2, miss3)):
                lacks = mask_union(items.values())
                counts['delivery' + str(k)] += COUNT(lacks)
                for b, w in items.items():
                    per_book[b][k] += COUNT(w)
                if detail:
                    late['可见' + str(k)].extend(n for i, n in enumerate(names) if (lacks >> i) & 1)
        print('规定列', dict(counts))
        require(counts['omit22932'] and counts['omit25157'], '规定列原子集合未必极小')
        print('各分书在第0、1、2、3次后尚缺可见项的列数',
              {b: list(row.values()) for b, row in per_book.items()})
        if detail:
            for name, unmet in late.items():
                print(name, unmet)

    def valid(self, data):
        return (legal(self.atoms, data) and not any(
            all(x in data for x in self.laws[j][0]) for j in self.denials))

    def supports(self, x, path):
        """只为寻找见证生成候选，找到后另查整表。证书上界不依赖此处枚举。"""
        if x in path:
            return
        if x in self.external:
            yield {x}
            return
        if x in self.fixed:
            yield set()
            return
        for j in self.producers[x]:
            for t in product(*(self.supports(v, path | {x}) for v in self.laws[j][0])):
                yield set.union(*t)

    def candidates(self, x):
        rows = []
        for j in self.producers[x]:
            if j not in self.local:
                continue
            for k in self.fan[x]:
                if self.owners[k] <= self.owners[j]:
                    continue
                raw = (set(self.laws[k][0]) - {x}) | set(self.laws[j][0])
                for parts in product(*(self.supports(w, {x}) for w in sorted(raw))):
                    obs = frozenset.union(frozenset({2503}), *parts)
                    if x not in obs and obs <= self.external and legal(self.atoms, obs):
                        rows.append((sorted(obs), j, k))
        return sorted(rows, key=lambda t: (len(t[0]), *t))

    def omission(self, x):
        for obs, j, k in self.candidates(x):
            start = columns([obs], self.fixed)
            m = self.close(self.full, start)
            if not self.valid(m):
                continue
            # 允许发送除了 x 之外的一切事实，甚至不限制轮数。
            seed = self.close(self.enter, start)
            if x in seed:
                continue
            while True:
                pooled, _ = self.step(seed)
                nxt = {a: 1 for a in pooled if a != x}
                if nxt == seed:
                    break
                require(seed.keys() < nxt.keys() <= m.keys(), '上界构造异常')
                seed = nxt
            q = self.laws[k][1]
            if q not in m or q in pooled or not set(self.laws[k][0]) <= m.keys():
                continue
            require(x in pooled and set(self.laws[j][0]) <= m.keys() and
                    q not in self.close(self.exit, pooled),
                    ('遗漏见证异常', x))
            top = m.copy()
            add(top, self.choices(m)[1])
            self.verify(top, 1)
            return obs, j, k, q
        raise ValueError(('缺少独立必要性见证', x))

    def minimum(self, detail):
        for x in sorted(self.first | self.last):
            obs, j, k, q = self.omission(x)
            if detail:
                print('停寄', x, '给证', obs, '来源与接收', j, k, '漏失', q,
                      '依据', list(self.laws[j][3]), list(self.laws[k][3]))
        print('无限轮仍不可停寄的有号项', len(self.first | self.last))

    def sample(self, obs, ignore=frozenset(), test=()):
        require(set(obs) <= self.external and legal(self.atoms, obs), ('外给越界', obs))
        raw = columns([set(obs) | set(test)], self.fixed)
        m = self.close(self.full, raw, ignore)
        if not self.valid(m):
            return None
        top = m.copy()
        add(top, self.choices(m)[1])
        require(legal(self.atoms, top), '补全非法')
        self.verify(top, 1, ignore)
        return m

    def examples(self, detail):
        a = {2503, 5910, 5914, 38031, 31900, -33774, 3514, 3516}
        b = a - {38031}
        q = 3513
        path = (3789, 53334, 26852, 53445, 2234)
        truth = self.sample(a)
        require(truth and q in truth and self.sample(a, test=[-q]) is None,
                '两次交接的正证失败')
        for obs, drop in ([(a - {x}, set()) for x in sorted(a - {2503})] +
                          [(a, {j}) for j in path]):
            require(all(self.sample(obs, drop, [z]) is not None for z in (q, -q)),
                    ('撤项未恢复两种取值', obs, drop))
        start = self.close(self.enter, columns([a, b], self.fixed))
        x0 = self.step(start)[0]
        x1 = self.step(x0)[0]
        x2 = self.step(x1)[0]
        require(all(w == 3 for w in restrict(x0, self.scopes['SW']).values()) and
                x0[721] == 3 and 3515 not in x0 and x1[3515] == 1 and
                q not in x1 and x2[q] == 1 and self.sample(b) is not None and
                all(self.owners[j] == {book} for j, book in zip(path, ('SW','SW','SH','SH','SW'))),
                '回到素问的证据不成立')
        # 用充足背景复核气至和五日预断的区别。另一个出处已给喘息，单列对照。
        hist = (a - {5914}) | {3213, 5912}
        no_visit, visit = self.sample(hist), self.sample(hist | {5914})
        require(no_visit and 5911 in no_visit and not {5914, 721, q} & no_visit.keys()
                and visit and q in visit, '预断混作实见')
        comparison = (a - {5914, 5910}) | {7083, 7085}
        early = self.step(self.close(self.enter, columns([comparison], self.fixed)))[0]
        require(7087 in early and 3515 not in early and q in self.sample(comparison) and
                q in self.step(columns([comparison | {3515}], self.fixed))[0],
                '喘息与喘的额外对应须另判')
        print('两次交换', sorted(a), '路径', path, '目标', q, '逐撤给证7、逐撤规则5均两可')
        c = (a - {3514, 3516}) | {6345, 23622, 23772}
        model = self.sample(c)
        seed = self.close(self.enter, columns([c], self.fixed))
        rounds, sw_has = [], []
        for n in range(4):
            sw_has.append(10272 in self.close(self.tables['SW'], restrict(seed, self.scopes['SW'])))
            seed, miss = self.step(seed, model)
            rounds.append((10272 in seed, {k for k, v in miss.items() if v}))
        require(not rounds[1][0] and rounds[2][0] and 'SW' in rounds[2][1] and
                not rounds[3][1] and 10272 in self.scopes['SW'] and
                sw_has == [False, False, False, True],
                '分发末次新结论的见证不符')
        print('三次可见投递', sorted(c), '目标10272', [(t, sorted(d)) for t,d in rounds])
        for x in SIGNS:
            m = self.sample({2503, x})
            require(m and m.keys() & self.last == {x} and not set(CUE) <= m.keys(),
                    ('单见误成四项同见', x))
        for w in (set(), {33496}, {40559}, {33496,40559}):
            m = self.sample({2503, 5039} | w)
            require(m and ({33496,40559,COMMON} & m.keys()) ==
                    ({33496,40559,COMMON} if w else set()), '见肝病对齐有误')
        require(48995 in self.sample({2503, 884}) and 884 not in self.sample({2503, 48995}),
                '冬伤寒对应方向改变')
        # 卸去四项正向投影，仍有其他一次交换的必要实例。
        obs = {2503, 757, 51660}
        cut = set(range(53442, 53446))
        require(756 in self.sample(obs, cut) and
                756 not in self.step(self.close(self.enter, columns([obs], self.fixed)))[0],
                '撤项后一次交换下界有变')
        if detail:
            for j in [*path, 26851, 53444, 16906, 53385, 501]:
                print(j, self.laws[j])
            print('实见后新增', sorted(visit.keys()-no_visit.keys()))
            print('第二次交换后新增', sorted(x2.keys()-x1.keys()))
        print('单项、同指、单向与预断对照通过')

    def variants(self, detail):
        """保留四条原断语，只切换各自投到可再用观察的一步。"""
        anchor = {2503, 38031, 31900, -33774}
        from_sw = anchor | {5910, 5914}
        cases = [(anchor | {45089, 3848, 4203, 34208, 35001}, 41225),
                 (from_sw, 23591), (from_sw | {-43401}, 43400),
                 (from_sw | {3514, 3516}, 3513)]
        seen = Counter()
        for switches in range(16):
            drop = {53442+i for i in range(4) if not switches & (1 << i)}
            for i, (obs, goal) in enumerate(cases):
                exact = self.sample(obs, drop)
                require(exact is not None, ('变体缺相容见证', switches, i))
                initial = self.close(self.enter, columns([obs], self.fixed))
                x0 = self.step(initial, ignore=drop)[0]
                x1 = self.step(x0, ignore=drop)[0]
                x2 = self.step(x1, ignore=drop)[0]
                require(goal not in x1 and (goal in x2) == (53442+i not in drop) and
                        self.close(self.exit, x2) == exact, ('变体下界不符', switches, i))
            seen[2 if switches else 1] += 1
        print('四处投影的16种读法按最大交换次数分组', dict(seen))
        if detail:
            print('逐项下界', [(sorted(x), y) for x,y in cases])


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--detail', action='store_true', help='列出原列号和逐项停寄见证')
    args = parser.parse_args()
    task = Audit()
    task.prove()
    task.simultaneous()
    task.examples(args.detail)
    task.variants(args.detail)
    task.prescribed(args.detail)
    task.minimum(args.detail)
