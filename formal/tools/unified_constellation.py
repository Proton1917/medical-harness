"""七分书联合反证。分批读既有极小输入和撤项见证，重新推导每个分书子集的全部冲突。

只读正式数据。位集的一位是一份原输入，不能在不同输入或不同分书组合间拼用前件。
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import reduce
from itertools import combinations, product
import json
from operator import or_
from pathlib import Path

from global_closure import accepted
from global_conflicts import legal, relevant
from global_instantiation import _boundary
from global_ledger import require
from global_math import BOOKS
from global_solver_archive import Rows
from global_solver_labels import COLUMNS, _check_models, _positions, _trace
from global_solver_options import _options, _structure
from global_solver_trials import _audit
from global_witness import expand

DATA = Path(__file__).resolve().parents[2] / 'data' / 'medical-harness.json'
BOOK = tuple(BOOKS)
BIT = {b: 1 << i for i, b in enumerate(BOOK)}
ALL = sum(BIT.values())
SETS = range(ALL + 1)
count = getattr(int, 'bit_count', lambda n: bin(n).count('1'))
SIZE = tuple(map(count, SETS))
SUB = [[s ^ bit for bit in BIT.values() if s & bit] for s in SETS]
LAYERS = ('分书', '引文', '联合', '声称')
TRIGGER = 51024
NOTE = (23872, 4203, 34120, 33774)
SAMPLES = (79764, 134975, 136463, 51373, 134898)
WB = [([TRIGGER], q) for q in NOTE]
LS = [([23880], 23872)]


def names(s):
    return '-'.join(b for b in BOOK if BIT[b] & s) or '公共'


def union(values):
    return reduce(or_, values, 0)


def read():
    """沿 global_document 的分区换行读所需字段，跳过大页，保留 1 张原反证表的压缩文本。"""
    parent = child = None
    saved = {}
    with DATA.open('rb') as f:
        start = True
        while True:
            part = f.readline(262144)
            if not part:
                raise ValueError('缺少完整表联合反证')
            first, start = start, part.endswith(b'\n')
            if not first:
                continue
            if part.startswith(b' "'):
                parent = part.split(b'"', 2)[1]
            if part.startswith(b'  "'):
                child = part.split(b'"', 2)[1]
            if not (part.startswith((b' "program":', b' "correspondences":')) or
                    parent == b'naming' and (part.startswith(b'  "laws":') or
                      child in (b'profiles',b'clinical',b'option_models') and
                      part.lstrip().startswith(b'"joint":')) or
                    parent == b'label_boundaries' and part.startswith(b'   "joint":')):
                continue
            if not start:
                part += f.readline()
                start = True
            key, value = part.rstrip(b',\n').split(b':', 1)
            if key == b' "program"':
                p = json.loads(value)
            elif key == b' "correspondences"':
                links = json.loads(value)
            elif key == b'  "laws"':
                p['laws'].extend(json.loads(value))
            elif parent == b'naming':
                row = json.loads(value)
                saved[child.decode('ascii')] = dict(joint=row) if child != b'clinical' else dict(profiles=dict(joint=row))
            else:
                text = value.decode('ascii')
                pos = text.index('"pages":[') + len('"pages":[')
                end = text.index(']},"model":', pos)
                meta = json.loads(text[:pos] + text[end:])
                common = dict(extension=True,forced_or_selected=meta['fixed'])
                saved.update(program=p,instantiation=dict(profiles=dict(joint=dict(shared=common))))
                cols, _, joint = expand(saved, 'joint')
                require(len(cols) == 10134 and joint['active'] == list(accepted(p['laws'],'joint')) and
                        not any(TRIGGER in m or 23880 in m for m in joint['model']),
                        '新增方向触及规定实例，需重审')
                print('规定输入',len(cols),'原共同见证中两处新触发均为零')
                return p, links, meta, text[pos:end]


def page_rows(meta, pages):
    decode, page = json.JSONDecoder().raw_decode, meta['cores']
    pos = n = 0
    while pos < len(pages):
        if pos:
            require(pages[pos] == ',', '分页分隔丢失')
            pos += 1
        data, pos = decode(pages, pos)
        require(len(data) == min(page['page_size'], page['length']-n), '反证页长不符')
        yield from Rows(dict(page, length=len(data), pages=[data]), COLUMNS)
        n += len(data)
    require(n == page['length'], '缺页')


class Scope:
    def __init__(self, p, links, meta):
        self.p, self.meta = p, meta
        self.laws, self.atoms = laws, atoms = p['laws'], p['atoms']
        active = list(accepted(laws, 'joint'))
        self.full = set(active)
        self.domain, self.signed, targets, self.cone = relevant(laws, active)
        self.books = {b: set(accepted(laws, 'joint', {b})) for b in BOOK}
        self.owners = [sum(BIT[b] for b in BOOK if j in self.books[b]) for j in range(len(laws))]
        base = set.union(*self.books.values())
        self.extra = extra = self.full - base
        self.public = public = set.intersection(*self.books.values())
        self.bridges = {j for j in active if laws[j][2] == 'bridge'}
        require(base <= self.full and extra <= self.bridges and
                public == {j for j in active if {'norms', 'strict_order'}.intersection(laws[j][3])},
                '分书并集或公共规范有变')
        sources = defaultdict(set)
        for rec in links:
            if rec.get('law') in extra and rec['configs'] & 4:
                sources[rec['law']].update(rec['sources'])
        for rec in p['shared'].values():
            if rec['law'] in extra and rec['configs'] & 4:
                sources[rec['law']].update(rec['sites'])
        require(sources.keys() == extra and all(sources.values()), '联合对应缺出处')
        self.cited = {j: union(BIT[k[:2]] for k in ks) for j, ks in sources.items()}
        self.local = defaultdict(int)
        for b, ids in self.books.items():
            for x in relevant(laws, sorted(ids))[0]:
                self.local[x] |= BIT[b]
        require(self.domain == self.local.keys(), '分书外给项并集和原域不同')
        self.person, self.fixed = meta['topic'], set(meta['fixed'])
        self.examples = {}
        self.patient = set(meta['patient'])
        require((len(active), len(public), len(extra), len(self.bridges), len(self.cone),
                 len(self.domain), self.person, meta['cores']['length'], len(self.patient)) ==
                (53382, 77, 44, 366, 1016, 20456, 2503, 208983, 67682), '验收底表已变')
        require(meta['patient'] == sorted(self.patient) and min(self.patient) >= 0 and
                max(self.patient) < meta['cores']['length'], '固定受诊者行号越界')
        # 选择补值、时间与公共量不改变冲突判定。分书缩减只会删去规则。
        self.choices, _, blocks = _options(p, 'joint', active, None)
        _structure(p, active, self.choices, blocks)
        for o in self.choices.values():
            require(self.owners[o['denial']] == BIT[o['source'][:2]], '触发选项与分书错配')
        self.shared = shared = _boundary(p)
        sensitive = {'time', 'before', 'formulation'}
        require(len(self.choices) == 111 and len(shared) == 40 and len(self.fixed) == 34 and
                not any(abs(x) in shared for x in targets | self.domain) and
                all(x not in shared and atoms[x][0] not in sensitive for x in blocks), '补值越界')
        for j in active:
            body, y = laws[j][:2]
            if y and atoms[abs(y)][0] in sensitive:
                require(j == 53446 and atoms[y] == ['before','病','中满'] and
                        ['before','中满','病'] not in atoms, '时序或方本改变')
            if abs(y) in shared:
                require(y in self.fixed, '产生其他公共量')
            if any(abs(x) in shared for x in body):
                require(all(abs(x) in shared for x in body) and
                        (not self.fixed.issuperset(body) or y in self.fixed), '公共量不隔离')
        inputs, self.presence = _check_models(p, dict(topic=self.person, fixed=meta['fixed'],
            external=self.domain, shared=shared, uniform=True), meta)
        _audit(p, active, dict(inputs=inputs, model=meta['model'], bad=[]))
        print('完整律', len(active), '归属分书数', sorted(Counter(SIZE[self.owners[j]] for j in active).items()),
              '反证依赖', len(self.cone), '联合对应',
              [(j,names(self.cited[j])) for j in self.cone if j in extra], flush=True)

    def on(self, layer, s, j):
        if j in self.public or self.owners[j] & s:
            return True
        if layer == '声称':
            return j in self.bridges
        if j in self.extra:
            return layer == '联合' or layer == '引文' and s & self.cited[j] == self.cited[j]
        return False

    def batches(self, pages, size=16384):
        group = []
        used = total = fixedtotal = 0
        prev = ()
        for i, (xs, path, refs) in enumerate(page_rows(self.meta, pages)):
            order = tuple(xs)
            given = set(xs)
            require(order > prev and len(given) == len(xs) and given <= self.domain and
                    legal(self.atoms, given), ('输入不合法或顺序有变', i))
            prev = order
            _trace(self.laws, self.full, xs, path)
            patient = i in self.patient
            used |= _positions(xs, refs, len(self.meta['model']), self.presence, self.person, patient)
            total += len(xs)
            if i in SAMPLES:
                self.examples[i] = order, path, refs
            if patient:
                fixedtotal += len(xs) - (self.person in given)
            group.append((i, order))
            if len(group) == size:
                yield group
                group = []
        if group:
            yield group
        require((total, fixedtotal, count(used)) == (2679808,826778,450), '撤项模型未核齐')
        print('逐撤模型', count(used), '原域撤项', total, '固定受诊者撤项', fixedtotal, flush=True)


def make_columns(group, fixed, scope):
    n = len(group)
    whole = (1 << n) - 1
    cells = defaultdict(lambda: bytearray((n+7)//8))
    for i, (_, row) in enumerate(group):
        for x in row:
            cells[x][i//8] |= 1 << (i%8)
    given = {x: int.from_bytes(col, 'little') for x, col in cells.items()}
    absent = defaultdict(int)
    for x, col in given.items():
        if not fixed or x != scope.person:
            absent[scope.local[x]] |= col
    admitted = [whole ^ union(bits for key,bits in absent.items() if not s & key) for s in SETS]
    if fixed:
        given[scope.person] = whole
    return given, admitted


def close(given, rules, signed):
    """所有输入在同一子表上分别跑至不动点，读全体冲突终点。"""
    live = given.copy()
    def fire(body):
        bits = live.get(body[0], 0)
        for x in body[1:]:
            if not bits:
                break
            bits &= live.get(x, 0)
        return bits
    changed = True
    while changed:
        changed = False
        for body, y in rules:
            if y:
                hits = fire(body)
                old = live.get(y, 0)
                if hits & ~old:
                    changed = True
                    live[y] = hits | old
    opposite = union(live.get(x, 0) & live.get(-x, 0) for x in signed)
    binary, choice, other = 0, 0, 0
    for body, y in rules:
        if not y:
            bits = fire(body)
            if y == 0:
                binary |= bits
            elif body == [16559, 16561, 16562]:
                choice |= bits
            else:
                other |= bits
    require(not other, '发现其他析取终点')
    return opposite, choice, binary


def rule(scope, j):
    body, y, _, refs = scope.laws[j]
    return (body, y if y or 'norms' in refs else None)


def catalogue(scope, note):
    groups = defaultdict(list)
    for layer in LAYERS:
        for s in SETS:
            ids = tuple(j for j in scope.cone if scope.on(layer,s,j))
            local = tuple(k for k,(body,_) in enumerate(note)
                          if layer == '声称' or s & BIT['WB' if body == [TRIGGER] else 'LS'])
            groups[ids,local].append((layer,s))
    return [([rule(scope,j) for j in ids] + [note[k] for k in local],who)
            for (ids,local),who in groups.items()]


def results():
    return {(layer, fixed, limit):Results() for layer in LAYERS
            for fixed in (False,True) for limit in (False,True)}


class Results:
    def __init__(self):
        self.hist = Counter()
        self.hits = Counter()
        self.minimal = Counter()
        self.signature = Counter()
        self.exclusive = Counter()
        self.pattern = Counter()
        self.families = Counter()

    def update(self, group, rows, kinds, given):
        n = len(group)
        left = (1 << n) - 1
        first = [0] * 8
        all_min = []
        for s in SETS:
            hits = rows[s]
            self.hits[s] += count(hits)
            prior = union(rows[t] for t in SUB[s])
            require(not prior & ~hits, ('失去单调性', s))
            added = hits ^ prior
            if added:
                self.minimal[s] += count(added)
                first[SIZE[s]] |= added
                all_min.append((s, added))
        at_least_one, multi = 0, 0
        for _, col in all_min:
            multi |= at_least_one & col
            at_least_one |= col
        # 相同一行可能有多组互不包含的证明。保留整族，供安排固定检查组合。
        pieces = {():multi} if multi else {}
        for s, col in all_min:
            n_sole = count(col & ~multi)
            self.exclusive[s] += n_sole
            if n_sole:
                self.families[(s,)] += n_sole
            if not multi & col:
                continue
            for key, data in list(pieces.items()):
                hit = data & col
                if hit:
                    pieces[key+(s,)] = hit
                    if data == hit:
                        del pieces[key]
                    else:
                        pieces[key] = data ^ hit
        for key, data in pieces.items():
            require(len(key)>1, '多路证明误分')
            self.families[key] += count(data)
        for k, col in enumerate(first):
            new = col & left
            left ^= new
            self.hist[k] += count(new)
            self.pattern[k,'同刻恶寒'] += count(new & given.get(-33774,0) & given.get(51025,0))
            self.pattern[k,'同位迟数'] += count(new & given.get(31900,0) & given.get(51026,0))
            self.pattern[k,'限两法'] += count(new & given.get(16560,0))
            for name, bits in kinds:
                self.signature[k,name] += count(new & bits)
        self.hist[None] += count(left)
        require(left & rows[ALL] == 0, '极小子族遗漏')


def compute(scope, rules, group, fixed, out, signed):
    if not group:
        return
    given, admitted = make_columns(group, fixed, scope)
    table = {layer:[0]*len(SETS) for layer in LAYERS}
    for rows, who in rules:
        a,b,c = close(given, rows, signed)
        for layer,s in who:
            table[layer][s] = a|b|c
            if layer == '联合' and s == ALL:
                require(a|b|c == (1<<len(group))-1, '全表反证漏项')
                kinds = [('肯否',a),('析取',b&~a),('二元',c&~(a|b))]
    for layer in LAYERS:
        rows = table[layer]
        require(layer == '分书' or rows[ALL] == (1<<len(group))-1, layer)
        out[layer,fixed,False].update(group, rows, kinds, given)
        out[layer,fixed,True].update(group, [a & b for a,b in zip(admitted, rows)], kinds, given)


def select(group, bits):
    col = bits.to_bytes((len(group)+7)//8, 'little')
    return [row for i,row in enumerate(group) if col[i//8] >> (i%8) & 1]


def chunks(group, size=8192):
    for pos in range(0,len(group),size):
        yield group[pos:pos+size]


class Reading:
    """每轮只增加一个触发条件的有向投影，重建极小输入。"""
    def __init__(self, scope, add, previous=None):
        self.scope = scope
        prefix = [] if previous is None else WB
        key, = add[0][0]
        self.tag = '吴注' if add == WB else ('吴注加日作' if prefix else '日作')
        self.given = 51025 if add == WB else 23880
        self.outputs = [q for _,q in add]
        self.base = [rule(scope,j) for j in scope.cone] + prefix
        self.previous = scope.signed if previous is None else previous.signed
        self.signed = sorted(set(self.previous).union(self.outputs))
        self.extended = self.base + add
        self.rules = catalogue(scope, prefix+add)
        self.out = results()
        self.kept = {False:[], True:[]}
        self.residual = {False:set(), True:set()}
        self.changed = {False:[], True:[]}
        self.new = {False:[], True:[]}
        self.deletions = Counter()
        # 无环的小段独立反查全部支持，与归档上界逐项比较。
        producers = defaultdict(list)
        for j in scope.full:
            body,y = scope.laws[j][:2]
            producers[y].append(body)
        for body,y in prefix:
            producers[y].append(body)
        def supports(a, seen):
            require(a not in seen and a not in self.outputs, '触发条件依赖试读后件或回路')
            ans = {frozenset([a])} if a in scope.domain else set()
            for body in producers[a]:
                for operands in product(*(supports(x, seen | {a}) for x in body)):
                    ans.add(frozenset().union(*operands))
            return {s for s in ans if not any(t < s for t in ans)}
        need = supports(key, set())
        archive = dict(scope.meta['upper'])[key]
        require(need == set(map(frozenset, Rows(archive, ('support',)))) and
                all(self.given in t for t in need), '触发支持不同')
        self.triggers = {}
        for fixed in (False,True):
            allsets = {s - {scope.person} if fixed else s for s in need}
            self.triggers[fixed] = sorted((s for s in allsets if not any(t < s for t in allsets)),
                                          key=lambda s:tuple(sorted(s)))
            self.residual[fixed].update([(-q,) for q in self.outputs])
        require(all(q in scope.domain and -q in scope.domain and not producers[-q]
                    and q not in scope.shared for q in self.outputs), '新观察超出可补值范围')
        require([scope.atoms[q] for q in NOTE] == [['observed',x] for x in
                ('头痛','身痛','fever','aversion_cold')], '试读观察列不符')
        require(scope.atoms[23880] == ['observed_on',['condition','头痛'],'日作'] and
                producers[TRIGGER] == [scope.laws[36891][0]] and TRIGGER not in scope.domain,
                '触发列有误')
        # 复核新增方向亦服从析取补值限制，且不改变外给边界。
        ext = dict(scope.p, laws=scope.laws + [[b,y,'bridge',{}] for b,y in prefix+add])
        ids = sorted(scope.full) + list(range(len(scope.laws),len(ext['laws'])))
        choices, _, blocks = _options(ext, 'joint', ids, None)
        _structure(ext, ids, choices, blocks)
        domain,signed,_,cone = relevant(ext['laws'],ids)
        require((domain,signed) == (scope.domain,self.signed) and
                set(cone).issubset(set(scope.cone).union(range(len(scope.laws),len(ext['laws'])))),
                '新增冲突依赖漏列')

    def observe(self, group, fixed, following=None):
        # 不能触发试读的原行在任何子表都不会改变，直接送入下一次试读。
        for i, row in group:
            if any(q in row for q in self.outputs):
                self.residual[fixed].add(tuple(x for x in row if x not in self.outputs and
                                               not (fixed and x == self.scope.person)))
            if self.given in row and any(t.issubset(row) for t in self.triggers[fixed]):
                self.changed[fixed].append((i,row))
            elif following and (23872 in row or 23880 in row):
                following.observe([(i,row)],fixed)

    def survivors(self, group, fixed):
        """候选均须在新表有反证，每个单删在新表都要可补全。"""
        if not group:
            return []
        given = make_columns(group,fixed,self.scope)[0]
        active = union(close(given,self.extended,self.signed))
        require(active == (1<<len(group))-1, '试读候选不受阻')
        removed, owner = [], []
        def check():
            nonlocal active
            cols = make_columns(removed,fixed,self.scope)[0]
            hits = union(close(cols,self.extended,self.signed))
            flags = hits.to_bytes((len(removed)+7)//8,'little')
            for i,j in enumerate(owner):
                if flags[i//8] >> (i%8) & 1:
                    active &= ~(1<<j)
            removed.clear()
            owner.clear()
        for j,(i,row) in enumerate(group):
            for k,x in enumerate(row):
                if fixed and x == self.scope.person:
                    continue
                self.deletions[fixed] += 1
                removed.append((i,row[:k]+row[k+1:]))
                owner.append(j)
                if len(removed) == 8192:
                    check()
        if removed:
            check()
        return select(group, active)

    def finish(self, prior, oldrules):
        for fixed in (False,True):
            old = self.changed[fixed]
            self.kept[fixed] = self.survivors(old, fixed)
            # 只重算会改变的原行。完全相同的输入与子表真值直接保留。
            sub = results()
            compute(self.scope, oldrules, old, fixed, sub, self.previous)
            for (layer, isfixed, limit), r in self.out.items():
                if isfixed != fixed:
                    continue
                for field in ('hits','hist','minimal','exclusive','pattern','signature','families'):
                    a = getattr(prior[layer,fixed,limit],field)
                    b = getattr(sub[layer,fixed,limit],field)
                    require(all(a[k]>=n for k,n in b.items()), '旧行移出错位')
                    setattr(r,field,a-b)
            compute(self.scope,self.rules,self.kept[fixed],fixed,self.out,self.signed)
            # 新反证若在旧表已受阻，就不可能成为原极小表之外的极小输入。
            added = self.new[fixed]
            tested = 0
            for k,t in enumerate(self.triggers[fixed]):
                candidates = set()
                for rest in self.residual[fixed]:
                    u = t.union(rest)
                    if self.scope.person in u and fixed:
                        raise ValueError('受诊者未投影')
                    if not legal(self.scope.atoms,u):
                        continue
                    # 若包含更早的触发组，用它替换 t 只会缩小候选。在该组中检查即可。
                    if any(v <= u for v in self.triggers[fixed][:k]):
                        continue
                    candidates.add(tuple(sorted(u,key=abs)))
                for group in chunks(list(enumerate(sorted(candidates)))):
                    cols = make_columns(group,fixed,self.scope)[0]
                    oldhits = union(close(cols,self.base,self.previous))
                    test = select(group, ((1<<len(group))-1)^oldhits)
                    tested += len(test)
                    for _,row in self.survivors(test,fixed):
                        added.append((self.tag+str(len(added)), row))
            require(len(set(row for _,row in added)) == len(added), '试读极小行重复')
            for group in chunks(added,16384):
                compute(self.scope,self.rules,group,fixed,self.out,self.signed)
            print(self.tag, '定人' if fixed else '原域', '触发组',len(self.triggers[fixed]),
                  '受影响旧行',len(old), '被更小组吸收',len(old)-len(self.kept[fixed]),
                  '新候选',tested, '新增极小输入',len(added),'逐撤位置',self.deletions[fixed],flush=True)
        return self.out


def sweep(scope, pages):
    rules = catalogue(scope, [])
    print('依赖子表', len(rules), flush=True)
    out = results()
    reading = Reading(scope, WB)
    daily = Reading(scope, LS, reading)
    single = Reading(scope, LS)
    for batch in scope.batches(pages):
        for fixed in (False,True):
            group = [(i,xs) for i,xs in batch if not fixed or i in scope.patient]
            compute(scope,rules,group,fixed,out,scope.signed)
            reading.observe(group, fixed, daily)
            single.observe(group, fixed)
    revised = reading.finish(out,rules)
    for fixed in (False,True):
        daily.observe(reading.kept[fixed]+reading.new[fixed],fixed)
    daily.finish(revised,reading.rules)
    single.finish(out,rules)
    return out, reading, daily, single


def examples(scope, reading, daily, verbose):
    """独立逐行正推，不用前面的位表；逐撤后真选析取成员并回代全部所留律。"""
    start = len(scope.laws)
    laws = scope.laws + [[body,y,'bridge',{}] for body,y in WB+LS]
    fan = defaultdict(list)
    for j in sorted(scope.full) + list(range(start,len(laws))):
        for a in laws[j][0]:
            fan[a].append(j)

    def check(row, selected, note, omitted=(), *, bad=False):
        given = set(row) | scope.fixed
        known, pending = given.copy(), sorted(given)
        def on(j):
            return (j in selected if j < start else j-start < len(note)) and j not in omitted
        while pending:
            x = pending.pop()
            for j in fan[x]:
                body,y = laws[j][:2]
                if on(j) and y not in known and known.issuperset(body):
                    if not y or -y in known:
                        require(bad, ('撤后仍冲突', j, omitted))
                        return
                    known.add(y)
                    pending.append(y)
        require(not bad, '复算未得到反证')
        for o in scope.choices.values():
            if on(o['denial']) and o['trigger'] in known:
                x = next(a for a,b in o['members'] if b not in known)
                known.add(x)
        require(given <= known and legal(scope.atoms,known) and
                {x for x in known if abs(x) in scope.shared} == scope.fixed,
                '时序、肯否、方本、公共量或输入保持失败')
        for j in list(selected) + list(range(start,start+len(note))):
            body,y = laws[j][:2]
            if j not in omitted and known.issuperset(body):
                require(y in known, ('撤后见证违反生效律', j))
        for o in scope.choices.values():
            if on(o['denial']) and o['trigger'] in known:
                require(any(a in known and b not in known for a,b in o['members']), '撤后漏选')
        return sorted(known - given)

    removed = {}
    for fixed in (False,True):
        removed[fixed] = {i for i,_ in reading.changed[fixed]} - {i for i,_ in reading.kept[fixed]}
    require(136463 in removed[False] and 51373 in removed[True], '吴注反例没有缩小')
    new = dict(reading.new[False])
    six = {i for i,xs in new.items() if 23880 in xs and 53130 in xs
           and {36412,36414,36417}.intersection(xs) and 23879 in xs and
           (1629 in xs or {9834,9836}.issubset(xs))}
    require(len(six)==6 and six.issubset({i for i,_ in daily.changed[False]}) and
            six.isdisjoint(i for i,_ in daily.kept[False]), '头痛反例没有缩小')
    for i in sorted(six):
        row = new[i]
        identity, = {36412,36414,36417}.intersection(row)
        rule_id = {36412:53456,36414:53454,36417:53455}[identity]
        path = ([1110] if 1629 in row else [6214]) + [53313,rule_id,36891,start,16980,
                  53670 if 1629 in row else 53669]
        scope.examples[i] = row,path,[]
    specifications = [
        (79764,'声称','SW SH WB',False,[]),
        (134975,'联合','SW LS SH WB',False,[]),
        (134975,'联合','SW LS SH WB',True,[]),
        (136463,'引文','SW LS NJ SH JG WB',False,[]),
        (51373,'引文','SW LS NJ SH WB',True,[]),
        (134898,'引文','SW LS SH JG WB',False,WB+LS),
        (134975,'引文','SW LS SH WB',True,WB+LS),
    ] + [(i,'引文','SW LS NJ SH JG WB',False,WB) for i in sorted(six)]
    for i,layer,books,fixed,note in specifications:
        row,path,refs = scope.examples[i]
        needed = union(BIT[b] for b in books.split())
        given = set(row) | ({scope.person} if fixed else set())
        def theory(mask):
            return {j for j in scope.full if scope.on(layer,mask,j)}
        def extra(mask):
            return [a for a in note if a in WB and mask & BIT['WB'] or a in LS and mask & BIT['LS']]
        selected = theory(needed)
        _trace(laws,selected | set(range(start,start+len(note))),given,path)
        check(given,selected,note,bad=True)
        drops = {}
        for b in books.split():
            # 去掉所需书中任一本，其他六书全部留下，比只验原组少一本更强。
            mask = ALL ^ BIT[b]
            active = theory(mask)
            # 各试读在原有五个附加位置上分别开关，不能移动位置。
            unavailable = {start+j for j,a in enumerate(note) if a not in extra(mask)}
            drops[b] = check(given,active,note,unavailable)
        units = [[j] if j != 11758 else [11758,11759] for j in path if j != 11759]
        for unit in units:
            check(given,scope.full,note,unit)
        for x in given:
            if not fixed or x != scope.person:
                check(given-{x},scope.full,note)
        print('实例',i,layer,'定人' if fixed else '原域','附加投射',len(note),
              '逐撤分书', {b:len(z) for b,z in drops.items()}, '撤律组',len(units),
              '撤输入',len(given)-int(fixed))
        if verbose:
            print('外给',row,'路径',path,'原证书逐撤模型',refs,'撤书后在外给和公共量之外的全部真值',drops)
    # “取阳后”只作为有据的同一次反应补证，另核不带此项的旧例。
    row = set(scope.examples[134975][0]) | {23447,scope.person}
    check(row,scope.full,[],bad=True)
    for b in ('SW','LS','SH','WB'):
        check(row,{j for j in scope.full if scope.on('联合',ALL ^ BIT[b],j)},[])
    print('134975 补同次取阳前件后，四书仍缺一不可')


def suite(r):
    # 未进入任何极小证明的分书可以删掉；把每次检验补至允许上限只会增加覆盖。
    used = union(s for key in r.families for s in key)
    width = max(k for k in range(8) if r.hist[k])
    panels = [s for s in SETS if SIZE[s] == width and s & used == s]
    # 一行有几组独立来源，只要一次检验包含其中任一组即可。
    needs = {sum(1<<i for i,s in enumerate(panels) if any(t & s == t for t in key))
             for key in r.families}
    mandatory = union(m for m in needs if count(m) == 1)
    rest = [m for m in needs if not m & mandatory]
    spare = [1<<i for i in range(len(panels)) if not mandatory & (1<<i)]
    for k in range(len(spare)+1):
        best = [mandatory | mask for extra in combinations(spare,k)
                for mask in [union(extra)] if all(m & mask for m in rest)]
        if best:
            return count(best[0]),len(best),[names(s) for i,s in enumerate(panels) if best[0] & (1<<i)]
    raise ValueError('缺少全覆盖组合')


def report(results, show):
    for (layer, fixed, limit), r in results.items():
        profiles = [r.hist[k] for k in (*range(8),None)]
        same = [names(s) for s in SETS if not r.hist[None] and
                r.hits[s] == r.hits[ALL] and all(r.hits[t]<r.hits[s] for t in SUB[s])]
        print(layer, '定人' if fixed else '原域', '限来源' if limit else '同给', profiles,
              '一次合用', same, '独有极小组数', sum(r.exclusive.values()), flush=True)
        require(sum(r.families.values()) == r.hits[ALL] and sum(profiles) == r.hits[ALL]+r.hist[None],
                '分层合数不符')
        if not r.hist[None]:
            print('逐例上限内最少检验数、等宽最优方案数、示例',suite(r))
        if not limit:
            print('分层', {k: [r.signature[k,t] for t in ('肯否','析取','二元')] +
                   [r.pattern[k,t] for t in ('同刻恶寒','同位迟数','限两法')]
                   for k in range(8) if r.hist[k]})
            top = max(k for k in range(8) if r.hist[k])
            print('最高', [(names(s), r.minimal[s], r.exclusive[s]) for s in SETS
                          if SIZE[s] == top and r.minimal[s]])
        if show:
            for s in SETS:
                print(names(s), r.hits[s], r.minimal[s],r.exclusive[s])
            for key in sorted(r.families):
                print('可替代的极小组', ' | '.join(map(names,key)), r.families[key])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--all', action='store_true', help='按组合列出累计和包含极小次数')
    args = parser.parse_args()
    p, links, meta, pages = read()
    scope = Scope(p, links, meta)
    prior, reading, daily, single = sweep(scope,pages)
    print('每行前九数依次为最少零至七书的行数和七书仍漏数。分层按肯否、析取、二元、'
          '同给形似伤寒和不恶寒、同给迟与右洪数、限取汗下统计，后三项可交叠。')
    if args.all:
        print('每个组合的三列为累计命中、包含极小、唯一极小。书号顺序',BOOK)
    print('原表')
    report(prior, args.all)
    print('只纳入头痛日作')
    report(single.out,args.all)
    print('第二十二条注文同刻投影')
    report(reading.out, args.all)
    print("再纳入头痛日作")
    report(daily.out,args.all)
    examples(scope, reading, daily, args.all)


if __name__ == '__main__':
    main()
