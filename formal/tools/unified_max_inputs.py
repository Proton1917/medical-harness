"""在有据联合的完整表上求可自由给入的项目。只读原证书，不改规则或病例。"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
import json
from math import prod
import sys

from global_family_check import _erase
from global_ledger import require
from global_solver_families import Index, _compact, _ZDD
from unified_constellation import DATA, Scope, read

OBSERVE = {"observed", "observed_on", "exam", "pulse_feature", "pulse_pattern"}
RECORD = OBSERVE | {"history", "happened", "periodic", "pulse_history", "reaction",
                    "response", "follow_up", "exposure", "frequency"}
GROUPS = {"观察": OBSERVE, "观察与病史": RECORD, "分类": {"class", "patient_class"},
          "范围": {"scope"}}


def family():
    """分段略过档案大页，只提取完整表的整组反例图。"""
    section = None
    with DATA.open("rb") as f:
        start = True
        while True:
            line = f.readline(262144)
            require(line, "缺完整反证族")
            first, start = start, line.endswith(b"\n")
            if not first:
                continue
            if line.startswith(b' "'):
                section = line.split(b'"', 2)[1]
            if section == b"families" and line.startswith(b'   "joint":'):
                if not start:
                    line += f.readline()
                return json.loads(line.rstrip(b",\n").split(b":", 1)[1])


def original():
    """比较两条读取路线。逐行检查全表反证、逐撤见证及两种投影的双向覆盖。"""
    p, links, meta, pages = read()
    scope = Scope(p, links, meta)
    raw = family()
    full = Index(raw)
    require(full.counts[full.root] == 479127, "整组反证数有变")
    base = len(scope.atoms)
    ordinary = _erase(raw, base, None)
    fixed = _erase(raw, base, scope.person)
    require((ordinary.counts[ordinary.root], fixed.counts[fixed.root],
             fixed.deletions[fixed.root]) == (208983, 67682, 826778), "固定投影数改变")
    orders = bytearray(ordinary.counts[ordinary.root])
    reverse = [None] * fixed.counts[fixed.root]
    for batch in scope.batches(pages):
        for i, row in batch:
            k = ordinary.rank(row)
            require(k is not None and not orders[k], ("固定规则投影重复或遗漏", i))
            orders[k] = 1
            if i in scope.patient:
                k = fixed.rank([x for x in row if x != scope.person])
                require(k is not None and reverse[k] is None, ("固定受诊者投影重复或遗漏", i))
                reverse[k] = i
    require(all(orders) and None not in reverse, "整组投影缺少固定表来源")
    return Archive(scope.atoms, scope.domain - {scope.person}, fixed, reverse)


def projected(index, pool, background, code):
    """固定项并入前提，域外项不可自由给入。合并方向时重新排序并按包含取极小。"""
    order = list(dict.fromkeys(code(x) for x in index.order if x in pool))
    d = _ZDD(order)
    memo = [0, 1]
    for i, left, right in index.nodes:
        key = index.order[i]
        a, b = memo[left], memo[right]
        if key in background:
            result = d.union(a, b)
        elif key not in pool:
            result = a
        else:
            x = code(key)
            k = d.rank[x]
            if k < min(d.var[a], d.var[b]):
                result = d.node(k, a, d.without(b, a))
            else:
                result = d.union(a, d.product(d.single(x), b))
        memo.append(result)
    nodes, root, _ = _compact(d, memo[index.root], {})
    return Index(dict(nodes=nodes, order=order, root=root))


class Archive:
    def __init__(self, atoms, domain, index, reverse):
        self.atoms, self.domain, self.index = atoms, domain, index
        self.rows = {tuple(index.nth(i)): number for i, number in enumerate(reverse)}
        self.people = sorted(self.subset({"patient_class"}))
        require(len(self.rows) == 67682 and len(domain) == 20455 and
                self.people == [23622, 36412, 36414, 36417, 41008] and
                all(-x not in domain for x in self.people), "受诊者背景范围或相反项有变")

    def subset(self, kinds):
        return {x for x in self.domain if self.atoms[abs(x)][0] in kinds}

    def panel(self, group, axis=False, background=None):
        pool = self.domain if group == "全表" else self.subset(GROUPS[group])
        if background is not None:
            require(set(background) <= set(self.people), "固定项只接受登记的受诊者分类号")
            pool = pool.difference(self.people)
        return Panel(self, pool, set(background or ()), axis)


class Panel:
    def __init__(self, archive, pool, background, axis):
        code = abs if axis else lambda x: x
        require(not pool & background, "固定项不得重新作自由项")
        self.pool = set(map(code, pool))
        self.index = index = projected(archive.index, pool, background, code)
        self.active = {index.order[v] for v, _, _ in index.nodes}
        self.rows = {}
        # 从原行直接算，逐一取回保留项的原行号。合并或产生真超集都须保留覆盖。
        allow = pool | background
        for row, number in archive.rows.items():
            if allow.issuperset(row):
                key = tuple(sorted(code(x) for x in row if x not in background))
                self.rows.setdefault(key, number)
        if len(self.rows) != index.counts[index.root]:
            smaller = {tuple(index.nth(i)) for i in range(index.counts[index.root])}
            for key in list(self.rows):
                if key not in smaller:
                    require(self._covered(set(key)), ("投影丢失反例", self.rows[key]))
                    del self.rows[key]
        require(len(self.rows) == index.counts[index.root] and
                all(tuple(index.nth(i)) in self.rows for i in range(index.counts[index.root])),
                "投影的来源或编号不全")
        require(() not in self.rows, "固定背景自身已冲突")
        self.edges = sorted(self.rows)

    def _covered(self, keep):
        """只在投影后确有真超集时回查。"""
        d = self.index
        stack = [d.root]
        seen = {0}
        while stack:
            n = stack.pop()
            if n == 1:
                return True
            if n not in seen:
                seen.add(n)
                j, l, r = d.nodes[n-2]
                stack.append(l)
                if d.order[j] in keep:
                    stack.append(r)
        return False

    def query(self, keep):
        """一次正向求命中，一次反向求每个缺项的复加障碍。返回的均是原表行号。"""
        d = self.index
        require(keep <= self.pool, ("不在面板内", sorted(keep-self.pool)))
        reached = [False, True]
        for v, l, r in d.nodes:
            reached.append(reached[l] or d.order[v] in keep and reached[r])

        def finish(node, prefix):
            trail = list(prefix)
            while node > 1:
                j, left, right = d.nodes[node-2]
                if reached[left]:
                    node = left
                else:
                    trail.append(d.order[j])
                    node = right
            require(node == 1, "无反例的路径")
            return self.rows[tuple(sorted(trail))]

        if reached[d.root]:
            return finish(d.root, ()), {}
        prefixes = {d.root: ()}
        lost = {}
        for i in range(len(d.nodes)+1, 1, -1):
            if i not in prefixes:
                continue
            j, l, r = d.nodes[i-2]
            x = d.order[j]
            prior = prefixes.pop(i)
            prefixes[l] = prior
            if x in keep:
                prefixes[r] = (*prior, x)
            elif reached[r] and x not in lost:
                lost[x] = finish(r, (*prior, x))
        return None, lost

    def check(self, omit):
        """第二种检查不依赖决策图的查找次序。按集合逐行找反证和每一项的必要性。"""
        require(omit <= self.pool, ("越界撤项", sorted(omit-self.pool)))
        failed, lost = self.query(self.pool-omit)
        sole = set()
        proofs = {k: x for x, k in lost.items()}
        require(len(proofs) == len(lost), "同一反例不能单独阻止两个不同的复加项")
        missed = False
        for row, k in self.rows.items():
            hits = omit.intersection(row)
            if not hits:
                missed = True
            if k == failed:
                require(not hits, ("错指原反例", k))
            if len(hits) == 1:
                sole.update(hits)
            if k in proofs:
                require(hits == {proofs[k]}, ("逐撤见证错位", k))
        require(missed == (failed is not None) and (missed or lost.keys() == sole),
                "逐行与压缩图的扩充判断不符")
        return failed, lost

    def extend(self, keep, omit):
        """查找包含 keep、避开 omit 的极大面板。先为每个强制撤项同时保住一组反例的余项。"""
        require(not keep & omit and (keep | omit) <= self.pool, "指定项目越界或自相矛盾")
        if not omit <= self.active:
            return None
        witnesses = {x: [] for x in omit}
        for row in self.edges:
            xs = omit.intersection(row)
            if len(xs) == 1:
                x = xs.pop()
                witnesses[x].append(set(row)-{x})

        def search(seed):
            fail, blocked = self.query(seed)
            if fail is not None:
                return None
            missing = omit - blocked.keys()
            if not missing:
                return seed
            x = min(missing, key=lambda a: (len(witnesses[a]), a))
            for other in sorted(witnesses[x], key=lambda row: len(row-seed)):
                found = search(seed | other)
                if found is not None:
                    return found
            return None

        start = search(keep)
        if start is None:
            return None
        final = (self.pool-self.active) | start
        for x in sorted(self.active-start-omit):
            final.add(x)
            if self._covered(final):
                final.remove(x)
        excluded = self.pool-final
        fail, blocked = self.check(excluded)
        require(fail is None and blocked.keys() == excluded and omit <= excluded and keep <= final,
                "扩展不极大或违背指定项")
        return excluded


def candidate(edges):
    """只负责提出一组短撤项。总数的证明来自不交叠反例。"""
    occurrence = defaultdict(list)
    weights = []
    scores = Counter()
    length = max(map(len, edges), default=0)
    width = len(edges).bit_length()
    for i, row in enumerate(edges):
        w = 1 << (width * (length-len(row)))
        weights.append(w)
        for x in row:
            scores[x] += w
            occurrence[x].append(i)
    pending = len(edges)
    order = []
    while pending:
        x = max(scores, key=lambda v: (scores[v], -v))
        order.append(x)
        for i in occurrence[x]:
            if weights[i]:
                for y in edges[i]:
                    scores[y] -= weights[i]
                weights[i] = 0
                pending -= 1
    take = set(order)
    remaining = [take.intersection(e) for e in edges]
    for x in order:
        if not any(len(remaining[i]) == 1 for i in occurrence[x]):
            take.remove(x)
            for i in occurrence[x]:
                remaining[i].remove(x)
    return take


def packing(rows, chosen):
    """与每个候选撤项只相交一次的反例中，各挑一条，要求彼此无公共项目。"""
    group = {x: [] for x in chosen}
    for e in rows:
        meet = chosen.intersection(e)
        require(meet, ("仍有未覆盖的反例", e))
        if len(meet) == 1:
            group[meet.pop()].append(e)

    def find(choices):
        if not choices:
            return []
        x = min(choices, key=lambda k: (len(choices[k]), k))
        for row in sorted(choices[x], key=len):
            taken = set(row)
            rest = {y: [a for a in options if taken.isdisjoint(a)]
                    for y, options in choices.items() if y != x}
            if all(rest.values()):
                answer = find(rest)
                if answer is not None:
                    return [row, *answer]
        return None

    selected = find(group)
    require(selected is not None, "没有找到相同大小的不交叠反例，不能断言最优")
    return sorted(selected)


def restrict(rows, pack):
    """达到下界时只能从每组取一个。凡只有一组能命中某行，该组只许取能命中该行的值。"""
    slots = [set(e) for e in pack]
    owner = {x: i for i, e in enumerate(pack) for x in e}
    require(len(owner) == sum(map(len, pack)), "反例有交叠")
    def collect(items):
        table = {}
        for key, row in items:
            if key not in table or len(row) < len(table[key]):
                table[key] = row
        return table
    pending = collect((frozenset(owner.keys() & set(e)), e) for e in rows)
    proof = []
    while True:
        total = sum(map(len, slots))
        again = {}
        for reduced, row in pending.items():
            require(reduced, ("无可选项", row))
            groups = {owner[x] for x in reduced}
            if any(reduced.issuperset(slots[i]) for i in groups):
                continue
            if len(groups) == 1:
                i = next(iter(groups))
                slots[i].intersection_update(reduced)
                proof.append((i, row))
            else:
                again[reduced] = row
        valid = frozenset().union(*slots)
        pending = collect((valid & set_e, row) for set_e, row in again.items())
        if len(valid) == total:
            return slots, pending, proof


def partition(slots, clauses):
    """同一剩余条件的各组共用一个块。只在块内穷举，块间做独立乘积。"""
    owner = {x: i for i, options in enumerate(slots) for x in options}
    parts = [{i} for i in range(len(slots))]
    for e in clauses:
        joint = {owner[x] for x in e}
        overlap = [p for p in parts if not p.isdisjoint(joint)]
        parts = [p for p in parts if p.isdisjoint(joint)]
        parts.append(set().union(*overlap))
    return sorted(tuple(sorted(p)) for p in parts)


class Optima:
    def __init__(self, panel, proposal=None, protect=frozenset()):
        self.panel = panel
        self.protect = protect
        self.rows = panel.rows if not protect else {
            tuple(x for x in e if x not in protect): i for e, i in panel.rows.items()}
        require(() not in self.rows, "要求保留的项已经包含整个反例")
        rows = sorted(self.rows)
        self.chosen = candidate(rows) if proposal is None else proposal
        self.pack = packing(rows, self.chosen)
        slots, pending, proof = restrict(rows, self.pack)
        self.steps = proof
        self.slots = slots
        # 纳入多次收缩后仍有用的最小条件。更大的条件由较小者保证。
        self.left = {e: pending[e] for e in pending if not any(f < e for f in pending)}
        self.parts = partition(slots, self.left)
        self.blocks = []
        for part in self.parts:
            local = set().union(*(slots[i] for i in part))
            required = [e for e in self.left if local.issuperset(e)]
            self.blocks.append([a for a in product(*(sorted(slots[i]) for i in part))
                                if all(not e.isdisjoint(a) for e in required)])
        self.count = prod(map(len, self.blocks))
        self.verify()

    def verify(self):
        """反向核验每次收缩、每个没选到的局部组合和每条旧反例。"""
        require(self.count > 0 and len(self.chosen) == len(self.pack)
                and all(e in self.rows for e in self.pack)
                and len(set().union(*self.pack)) == sum(map(len, self.pack)),
                "缺少达到下界的方案或不交叠证书")
        restore = [set(e) for e in self.pack]
        for i, e in self.steps:
            require(e in self.rows and all(not options.intersection(e) for j, options in enumerate(restore)
                                        if i != j), ("跨组误删", i, e))
            restore[i].intersection_update(e)
        require(restore == self.slots and all(restore), "取值收缩没有证据")
        require(len(self.parts) == len(self.blocks) and
                sorted(i for part in self.parts for i in part) == list(range(len(restore))),
                "分块重复或缺项")
        require(all(e in self.rows for e in self.left.values()), "剩余条件没有原表来源")
        masks = {}
        for j, (part, choices) in enumerate(zip(self.parts, self.blocks)):
            whole = (1 << len(choices))-1
            all_choices = set(product(*(sorted(restore[i]) for i in part)))
            require(len(set(choices)) == len(choices) and set(choices) <= all_choices,
                    ("块内赋值重复或越界", part))
            outside = set().union(*(s for i, s in enumerate(restore) if i not in part))
            for omitted in all_choices-set(choices):
                free = outside.union(omitted)
                require(any(free.isdisjoint(e) for e in self.left.values()),
                        ("删去的局部组合可能仍有解", omitted))
            for k, choice in enumerate(choices):
                for x in choice:
                    masks[x] = j, masks.get(x, (j, 0, whole))[1] | (1 << k), whole
        self.available = set(masks)
        self.forced = {x for x, (_, mask, whole) in masks.items() if mask == whole}
        # 每条原反例至少有一个块，无论该块选哪种赋值，都会碰到它。
        for e in self.rows:
            hit = {}
            for x in e:
                if x not in masks:
                    continue
                i, mask, whole = masks[x]
                hit[i] = hit.get(i, 0) | mask
                if hit[i] == whole:
                    break
            else:
                raise ValueError(("存在未覆盖反例的块间组合", self.rows[e]))
        for k in {0, self.count//2, self.count-1}:
            pick = self.nth(k)
            require(self.rank(pick) == k and len(pick) == len(self.pack), ("编号不往返", k))

    def filtered(self, keep, omit):
        require((keep | omit) <= self.panel.pool and not keep & omit, "所需项越界或自相矛盾")
        if not omit <= self.available:
            return 0, None
        answer = 1
        example = set()
        for choices in self.blocks:
            must = omit.intersection(set().union(*choices))
            suitable = [a for a in choices if keep.isdisjoint(a) and must.issubset(a)]
            if not suitable:
                return 0, None
            answer *= len(suitable)
            example.update(suitable[0])
        return answer, example

    def bounds(self, keep, omit):
        return self.filtered(keep, omit)[0]

    def nth(self, k):
        require(0 <= k < self.count, ("最大面板编号越界", k))
        out = set()
        for choices in reversed(self.blocks):
            k, digit = divmod(k, len(choices))
            out.update(choices[digit])
        return out

    def rank(self, omit):
        k = 0
        if not omit <= self.available:
            return None
        for choices in self.blocks:
            matched = [i for i, a in enumerate(choices) if omit.issuperset(a)]
            if len(matched) != 1:
                return None
            k = k*len(choices) + matched[0]
        return k if self.nth(k) == omit else None


def reduce_extra(edges, chosen, last=()):
    """删除当前选择中没有单独挡住任何反例的项。"""
    patterns = {frozenset(chosen.intersection(e)) for e in edges}
    require(frozenset() not in patterns, "候选漏掉反例")
    chosen = set(chosen)
    for x in sorted(chosen, key=lambda x: (x in last, x)):
        if frozenset((x,)) not in patterns:
            patterns = {e-{x} if x in e else e for e in patterns}
            chosen.remove(x)
    return chosen


def proposed(edges, reference, keep):
    """从已知方案补足改动，也从头求解。两种候选须通过同一组下界与覆盖检查。"""
    choices = []
    for seed in (reference.chosen, reference.nth(0), reference.nth(reference.count-1), set()):
        seed = seed-keep
        added = candidate([e for e in edges if seed.isdisjoint(e)])
        choices.append(reduce_extra(edges, seed|added))
    take = min(choices, key=len)
    # 若取同列另一方向及二元反例的另一端，可使多个旧选择一并多余，另作候选。
    signs = set().union(*edges)
    repeats = {frozenset(e) for e in edges if len(e) == 2}
    for x in sorted(take):
        if -x not in signs or -x in take:
            continue
        for pair in sorted([e for e in repeats if x in e], key=sorted):
            if pair <= take:
                continue
            trial = reduce_extra(edges, take | pair | {-x}, (pair-{x}) | {-x})
            if len(trial) < len(take):
                take = trial
    return take


def protected(opt, keep):
    """保留某项是一种测量要求，不改变允许外给的记录集合。"""
    rows = sorted({tuple(x for x in e if x not in keep) for e in opt.panel.edges})
    chosen = proposed(rows, opt, keep)
    result = Optima(opt.panel, chosen, keep)
    fail, blocked = opt.panel.check(result.nth(0))
    require(fail is None and blocked.keys() == result.nth(0) and not result.available & keep,
            "保留条件下未达到下界")
    return result


def sensitivity(a, menu):
    opt = Optima(a.panel(menu))
    summary(menu, opt)
    costs = Counter()
    tests = [{x} for x in sorted(opt.forced)]
    if menu == "全表":
        tests.append({34927, 35215})
    for keep in tests:
        result = protected(opt, keep)
        delta = len(result.pack)-len(opt.pack)
        require(delta > 0, ("原判必撤有误", keep))
        if len(keep) == 1:
            costs[delta] += 1
        print("保留", sorted(keep), "最少撤", len(result.pack), "增加", delta,
              "个数", result.count, "不交叠反例", sorted(result.rows[e] for e in result.pack),
              "撤项例", sorted(result.nth(0)), flush=True)
    print(menu, "单独要求保留时额外要撤的数量及对应项目数",
          [(0, len(opt.panel.pool)-len(opt.forced)), *sorted(costs.items())])



def summary(label, opt):
    panel = opt.panel
    sizes = (len(panel.pool), len(panel.edges), len(panel.index.nodes), len(panel.active),
             len(opt.pack), len(panel.pool)-len(opt.pack), len(opt.forced), len(opt.available), opt.count)
    print(label, "项目、极小反例、图节点、反例所涉项、最少撤项、最多保留、必撤、至少一案撤过、最优方案数",
          *sizes, flush=True)
    return sizes


def cohorts(a):
    """同一人同诊，五个身份项固定或暂不外给。只在投影图逐节点相同时复用结论。"""
    for group in ("全表", "观察"):
        saved = {}
        signatures = {}
        for mask in range(32):
            bg = {x for i, x in enumerate(a.people) if mask & (16 >> i)}
            pool = a.domain-set(a.people) if group == "全表" else a.subset(OBSERVE)
            idx = projected(a.index, pool, bg, lambda x: x)
            signature = (23622 in bg and group == "全表",
                         bool(bg.intersection((36412, 36414, 36417))), 41008 in bg)
            graph = idx.nodes, idx.root, idx.order
            if signature in signatures:
                require(graph == signatures[signature], ("人群内投影不同", mask))
            else:
                require(graph not in signatures.values(), "人群投影差异并未出现")
                signatures[signature] = graph
                opt = Optima(a.panel(group, background=bg))
                s = summary(group+" "+"".join(str(int(x)) for x in signature), opt)
                heat, _, damp = signature
                expected = (81+heat+damp, 20451394564191682560*(1+heat)) if group == "全表" else (
                    18+damp, 1024)
                require((s[4], s[-1]) == expected, ("背景结论有变", group, bg))
                saved[signature] = [e[0] for e in opt.panel.edges if len(e) == 1]
                print("单项即受阻", sorted(saved[signature]))
        print(group, "已比对 32 组，反例族种数", len(signatures))


def spectrum(edges, collapse=False):
    """计数极小撤项，按撤项数返回系数。正条件须命中，负条件须有一个避开的候选。"""
    marks = defaultdict(list)
    for i, e in enumerate(edges):
        for x in e:
            marks[x].append(i)
    labels = {}
    # 出现位置完全相同的项只能撤其中一个，复算时可把它们作为同一分支的不同取值。
    codes = {x: 1 << labels.setdefault(tuple(rows) if collapse else x, len(labels))
             for x, rows in sorted(marks.items())}
    ways = Counter(codes.values())
    width = len(marks)+1
    base = 1 << width
    size = getattr(int, "bit_count", lambda x: bin(x).count("1"))

    def bits(mask):
        while mask:
            x = mask & -mask
            yield x
            mask ^= x

    def union(masks):
        accum = 0
        for m in masks:
            accum |= m
        return accum

    def minimal(masks):
        posting = defaultdict(list)
        out = []
        for e in sorted(set(masks), key=lambda x: (size(x), x)):
            if not e:
                return (0,)
            terms = list(bits(e))
            if any(e & f == f for x in terms for f in posting.get(x, ())):
                continue
            posting[min(terms, key=lambda x: len(posting.get(x, ())))].append(e)
            out.append(e)
        return tuple(out)

    def simplify(pos, neg):
        scale = 1
        while True:
            pos = minimal(pos)
            if not pos:
                return scale if all(neg) else 0
            if not pos[0]:
                return 0
            must = union(e for e in pos if not e & (e-1))
            if must:
                scale *= prod(base*ways[x] for x in bits(must))
                pos = [e for e in pos if not e & must]
                neg = [[e for e in g if not e & must] for g in neg]
                continue
            active = union(pos)
            tests = set()
            for g in neg:
                if any(not e & active for e in g):
                    continue
                small = minimal(e & active for e in g)
                left = tuple(e for e in small if not any(m & e == m for m in pos if m <= e))
                if not left:
                    return 0
                tests.add(left)
            never = union(g[0] for g in tests if len(g) == 1)
            if not never:
                return scale*visit(pos, tuple(sorted(tests)))
            pos = [e & ~never for e in pos]
            neg = [g for g in tests if len(g) > 1]

    @lru_cache(maxsize=16000)
    def visit(pos, neg):
        parts = []
        for e in (*pos, *map(union, neg)):
            for prior in parts.copy():
                if prior & e:
                    e |= prior
                    parts.remove(prior)
            parts.append(e)
        if len(parts) > 1:
            return prod(simplify([e for e in pos if e & part],
                                 [g for g in neg if g[0] & part]) for part in parts)
        # 此处权重只决定先分哪一项。两支均算，系数全程使用整数。
        score = Counter()
        for e in pos:
            w = 2**(-size(e)/2)
            for i in bits(e):
                score[i] += w
        x = max(score, key=score.get)
        skip = simplify([e & ~x for e in pos], neg)
        fresh = [e ^ x for e in pos if x & e]
        take = simplify([e for e in pos if not x & e],
                        [[e for e in g if not x & e] for g in neg] + [fresh])
        return skip + base*ways[x]*take

    packed = simplify([union(codes[x] for x in row) for row in edges], [])
    visit.cache_clear()
    return {i: v for i in range(width) if (v := (packed >> (width*i)) & (base-1))}


def cardinalities(a):
    observe = a.panel("观察")
    regular = Optima(observe)
    summary("观察", regular)
    hist = spectrum(observe.edges)
    require(hist and hist[min(hist)] == regular.count and min(hist) == len(regular.pack),
            "两种算法的最少撤项或最优方案数不同")
    print("全部观察极大面板，撤项数与方案数", sorted(hist.items()), "合计", sum(hist.values()), flush=True)
    require(hist == spectrum(observe.edges, True), "合用相同出现位置的项以后计数改变")
    print("第二次压缩计数逐项相符", flush=True)
    # 在全图中取一个没有横跨两域的子域，任一局部极大面板可再扩大全域。
    active = observe.active
    crossing = {frozenset(e)-active for e in a.rows
                if not active.isdisjoint(e) and not active.issuperset(e)}
    singles = {next(iter(e)) for e in crossing if len(e) == 1}
    outside = [e for e in a.rows if active.isdisjoint(e) and singles.isdisjoint(e)]
    pool = set().union(*outside)
    cut = candidate([tuple(sorted(e)) for e in crossing if pool.issuperset(e)])
    extra = [e for e in outside if cut.isdisjoint(e)]
    extra_pool = set().union(*extra)
    combined = active | extra_pool
    require(not active & extra_pool and
            {e for e in a.rows if combined.issuperset(e)} == set(observe.edges) | set(extra),
            "出现跨域反例，不能相乘")
    other = spectrum(extra)
    require(other == spectrum(extra, True), "附加分量压缩前后不一致")
    print("独立附加域，项目、反例、极大面板数", len(extra_pool), len(extra), sum(other.values()))
    print("全表极大面板数下界", sum(hist.values())*sum(other.values()))


def local_test(a):
    """溢饮、淋家、疮家三项，直接穷举原域，核对大小不同的极大面板。"""
    ids = (3191, 36412, 36414)
    p = Panel(a, set(ids), set(), False)
    require(p.rows == {(3191, 36412): 79351, (3191, 36414): 79352}, "原反例改变")
    o = Optima(p)
    free = [set(x for x, b in zip(ids, bits) if b) for bits in product(range(2), repeat=3)]
    free = [s for s in free if not any(s.issuperset(e) for e in p.edges)]
    maximal = [s for s in free if not any(s < t for t in free)]
    require(maximal == [{36412, 36414}, {3191}] and o.count == 1 and o.nth(0) == {3191},
            "三项实例的极大和最大混淆")
    for states in product(range(3), repeat=3):
        keep, omit = ({x for x, k in zip(ids, states) if k == v} for v in (1, 2))
        expected = [p.pool-s for s in maximal if keep <= s and omit.isdisjoint(s)]
        found = p.extend(keep, omit)
        require((found in expected if expected else found is None) and
                o.bounds(keep, omit) == sum(len(t) == 1 for t in expected), ("指定项", states))
    print("原反例 79351、79352，全部 8 个子集与 27 种保留或排除条件通过")


def regression(a):
    local_test(a)
    require(len({abs(x) for x in a.domain}) == 20228 and sum(x < 0 for x in a.domain) == 334,
            "原子正反方向有变")
    primary = Optima(a.panel("全表"))
    require(summary("有号", primary) == (20455, 67682, 5919, 1008, 83, 20372, 34, 172,
                                         122708367385150095360), "全表结论有变")
    require(min(map(len, primary.panel.edges)) == 2 and
            list(primary.left.values()) == [(-35216, 34927, 35215, 35954)] and
            primary.bounds({34927, 35215}, set()) == 0, "两组选择不再由第 206638 行约束")
    axes = Optima(a.panel("全表", True), set(map(abs, primary.chosen)))
    require(summary("整列", axes) == (20228, 64432, 6310, 974, 82, 20146, 35, 169,
                                      30677091846287523840), "整列结论有变")
    for opt in (primary, axes):
        for k in (0, opt.count-1):
            sample = opt.nth(k)
            fail, blocked = opt.panel.check(sample)
            require(fail is None and blocked.keys() == sample and
                    opt.bounds(set(), sample) == 1, "最少撤项缺见证")
        x = min(sample)
        require(opt.panel.check(sample-{x})[0] is not None, "少撤一项未失败")
        unused = min(opt.panel.pool-opt.panel.active)
        require(unused not in opt.panel.check(sample | {unused})[1], "误报极大")
    tables = {}
    for group in GROUPS:
        for axis in (False, True):
            o = Optima(a.panel(group, axis))
            summary(group+("整列" if axis else "有号"), o)
            if not axis:
                tables[group] = o
            require(o.count == tables[group].count, ("分域整列与有号计数不同", group))
    obs, extra = tables["观察"], tables["观察与病史"]
    require((len(obs.pack), len(extra.pack), obs.count, extra.count) == (18, 18, 1024, 768)
            and obs.available-extra.available == {38248}, "观察与病史范围有变")
    other = obs.panel.extend({3289}, set())
    require(other is not None and len(other) > len(obs.pack) and
            obs.panel.extend({3289, -26891}, set()) is None, "脉浮与明否浮特征的对照失效")
    print("保留 3289 后实际扩到的观察极大面板", len(obs.panel.pool)-len(other), "项")
    cohorts(a)


def show_choices(a, opt):
    print("原反例行号、全部项目、收缩后取值")
    for e, slot in zip(opt.pack, opt.slots):
        print(opt.rows[e], list(e), sorted(slot))
    print("逐步收缩所用反例", [(i, opt.rows[e]) for i, e in opt.steps])
    print("剩余条件", [(sorted(e), opt.rows[row]) for e, row in opt.left.items()])
    print("块内选项数与块数", sorted(Counter(map(len, opt.blocks)).items()))
    print("所有最少撤项方案都撤去", sorted(opt.forced))
    for x in sorted(opt.available):
        print(x, "必撤" if x in opt.forced else "可选", *a.atoms[abs(x)])


def show_panel(o, omit):
    failed, lost = o.panel.check(omit)
    if failed is not None:
        print("无普遍补全，已含原反例", failed)
        return
    if omit != lost.keys():
        print("可自由给定，仍可分别加入", sorted(omit-lost.keys()))
        return
    k = o.rank(omit)
    print("极大面板，保留", len(o.panel.pool)-len(omit), "项，",
          "未达原域最大基数" if k is None else f"最大基数方案编号 {k}")
    print("撤去", sorted(omit))
    print("逐项复加时命中的原反例", sorted(lost.items()))


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--menu", choices=["全表", *GROUPS], default="全表")
    ap.add_argument("--axis", action="store_true", help="按无号的列计。每列保留原可给的方向")
    ap.add_argument("--people", type=int, nargs="*", help="固定所列身份，其余身份不外给。无参数为均不外给")
    ap.add_argument("--verify", action="store_true", help="查全部分域、反例对照和 32 种受诊者背景")
    ap.add_argument("--sensitivity", action="store_true", help="在全表及观察有号项中逐一强制保留")
    ap.add_argument("--cardinalities", action="store_true", help="计数观察域全部极大面板并算全域下界")
    ap.add_argument("--certificate", action="store_true", help="列出不交叠反例和全部最优方案的分组")
    ap.add_argument("--index", type=int, help="按零起编号取一份最大基数面板")
    ap.add_argument("--check", type=int, nargs="*", help="列出所有撤项，检查剩余面板")
    ap.add_argument("--keep", type=int, nargs="*", default=[], help="查询时要求留在面板中的项")
    ap.add_argument("--omit", type=int, nargs="*", default=[], help="查询时要求不在面板中的项")
    args = ap.parse_args()
    sys.setrecursionlimit(max(6000, sys.getrecursionlimit()))
    a = original()
    if args.verify:
        regression(a)
        return
    if args.sensitivity:
        sensitivity(a, "观察")
        sensitivity(a, "全表")
        return
    if args.cardinalities:
        cardinalities(a)
        return
    if args.people is not None and args.menu not in ("观察", "全表"):
        ap.error("固定受诊者分类时选择全表或观察")
    panel = a.panel(args.menu, args.axis, args.people)
    seed = None
    if args.axis and args.menu == "全表":
        seed = set(map(abs, candidate(a.panel(args.menu, False, args.people).edges)))
    opt = Optima(panel, seed)
    summary(args.menu, opt)
    if args.certificate:
        show_choices(a, opt)
    if args.index is not None:
        show_panel(opt, opt.nth(args.index))
    if args.check is not None:
        show_panel(opt, set(args.check))
    if args.keep or args.omit:
        keep, omit = set(args.keep), set(args.omit)
        count, pick = opt.filtered(keep, omit)
        print("符合指定项的原最大基数方案数", count)
        linked = args.menu == "全表" and keep == {34927, 35215}
        if (not count and not omit and not args.axis and args.people is None
                and args.menu in ("全表", "观察") and (len(keep) == 1 or linked)):
            tighter = protected(opt, keep)
            print("保留所指项时，最少撤", len(tighter.pack), "方案数", tighter.count,
                  "不交叠反例", sorted(tighter.rows[e] for e in tighter.pack))
            pick = tighter.nth(0)
        if pick is None:
            pick = panel.extend(keep, omit)
        if pick is None:
            print("无符合指定项的极大面板")
        else:
            show_panel(opt, pick)


if __name__ == "__main__":
    main()
