"""有据联合单后件表的任意层扩充。固定同项正反相斥，隐键独立，逐个可见赋值比较。
下界把修补点的隐值取交，按前件与后件分配不同的律。上界把全部标记逆序消去。
"""
from argparse import ArgumentParser, Namespace
from collections import Counter, defaultdict
from itertools import combinations, product
from mmap import ACCESS_READ, mmap

from global_document import MARK, Sections
from global_ledger import require
from unified_irredundance import (DATA, Table, components, conflict, original, rectangles,
                                 split_rows, test_family)


def live_points(t, cells):
    """每个试验可只要求原后件，也可再指定一个删去就回到模型的前件。"""
    points = {j: v - {h} for v, cols in cells.items() for h, j in cols.items()}
    by_head, by_input = defaultdict(list), defaultdict(list)
    for j in sorted(points):
        by_head[t.head[j]].append(j)
    unique = {js[0]: (h, set(), points[js[0]]) for h, js in by_head.items() if len(js) == 1}
    # 图的每个顶点是一种选法。边表示某一条律可能同时排除这两点。
    graph = {}
    for j in sorted(points.keys() - unique.keys()):
        graph[j, 0] = set()
        for x in t.body[j]:
            v = points[j] - {x}
            if t.close(v)[0] == v:
                graph[j, x] = set()
                by_input[x].append(j)
    for j, x in graph:
        for k in by_head[t.head[j]]:
            if (j, x) != (k, 0) and (not x or x in points[k]):
                graph[j, x].add((k, 0))
                graph[k, 0].add((j, x))
        if x:
            for y in points[j]:
                graph[j, x].update((k, y) for k in by_input.get(y, ())
                                    if x in points[k] and (k, y) != (j, x))
    # 如果与 u 冲突的其他选项也都与 v 冲突，且这两项互斥，就只留 u。
    picked = []
    while True:
        n = len(graph)
        for u in tuple(graph):
            if u not in graph:
                continue
            if not graph[u]:
                picked.append(u)
                del graph[u]
                continue
            for v in sorted(graph[u]):
                if graph[u] - {v} <= graph[v]:
                    for z in graph[v]:
                        graph[z].remove(v)
                    del graph[v]
        if len(graph) == n:
            break
    # 各连通分量分别找见证。平手时试不同次序，所得数目不作为最优性证明。
    todo = set(graph)
    while todo:
        pending, group = [min(todo)], set()
        while pending:
            v = pending.pop()
            if v not in group:
                group.add(v)
                pending.extend(graph[v] - group)
        todo -= group
        keys, best = sorted(group), []
        for step in range(24):
            # 固定线性同余次序只用于搜索，分配依据由 verify_points 从原表另验。
            order = {v: ((i + step) * (1 + step * 1103515245)) % 2147483647
                     for i, v in enumerate(keys)}
            available, trial = group.copy(), []
            while available:
                v = min(available, key=lambda v: (len(graph[v] & available), order[v], v))
                trial.append(v)
                available -= graph[v] | {v}
            if len(trial) > len(best):
                best = trial
        picked.extend(best)
    return unique | {j: (t.head[j], {x} if x else set(), points[j]) for j,x in picked}


def complements(t, dead, active):
    """W 可增加别项，只要仍违原律且 W 去掉 x 就有模型。"""
    # 撤 x 的反例只能用含 x 的律。对可共用的显后件，先尝试把它放进反例。
    heads, probes = defaultdict(set), defaultdict(set)
    keys = {x for j in dead for x in t.body[j]}
    for h, s, w in active.values():
        for x in keys & w:
            if s:
                probes[x].update(s)
            else:
                heads[x].add(h)
    options = {}
    for j, raw in dead.items():
        options[j] = []
        for x in t.body[j]:
            v, _ = t.close((raw - {x}) | heads[x])
            w = v | {x}
            if x in v or conflict(w) is not None or t.head[j] in w or w & probes[x]:
                continue
            t.check(v)
            require(w.issuperset(t.body[j]) and w.issuperset(heads[x]), ("无解前件的单撤点", j, x))
            options[j].append((x, w))
    chosen = {}
    for j in sorted(dead, key=lambda k: (len(options[k]), k)):
        for x, w in sorted(options[j], key=lambda p: (len(p[1]), p[0])):
            if all(x not in v or s.isdisjoint(w) for _, s, v in chosen.values()):
                chosen[j] = (0, {x}, w)
                break
        require(j in chosen, ("无解前件的单撤点分配失败", j))
    return chosen


def verify_points(t, selected):
    """不借选点图，重查每个反模型及任意两点不能共用一律的条件。

    只计出口时，给 W 补 h 即有模型，沿用该模型的隐值，违反律的后件必为 h。
    另指定 x 时，W 去掉 x 也是模型。把两份隐值取交，在 W 上违反的律必需 x，
    后件只能是隐项或 h。无解前件只用撤 x 的模型，允许任何未在 W 的后件或拒绝。
    """
    exits, marked = {}, []
    for j, (h, s, w) in selected.items():
        require(j in t.all and w.issuperset(t.body[j]) and t.head[j] not in w and
                conflict(w) is None and all(0 < abs(a) < len(t.atoms) for a in w),
                ("试验点没有排除原赋值", j))
        if h:
            require(h == t.head[j], ("补回的后件不符", j))
            t.check(w | {h})
        if s:
            x, = s
            require(x in w, ("所撤项缺失", j))
            t.check(w - s)
            marked.append((j, h, x, w))
        else:
            require(h and h not in exits, ("空选项须有独立可见后件", j))
            exits[h] = w
    # 两点都指定前件时，共用一律要求各自的指定项都落在另一试验点中。
    for (i, _, x, w), (j, _, y, v) in combinations(marked, 2):
        require(x not in v or y not in w, ("两点可能共用一条律", i, j))
    for j, h, x, w in marked:
        if h:
            require(x not in exits.get(h, ()), ("可能与同后件出口重合", j, h))
        else:
            require(all(x not in v or k in w for k, v in exits.items()),
                    ("无解前件可能占用原出口", j))
    print("只计出口", len(exits), "另撤一项", len(marked), "合计", len(selected))
    return len(selected)


def seven(t, selected):
    """对两组三行三列七格检查全部可见赋值及外部分配的边界。"""
    regions, zones = [], []
    for source, target, fixed in (
        ((11931, 12037, 12080), (11936, 11945, 11938),
         {11937, 11939, 11946, *range(28532, 28536), *range(28540, 28544), *range(28548, 28552)}),
        ((21663, 21660, 32525), (21664, 21662, 32527), set()),
    ):
        pool = fixed.union(source, target)
        require(len(pool) == len(fixed)+6 and conflict(pool) is None, "七格行列重叠或相反")
        laws = [(set(t.body[j]), t.head[j]) for j in t.all if pool.issuperset(t.body[j])]
        total = 0
        for bits in product((False, True), repeat=6):
            w = fixed | {x for x, v in zip(source+target, bits) if v}
            a, b, c, x, y, z = bits
            expected = ((not (a or b or c) or x) and
                        (not (a or b) or y) and (not (a or c) or z))
            actual = all(not need <= w or h in w for need, h in laws)
            require(actual == expected, ("七格赋值", source, bits))
            total += actual
        taken = {j for j, (h, s, _) in selected.items() if (not s and h in target) or s & pool}
        slots = {(selected[j][0], tuple(selected[j][1])) for j in taken}
        expected = {(h, ()) for h in target} | {(h, (r,)) for h, r in zip(target, source)}
        require(total == 17 and len(taken) == 6 and slots == expected and all(pool.isdisjoint(p)
                and taken.isdisjoint(u) for p, u in regions), ("七格占用范围或撤项", source, taken))
        print("七格", source, target, "六位64组可行", total, "原下界占用", sorted(taken))
        regions.append((pool, taken))
        zones.append((pool, set(target), fixed | set(target[1:]), target[0]))
    return zones


def column_points(t, cells, selected, ids):
    """查缺项点的可用入口，确认已分配的显出口只有一个。"""
    w = {j: row - {h} for row, cols in cells.items() for h, j in cols.items() if j in ids}
    exits = {h for h, s, _ in selected.values() if not s}
    owners = {x: j for j, (_, s, _) in selected.items() for x in s}
    require(len(exits) + len(owners) == len(selected), "出口或撤项重号")
    gates = {i: {owners[x] for x in w[i] if x in owners} for i in ids}
    for i in ids:
        h = t.head[i]
        require(set(t.body[i]) <= w[i] and h not in w[i] and h in exits and
                all(selected[j][0] not in (0, h) for j in gates[i]), ("无法固定出口", i))
        t.check(w[i] | {h})
    return w, gates


def ordered_gate(t, cells, selected, zones):
    """依次核各组可见出口的隐前件，前组已经得到的隐项不重复计数。"""
    roots = (
        ((9751, 8984), (9753, 9396)),
        ((9390, 8787, 9187), (9392, 9594, 9189), (9397, 9597)),
    )
    used = {k for group in roots for col in group for k in col}
    w, marks = column_points(t, cells, selected, used)
    require(len(zones)==2, "需要两组七格范围")
    # 七格组若借同一条首条纯隐律，第一组启动模型能使第二组共同出口获得全部隐前件。
    test,_ = t.close(zones[0][0] | zones[1][2])
    t.check(test)
    require(zones[1][3] not in test, "七格额外纯隐律未区分")
    previous = zones[0][0] | zones[1][0]
    labels = zones[0][1] | zones[1][1]
    extra = 2
    for group in roots:
        U = set().union(*(w[col[0]] for col in group))
        incoming = set().union(*(marks[col[0]] for col in group))
        target = [t.head[col[0]] for col in group]
        require(len(incoming)==1 and len(set(target))==len(group) and labels.isdisjoint(target)
                and all(all(t.head[i]==h for i in col) for col,h in zip(group,target)), "中心范围或入口有误")
        center,_=t.close(U)
        t.check(center)
        bounds = [frozenset.intersection(*(w[i] for i in col)) for col in group]
        forbidden = {}
        for b,k in enumerate(target):
            ref,_ = t.close(previous | bounds[b])
            t.check(ref)
            require(k not in ref, ("未排除空隐前件",k))
            for a,col in enumerate(group):
                if a == b:
                    continue
                for i in col:
                    model,_ = t.close(ref | w[i])
                    if conflict(model) is None and k not in model:
                        t.check(model)
                        forbidden[a,b] = i
                        break
        # 0 表示为这列额外付一条显律，非零表示本组新增隐项的某个非空子集。
        n=len(target)
        costs=[]
        for size in range(n+1):
            for assignment in product(range(1<<size), repeat=n):
                if all(not assignment[a] or not assignment[b] or
                       assignment[b]&~assignment[a] for a,b in forbidden):
                    costs.append(max(0,size-1)+assignment.count(0))
        delta=min(costs)
        extra+=delta
        print("中心",next(iter(incoming)),"出口",target,"排除包含的见证",forbidden,"额外下界",delta)
        previous |= center
        labels.update(target)
    require(extra==5, "七格及各中心下界改变")
    return extra + mixed(t, cells, selected, previous, labels)


def mixed(t, cells, selected, previous, labels):
    """一列可用多个隐入口。将其他已占入口的补回模型加入原给证，再检验跨组使用。"""
    # 各列首项是中心。对照点 s 在左列，提供一份能触发左列、但右列仍可缺的模型。
    rows = (
        (26564, (26563, 26194), (26565, 24984, 27769, 28413, 28419, 28424, 28429, 28435), 26194),
        (42123, (27724, 27726), (42124, 42121), 27726),
        (27195, (26499, 25235), (25319, 25318), 25235),
        (33474, (33483, 24488), (33488, 31575), 24488),
        (35967, (41673, 41672, 41674, 41675, 41676), (45145, 45144), 41674),
        (27950, (27951, 26533), (27949, 28409), 26533),
        (31639, (31640, 27119, 27760, 31437, 31438, 33511),
                (28600, 27113, 27219, 27220, 27228, 28597, 28603, 28608), 33511),
        (26772, (24557, 24558, 24560), (26778, 26779, 26780), 24558),
        (23695, (23703, 23704, 23705), (24562, 24561, 24563), 23705),
    )
    ids = {j for _, left, right, _ in rows for j in left + right}
    w, gates = column_points(t, cells, selected, ids)

    def supply(col, key):
        # 全列只可能共用一个已计出口。除 key 之外，提供本列中心所有其他入口的补回模型。
        i = col[0]
        require(key in gates[i] and all(t.head[j] == t.head[i] for j in col), ("出口或入口", i))
        need = set.intersection(*(set(w[j]) for j in col))
        for j in gates[i] - {key}:
            y, _, point = selected[j]
            t.check(point | {y})
            need.update(point | {y})
        return need

    def misses(input_set, h):
        v, _ = t.close(input_set)
        if h in v or conflict(v) is not None:
            return False
        t.check(v)
        return True

    groups = []
    used = set(labels)
    for key, left, right, s in rows:
        i, j = left[0], right[0]
        h, k = t.head[i], t.head[j]
        require(h != k and {h, k}.isdisjoint(used) and s in left and
                previous.isdisjoint(w[i] | w[j]), "前组与本组可能共用额外律")
        used.update((h, k))
        first, _ = t.close(supply(left, key) | previous)
        second, _ = t.close(supply(right, key) | w[s])
        t.check(first)
        t.check(second)
        require(h not in first and k not in second, ("缺分离模型", key))
        groups.append((h, ((w[i], first), (w[j], second))))
        print("共用一项的两列", key, h, k, "中心可用入口", sorted(gates[i]), sorted(gates[j]))
    for (h, a), (k, b) in combinations(groups, 2):
        # 外显前件在本组某中心内而不在相应反模型内的律，不能同时担任另一组的这种律。
        for (u, p), (v, q) in product(a, b):
            require(u & v <= p or u & v <= q, ("可见前件能在两组重复使用", h, k))
        # 若额外律在左中心首次产生区别于共同入口的新隐项，它须读共同入口的隐后件。
        # 另一组左中心若也启动同一律，补入本组左反模型的条件后就不应再缺本组目标。
        require(misses(a[0][0] | b[0][1], k) or misses(b[0][0] | a[0][1], h),
                ("两组的首次新增隐项不能区分", h, k))
        for left, other, target in ((a, b, h), (b, a, k)):
            u, p = left[0]
            for v, q in other:
                require(u & v <= q or misses(v | p, target),
                        ("首次新增隐项可能占用另一组可见前件", h, k))
    print("多入口组", len(groups), "逐对分离", len(groups)*(len(groups)-1)//2)
    return len(groups)


def crossing(t, base):
    """同后件的一个有序对占一列。两列能同拆，当且仅当各自的行差在另一列同一行中。"""
    by_head, have = defaultdict(list), defaultdict(set)
    for j in sorted(base):
        by_head[t.head[j]].append(j)
    body = {j: frozenset(t.body[j]) for g in by_head.values() if len(g) > 1 for j in g}
    for j, b in body.items():
        for x in b:
            have[x].add(j)
    def containing(d):
        require(d, "同后件的前件不应相互包含")
        return set.intersection(*(have[x] for x in d))
    parent = {}
    def root(x):
        parent.setdefault(x, x)
        while x != parent[x]:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    n = 0
    for g in by_head.values():
        for i, j in combinations(g, 2):
            ys = defaultdict(list)
            for y in containing(body[j] - body[i]):
                ys[t.head[y]].append(y)
            for x in containing(body[i] - body[j]):
                for y in ys[t.head[x]]:
                    if min(x, y) < i or x == y or (x == i and y <= j):
                        continue
                    if not (body[x] - body[y] <= body[i] and body[y] - body[x] <= body[j]):
                        continue
                    require(len({i, j, x, y}) == 4, "两列在一行重合，须另分型")
                    a, b = body[i] & body[x], body[j] & body[y]
                    c, d = body[i] & body[j], body[x] & body[y]
                    require((a | c, b | c, a | d, b | d) == (body[i],body[j],body[x],body[y]),
                            "交叉条件不能逐支还原")
                    for z in (j, x, y):
                        parent[root(z)] = root(i)
                    n += 1
    sizes = Counter(root(j) for j in parent)
    require((n, len(sizes), len(parent)) == (3140, 117, 1182), "二行二列候选变化")
    print("二行二列的拆法、按共用原律连通的分量、涉及原律", n, len(sizes), len(parent),
          "按大小", sorted(Counter(sizes.values()).items()))
    return {j:root(j) for j in parent}


def first_layer(t, base):
    """与原单层法相同的选块，仅用于取得构造。"""
    rows = split_rows(t, base)
    supports = {b:frozenset(cols) for b, cols in rows.items() if len(cols)>1}
    blocks = {}
    for bs, hs in rectangles(supports):
        n = len(bs) + len(hs)
        if n >= len(bs)*len(hs):
            continue
        ids = frozenset(rows[b][h] for b,h in product(bs,hs))
        plan = n,tuple(sorted(bs)),tuple(sorted(hs))
        blocks[ids] = min(blocks.get(ids,plan),plan)
    def save(paths):
        return len(set().union(*paths)) - sum(blocks[p][0] for p in paths)
    selection = []
    for group in components(blocks):
        selection.extend(max((s for k in range(len(group)+1) for s in combinations(group,k)), key=save))
    return [blocks[s][1:] for s in selection]


def rewrite(t, base, chosen):
    """一个标记的入口、出口都计费。逆展时对同一个原子重复检查只记一次。"""
    regions = crossing(t,base)
    original_rows = {(t.head[j],frozenset(t.body[j])):j for j in base}
    rules = set(original_rows)
    initial = len(t.atoms)
    fresh = initial
    markers = {}
    require(len(original_rows)==len(base) and all(abs(a) < initial for h,b in rules for a in b|{h}),
            "原表有重合或隐键与旧键相撞")
    def fold(entries, exits):
        nonlocal fresh
        bs = frozenset(map(frozenset,entries))
        hs = frozenset((h,frozenset(z)) for z,h in exits)
        old = {(h,b|z) for b in bs for h,z in hs}
        require(len(old)==len(bs)*len(hs) and old <= rules, "拆分不对应原表")
        rules.difference_update(old)
        y = fresh
        fresh += 1
        rules.update((y,b) for b in bs)
        rules.update((h,z|{y}) for h,z in hs)
        return y
    for bs, hs in chosen:
        common = frozenset.intersection(*map(frozenset,bs))
        entries = frozenset(frozenset(b)-common for b in bs)
        require(entries not in markers, "重复的入口组")
        markers[entries] = fold(entries, [(frozenset(z)|common,h) for z,h in hs])
    require(len(rules)==52913 and len(markers)==57, "起始单层构造变化")
    def mark(*xs):
        return markers[frozenset(frozenset({x}) for x in xs)]
    # 两支是四支的一部分。原两支的公共条件 62136 已移至各自出口。
    small = mark(49219,49490)
    four = mark(49219,49490,49491,49496)
    for x in (49219,49490):
        rules.remove((four, frozenset({x})))
    rules.add((four,frozenset({small})))
    fold([(four,), (49492,)], [(tuple(z-{four}),h) for h,z in rules
                                if four in z and h in (48727,57604,57606)])
    # 两组各三支，有两个共同入口。新标记同时送给旧标记及带局部条件的 36175。
    fold([(33831,), (34973,)], [((),mark(33830,33831,34973)), ((),mark(33831,34973,38033)),
                                ((-36156,2503,35600),36175)])
    # 前两路在入口已检查受诊者，第三路只有 37738 需要它。
    fold([t.body[j] for j in (26533,27951,31642)], [((2503,),37738), ((),37739)])
    kinds = Counter((h >= initial, any(x >= initial for x in b)) for h,b in rules)
    # 每步找不再读其他标记的入口，保留所有出口的局部条件，检查没有环、漏项和多余行。
    def expand(source, off=()):
        r = {rule:set() for rule in source}
        left = set(range(initial,fresh)) - set(off)
        while left:
            incoming = defaultdict(list)
            for h,b in r:
                if h in left:
                    incoming[h].append(b)
            ready = {h for h in left if incoming[h] and all(b.isdisjoint(left) for b in incoming[h])}
            require(ready, "缺标记入口或依赖成环")
            after,used = defaultdict(set),set()
            for h,b in r:
                if h in ready:
                    continue
                active = sorted(b & ready)
                used.update(active)
                for terms in product(*(incoming[x] for x in active)):
                    key = h,b.difference(active).union(*terms)
                    after[key].update(r[h,b],active)
                    for y,v in zip(active,terms):
                        after[key].update(r[y,v])
            require(used==ready,"标记未使用")
            left -= ready
            r = after
        return r
    witness = expand(rules)
    require(witness.keys()==original_rows.keys() and len(rules)==52909, "多层逆展与最短原子表不同")
    groups = defaultdict(set)
    for rule,used in witness.items():
        for y in used:
            groups[y].add(regions[original_rows[rule]])
    require(set(groups)==set(range(initial,fresh)) and all(len(s)==1 for s in groups.values()),
            "共用标记跨越分量")
    owner = {y:next(iter(S)) for y,S in groups.items()}
    total,price = Counter(regions.values()),Counter()
    for h,b in rules:
        ix = {owner[x] for x in b|{h} if x>=initial}
        if ix:
            require(len(ix)==1,"不同分量共用一律")
            price[next(iter(ix))]+=1
        elif original_rows[h,b] in regions:
            price[regions[original_rows[h,b]]]+=1
    print("分量原律、重写后条数及分量数",sorted(Counter((total[x],price[x]) for x in total).items()))
    require(sum((total-price).values())==340 and all(price[x]<=total[x] for x in total), "逐分量计价不符")
    # 负对照。撤去最后一组出口上的 2503，人工给两项，原表可以只得 37739。
    sample,_ = t.close((40073,40074))
    t.check(sample,t.all-base)
    require(37739 in sample and not {2503,37738}&sample, "额外对应的反模型丢失")
    edited = rules-{(37738,frozenset({2503,fresh-1}))} | {(37738,frozenset({fresh-1}))}
    require(expand(edited).keys()-original_rows.keys()=={(37738,frozenset({40073,40074}))},
            "未检出撤去受诊者的多余一支")
    direct = {original_rows[r] for r in rules & original_rows.keys()}
    affected = base-direct
    require(affected <= regions.keys(), "实际共用组脱离候选")
    print("标记、直写、入口、标记间、出口、合计、逆展原律", fresh-initial,kinds[False,False],
          kinds[True,False],kinds[True,True],kinds[False,True],len(rules),len(original_rows),
          "触及分量",len({regions[i] for i in affected}))
    print("撤出口2503会误添",sorted(sample),"可缺37738")
    return warm(t, rules, original_rows, initial, four, expand)


def warm(t, rules, original_rows, initial, four, expand):
    """四温的两个特有出口已明排温毒，故可改由五温入口直接触发。"""
    five, = (h for h,b in rules if h >= initial and b == {four})
    require((five,frozenset({49492})) in rules, "五温缺温毒入口")
    merged = {(h,(b-{five})|{four} if five in b else b)
              for h,b in rules if h!=five}
    merged.add((four,frozenset({49492})))
    unfolded = expand(merged,{five})
    expected = {(35114, frozenset({-49497,-49494,-49493,-49492,6046,21590,36559,49492})),
                (49735, frozenset({-49497,-49494,-49493,-49492,-33774,6434,21590,36198,49492}))}
    require(t.atoms[49492]==["class","WB","温毒"] and len(merged)==52908 and
            unfolded.keys()==original_rows.keys()|expected and len(unfolded)==53251,
            "合并后缺原支或另有多余律")
    for head,b in sorted(expected):
        require({49492,-49492}<=b, "新增前件未排除温毒")
        # 撤去这一处明否后，原表有一个满足其余前件而没有该后件的模型。
        v,_ = t.close(b-{-49492})
        t.check(v)
        require(head not in v and 49492 in v, "撤温毒明否的反模型失效")
        print("五温共用新增",sorted(b),"推出",head,"删去温毒明否后原表可缺该后件")
    count = Counter((h>=initial,any(x>=initial for x in b)) for h,b in merged)
    print("合用五温标记、直写、入口、标记间、出口、合计、逆展",len({h for h,b in merged if h>=initial}),
          count[False,False],count[True,False],count[True,True],count[False,True],len(merged),len(unfolded))
    return merged


def peel(base):
    """同一轮先看整个余表。记录的是律号，两类都能删时只计终点一次。"""
    current, sizes = base.copy(), []
    while current:
        use = Counter(x for _, b in current.values() for x in b)
        heads = Counter(h for h, _ in current.values() if h)
        sinks = {j for j, (h, _) in current.items() if h and heads[h] == 1
                 and not heads[-h] and not use[h] and not use[-h]}
        sources = {j for j, (_, b) in current.items()
                   if any(use[x] == 1 and not heads[x] for x in b)} - sinks
        if not sinks and not sources:
            break
        sizes.append((len(sinks), len(sources)))
        for j in sinks | sources:
            del current[j]
    print("各轮唯一终点、单现前件", sizes)
    return current


def split_core(core):
    """按共用的底层原子分组。同一项的正反必须相连，拒绝标记 0 不参加。"""
    by_atom = defaultdict(set)
    for j, (h, b) in core.items():
        require(b, ("分量分解须允许空模型", j))
        for x in b | {h}:
            if x:
                by_atom[abs(x)].add(j)
    waiting, groups = set(core), []
    while waiting:
        seen, stack = set(), [min(waiting)]
        while stack:
            j = stack.pop()
            if j not in waiting:
                continue
            waiting.remove(j)
            seen.add(j)
            h,b = core[j]
            for x in b | {h}:
                stack.extend(by_atom.pop(abs(x), ()))
        groups.append(seen)
    return groups


def special_eight(core, group):
    """核无顶八律的完整形状。两侧的触发分别要求正项俱给、至少一项明否。"""
    p, q, x, y = 64809, 64810, 64815, 64816
    a, b, c, d = 64814, 64817, 64818, 64819
    expected = {(h, frozenset({p,q,x,y})) for h in (a,b)}
    expected.update((h, frozenset({p,q,z})) for z in (-x,-y) for h in (c,d))
    expected.update((0, frozenset(t)) for t in ((a,c),(b,d)))
    require(len(group)==8 and {core[i] for i in group} == expected, "八律的前件或拒绝改变")
    # 每份列举都直接代入八律。不在本分量的项全不取。以下各行的下标只标补撤方向。
    def model(v):
        return conflict(v) is None and all(not t <= v or h in v for h,t in expected)
    require(model(set()) and model({c,d}) and model({p,q,x,y,a,b}), "八律参照")
    for z,u,v in ((-x,c,d),(-y,d,c)):
        for h,k in ((u,v),(v,u)):
            w = {p,q,z,k}
            require(not model(w) and model(w|{h}) and model(w-{z}), "明否配对")
    for r,s in ((a,c),(b,d)):
        require(not model({r,s}) and model({s}), "独立禁配")
    start = {p,q,x,y}
    require(not model(start), "共同正入口")
    for h,k in ((a,b),(b,a)):
        w = start | {k}
        require(not model(w) and model(w | {h}) and model(w - {x}), "肯定配对")


def component_upper(core, upper, groups, first):
    """按原支恢复复用标记，同一条有效律只给一个分量计费。"""
    owners = {j: min(g) for g in groups for j in g}
    require(owners.keys() == core.keys(), "分量没有覆盖余表")
    by_rule = {(h, frozenset(b)): j for j, (h, b) in core.items()}
    starts = defaultdict(list)
    rows = {}
    for i, (h, terms) in enumerate(upper):
        b = frozenset(terms)
        if h >= first:
            starts[h].append((i, b))
        if h >= first or any(x >= first for x in b) or (h,b) in by_rule:
            rows[i] = (h,b)
    used = defaultdict(set)
    recovered = set()
    def check(h, b, path):
        k = next((x for x in b if x >= first), None)
        if k is not None:
            require(k in starts, "标记没有入口")
            for i, need in starts[k]:
                require(i not in path, "标记没有消去")
                check(h, (b-{k}) | need, path | {i})
        elif conflict(b) is None:
            require((h,b) in by_rule, ("逆展多出一支",h,b))
            j = by_rule[h,b]
            recovered.add(j)
            for i in path:
                used[i].add(owners[j])
    for i, (h,b) in rows.items():
        if h < first:
            check(h,b,{i})
    require(recovered == core.keys() and rows.keys() == used.keys() and
            all(len(v)==1 for v in used.values()), "逆展缺支、有闲置或跨分量律")
    # 连同因正反相斥而多出的空支，任何入口与出口均留在对应的原分量内。
    scope = defaultdict(set)
    for j, (h,b) in core.items():
        scope[owners[j]].update(set(b)|{h})
    hidden_owner = {}
    for i,(h,b) in rows.items():
        k, = used[i]
        for x in b | {h}:
            require((x in scope[k] if x < first else hidden_owner.setdefault(x,k) == k),
                    ("律含界外原子",i,x))
    packages = defaultdict(set)
    for i,labels in used.items():
        packages[next(iter(labels))].add(rows[i])
    return packages


class SliceTable:
    """只依赖余表，不能从已剥离的分支取补证。"""
    def __init__(self, core, first):
        self.head = {j: h for j,(h,b) in core.items()}
        self.body = {j: frozenset(b) for j,(h,b) in core.items()}
        self.all = set(core)
        self.atoms = range(first)
        self.fan = defaultdict(list)
        for j,b in self.body.items():
            for x in b:
                self.fan[x].append(j)
    def close(self, givens, skip=()):
        w, todo = set(givens), list(givens)
        while todo:
            for j in self.fan[todo.pop()]:
                h = self.head[j]
                if h not in w and j not in skip and self.body[j] <= w:
                    w.add(h)
                    todo.append(h)
        return w, None
    def check(self, w):
        require(conflict(w) is None and self.close(w)[0]==w, "分量反模型不符")


def core_points(t, selected):
    """沿用先前选择的撤项。所有赋值、反例、补回模型都重新从余表求。"""
    cells, probes, dead = defaultdict(dict), {}, {}
    for j in t.all:
        c, _ = t.close(t.body[j])
        h = t.head[j]
        if conflict(c) is None:
            cells[frozenset(c)][h] = j
            if j in selected:
                probes[j] = (h, selected[j][1], c-{h})
        else:
            dead[j] = t.close(t.body[j], {j})[0]
    for j, raw in dead.items():
        x, = selected[j][1]
        extend = {h for h,s,v in probes.values() if not s and x in v}
        probes[j] = (0, {x}, t.close((raw-{x}) | extend)[0] | {x})
    return cells, probes


def component_bounds(core, upper, selected, groups, first):
    packages = component_upper(core, upper, groups, first)
    price = {k:len(v) for k,v in packages.items()}
    t = SliceTable(core, first)
    cells, probes = core_points(t, selected)
    low = verify_points(t, probes)
    zones = seven(t, probes)
    present = {abs(x) for h,b in core.values() for x in set(b)|{h} if x}
    # 七格第一组固定列中仅为旧表其他规则保留的 12 个项，在余表不再出现。
    # 与这些项的正反都不发生联系，所以已验的 64 种取值在删项后完全相同。
    trim = []
    for pool, tags, fixed, x in zones:
        gone = {u for u in pool if abs(u) not in present}
        require(gone <= fixed - tags, "七格删除了行或列")
        trim.append((pool-gone, tags, fixed-gone, x))
    increment = ordered_gate(t, cells, probes, trim)
    # 24480 的两列共用唯一入口。单取该区，前序区可留空，另八组无需动用。
    w, gates = column_points(t, cells, probes, {33483,24488,33488,31575})
    owner = {j:min(g) for g in groups for j in g}
    require(all(owner[j]==24480 for j in w) and gates[33483]==gates[33488]=={33474},
            "两列的共同入口改变")
    for givens, y in ((w[33483]&w[24488],35131),
                      ((w[33488]&w[31575])|w[24488],43710)):
        v, _ = t.close(givens)
        t.check(v)
        require(y not in v, "独立两列未分开")
    require(t.head[33483]==t.head[24488]==35131 and t.head[33488]==t.head[31575]==43710,
            "两列后件改变")
    # 整个余表的下界减去其余各分量可达到的价格，仍是该分量的下界。
    total, reach = low + increment, sum(price.values())
    out, reduced, erased = {}, 0, 0
    for g in groups:
        k = min(g)
        separate = 1 if k in (7841,15395,24480) else 0
        inside = set(g) & probes.keys()
        allowed = {x for j in g for x in t.body[j]|{t.head[j]}}
        for j in inside:
            h, s, w = probes[j]
            target, old_s, old_w = selected[j]
            require((h,s,w) == (target,old_s,old_w & allowed),
                    ("分量取值或补撤项与原点的限制不符",k,j))
            reduced += w != old_w
            erased += len(old_w-w)
        bound = max(len(inside)+separate,total-(reach-price[k]))
        require(bound <= price[k], ("分量上下界交叉",k))
        out[k] = (len(g),bound,price[k])
    print("逐点重算", low, "减少取值的点", reduced, "去掉取值次数", erased)
    return out,packages

def hidden_antecedents(core, upper, first):
    """core 为剥离后的有号律字典。核对双入口、三出口及未出现完整前件的见证。"""
    a, b, shared = 36131, 35215, 33836
    pairs = ((25318, 25319), (25320, 25321), (26557, 26558))
    selected = {j for pair in pairs for j in pair}
    tails = {}
    for j, k in pairs:
        y, left = core[j]
        z, right = core[k]
        require(y == z and left - right == {a} and right - left == {b}, ("入口不符", j, k))
        tails[y] = left & right
    require(set(tails) == {36130, 36135, 35418} and
            frozenset.intersection(*tails.values()) == {shared} and
            all(not (x <= y or y <= x) for x, y in combinations(tails.values(), 2)),
            "三个出口的共同条件或独有条件改变")
    inputs = frozenset({a, b}).union(*tails.values())
    visible = inputs.union(tails)
    # 只留这22个有号位置，其余一律未取。检查全部律，包括会向范围外给后件的律。
    require(len(inputs) == 19 and len(visible) == 22 and all(0 < x < first for x in visible)
            and {j for j, (_, body) in core.items() if body <= visible} == selected,
            "限制到六条时还有别的约束")
    require(not any(body <= {a, shared} for _, body in core.values()),
            "吐后与伤寒已含别的完整前件")
    # 双入口只能各有一个可选的共同项。每个出口也只能省去这个共同项。
    # 展开后逐对比较，两个入口均保留原名且互不包含，故恰好相等才可用。
    choices = []
    for bits in product((False, True), repeat=5):
        sources = [frozenset({x, shared} if use else {x}) for x, use in zip((a, b), bits)]
        outlets = [tail if use else tail - {shared} for tail, use in zip(tails.values(), bits[2:])]
        if all(sources[i] | outlets[t] == core[pair[i]][1]
               for t, pair in enumerate(pairs) for i in range(2)):
            choices.append(bits)
    require(len(choices) == 11 and len({c[:2] for c in choices}) == 4, "可行的共同条件位置")
    markers = [m for m, body in upper if m >= first and body == {a}
               and {x for h, x in upper if h == m} == {frozenset({a}), frozenset({b})}
               and all((h, tail | {m}) in upper for h, tail in tails.items())]
    require(len(markers) == 1, "构造中未找到唯一对应的双入口标记")
    print("六条限制", sorted(selected), "入口", a, b, "共同项", shared,
          "五律写法", len(choices), "隐函数", len({c[:2] for c in choices}), "构造使用", markers[0])
    return markers[0]


class SupportTable:
    def __init__(self, rules, first):
        self.first = first
        self.rules = rules
        self.next = defaultdict(list)
        self.targets = defaultdict(set)
        for j,(h,b) in rules.items():
            require(0 not in b, ("拒绝标记不能作前件",j))
            self.targets[b].add(h)
            for x in b or (None,):
                self.next[x].append(j)

    def close(self, b, skip=None):
        """最小闭包。有拒绝或可见正反同得时返回 None。"""
        v = set(b)
        if 0 in v or any(-x in v for x in v if x < self.first):
            return None
        todo = list(v) + [None]
        while todo:
            for j in self.next.get(todo.pop(), ()):
                h, u = self.rules[j]
                if j == skip or h in v or not u <= v:
                    continue
                if h == 0 or (h < self.first and -h in v):
                    return None
                v.add(h)
                todo.append(h)
        return frozenset(v)


def subsets(s):
    items = sorted(s)
    for n in range(len(s)+1):
        yield from map(frozenset, combinations(items,n))


def function_groups(family):
    links = defaultdict(set)
    for group in family:
        for i in group:
            links[i].update(group)
    left = set(links)
    while left:
        now = set()
        stack = [min(left)]
        while stack:
            i = stack.pop()
            if i not in now:
                now.add(i)
                stack.extend(links[i]-now)
        left -= now
        yield frozenset(now)


class Functions:
    """一个隐项用迫使其成立的按包含极小的原表模型表示。"""
    def __init__(self, old, upper):
        self.old = old
        first = old.first
        self.labels = frozenset(h for h,b in upper.rules.values() if h>=first)
        require(all(-first<x<first for h,b in old.rules.values() for x in b|{h}), "旧表有隐项")
        require(all(-first<x<first or x in self.labels for h,b in upper.rules.values() for x in b|{h}),
              "未定义的隐项或额外的反号约束")
        self.support = {y:frozenset() for y in self.labels}
        rules = [(h,b) for h,b in upper.rules.values() if h in self.labels]
        sizes = []
        for _ in range(len(self.labels)+1):
            candidates = defaultdict(set)
            for h,b in rules:
                candidates[h].update(self.models(b))
            after = {}
            for h in self.labels:
                minimal = []
                for u in sorted(candidates[h],key=len):
                    if not any(v<=u for v in minimal):
                        minimal.append(u)
                after[h] = frozenset(minimal)
            if self.support == after:
                break
            self.support = after
            sizes.append(sum(map(len,after.values())))
        else:
            raise ValueError("最小隐闭包未稳定")
        require(all(self.support.values()) and len(set(after.values()))==len(after)==59,
              "隐项有重复、恒假或个数改变")
        require(all(old.close(v)==v for sets in after.values() for v in sets), "支持不是旧模型")
        for h,b in upper.rules.values():
            if h not in self.labels:
                require(all(h in v for v in self.models(b)), ("原模型不能扩充",h,b))
        for b,goals in old.targets.items():
            v = upper.close(b)
            require(v is None or goals<=v, ("扩充表不能推出原律",b))
        print("原律、不同前件、构造律、隐项、各轮极小支持数",
              len(old.rules),len(old.targets),len(upper.rules),len(self.labels),sizes)

    def models(self, terms):
        """对每个隐前件各选一个支持，与可见前件合并后取原表闭包。"""
        hidden = terms & self.labels
        for choice in product(*(self.support[y] for y in hidden)):
            closed = self.old.close((terms-hidden).union(*choice))
            if closed is not None:
                yield closed

    def marks(self, v):
        return frozenset(y for y,sets in self.support.items() if any(q<=v for q in sets))

    def entails(self, h, terms):
        return all(h in v or (h in self.labels and h in self.marks(v)) for v in self.models(terms))

    def probes(self):
        targets, dead = defaultdict(list), []
        for j,(h,b) in self.old.rules.items():
            v = self.old.close(b)
            if v is None:
                w = self.old.close(b,j)
                require(w is not None and h not in w and b<=w, ("无解前件缺单撤模型",j))
                dead.append(w | self.marks(w))
            else:
                require(h in v and h not in b, ("后件不敏感",j))
                targets[h].append((v | self.marks(v))-{h})
        print("显后件试验、无解前件试验",sum(map(len,targets.values())),len(dead))
        for y,sets in self.support.items():
            for q in sorted(sets,key=lambda b:sorted(b)):
                targets[y].append((q | self.marks(q))-{y})
        return targets,dead


def separate_dead(F, targets, dead):
    """异点共用一条律时，前件必包含于两点交。对可用函数全集核查，此后删隐项只会缩小交。"""
    # 无解点所选的隐项必须包含在某一旧模型的最小隐值内，故能通过独立向下封闭的隐项限制。
    require(F.old.close(set()) is not None,"无基础模型")
    for w in dead:
        hidden = w & F.labels
        require(len(hidden)<=1 and all(F.support[y] for y in hidden),"无解点的隐赋值可能不合法")
    print("无解点可用隐项个数",sorted(Counter(len(w & F.labels) for w in dead).items()))
    for u,v in combinations(dead,2):
        z = u&v
        a = z-F.labels
        require(F.old.close(a)==a and a|F.marks(a)==z, "两无解点的交不是完整扩充")
    from functools import lru_cache
    @lru_cache(None)
    def required(terms):
        models = [v | F.marks(v) for v in F.models(terms)]
        require(models, ("公共前件无原模型",terms))
        return frozenset.intersection(*models)
    for w in dead:
        for h,points in targets.items():
            if h in w:
                continue
            for x in points:
                require(h not in required(w & x), ("无解点可以与产出点共用",h))
    print("无解点逐对核查、与各产出点核查所用的不同交集",len(dead)*(len(dead)-1)//2,
          required.cache_info().currsize)


def units(F,targets):
    """同一产出两点可能共用的必要条件。记录使交集足以推出该项的全部极小隐项组合。"""
    for h,points in targets.items():
        edges = []
        for i,j in combinations(range(len(points)),2):
            z = points[i]&points[j]
            if not F.entails(h,z):
                continue
            visible = z-F.labels
            ways = []
            for need in subsets(z&F.labels):
                if not any(t<=need for t in ways) and F.entails(h,visible|need):
                    ways.append(need)
            require(ways,"缺少取到的条件")
            edges.append((i,j,ways))
        used = set()
        # 先按可能共用的点拆分。无边的各点单独计数。
        for comp in function_groups([{i,j} for i,j,s in edges]):
            used.update(comp)
            rows = [(i,j,w) for i,j,w in edges if i in comp]
            require(all(j in comp for i,j,w in rows),"分组漏边")
            keys = {b for i,j,w in rows for s in w for b in s}
            if h in F.labels:
                keys.add(h)
            yield h,comp,rows,frozenset(keys)
        other = frozenset(range(len(points)))-used
        if other:
            yield h,other,[],frozenset({h}&F.labels)


def fee(h,comp,rows,keys,mask,first):
    if h>=first and h not in mask:
        return 0
    if not rows:
        return len(comp)
    # 只求互不共用的点，不要求选点算法已经最优。
    graph = {x:set() for x in comp}
    for i,j,ways in rows:
        if any(s<=mask for s in ways):
            graph[i].add(j)
            graph[j].add(i)
    remaining,selected = set(comp),set()
    while remaining:
        i = min(remaining,key=lambda x:(len(graph[x]&remaining),x))
        remaining -= {i}|graph[i]
        selected.add(i)
    require(all(not any(s<=mask for s in ways) for i,j,ways in rows
              if i in selected and j in selected),"下界重复占用")
    return len(selected)


def fixed_functions(old,upper,first):
    old,upper = SupportTable(old,first),SupportTable(dict(enumerate(upper)),first)
    F = Functions(old,upper)
    targets,dead = F.probes()
    separate_dead(F,targets,dead)
    fixed = len(dead)
    changing = []
    for unit in units(F,targets):
        if unit[-1]:
            changing.append(unit)
        else:
            fixed += fee(*unit,set(),first)
    blocks = list(function_groups(u[-1] for u in changing))
    require(set().union(*blocks)==F.labels,"有未覆盖的隐项")
    minimum = fixed
    without = fixed
    deviations = Counter()
    for S in blocks:
        here = [u for u in changing if u[-1]&S]
        require(all(u[-1]<=S for u in here),"费用跨组")
        values = {K:sum(fee(*u,K,first) for u in here) for K in subsets(S)}
        require(all(z>values[S] for K,z in values.items() if K!=S),"有缺项的取等候选")
        minimum += min(values.values())
        without += values[frozenset()]
        if len(S)>1:
            print("同组取舍与下界",[(sorted(k),z) for k,z in values.items()])
        else:
            deviations[values[frozenset()]-values[S]]+=1
    print("固定费用、取舍分量、无隐项下界、任意取舍下界",fixed,Counter(map(len,blocks)),without,minimum)
    print("单项撤去的额外费用及项数",sorted(deviations.items()))
    require(minimum==len(upper.rules)==52908 and without==len(old.rules)==53249,"未匹配构造")
    # 负对照只撤两个出口的温毒明否。仍有原模型具温毒及其余前件，但未取该结论。
    bad = set()
    for h,b in upper.rules.values():
        if h in (35114,49735) and b&F.labels and -49492 in b:
            if any(h not in v and 49492 in v for v in F.models(b-{-49492})):
                bad.add(h)
    require(bad=={35114,49735},"未检出丢失明否条件")
    print("撤温毒明否有反模型的后件",sorted(bad))


def structure(t, base, upper, selected):
    """传入等价子表的律号、改写表和已核的原分配，返回唯一待求分量的两张表。"""
    first = len(t.atoms)
    old = {j:(t.head[j],frozenset(t.body[j])) for j in sorted(base)}
    core = peel(old)
    removed = {old[j] for j in old.keys()-core.keys()}
    require(len(old) == len(base) == 53249 and len(core) == 1431 and
            len(removed)==51818 and removed<=upper, "剥离代价与原构造不符")
    groups = split_core(core)
    tops, rest = [], {}
    for group in groups:
        scope = {x for j in group for x in core[j][1] | {core[j][0]}}
        if conflict(scope) is None:
            tops.append(group)
        else:
            rest[min(group)] = group
    require((len(tops),sum(map(len,tops)))==(52,738) and
            {k:len(v) for k,v in rest.items()}=={1583:685,47076:8}, "有顶分量或剩余两组改变")
    special_eight(core, rest[47076])
    result, packages = component_bounds(core, upper, selected, groups, first)
    require(all(lo==hi for k,(_,lo,hi) in result.items() if k!=1583)
            and result[1583]==(685,534,574), "分量成本或不确定范围改变")
    top_price = sum(result[min(g)][1] for g in tops)
    fixed = len(removed) + top_price + result[47076][1]
    hard = {j:core[j] for j in sorted(rest[1583])}
    candidate = packages[1583]
    require(len(candidate)==574 and fixed==52334, "未定部分计价")
    print("剥离、52个有顶分量最少、另八律、固定合计",len(removed),top_price,result[47076][1],fixed)
    print("剩余分量最小律号、原律、下界、上界",1583,*result[1583])
    hidden_antecedents(hard, candidate, first)
    fixed_functions(old,upper,first)
    return hard,candidate,first


def row_bound(neighbors):
    """按不同列邻域的交归并跨组升弧。同组的私人费用另由覆盖数给出。"""
    groups = Counter(frozenset(xs) for xs in neighbors.values())
    shared = {a & b for a,b in combinations(groups,2) if len(a & b) >= 2}
    require(len(shared)==2 and all(len(s)==2 for s in shared), "共享弧不再限于两对")
    edges=sorted((i,tuple(sorted(s))) for s in shared for i in s)
    best={}
    for chosen in product((False,True), repeat=len(edges)):
        enabled = {(i,frozenset(s)) for (i,s),on in zip(edges,chosen) if on}
        paired = frozenset(s for s in shared if all((i,s) in enabled for i in s))
        price=len(enabled)
        for N,m in groups.items():
            # 弧头为二元组。只开一边时到达该弧头的行至多一个，单点本已可用。
            sets = [{i} for i in sorted(N)]+[s for s in paired if s<=N]
            k=next(n for n in range(1,len(N)+1)
                   if any(set().union(*a)==N for a in combinations(sets,n)))
            price+=min(m*k,m+k)
        best[paired]=min(best.get(paired,price),price)
    print("共享支持对与最低费用",sorted((sorted(sorted(p) for p in z),c) for z,c in best.items()))
    return min(best.values())


def lifted_bound(core, selected, first):
    """以剥离后仍有685条的有号原表复算。selected 同初次分配。"""
    t=SliceTable(core,first)
    cells,points=core_points(t,selected)
    require(len(core)==685 and verify_points(t,points)==523,"须用685律及523点")
    def close(s):
        v=t.close(s)[0]
        t.check(v)
        return v

    # 先核双列、三列的入口唯一，保证另加三律。前序集合从空开始。
    earlier = (((9751,8984),(9753,9396)), ((9390,8787,9187),(9392,9594,9189),(9397,9597)))
    pairs = (
        (26564, (26563,26194), (26565,24984,27769,28413,28419,28424,28429,28435),26194),
        (42123, (27724,27726), (42124,42121),27726),
        (27195, (26499,25235), (25319,25318),25235),
        (35967, (41673,41672,41674,41675,41676), (45145,45144),41674),
        (27950, (27951,26533), (27949,28409),26533),
        (31639, (31640,27119,27760,31437,31438,33511),(28600,27113,27219,27220,27228,28597,28603,28608),33511))
    ids = {i for group in earlier for col in group for i in col}
    ids.update(i for _,l,r,_ in pairs for i in l+r)
    w,gates=column_points(t,cells,points,ids)
    prev,labels=set(),set()
    def misses(group,h):
        v=t.close(group)[0]
        return conflict(v) is None and h not in v
    def need(col):
        require(all(t.head[i]==t.head[col[0]] for i in col),"目标不齐")
        return set.intersection(*(set(w[i]) for i in col))
    for group in earlier:
        central=close(set().union(*(w[c[0]] for c in group)))
        require(len(set().union(*(gates[c[0]] for c in group)))==1, "非单入口")
        outs=[t.head[c[0]] for c in group]
        require(len(set(outs))==len(outs) and not labels.intersection(outs),"显出口复用")
        forbidden=set()
        for b,h in enumerate(outs):
            d=close(prev|need(group[b]))
            require(h not in d, "目标已出现")
            for a,col in enumerate(group):
                if a!=b and any(misses(d|w[i],h) for i in col):
                    forbidden.add((a,b))
        # 对这两个小组，除最多一个方向外所有有序真包含均已被排除。
        n=len(outs)
        cost=min(max(0,size-1)+a.count(0) for size in range(n+1)
                 for a in product(range(1<<size),repeat=n)
                 if all(not a[i] or not a[j] or a[j]&~a[i] for i,j in forbidden))
        require(cost==n-1,"共用入口界下降")
        prev.update(central)
        labels.update(outs)

    # 取九行十一列，四个列邻域。旧归账中三个外来入口的补回模型另并入各列反模型。
    X={33827,33830,33831,33832,34973,35028,38033,38720,38721}
    Y={33825,-33833,-33834,35219,35221,38032,38034,38035,38719,38722,38723}
    F={2503,33826,33828,33829,33837,34927,35220,35523,36612}
    U=F|X|Y
    t.check(U)
    require(Y.isdisjoint(labels) and len(U)==len(F)+len(X)+len(Y),"行列有交")
    rows={i:close(F|{i}) for i in X}
    neighbors={y:{i for i,m in rows.items() if y in m} for y in Y}
    offered={j for j,(h,s,_) in points.items() if (not s and h in Y) or s&U}
    outside={j for j in offered if points[j][0] not in Y}
    require(outside=={25168,25382,28065} and len(offered-outside)==20,"归账位置改变")
    base=prev.copy()
    for j in outside:
        h,_,s=points[j]
        t.check(s|{h})
        base.update(s|{h})
    for y,N in neighbors.items():
        d=close((U-N-{y})|base)
        require(y not in d and N,"列已被强制")
        for i,m in rows.items():
            require(m<=U and ((m<=d) if i not in N else
                    ((m-{y})-d=={i} and y in t.close(m-{y})[0])),"支持集边界不符")
    cost=row_bound(neighbors)
    require(cost==25, "局部路径下界改变")
    labels.update(Y)

    # 复用原 mixed 的六组。左侧纳入整个U，右侧额外给出本列中心与U的交。
    done=[]
    for pivot,left,right,s in pairs:
        i,j=left[0],right[0]
        h,k=t.head[i],t.head[j]
        require(h!=k and {h,k}.isdisjoint(labels) and prev.isdisjoint(w[i]|w[j]) and s in left,
                "重复占用")
        labels.update((h,k))
        def supply(col):
            require(pivot in gates[col[0]],"缺共同入口")
            extra=need(col)
            for p in gates[col[0]]-{pivot}:
                z,_,body=points[p]
                extra.update(body|{z})
            return extra
        d=close(supply(left)|prev|U)
        e=close(supply(right)|w[s]|(U&w[j]))
        require(h not in d and k not in e,"反模型不再分开")
        done.append((h,((w[i],d),(w[j],e))))
    for (h,a),(k,b) in combinations(done,2):
        require(all(u&v<=p or u&v<=q for (u,p),(v,q) in product(a,b)),"重复可见前件")
        require(misses(a[0][0]|b[0][1],k) or misses(b[0][0]|a[0][1],h),"重复首个隐项")
        for a1,b1,y in ((a,b,h),(b,a,k)):
            u,p=a1[0]
            require(all(u&v<=q or misses(v|p,y) for v,q in b1),"首隐项与别组重合")
    result=len(points)+3+cost-len(offered-outside)+len(done)
    print("685律下界",result,"共用入口另计3，十一列",cost,"与原分配最多重合20，其他混合组",len(done))
    return result


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--detail", action="store_true", help="列出逐个可见坐标的分离试验与标记取值")
    cli.add_argument("--lean", action="store_true", help="将归约所得余表及构造逐条与 Lean 中的表核对")
    args=cli.parse_args()
    with DATA.open("rb") as f, mmap(f.fileno(), 0, access=ACCESS_READ) as doc:
        start = doc.find(MARK)
        require(start >= 0 and doc[-3:] == b'}}\n', "统一导出分区改变")
        t = Table(Sections(doc, (), start + len(MARK), len(doc) - 2))
    base = original(t, Namespace(law=None, list=False))
    _, cells, dead = test_family(t, base)
    active = live_points(t, cells)
    extra = complements(t, dead, active)
    require(active.keys().isdisjoint(extra) and extra.keys() == dead.keys(), "单撤试验重叠或漏项")
    print("可补试验", len(active), "无解前件", len(extra),
          "其中增加其他可见项", sum(w != dead[j] for j, (_, _, w) in extra.items()))
    selected = active | extra
    first = verify_points(t, selected)
    increase = ordered_gate(t, cells, selected, seven(t, selected))
    lower = first + increase
    rules = rewrite(t, base, first_layer(t, base))
    upper = len(rules)
    hard, candidate, start = structure(t, base, rules, selected)
    from unified_layer_reduction import reduce_hard
    reduced, solution, _ = reduce_hard(hard, candidate, start, peel)
    if args.lean:
        from unified_scope_cases import check_implementation
        check_implementation(reduced, solution, start)
    from unified_layer_lower import allocation
    from unified_layer_functions import finite_signatures, restore_groups
    original_bound = lower
    path_bound = upper - len(candidate) + lifted_bound(hard, selected, start)
    lower = upper - len(solution) + allocation(SliceTable(reduced,start), verify_points, row_bound)
    require((original_bound, path_bound, lower) == (52868, 52871, 52908), "分层计数证书改变")
    restore_groups(hard, candidate, reduced, solution, start)
    finite_signatures(reduced,solution,start)
    from unified_layer_panels import separate
    last, witness, _ = separate(reduced, solution, start, peel)
    charge = upper - len(witness)
    require(charge == 52530 and len(last)==441, "末表归约或计价有变")
    print("精确归约", charge, "加", len(last), "律余表最少数，余表范围", lower-charge, len(witness))
    from unified_layer_identification import run
    from unified_layer_costs import check_guard, overlapping_columns, price_private, single_role
    from unified_yangming import replay_reduced
    run(reduced,solution,last,witness,start,args.detail)
    replay_reduced({j:(t.head[j],frozenset(t.body[j])) for j in range(27038,27048)}, last, witness)
    require(check_guard(last)==3,"单代表逆代上界改变")
    overlapping_columns(last)
    single_role(last,witness,start)
    final, construction, _ = price_private(last,witness,start)
    single_role(final,construction,start)
    from unified_denial_cost import check_denials
    check_denials(final,construction,start)
    from unified_layer_local import check as local_cost
    local_cost(final,construction,start,detail=args.detail)
    price=upper-len(construction)
    require(price==52555 and len(final)==415, "最后分块费用变化")
    print("精确归约", price, "加",len(final), "律余表最少数，余表范围",lower-price,len(construction))
    prefix = upper - len(solution)
    print("原试验及十四条下界", original_bound, "九行十一列下界", path_bound, "固定代价", prefix, "余表原律", len(reduced),
          "余下最少数范围", lower-prefix, len(solution))
    require(first == 52854 and increase == 14 and lower <= upper, "证书下界或多层构造改变")
    print("任意多层单后件律 下界", lower, "上界", upper, "相差", upper - lower)


if __name__ == "__main__":
    main()
