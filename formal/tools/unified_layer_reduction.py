"""从已核的有据联合分量继续化简。返回无条件等价计价的余表、其构造和隐项起始编号。"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations

from global_ledger import require

def terminal_stars(core, upper, peel):
    """中心无生产，两个末端只在此一对拒绝中做前件。正反号一并核对。"""
    current = core.copy()
    for center, j, k in ((3814, 53674, 53675), (35218, 53691, 53692), (38166, 53700, 53701)):
        ends = current[j][1] | current[k][1]
        require(len(ends) == 3 and min(ends) > 0 and
                current[j][1] & current[k][1] == {center} and
                all(current[i][0] == 0 and len(current[i][1]) == 2 for i in (j, k)),
                ("两条拒绝的形状", center))
        for i, (h, b) in current.items():
            require(b and abs(h) != center and -h not in ends and
                    (i in (j, k) or ends.isdisjoint(map(abs, b))), ("中心或末端另有用途", center, i))
        del current[j], current[k]
    rest = peel(current)
    paid = {core[j] for j in core.keys() - rest.keys()}
    remaining = set(upper) - paid
    require(len(core) == 685 and len(current) == 679 and len(rest) == 672 and
            len(paid) == 13 and paid <= set(upper) and len(remaining) == 561, "末端分拆与上界不合")
    print("三组末端拒绝精确计价 6，续剥 7，余表 672，沿用构造 561")
    return rest, remaining

def _subsets(mask):
    t = mask
    while t:
        yield t
        t = (t-1) & mask


def _path_cost(targets):
    """每个数写一列的相邻行。边只在本列子集内使用，缩小支持免费。"""
    counts = Counter(targets)
    # 一条升弧的终点若只被一列包含，路径到达弧起点后可直接接该列，费用不增。
    occ = Counter(s for t in targets for s in _subsets(t) if s & (s-1))
    edges = sorted((a,b) for b,n in occ.items() if n>1 for a in _subsets(b) if a!=b)
    require(len(edges)<=16, "升弧数超出本证书范围")

    @lru_cache(None)
    def outlets(t, selected):
        # reach[s] 为在集合 s 中仍可到达 s 的起始行。每次到达即沿所有下降弧传播。
        reach = {s: (0 if s & (s-1) else s) for s in _subsets(t)}
        changed = True
        while changed:
            changed = False
            for a,b in selected:
                fresh = reach[a] & ~reach[b]
                if fresh:
                    changed = True
                    for s in _subsets(b):
                        reach[s] |= fresh & s
        # 在列 t 选择任意多个出口，各自覆盖对应起点可达的行。
        choices = set(reach.values())
        covers = {0}
        for k in range(1, bin(t).count("1")+1):
            covers = {a|b for a in covers for b in choices}
            if t in covers:
                return k
        raise ValueError("直接出口缺失")

    best = sum(bin(t).count("1") for t in targets)
    examined = 0
    for k in range(len(edges)+1):
        if k+len(targets)>=best:  # 每列还需至少一个出口。
            break
        for selected in combinations(edges,k):
            examined += 1
            cost = k+sum(n*outlets(t,tuple(e for e in selected if e[1]&t==e[1]))
                         for t,n in counts.items())
            best = min(best,cost)
    return len(edges), examined, best


def paired_block(core, upper, first):
    """在末端剥离后使用。返回余表和相应构造，后续方可合并13264、13265。"""
    xs = (12476,12499,12519,12552,12574,12595,12640,12651,12654)
    ys = {12628,12630,12637,12638,12641,12646,13047,13048,13054,13271,13491,13492,13718}
    bg = {12629,12631}
    part = set(xs) | ys | bg
    port, twins = 12499, {13264,13265}
    marks = {x for h,b in upper if h in ys for x in b if x >= first}
    require(len(marks) == 3, "九行块的标记数")
    local = {(h,frozenset(b)) for h,b in core.values() if h in ys}
    require(len(local)==32 and len(core)==672 and len(upper)==561, "范围改变")
    require(all(len(b-bg)==1 and b-bg<=set(xs) for h,b in local), "原前件不再为单行")
    cells = {y: {next(iter(b-bg)) for h,b in local if h==y} for y in ys}
    require(sum(map(len,cells.values()))==32 and all(cells.values()), "缺列或重复格")

    # 外部只能通过12499与一对同现的独有前件相接。去反号后再核界，防止漏掉相斥。
    joins = {(13263,frozenset(twins|{port})),(13266,frozenset(twins|{port}))}
    def trim(items):
        rest, used = {}, set()
        for j,(h,b) in items:
            b = frozenset(b)
            if (h,b) in joins:
                used.add((h,b))
                b = b-{port}
            else:
                require(not (set(map(abs,b|{h})) & twins), ("双生源另有用处", j))
            require(b and not (set(map(abs,b|{h})) & (part|marks)), ("边界不闭", j))
            rest[j] = (h,b)
        require(used==joins,"入口位置不符")
        return rest

    reduced = trim((j,(h,b)) for j,(h,b) in core.items() if h not in ys)
    shorter = list(trim((j,(h,b)) for j,(h,b) in enumerate(upper) if h not in ys|marks).values())
    # 三个标记仅合并单行。逐格逆展上界的29条，必须精确回到未固定背景的32条。
    starts = {z:[frozenset(b) for h,b in upper if h==z] for z in marks}
    require(all(len(v)==2 and all(len(b)==1 and b<=set(xs) for b in v)
                    for v in starts.values()), "标记入口变化")
    expanded = set()
    for h,b in upper:
        if h not in ys:
            continue
        b = frozenset(b)
        keys = b & marks
        require(len(keys)<=1, "出口使用多个标记")
        for add in starts[next(iter(keys))] if keys else [frozenset()]:
            expanded.add((h,(b-keys)|add))
    require(expanded==local and len(reduced)==640 and len(shorter)==532,"逆展未回到原表")

    # 直接核原表的顶点、行模型、列反模型，所有块外键都不取。
    def ok(v):
        return all(not set(b)<=v or h in v for h,b in core.values())
    require(ok(part),"顶模型")
    for x in xs:
        m = bg | {x} | {y for y in ys if x in cells[y]}
        require(ok(m), ("行模型",x))
        for y in ys:
            d = part-cells[y]-{y}
            require(ok(d) and ((y in m and not ok(m-{y}) and (m-{y})-d=={x})
                                   or (y not in m and m<=d)), ("行列见证",x,y))

    # 支持至少两行的升弧若能用于两列，则它们必在同一组内。
    todo = set(ys)
    bounds = []
    while todo:
        cols = {min(todo)}
        while True:
            new = {z for z in todo-cols if any(len(cells[z]&cells[y])>=2 for y in cols)}
            if not new:
                break
            cols |= new
        todo -= cols
        targets = tuple(sum(1<<i for i,x in enumerate(xs) if x in cells[y]) for y in sorted(cols))
        arcs, trials, lower = _path_cost(targets)
        bounds.append(lower)
        print("子集路径",sorted(cols),"候选升弧",arcs,"枚举",trials,"至少",lower)
    require(sorted(bounds)==[2,2,2,9,14] and sum(bounds)==len(upper)-len(shorter), "局部界差异")
    return reduced, set(shorter)


def _closure(table, seed):
    v = set(seed)
    while 0 not in v and not any(-x in v for x in v):
        more = {h for h,b in table.values() if b <= v} - v
        if not more:
            return v
        v.update(more)
    return None


def _ports(table):
    """同一项的反面出现时，不能用下面的单向截断。"""
    heads, uses = defaultdict(set), defaultdict(set)
    for j,(h,b) in table.items():
        heads[h].add(j)
        for x in b:
            uses[x].add(j)
    vocab = heads.keys() | uses.keys()
    sources = {x:frozenset(js) for x,js in uses.items() if x not in heads and -x not in vocab}
    sinks = {x:js for x,js in heads.items() if x and x not in uses and -x not in vocab}
    return sources, sinks


def _group(columns):
    groups = defaultdict(list)
    for x in sorted(columns):
        groups[columns[x]].append(x)
    return groups


def _section(rules, on, off=()):
    require(not on.intersection(off), "同一项固定为相反值")
    no = set(off) | {-x for x in on.union(off)}
    return {(0 if h in no else h, b-on) for h,b in rules if h not in on and no.isdisjoint(b)}


def _routes(table, sources):
    return {x:frozenset((table[j][0],table[j][1]-{x}) for j in js) for x,js in sources.items()}


def _outputs(table, sinks):
    return {x:frozenset(table[j][1] for j in js) for x,js in sinks.items()}


def _live_route(table, routes):
    for h,b in routes:
        v = _closure(table,b)
        if v is not None and h not in v:
            return True
    return False


def _private_routes(table):
    """九组析取的每路各有独占项，附加项可重叠。按未缩的原律重查使用范围。"""
    groups = [
        {3962:{23769}, 23770:{23771}, 23775:{23771}, 23778:set()},
        {8409:{38335}, 59107:set()}, {23739:set(), 23740:{23741}},
        {23873:{23874}, 23875:{23876}}, {38804:{38803}, 38805:{38803}},
        {38852:{38848,38849}, 38853:{38848,38849}},
        {41670:{30935,51150}, 52025:{30935,51150}},
        {46148:{46149}, 46151:set()}, {57853:{57854}, 57862:set()},
    ]
    fixed = set()
    for group in groups:
        sources, _ = _ports(table)
        extra = frozenset().union(*group.values())
        keys = group.keys()
        require(keys.isdisjoint(extra) and keys | extra <= sources.keys(), "析取的原项并非独占输入")
        for j,(h,b) in table.items():
            found = keys & b
            require(len(found) <= 1 and b & extra == set().union(*(group[x] for x in found)),
                    ("附加条件越出原路", j))
        table = {j:(h,b-extra) for j,(h,b) in table.items()}
        shapes = set(_routes(table, {x:sources[x] for x in keys}).values())
        require(len(shapes)==1 and _live_route(table,next(iter(shapes))), ("没有同形且有效的入口", keys))
        fixed.update(extra)
    return table, fixed


def _orbits(table):
    table, on = _private_routes(table)
    off, fee, counts = set(), 0, Counter()
    while True:
        sources, sinks = _ports(table)
        kinds = (("合取",sources), ("析取",_routes(table,sources)), ("出口",_outputs(table,sinks)))
        for kind, cols in kinds:
            for pattern, group in _group(cols).items():
                if len(group) <= 2:
                    continue
                if kind == "析取" and not _live_route(table,pattern):
                    continue
                if kind == "出口" and not any(_closure(table,b) is not None for b in pattern):
                    continue
                rest = frozenset(group[2:])
                if kind == "合取":
                    table = {j:(h,b-rest) for j,(h,b) in table.items()}
                else:
                    table = {j:(h,b) for j,(h,b) in table.items() if h not in rest and rest.isdisjoint(b)}
                    fee += len(rest)
                (off if kind == "析取" else on).update(rest)
                counts[kind] += 1
                break
            else:
                continue
            break
        else:
            require(counts=={"合取":34,"析取":4,"出口":8} and fee==21 and (len(on),len(off))==(93,8),
                    ("轨道或截面变化", counts,fee))
            print("九组独占入口，重复组数", dict(counts), "最少律数减", fee)
            return table,on,off


def _rectangles(table):
    """两行各有一项只用于本行，两列只作本矩形的后件。其余条件允许在块外另用。"""
    on, off = set(), set()
    while True:
        sources, sinks = _ports(table)
        for bodies, ys in _group(_outputs(table,sinks)).items():
            if len(bodies)!=2 or len(ys)!=2:
                continue
            rows = set().union(*(sinks[y] for y in ys))
            if len(rows)!=4:
                continue
            xs = set()
            for b in sorted(bodies, key=sorted):
                here = {j for j in rows if table[j][1]==b}
                require({table[j][0] for j in here}==set(ys), "出口归属有误")
                private = [x for x in b if sources.get(x)==here]
                if not private:
                    break
                xs.add(min(private))
            if len(xs)!=2:
                continue
            witnesses = [_closure(table,b-xs) for b in bodies]
            if any(v is None or not v.isdisjoint(xs.union(ys)) for v in witnesses):
                continue
            print("独占矩形", sorted(rows), "入口", sorted(xs), "出口", ys)
            table = {j:r for j,r in table.items() if j not in rows}
            on.update(ys)
            off.update(xs)
            break
        else:
            require(len(on)==len(off)==20, "独占矩形数变化")
            return table,on,off


def _factor_sources(table, paired):
    """严格模式仅用成对的保留源逆代。一般模式仅许下界迁回，具体上界另验。"""
    sources, _ = _ports(table)
    groups = _group(sources)
    pool = [s for s,xs in groups.items() if not paired or len(xs)>=2]
    generators = {s for s in pool if set().union(*(q for q in pool if q<s)) != s}
    representatives = {s:groups[s][0] for s in generators}
    gone = frozenset(x for x,s in sources.items()
                     if (s not in generators and s == set().union(*(q for q in generators if q<s)))
                     or (not paired and s in generators and x!=representatives[s]))
    restore = {x:frozenset(y for y in gone if s <= sources[y]) for s,x in representatives.items()}
    if paired:
        require(all(len(groups[s])>=2 and gone.isdisjoint(groups[s]) for s in generators),
                "逆代入口没有同时出现的两个保留项")
    small = {j:(h,b-gone) for j,(h,b) in table.items()}
    require(all(b and b.union(*(restore.get(x,()) for x in b))==table[j][1]
                for j,(_,b) in small.items()), "原前件不能逐字恢复")
    return small, gone, {x:v for x,v in restore.items() if v}


def _lift(program, subst):
    """对这份给定的上界核实可直接逆代，不能把这个性质当作任意实现的前提。"""
    require(all(h not in subst and -h not in subst and all(-x not in subst for x in b)
                for h,b in program), "具体构造需另设逆代门")
    return {(h,b.union(*(subst.get(x,()) for x in b))) for h,b in program}


def _verify(table, program, first, dimensions):
    keys = {abs(x) for h,b in table.values() for x in b | {h} if x}
    shape = len(table), len(keys), sum(len(b) for h,b in table.values()), len(program)
    require(shape==dimensions and len(set(table.values()))==len(table) and max(keys)<first,
            ("余表维数或编号变化",shape))
    require(all(all((abs(x) in keys or x>=first) for x in b | {h} if x) for h,b in program),
            "上界用了余表之外的可见项或未登记的负标记")
    # 只对已知构造要求逐层可展。下界所容许的实现可以有环。
    rows = set(program)
    hidden = {x for h,b in rows for x in b | {h} if x>=first}
    while hidden:
        ready = [x for x in hidden if all(hidden.isdisjoint(b) for h,b in rows if h==x)]
        require(ready, "构造含循环")
        for x in ready:
            incoming = [b for h,b in rows if h==x]
            require(incoming, ("标记没有入口",x))
            rows = {(h,b) for h,b in rows if h!=x and x not in b} | {
                (h,(b-{x}) | p) for h,b in rows if x in b for p in incoming}
            hidden.remove(x)
    extra = rows-set(table.values())
    require(len(extra)==2 and len(rows)==len(table)+2 and all({49492,-49492}<=b for _,b in extra),
            "逆展与目标表不符")
    print("原律、无号键、前件文字、构造",shape,"逆展后正反相抵",len(extra))


def reduce_hard(hard, candidate, first, peel):
    """接在 structure 返回值后。返回无条件余表与上界，条件缩表只用于单向结论。"""
    _verify(hard, candidate, first, (685,737,2604,574))
    t,u = terminal_stars(hard,candidate,peel)
    _verify(t,u,first,(672,724,2574,561))
    t,u = paired_block(t,u,first)
    _verify(t,u,first,(640,700,2526,532))
    for reduce_step, sizes in ((_orbits,(593,599,2107,511)), (_rectangles,(553,552,1999,471))):
        smaller,on,off = reduce_step(t)
        require(_section(t.values(),on,off)==set(smaller.values()), "余表不是所声称的截面")
        t,u = smaller,_section(u,on,off)
        _verify(t,u,first,sizes)
    sources,_ = _ports(t)
    for j,x in ((36252,5329),(33454,38605)):
        h,b = t[j]
        model = _closure(t,b-{x})
        require(sources.get(x)=={j} and model is not None and h not in model, ("缺单现源见证",j))
    rest = peel(t)
    require(t.keys()-rest.keys()=={36252,33454}, "末次剥离范围")
    u = u-{t[36252], t[33454]}
    _verify(rest,u,first,(551,550,1993,469))
    exact, removed, expansion = _factor_sources(rest, True)
    sol = _section(u, removed)
    require(len(removed)==11, "可按双生源精确恢复的项数变化")
    _verify(exact,sol,first,(551,539,1916,469))
    _verify(rest,_lift(sol,expansion),first,(551,550,1993,469))
    small, dropped, extra = _factor_sources(exact, False)
    short = _section(sol,dropped)
    _verify(small,short,first,(551,454,1519,469))
    _verify(exact,_lift(short,extra),first,(551,539,1916,469))
    print("无条件费用差 13+29+21+40+2=105，双生源再删11项不变。另删",len(dropped),
          "项仅迁回下界，具体构造可直接逆代。")
    return exact, sol, first
