"""按显项截面与隐闭包分离规则块，并核对具体构造与单代表逆代的费用界。"""
from collections import Counter
from itertools import combinations, product

from global_ledger import require
from unified_layer_reduction import (_closure, _ports, _group, _section, _routes, _live_route,
                                     _lift, _verify, _factor_sources)


def boundary_panels(table, program, first):
    t, u = dict(table), set(program)
    for source, private, outside in (
        (8667, {29355, 8151, 8157, 805, 4073}, 3775),
        (56795, {56727, 17898, 56800, 56802, 56796, 56797}, 35745),
    ):
        scope = private | {source}
        require(0 < min(scope) and max(scope) < first and outside not in scope, "私有项错位")
        # 恰好五条接触私有项，保留作用域外的同号、反号和所有其他约束。
        block = {j for j,(h,b) in t.items() if not scope.isdisjoint(map(abs, b | {h}))}
        rows = {t[j] for j in block}
        targets = {h for h,_ in rows} - {outside}
        require(len(block)==len(rows)==5 and targets<=private and len(targets)==2 and
                all(b <= scope and h in targets | {outside} for h,b in rows),
                ("五条边界改变", source))

        def model(v):
            return all(not b <= v or h in v for h,b in t.values())

        # P 关掉跨界入口。Q 打开这一路，只给同时满足两个出口所需的私有背景。
        p = private
        q = targets | {outside} | set().union(*(b for h,b in rows if source in b))
        require(model(p) and model(q) and not model(p|{source}), ("边界见证",source))
        for h in targets:
            require(not model(p-{h}) and not model(q-{h}) and model((p & q)-{h}),
                    ("交点或单删见证",h))
        require(rows <= u, ("上界中不是直写",source))
        t = {j:r for j,r in t.items() if j not in block}
        u -= rows
        print("跨界后件", outside, "移出原律", sorted(block), "两个模型", sorted(p), sorted(q), "精确费用 5")
    return t,u


def private_panels(table, program, first):
    # 每行给一个共享入口、独有入口、两个出口各自的附加条件。
    panels = (
        (5622, (5797,5807), {5800:{5801},5802:{5801}}),
        (1469, (39727,39730), {39728:{39698},55126:{55110}}),
        (-6917, (61422,), {58049:{61416,61419},61423:{61416,61419}}),
    )
    t, u = dict(table), set(program)
    for e, private, guards in panels:
        x, y = set(private), set(guards)
        g = set().union(*guards.values())
        v = x | y | g
        require(len(x) in (1,2) and len(y)==2 and all(guards.values())
                and len(v)==len(x)+len(y)+len(g) and 0<min(v)<=max(v)<first
                and abs(e) not in v, ("私有项有重合",e))
        def touches(row):
            h,b=row
            return abs(h) in v or any(abs(a) in v for a in b)
        rows={j for j,r in t.items() if touches(r)}
        rule_set={(h,frozenset(b|{a})) for a in x|{e} for h,b in guards.items()}
        require(len(rows)==len(rule_set) and {t[j] for j in rows}==rule_set, ("私有项越界",e))

        def ok(w):
            return 0 not in w and all(-a not in w for a in w) and all(
                not b <= w or h in w for h,b in t.values())
        require(ok(v) and ok(g) and not ok(g|{e}), ("局部模型或跨界反例",e))
        for a in x | {e}:
            require(ok(g|y|{a}), ("入口单取",a))
            for h in y:
                require(ok(g|(y-{h})) and not ok(g|(y-{h})|{a}), ("出口敏感性",a,h))

        part={r for r in u if touches(r)}
        marks={a for h,b in part for a in b|{h} if abs(a)>=first}
        require(len(marks)==1 and min(marks)>=first, ("局部标记",e))
        z,=marks
        part.update((h,b) for h,b in u if abs(h)==z or z in b or -z in b)
        expected={(z,frozenset({a})) for a in x|{e}} | {(h,frozenset(b|{z})) for h,b in guards.items()}
        require(part==expected and len(expected)==len(x)+3, ("标记另有使用",e))
        # 直接逐支展开，共享入口可有任意其他用途。
        require({(h,(b-{z})|a) for h,b in part if z in b for head,a in part if head==z}==rule_set,
                ("展开未回原块",e))
        t={j:r for j,r in t.items() if j not in rows}
        u-=part
        print("共享入口",e,"原律",sorted(rows),"局部模型",sorted(v),"精确费用",len(part))
    require(len(table)-len(t)==16 and len(program)-len(u)==14,"三块计费改变")
    return t,u


def _drop_panel(t, u, first, inputs, ys, charges):
    """所有输入仅在指定列作前件，列为独占末端，核构造的局部逆展。"""
    sources, sinks = _ports(t)
    js = {j for j,(h,b) in t.items() if h in ys}
    require(inputs <= sources.keys() and ys <= sinks.keys() and
            all(sources[x] <= js for x in inputs) and
            all(t[j][1] & inputs for j in js), ("分离条件不满足", sorted(ys)))
    marks = set()
    while True:
        part = {(h,b) for h,b in u if h in ys or h in marks}
        found = {x for _,b in part for x in b if abs(x)>=first}
        if found==marks:
            break
        require(marks<found and min(found)>=first, "标记范围")
        marks = found
    exclude = inputs | ys | marks
    require(len(part)==charges and all(exclude.isdisjoint(map(abs,b|{h})) for h,b in u-part),
            ("上界另用入口或标记", sorted(ys)))
    expanded = {(h,b) for h,b in part if h in ys}
    for z in sorted(marks):
        guards = {b for h,b in part if h==z}
        require(guards and all(b.isdisjoint(marks) for b in guards), "非本段的一层标记")
        expanded = {(h,b) for h,b in expanded if z not in b} | {
            (h,(b-{z})|g) for h,b in expanded if z in b for g in guards}
    require(len(expanded)==len(js) and expanded=={t[j] for j in js},"还原原支失败")
    print("分离出口", sorted(ys),"原支",len(js),"精确费用",charges)
    return {j:r for j,r in t.items() if j not in js}, u-part


def _fan_panel(t, u, first, left, ys):
    """每行指定一个撤去即见效的入口，允许某个入口同时在其他行出现。"""
    inputs=set(left)
    witnesses={}
    for x,seed in left.items():
        m = _closure(t,seed)
        require(m is not None and x in m and ys<=m, ("行闭包",x))
        for y in ys:
            require(_closure(t,m-{y})==m and _closure(t,m-{x,y})==m-{x,y},
                    ("撤项未恢复",x,y))
        witnesses[x]=m
    require(all(a not in witnesses[b] or b not in witnesses[a] for a,b in combinations(inputs,2)),
            "两行可共用带所选入口的律")
    require(all(any(x not in m for m in witnesses.values()) for x in inputs),"入口被所有行共用")
    m,n=len(inputs),len(ys)
    # k 行另收隐律，其余 m-k 行每列须有互异的显律。只有一行未收隐律时，
    # 该行入口在另一行缺失，故每列还须一个不同出口。
    price=min(k+n*max(1,m-k)+n*int(k==m-1) for k in range(m+1))
    return _drop_panel(t,u,first,inputs,ys,price)


def _product_panel(t, u, first, xs, ws, ys, shared, fixed):
    """两组二选一。末项若在块外也出现，须再核一个全真截面。"""
    inputs = (xs | ws) - shared
    require(len(xs)==len(ws)==2 and len(xs|ws)==4 and shared<=ws and
            ((len(ys),len(shared)) in ((2,0),(3,1))), "双析取形状变化")
    witnesses={}
    for x,w in product(xs,ws):
        m=_closure(t, fixed|{x,w})
        require(m is not None and m&(xs|ws)=={x,w} and ys<=m, ("双析取正例",x,w))
        for y in ys:
            require(_closure(t,m-{y})==m and all(_closure(t,m-{y,s})==m-{y,s}
                for s in {x,w}-shared), ("双析取逐项撤证",x,w,y))
        witnesses[x,w]=m
    if shared:
        private=fixed|inputs|ys
        require(_closure(t,private)==private and all(
            (h in ys or private.isdisjoint(map(abs,b|{h}))) for h,b in t.values()),
            "第二截面会改变块外约束")
        local,=ws-shared
        ext,=shared
        for y in ys:
            d=private-{local,y}
            require(_closure(t,d)==d and all(witnesses[x,local]<=private for x in xs) and
                    all((witnesses[a,local]&witnesses[b,ext])-{y}<=d for a,b in product(xs,xs)),
                    ("两路所见不能由列反例隔开",y))
    return _drop_panel(t,u,first,inputs,ys,len(ys)+4)



def _drop_singles(table, program, peel, sequence):
    """按顺序逐个查补回、撤项见证。单现前件只固定指定符号，保留反项的其他用途。"""
    rest = dict(table)
    for j, x in sequence:
        h, b = rest[j]
        if x is None:
            _, sinks = _ports(rest)
            v = _closure(rest, b)
            require(sinks.get(h) == {j} and v is not None and h in v
                    and _closure(rest, v - {h}) == v, ("唯一出口不可单撤", j))
        else:
            v = _closure(rest, b - {x})
            require(x in b and all(a != x and (i == j or x not in c)
                                  for i, (a, c) in rest.items())
                    and v is not None and not v.intersection({h,x,-x})
                    and h != x and _closure(rest, v | {x}) != v | {x},
                    ("单现输入不足以区分", j, x))
        del rest[j]
    removed = {table[j] for j, _ in sequence}
    require(rest == peel(table) and len(removed) == len(sequence) and removed <= program,
            "逐项核对与单现项剥离或现有构造不合")
    print("单现输入或唯一出口", [j for j,_ in sequence])
    return rest, program - removed


def peripheral_panels(table, program, first, peel):
    t,u=dict(table),set(program)
    for xs,ys,background in [
            ((23739,23740),{23738,23742,23747},{5622,23743,23744,23748,23749}),
            ((63326,63327),{63325,63330,63331},{63272,63332}),
            ((28346,28347),{28344,28348},{1602,2503,28345,28349})]:
        t,u=_fan_panel(t,u,first,{x:background|{x} for x in xs},ys)
    t,u=_product_panel(t,u,first,{53705,53710},{53707,53709},{53496,53703},set(),
                       {48727,53704,53706,53708,53711})
    t,u=_product_panel(t,u,first,{8409,59107},{51590,49494},{59106,59108,59109},{49494},
                       {35746,59103,59110})
    t,u=_drop_singles(t,u,peel,[(53449,None),(53670,3775),(27532,None)])
    entries={23767:16898,3962:16900,23770:16902,23772:16904,23773:16905,
             23774:16908,23776:16912,23777:16913,16383:16918}
    t,u=_fan_panel(t,u,first,{x:t[j][1]|{23622} for x,j in entries.items()},{23757,10272})
    return _drop_singles(t,u,peel,[(24348,23768),(37721,6345),(24347,None),(37722,None)])


def single(table):
    """支集不超过2的输入只保一个。其余按原有双代表证明。"""
    source,_=_ports(table)
    groups=_group(source)
    pool={s for s,xs in groups.items() if len(s)<=2 or len(xs)>=2}
    gens={s for s in pool if set().union(*(q for q in pool if q<s))!=s}
    reps={s:groups[s][:1 if len(s)<=2 else 2] for s in gens}
    gone={x for x,s in source.items() if (s in gens and x not in reps[s]) or
          (s not in gens and s==set().union(*(q for q in gens if q<s)))}
    restore={xs[0]:frozenset(y for y in gone if s<=source[y]) for s,xs in reps.items()}
    small={j:(h,b-gone) for j,(h,b) in table.items()}
    alive,_=_ports(small)
    for s,xs in reps.items():
        require(all(alive.get(x)==s and x not in gone for x in xs), "单向输入没有保留")
        require(len(s)<=2 or len(set(xs))==2, "没有第二代表")
    require(all(b and b.union(*(restore.get(x,()) for x in b))==table[j][1]
               for j,(_,b) in small.items()), "单代表逆代不足")
    return small, gone, {x:v for x,v in restore.items() if v}


def _same_pair(table):
    """一对纯输入的行完全同形，将只在两组行上共同出现的附加项固定。"""
    table=table.copy()
    groups=[]
    while True:
        source,_=_ports(table)
        by_rows=_group(source)
        for routes,xs in _group(_routes(table,source)).items():
            if len(xs)!=2 or not _live_route(table,routes):
                continue
            left,right=xs
            a,b=source[left],source[right]
            if not a.isdisjoint(b):
                continue
            common=frozenset(by_rows.get(a|b,[]))
            if not common:
                continue
            old=table
            table={j:(h,p-common) for j,(h,p) in old.items()}
            source2,_=_ports(table)
            new=_routes(table,{x:source2[x] for x in xs})
            require(new[left]==new[right] and _live_route(table,new[left]), "析取入口变化")
            require(all(new[left] and {left,right}.isdisjoint(p) for _,p in new[left]), "残余前件与入口重合")
            require(all(b and (b|common if b.intersection(xs) else b)==old[j][1] for j,(_,b) in table.items()), "析取逆代未恢复")
            groups.append((tuple(xs),common))
            break
        else:
            return table,groups


def _dims(t):
    return len(t),len({abs(x) for h,b in t.values() for x in b|{h} if x}),sum(len(b) for h,b in t.values())


def singles(table,upper,first):
    while True:
        small,gone,restore=single(table)
        if gone:
            sol=_section(upper,gone)
            require(_section(table.values(),gone)==set(small.values()), "单代表截面")
            _verify(small,sol,first,(*_dims(small),len(sol)))
            previous=_lift(sol,restore)
            _verify(table,previous,first,(*_dims(table),len(previous)))
            require(len(previous)==len(upper)==len(sol), "具体上界计数有变")
            print('单代表和双代表',len(gone),Counter(len(_ports(table)[0][x]) for x in restore))
            table,upper=small,sol
        small,groups=_same_pair(table)
        if groups:
            gone2=frozenset().union(*(v for xs,v in groups))
            sol=_section(upper,gone2)
            require(_section(table.values(),gone2)==set(small.values()), "成对截面")
            _verify(small,sol,first,(*_dims(small),len(sol)))
            previous=sol
            for xs,vs in reversed(groups):
                previous=_lift(previous,{x:vs for x in xs})
            _verify(table,previous,first,(*_dims(table),len(previous)))
            require(len(previous)==len(upper)==len(sol), "具体上界计数有变")
            print('入口对',groups)
            table,upper=small,sol
        if not gone and not groups:
            return table,upper


def _signed_square(table, program, first):
    keys = {36432,36433,36434}
    part = {j for j,(h,b) in table.items() if keys.intersection(map(abs, b | {h}))}
    require(part == {25560,25561,25562,25563}, "私有有号项被块外另用")
    expected = set()
    for a,b in product((36433,-36433),(36434,-36434)):
        w = frozenset({2503,a,b})
        y = -36432 if (a>0)==(b>0) else 36432
        expected.add((y,w))
        require(_closure(table,w) == w|{y} and all(_closure(table,w-{x}) == w-{x} for x in (a,b)),
                ("四格补点或逐撤不成立", a,b))
    require(expected=={table[j] for j in part} and expected<=program, "异号四条或上界改变")
    rest = {j:r for j,r in table.items() if j not in part}
    upper = program - expected
    print("两组正反输入四格、八次撤项，每条律至多承担两次，精确再减四。")
    return rest,upper


def _outside_head(table, upper, peel):
    """私有入口同时要求一个受排斥的出口和一个外部后件。"""
    x, y, z = 13263, 16561, 13266
    p = table[8978][1]
    part = {j for j, (h, b) in table.items() if (p | {x}).intersection(map(abs, b | {h}))}
    require(p == {13264} and part == {8978, 8979, 53679} and
            {table[j] for j in part} == {(x, p), (z, p), (0, frozenset((x, y)))},
            "私有入口、末端或拒绝形状改变")
    require(all(_closure(table, v) == v for v in (set(), {x}, {y}, p | {x, z})),
            "局部见证未通过整张余表")
    paid = {table[j] for j in part}
    require(paid <= upper, "私有入口三条未直接写入构造")
    print("私有入口与拒绝", sorted(part))
    return _drop_singles({j:r for j,r in table.items() if j not in part}, upper - paid, peel,
                         [(35980,None),(37246,None),(37244,51519),(37247,5673),
                          (53753,51518),(35796,49493),(37249,51522),(53754,51521)])


def _return_bound(table, ids, on, tests):
    """每个试验指定所撤输入、见证模型、出口。输入为 None 时检验返回闭包的一步。"""
    block = {j:table[j] for j in ids}
    rest = {j:r for j,r in table.items() if j not in ids}
    def keys(rows):
        return {abs(x) for h,b in rows.values() for x in b | {h} if x}
    private = keys(block) - keys(rest)
    outputs = {h for h,_ in block.values()}
    require(on is not None and outputs <= on and {abs(x) for x in on} <= private
            and _closure(table,on) == on, "固定模型触及块外或缺少出口")
    menu = {h:set() for h in outputs}
    sources = {}
    for name, x, v, ys in tests:
        require(name not in sources and v is not None and ys and ys <= outputs and ys <= v
                and _closure(table,v) == v, ("试验的补回模型不成立",name))
        if x is None:
            require(all(a in on for a in v if abs(a) in private), "返回试验用了关闭的输入")
        elif x in on:
            require(x in v and v <= on, ("内部试验越界",name))
        else:
            require(x in v and abs(x) in private and -x not in on, ("关闭项并不独占",name))
        sources[name] = x,v
        for y in ys:
            smaller = (v-{y}) & on if x is None else v-{x,y}
            require(y != x and _closure(table,v-{y}) == v and _closure(table,smaller) == smaller,
                    ("撤项没有区分出口",name,y))
            menu[y].add(name)
    require(sum(x is None for x,_ in sources.values()) <= 1, "返回步重复计算")
    for (x,v),(z,w) in combinations(sources.values(),2):
        require(x is None or z is None or x not in w or z not in v, "两个试验可能共用首步")
    for y,labels in menu.items():
        require(len(labels)>=2, ("出口没有两种需求",y))
        for name in labels:
            x,_ = sources[name]
            require(any((w <= on if x is None else x not in w)
                        for _,w in (sources[k] for k in labels if k != name)),
                    ("唯一显出口可能承担此步",name,y))
    # 穷尽用隐后件承担的需求集。每种需求允许在所有出口间复用。
    prices = []
    for n in range(len(sources)+1):
        def exits(labels, paid):
            missing = len(labels.difference(paid))
            return max(2,missing) if missing else 1
        prices.append(n + min(sum(exits(labels,paid) for labels in menu.values())
                              for paid in combinations(sources,n)))
    print("按隐后件承担的需求数分组，各组最少律数的下界",prices)
    return rest, private, prices


def _return_panel(table, program, first):
    """三个出口共用标记。分别核对下界的见证和上界的局部构造。"""
    p,q,r = 50362,50364,50365
    a,b,c = 50833,50834,50363
    ids = {36413,36414,36415,36761,36762,38587,38588,46148}
    ys = {p,q,r}
    on = _closure(table,{a,b})
    tests = [
        ("甲", a, _closure(table,{a}), {p}),
        ("乙", b, on, {q,r}),
        ("丙", c, _closure(table,{35523,49685,c}), ys),
        ("返", None, _closure(table,{-3965,35523,35651,53140}), {q,r}),
    ]
    rest, private, prices = _return_bound(table,ids,on,tests)
    require(prices==[8,7,7,7,7], "返回试验费用变化")
    out = {(h,k) for h,k in program if h in ys}
    marks = {x for _,k in out for x in k if x>=first}
    require(len(marks)==1, "三个出口未共用唯一标记")
    mark, = marks
    ins = {(h,k) for h,k in program if h==mark}
    require(not any(abs(x)>=first for _,k in ins for x in k), "标记另读隐项")
    expanded = {(h,k) for h,k in out if mark not in k} | {
        (h,(k-{mark}) | b) for h,k in out if mark in k for _,b in ins}
    short = program - out - ins
    require(all(abs(x) not in private|marks for h,k in short for x in k|{h}),
            "块外另用私有项或标记")
    require(expanded=={table[j] for j in ids} and len(out)+len(ins)==min(prices),
            "三个出口局部构造或逆展不合")
    print("三个出口", sorted(ids), "精确费用",min(prices))
    return rest,short


def guard_gap(table, solution, first):
    """核对纯输入合取逆代，并列出限制额外律数的不可达前件。"""
    reduced, fixed, subst = _factor_sources(table,False)
    sources,_ = _ports(reduced)
    require(subst.keys() <= sources.keys(), "逆代代表在缩表中出现反项或后件")
    short = _section(solution,fixed)
    _verify(reduced,short,first,(*_dims(reduced),len(short)))
    _verify(table,_lift(short,subst),first,(*_dims(table),len(solution)))
    blocked = []
    for j,(h,b) in reduced.items():
        m = _closure(reduced,b)
        if m is None:
            blocked.append(j)
        else:
            require(h and h in m and m.intersection(subst)==b.intersection(subst),
                    ("闭包缺后件或增加纯输入",j))
    print("另固定纯输入",len(fixed),"前件可达",len(reduced)-len(blocked),
          "不可达",len(blocked),"最少律数最多相差",len(blocked)//2)
    return reduced, short, blocked


def separate(hard, candidate, first, peel):
    """返回按精确差额得到的余表、具体构造、隐项起始号。另取截面只说明逆代费用界。"""
    _verify(hard,candidate,first,(551,539,1916,469))
    table,program = dict(hard),set(candidate)
    removed,fees = set(),[]
    for step,dimensions,fee in (
        (lambda t,u: boundary_panels(t,u,first), (541,526,1891,459), 10),
        (lambda t,u: private_panels(t,u,first), (525,510,1855,445), 14),
        (lambda t,u: peripheral_panels(t,u,first,peel), (464,447,1625,400), 45),
        (lambda t,u: singles(t,u,first), (464,395,1433,400), 0),
        (lambda t,u: _signed_square(t,u,first), (460,392,1421,396), 4),
        (lambda t,u: _outside_head(t,u,peel), (449,383,1405,385), 11),
        (lambda t,u: _return_panel(t,u,first), (441,377,1383,378), 7),
    ):
        rest,short = step(table,program)
        gone = table.keys()-rest.keys()
        require(rest.keys()<=table.keys() and removed.isdisjoint(gone)
                and len(program)-len(short)==fee, "某步重复计价或差额改变")
        require((not gone if not fee else all(table[j]==r for j,r in rest.items())),
                "删行和改前件未分开")
        removed.update(gone)
        fees.append(fee)
        _verify(rest,short,first,dimensions)
        table,program = rest,short
    require(removed==hard.keys()-table.keys() and len(removed)==110
            and sum(fees)==len(candidate)-len(program)==91, "总差额或原行数不合")
    reduced, short, blocked = guard_gap(table,program,first)
    require(_dims(reduced)==(441,354,1237) and len(short)==378 and len(blocked)==12
            and all(reduced[j][0]==0 for j in blocked), "额外截面或不可达前件变化")
    print("共移出 110 条原律，最少律数减少",sum(fees),"余表 441 条，377 个无号键。")
    return table,program,first
