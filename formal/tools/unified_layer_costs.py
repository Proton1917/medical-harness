"""按私有输入、出口和可以自由补入的条件分出精确费用。"""
from itertools import combinations, product
from global_ledger import require
from unified_layers import SliceTable, verify_points, peel, split_core, conflict
from unified_layer_reduction import _factor_sources, _ports, _routes, _outputs, _group, _section, _closure, _verify


def _pay_panel(t, program, first, columns, inputs, marked, direct):
    """前两列对角位置给列项，反对角给行项。其余列各取第一行。"""
    a,b = inputs
    off = set(inputs) | {x for x in marked if x}
    on = {t[i][0] for (i,_),x in zip(columns,marked) if not x}
    ids = {j for col in columns for j in col}
    require(len(columns)==len(marked)>=2 and len(ids)==2*len(columns)
            and len(on|off)==len(columns)+2, "行列计价位置有重叠")
    rest = {j:q for j,q in t.items() if j not in ids}
    require(all((h not in off and not(b & on) and -h not in on and h not in on and
                 not (b & off) and not (b & {-x for x in on})) for h,b in rest.values()),
            "截面改变了余表")
    # 非私有前件和非私有后件仍可供余表使用。这里只要求各对入口全同形。
    outputs, chosen = set(), {}
    for pos, ((i,j),x) in enumerate(zip(columns,marked)):
        h,g = t[i]
        k,v = t[j]
        require(h==k and g-v=={a} and v-g=={b} and
                (x in g&v if x else h in on), ("行列形状",i,j))
        outputs.add((h,g&v))
        for z,f in ((i,a),(j,b)):
            # 首两列各用两行，后续列选第一行。
            if pos>=2 and z==j:
                continue
            mark = f if ((pos==0 and z==j) or (pos==1 and z==i)) else x
            old = _closure(t,t[z][1])
            require(old is not None and h in old, ("旧前件不可达",z))
            chosen[z] = (h, {mark} if mark else set(), old-{h})
    require(len(outputs)==len(columns) and
            verify_points(SliceTable(t,first),chosen)==2+len(columns), "入口、出口下界")
    if direct:
        block = {t[i] for i in ids}
    else:
        gates = {h for h,v in program if h>=first and v=={a}}
        require(len(gates)==1,"私有标记有歧义")
        z, = gates
        block = {(z,frozenset({x})) for x in inputs}|{(h,v|{z}) for h,v in outputs}
        require(all(abs(h)!=z and z not in v and -z not in v for h,v in program-block),
                "标记另有用途")
    require(len(block)==len(columns)+2 and block<=program, "未能等费接回")
    print("私有行列", sorted(ids),"计价",len(block))
    return rest,program-block


def _free_condition(t, program):
    """两路入口共用一个可自由补入的旧条件，另一出口可在余表另有依据。"""
    x,y,u,v,m,n = 2438,2440,2445,2437,2444,-2436
    ids = {1583,1585,1588,1591}
    rest = {j:r for j,r in t.items() if j not in ids}
    charged = {(h,frozenset({z,q})) for z in (x,y) for q,h in ((u,m),(v,n))}
    require(charged=={t[j] for j in ids} and charged<=program,"双路原支或直接接回改变")
    require(all(not {x,y,m}.intersection(map(abs,b|{h})) for h,b in rest.values()),
            "入口和第一出口另用")
    for q,h in ((u,m),(v,n)):
        require(_closure(t,{q})=={q},"独给条件不合格")
        for z in (x,y):
            require(_closure(t,{z,q})=={z,q,h},"补回不是单后件")
    # 在任意余表模型上并入 u，只能补这些没有后续使用和反号的终点。
    end={h for h,b in rest.values() if u in b}
    require(end and min(end)>0 and all(-h not in end|{u} and -u not in b and
            not end.intersection(map(abs,b)) for h,b in rest.values()),
            "不能普遍补入参考条件")
    print("可自由补入",u,"可能新增",sorted(end),"双路分出",len(charged))
    return rest,program-charged


def price_private(table, upper, first):
    """输入 441 律及已验证的 378 律构造。按三组私有条件、一组私有出口与一组公共条件分离。"""
    require((len(table),len(upper))==(441,378),"起点表不符")
    t,p = table,upper
    for inputs, columns, marked, direct in (
        ((36340,38262),((26939,26938),(26941,26940),(26943,26942)),(37226,3471,38268),False),
        ((37233,37238),((26161,26162),(26163,26164)),(37237,37239),True),
        ((38247,38248),((26926,26927),(26928,26929)),(2770,38249),True),
    ):
        t,p = _pay_panel(t,p,first,columns,inputs,marked,direct)
    rest=peel(t)
    singles=t.keys()-rest.keys()
    require(singles=={25092,25044,26160,26091} and {t[j] for j in singles}<=p,
            "单现重算与构造不一致")
    # 前题单现消去所需的单撤见证，允许利用余下全部律。
    for j in singles:
        h,b=t[j]
        v=_closure({i:q for i,q in t.items() if i!=j},b)
        require(v is not None and h not in v,("单撤无证",j))
    p=p-{t[j] for j in singles}
    t,p=_pay_panel(rest,p,first,((27292,27291),(27294,27293)),(12419,38706),(0,0),True)
    t,p=_free_condition(t,p)
    keys={abs(x) for h,b in t.values() for x in b|{h} if x}
    require((len(t),len(p))==(415,353), "拆分计数变化")
    _verify(t,p,first,(415,len(keys),sum(len(b) for h,b in t.values()),353))
    print("移出原律",len(table)-len(t),"精确费用",len(upper)-len(p),
          "剩余连通分量",len(split_core(t)))
    return t,p,first


def overlapping_columns(table):
    """只在这一子域作反例。固定共同前件，两个后件可独立取值，最少律数仍不能相加。"""
    cols = (38162,12779)
    rows = (frozenset((26887,2503)), frozenset((38808,39236)),
            frozenset((35523,36708,2503,38315,721)))
    domain = set(cols).union(*rows)
    active = {j:q for j,q in table.items() if q[1]<=domain}
    require(set(active)=={26966,26969,27762,27763,28615,28616} and
            set(active.values())==set(product(cols,rows)) and
            conflict(domain) is None and all(x not in b for x,b in product(cols,rows)),
            "受限的两列不是完整配对")
    require(all(b-set().union(*(a for a in rows if a!=b)) for b in rows),
            "有一行没有独有项")
    print("两列条件独立，分别3律，共用5律", sorted(active))


def _single_rates(rows, a, b):
    """只数出现恰好一次的指定方向。"""
    ports = {x: [j for j,(_,body) in enumerate(rows) if x in body] for x in a}
    ports.update({y:[j for j,(h,_) in enumerate(rows) if h == y] for y in b})
    require(all(ports.values()), "原表敏感性丢失")
    rate = {}
    for x, used in ports.items():
        if len(used)==1:
            rate.setdefault(used[0],x)
    return rate


def _undo(roles, pairs, reduced, first):
    """给代表配新隐号，添加双入口或双出口，再按唯一读写位置逐一消去。"""
    hidden = first+max([x-first+1 for h,b in reduced for x in b|{h} if x>=first]+[0])
    names = {pair[0]: hidden+i for i,pair in enumerate(pairs)}
    def tag(x):
        return names.get(x,x)
    rules = [(tag(h),frozenset(tag(x) for x in b)) for h,b in reduced]
    for x,dup in pairs:
        for t in (x,dup):
            rules.append((tag(x),frozenset({t})) if x in roles else (t,frozenset({tag(x)})))
    for x in _single_rates(reduced,roles,names.keys()-roles).values():
        z=tag(x)
        writers=[b for h,b in rules if h==z and z not in b]
        readers=[(h,b-{z}) for h,b in rules if h!=z and z in b]
        require(len(readers if x in roles else writers)<=1, "消去改变另一独占位置")
        before=len(rules)
        rules=[(h,b) for h,b in rules if h!=z and z not in b]
        rules.extend((h,b|c) for b in writers for h,c in readers)
        require(len(rules)<before, "独占位置没有节省")
    return rules


def single_role(table,program,first):
    sources,sinks=_ports(table)
    a=[tuple(xs) for xs in _group(_routes(table,sources)).values() if len(xs)==2]
    b=[tuple(xs) for xs in _group(_outputs(table,sinks)).values() if len(xs)==2]
    pairs=a+b
    require(len({abs(x) for p in pairs for x in p})==2*len(pairs), "输入与出口重复")
    off={p[1] for p in a}
    on={p[1] for p in b}
    core={j:(h,body) for j,(h,body) in table.items() if h not in on and body.isdisjoint(off)}
    reduced=sorted(_section(program,on,off),key=lambda q:(q[0],sorted(q[1])))
    require(set(core.values())==_section(table.values(),on,off), "截面不是选定的代表")
    # 直接检查在所有其他对也仅有一名代表时，它仍能改变合法性。
    def active(x):
        for h,w in core.values():
            if x in w:
                v=_closure(core,w-{x})
                if v is not None and x not in v and h not in v:
                    return True
        return False
    def sensitive(x):
        return any(h==x and _closure(core,w) is not None for h,w in core.values())
    X={x for x,_ in a}
    Y={x for x,_ in b}
    require(all(active(x) for x in X) and all(sensitive(y) for y in Y), "截面代表不敏感")
    rate=_single_rates(reduced,X,Y)
    cost=len(reduced)-len(rate)
    require(cost+2*len(pairs)==len(program),"带权值与实有上界不合")
    # 以共同代表恢复其余原支。只检实际构造，无环要求不用于一般下界。
    restored=_undo(X,pairs,reduced,first)
    def check_program(t,u):
        dims=(len(t),len({abs(x) for h,w in t.values() for x in w|{h} if x}),
              sum(len(w) for h,w in t.values()),len(u))
        _verify(t,set(u),first,dims)
    check_program(core,reduced)
    check_program(table,restored)
    print("成对输入",a,"成对出口",b)
    print("原律、保留律、固定项、构造原价、独占位置、带权值、还原价",
          len(table),len(core),2*len(pairs),len(reduced),len(rate),cost,len(restored))
    return core,set(reduced),X,Y


def check_guard(table):
    t, fixed, subst = _factor_sources(table, False)
    source, _ = _ports(t)
    p = {x for x in subst if any(not any(source[x] < source[y]
         for y in subst if a in subst[y]) for a in subst[x])}
    require(all(b and b.union(*(subst[x] for x in b&p)) == table[i][1]
                for i,(_,b) in t.items()), "纯输入合取逆代失败")
    require(len(fixed)==23 and len(p)==22 and p<=source.keys(), "逆代代表改变")
    closed = {j:_closure(t,b) for j,(h,b) in t.items() if h}
    dead = {j:b for j,(h,b) in t.items() if not h}
    require(len(closed)==429 and len(dead)==12 and all(len(b)==2 for b in dead.values())
            and all(v is not None and (v&p)==t[j][1]&p for j,v in closed.items()),
            "可达和不可达分支改变")

    # 各行的受阻律只可能读 V 加 x 中的项。所有 V 都给足 p，另补指定后件。
    trials = ((38159,55784,None), (44964,45814,33657), (45814,45411,33660),
              (51400,51397,38991), (33954,33966,None),
              (36722,33966,26908))
    other = {t[i][0]: i for _,_,i in trials if i}
    end = {x for x,_,_ in trials}
    private = {33955,38224,38616}
    require(len(other)==4 and len(end)==6 and not (end|other.keys())&p
            and private <= source.keys() and not private&p, "端点、后件与独有入口重叠")
    marked = {}
    for x,y,i in trials:
        require({x,y} in dead.values(), ("拒绝缺失",x))
        v = _closure(t,p|{y}|({t[i][0]} if i else set()))
        require(v is not None and v.isdisjoint({x,-x}) and v.isdisjoint(private),
                ("不能在原模型上添加端点",x))
        marked[x] = v|{x}
    require(all(x not in marked[y] or y not in marked[x] for x,y in combinations(end,2)),
            "两行受阻律可能相同")
    for h,i in other.items():
        require([j for j,(k,_) in t.items() if k==h]==[i] and
                all(h not in m or h in t[j][1] or t[i][1]<=t[j][1]
                    for j,m in closed.items()), ("另补后件的费用",h))
    for x,_,i in trials[:4]:
        require([j for j,m in closed.items() if x in m and t[j][0]!=x] == ([i] if i else []),
                ("另有分支需要本项",x))
    require(all(not t[j][1]&end for j in closed), "正向分支读取端点")

    # 每组两律共用一份完整前件，相应原子 x 与 h 都能单补、撤去本行后可同时保留其余项。
    entries = [
        (23770,23771,33955,33954,33957),
        (26909,26908,38224,36722,38223),
        (27210,27211,38616,36722,38162),
    ]
    rows = {}
    for j,k,x,y,h in entries:
        rows.setdefault(y,set()).update((j,k))
        w = closed[j]
        require(t[j][0]==y and t[k][0]==h and t[j][1]==t[k][1] and
                {x,y,h}<=w and w&private=={x} and w&end=={y}
                and all(_closure(t,w-{x,z})==w-{x,z} and
                        _closure(t,w-{z})==w for z in (y,h)),
                ("补撤两问不符",j,k))
    for x,ids in rows.items():
        require({j for j,m in closed.items() if x in m}==ids, ("跨组占用端点",x))
    require(all(closed[i].isdisjoint(private) and closed[i]&end=={x}
                for x,_,i in trials[:4] if i), "另补后件与其他行交叉")
    require(all(source[x]=={j,k} for j,k,x,_,_ in entries), "独有入口出现位置改变")
    require(all(not (m & private) for j,m in closed.items()
                if j not in set().union(*rows.values())), "其他分支依赖独有入口")
    print("另固定",len(fixed),"个输入，恢复所需代表",len(p),"个",sorted(p))
    print("可达",len(closed),"拒绝",len(dead),"受阻律",sorted(end))
    print("双后件单撤",len(entries),"组")
    bound = (len(dead)-len(end))//2
    print("单代表逆代最少律数之差上限",bound)
    return bound
