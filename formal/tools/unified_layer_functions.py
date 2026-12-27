"""仅在有限的原模型族上施加支撑、共用与分离条件。"""
from collections import defaultdict,Counter
from math import prod
from itertools import product,combinations
from unified_layers import SupportTable, fee, subsets, function_groups
from global_ledger import require

EXPANDED = (71977, 71990, 71999, 72018)


def restore_groups(hard, candidate, core, solution, first):
    """同为二入二出的四个标记，在逆代前后逐一比较保留与展开的代价。"""
    from unified_layer_reduction import _verify

    def expand(rows, y):
        entries = [b for h,b in rows if h == y]
        exits = [(h,b-{y}) for h,b in rows if y in b]
        require(entries and exits and all(y not in b for b in entries)
                and all(h != -y and -y not in b for h,b in rows), ("标记使用有误", y))
        return {(h,b) for h,b in rows if h != y and y not in b} | {
            (h,b|c) for h,c in exits for b in entries}

    def check(rows, original):
        active = set()
        direct = set(rows)
        prices = []
        for y in EXPANDED:
            part = {(h,b) for h,b in rows if h == y or y in b}
            require(active.isdisjoint(part), ("重复计算同一律", y))
            active |= part
            prices.append((len(part),len(expand(part,y))))
            direct = expand(direct,y)
        feeds = {(h,b) for h,b in rows if h == 72030}
        require(feeds == {(72030,frozenset({x})) for x in (33831,34973)}, "上游标记变化")
        source = expand(active | feeds,72030)
        for y in EXPANDED:
            source = expand(source,y)
        branches = {j for j,item in original.items() if item in source}
        require(len(branches) == len(source), "四组展开未能回到原分支")
        return direct, prices, branches

    large, original, old_ids = check(candidate,hard)
    small, reduced, ids = check(solution,core)
    require(original == [(5,6),(5,6),(7,10),(5,6)] and reduced == [(4,4)]*4,
            "恢复重复入口或出口后的费用改变")
    require(len(old_ids) == 31 and ids == old_ids & core.keys(), "四组原支有漏项")
    _verify(hard, large, first, (685,737,2604,580))
    _verify(core, small, first, (551,539,1916,469))
    print("四组逆代前后保留与展开的费用", reduced, original, "原支数", len(old_ids))


def compute_masks(old,form,first):
    # 正文中的29项都是本构造的正标记，逐层展开求共同原前件。
    labels={h for h,b in form if h>=first}
    prior={j:[] for j in labels}
    for h,b in form:
        if h in labels: prior[h].append(b)
    def routes(terms,path=()):
        active=terms&labels
        require(active.isdisjoint(path),"构造中存在回路")
        def branches(y):
            for b in prior[y]:
                for t,u in routes(b,path+(y,)):
                    yield t,u|{y}
        for triple in product(*(branches(y) for y in active)):
            yield (terms-active).union(*(t for t,u in triple)),frozenset().union(*(u for t,u in triple))
    context=defaultdict(list)
    direct=defaultdict(set)
    for h,b in form:
        if h in labels:
            for source,_ in routes(b):
                out=old.close(source)
                if out is not None: direct[h].add(out)
        else:
            for source,known in routes(b):
                out=old.close(source)
                if out is None:continue
                require(h in out,"旧模型遗漏出口")
                for y in known:context[y].append(source)
    common={y:frozenset.intersection(*q) for y,q in context.items()}
    upper={y:{q for q in a if not any(k<q for k in a)} for y,a in direct.items()}
    lower={}
    for y,a in upper.items():
        s={old.close(q|common[y]) for q in a}
        require(None not in s,"空支持")
        lower[y]={q for q in s if not any(k<q for k in s)}
    return lower,upper

def anchor_bound(t,form,first):
    old=SupportTable(t,first)
    upper=SupportTable(dict(enumerate(form)),first)
    require(len(t)==551 and len(form)==469,"须使用指定的两张余表")
    for b,goals in old.targets.items():
        m=upper.close(b)
        require(m is None or goals<=m,"候选不能推出原律")
    L,U=compute_masks(old,form,first)
    ids=set(U)
    require(len(ids)==len(L)==29 and sum(L[b]!=U[b] for b in ids)==13,"隐函数或区间数变化")
    require(all(0<abs(x)<first or x in ids for h,b in form for x in b|{h} if x),"构造的隐项范围改变")
    def ceiling(v):return {y for y,ss in U.items() if any(s<=v for s in ss)}
    live,dead=defaultdict(list),[]
    for i,(h,b) in t.items():
        m=old.close(b)
        if m is None:
            d=old.close(b,i)
            require(d is not None and h not in d and b<=d,"拒绝点无见证")
            dead.append(d)
        else:
            require(h in m and h not in b,"失敏")
            live[h].append((m-{h},m))
    positive=set().union(*(s for s in L.values()))
    carriers={v for tests in live.values() for w,v in tests}
    for y,ss in L.items():
        for v in sorted(ss,key=sorted):live[y].append((v,v))
    zero={a&b for a,b in combinations(dead,2)}
    require(all(old.close(z)==z and not ceiling(z) for z in zero),"无解点交未分离")
    require(len(dead)==14 and zero=={frozenset()}|{frozenset({i}) for i in (16562,33957,33966,45814)},
            "无解点交集改变")
    negative={y:set() for y in ids}
    def witness(h,x,mask):
        candidates=[]
        for side in product(*(L[y] for y in sorted(mask))):
            m=old.close(x.union(*side))
            if m is not None and h not in m and h not in ceiling(m):
                candidates.append(m)
        if not candidates:return False
        if h in ids:negative[h].add(min(candidates,key=lambda q:(len(q),sorted(q))))
        return True
    for d in dead:
        for h,group in live.items():
            if h not in d:
                for w,v in group:
                    require(witness(h,d&w,set()),("拒绝点与产出点未分离",h))
    pairreq=[]
    fixed=len(dead)
    regular=[]
    for h,group in live.items():
        # 两点的公共隐前件只能来自两个上界都允许的类。去掉本列所问类的全部副本。
        edges=[]
        for i,j in combinations(range(len(group)),2):
            w,v=group[i]; x,u=group[j]
            joint=(ceiling(v)&ceiling(u))-{h}
            pairreq.append((h,v,u,joint))
            minimal=[]
            for K in subsets(joint):
                if not any(k<=K for k in minimal) and not witness(h,w&x,K):
                    minimal.append(K)
            if minimal:edges.append((i,j,minimal))
        # 保留所有可能占同一律的边；具有共同影响因素的选项才须联算。
        connected=set()
        for part in function_groups({i,j} for i,j,_ in edges):
            connected.update(part)
            rows=[e for e in edges if e[0] in part]
            tags={t for i,j,choices in rows for choice in choices for t in choice}
            if h in ids:tags.add(h)
            if tags:regular.append((h,part,rows,tags))
            else:fixed+=fee(h,part,rows,tags,set(),first)
        alone=set(range(len(group)))-connected
        if h in ids:regular.append((h,alone,[],{h}))
        else:fixed+=len(alone)
    cost,bare=fixed,fixed
    blocks=list(function_groups(q[-1] for q in regular))
    options=1
    for block in blocks:
        rows=[q for q in regular if block&q[-1]]
        values={K:sum(fee(*q,K,first) for q in rows) for K in subsets(block)}
        cost+=min(values.values())
        bare+=values[frozenset()]
        options*=sum(c==min(values.values()) for c in values.values())
        if len(block)>1: print('组',sorted(block),'费用',sorted((sorted(k),v) for k,v in values.items()))
    require((fixed,cost,bare,options)==(290,469,551,32),'分量计数有变')
    print('函数数、非退化、支持数',len(ids),sum(L[k]!=U[k] for k in ids),sum(map(len,L.values())))
    print('费用基数、分量、空选、下界、取等下界方案',fixed,Counter(map(len,blocks)),bare,cost,options)
    neg=set().union(*negative.values())
    print("参照模型数、支持模型数、指定答假模型数、无解点交数",len(carriers),len(positive),len(neg),len(zero),
          "并集",len(carriers|positive|neg|zero),"比较对",len(pairreq))
    require((len(carriers),len(positive),len(neg),len(carriers|positive|neg|zero),len(pairreq))==
            (389,94,64,479,1412),'有限模型或比较对有变')
    allowed={}
    for y in sorted(ids):
        # 同一后件的两点若都取真，所在类必须在这两个上界上都取真。
        q={(v,u) for h,v,u,b in pairreq if y!=h and y not in b}
        n={v for v in negative[y]|zero if not any(v<w for w in negative[y]|zero)}
        allowed[y]=q,n
        require(all(not any(s<=v for s in L[y]) for v in n),"必选与排除相撞")
    def matches(f,y):
        if any(f(m) for m in zero):return False
        if y is None: return not any(f(u) and f(v) for h,v,u,z in pairreq)
        q,n=allowed[y]
        return not any(f(v) for v in n) and all(f(v) for v in L[y]) and not any(f(u) and f(v) for u,v in q)
    for y in sorted(ids):
        require(matches(lambda v:y in ceiling(v),y),"旧函数不在界内")
    # 允许新函数在同一后件的两个试验点上不同时给真，因而不会进入两点的公共前件。
    special=lambda v:-46321 in v or -36434 in v
    require(matches(special,None) and all(not matches(special,y) for y in ids) and
            sum(special(v) for v in carriers)==4, "新函数的两两检验失效")
    require(not matches(lambda v:True,None) and all(not matches(lambda v:True,y) for y in ids),
            "未能排除恒真函数")
    # 读某一新项而无对应上下界时，跨两个触发同一后件的点必须能被检出。
    overloaded = lambda v: any(x in v for x in (2438,2439))
    require(not matches(overloaded,None) and all(not matches(overloaded,y) for y in ids),
            "误收能合用两个试验点的无类函数")
    print("只在一侧出现的新隐函数测试通过，取真的原前件闭包",4)
    return L,U


def transfer(source, start, first, plan=None):
    """plan 以标记为键，值为本次要从全部出口移到每个入口的条件子集。"""
    rules = set(start)
    removed = EXPANDED
    for y in removed:
        bs = [b for h,b in rules if h==y]
        exits = [(h,b-{y}) for h,b in rules if y in b]
        direct = {(h,b|c) for b in bs for h,c in exits}
        require(len(bs)==len(exits)==2 and len(direct)==4, ("中性拆分变化",y))
        rules = {(h,b) for h,b in rules if h!=y and y not in b} | direct
        require(len(rules)==len(start),("拆分改变条数",y))
    labels = {h for h,b in rules if h>=first}
    require(len(labels)==25 and all(len(b&labels)<=1 for h,b in rules), "标记数量或单入口范围变化")
    moves, symbols, options = {},{},{}
    initial = sum(len(b) for h,b in rules)
    increase = decrease = actual = 0
    for y in sorted(labels):
        bs = [b for h,b in rules if h==y]
        exits = [(h,b-{y}) for h,b in rules if y in b]
        if any(h>=first for h,c in exits) or any(b&labels for b in bs):
            continue
        common = frozenset.intersection(*(c for h,c in exits))
        if not common:
            continue
        require(all(not b&common for b in bs),("入口与共用条件有重叠",y))
        denotations = set()
        for extra in subsets(common):
            recover = {(h,(b|extra)|(c-extra)) for b in bs for h,c in exits}
            require(recover=={(h,b|c) for b in bs for h,c in exits}, ("逆展改变",y,extra))
            closed = {source.close(b|extra) for b in bs}
            require(None not in closed, ("入口失效",y,extra))
            minimal = frozenset(v for v in closed if not any(u<v for u in closed))
            require(len(minimal)==len(bs),("入口被吸收",y,extra))
            require(minimal not in symbols, ("取值函数相同",y,extra))
            symbols[minimal] = (y,extra)
            denotations.add(minimal)
        options[y] = len(denotations)
        moves[y] = common if plan is None else frozenset(plan.get(y,()))
        require(moves[y]<=common and options[y]==2**len(common), "非法迁移或取值重合")
        delta = len(bs)-len(exits)
        increase += max(0,delta)*len(common)
        decrease += min(0,delta)*len(common)
        actual += delta*len(moves[y])
        print(y,"入口",list(map(sorted,sorted(bs,key=sorted))),"出口数",len(exits),
              "可移",sorted(common),"可区分函数",options[y],"每移一项的前件增量",delta)
    require(len(moves)==11 and prod(options.values())==2**25,"总选择数变化")
    require(plan is None or set(plan)<=moves.keys(), "指定标记不可迁移")
    changed = {(h,b|moves[h] if h in moves else b-set().union(*(moves[x] for x in b & moves.keys())))
               for h,b in rules}
    require(len(changed)==len(rules)==469,"换位前后律数不同")
    require(initial+actual==sum(len(b) for h,b in changed),"前件实际数与增量不符")
    print("迁移前、最少、最多、当次前件数",initial,initial+decrease,initial+increase,initial+actual)
    print("原标记数、撤掉标记数、余标记数、可移组数、函数组数、律数",
          len(labels)+len(removed),len(removed),len(labels),len(moves),prod(options.values()),len(changed))
    return changed,symbols



def finite_signatures(core,upper,first):
    """返回一份25隐标记的同价构造，另给出469下界的有限检验。"""
    L,U=anchor_bound(core,upper,first)
    source=SupportTable(core,first)
    changed,symbols=transfer(source,upper,first)
    _,V=compute_masks(source,changed,first)
    moved={x for x,_ in symbols.values()}
    for family,(y,_) in symbols.items():
        # 任一新标记的最小支持族定义的函数位于对应端点之间。
        require(all(any(s<=m for s in family) for m in L[y]) and
                all(any(s<=m for s in U[y]) for m in family), "移项超出候选区间")
    require(all(V[y]==U[y] and frozenset(V[y]) not in symbols for y in V.keys()-moved)
            and all(frozenset(V[y]) in symbols for y in moved), "异组函数可能重合")
    return changed
