"""比较同价构造中可见投影、最小隐值与必要的观察条件。"""
from global_ledger import require
from unified_layers import SupportTable, subsets


def remove_markers(rows, remove):
    """只逆展二入二出的标记，入口、出口都计一条。"""
    rules = set(rows)
    for y in remove:
        ins = [b for h,b in rules if h == y]
        outs = [(h,b-{y}) for h,b in rules if y in b]
        expanded = {(h,b|c) for b in ins for h,c in outs}
        require(len(ins)==len(outs)==2 and len(expanded)==4, ("标记形状",y))
        rules = {(h,b) for h,b in rules if h!=y and y not in b} | expanded
        require(len(rules)==len(rows), ("逆展条数",y))
    return rules


def marks(rows, first):
    return {h for h,b in rows if h>=first}


def common(rows, first):
    ys = marks(rows,first)
    movable = {}
    for y in sorted(ys):
        outs = [(h,b-{y}) for h,b in rows if y in b]
        if not outs or any(h in ys for h,c in outs):
            continue
        share = frozenset.intersection(*(c for h,c in outs))
        if share:
            movable[y] = share
    require(all(len(b&ys)<=1 for h,b in rows),"出口读到多个标记")
    for y,C in movable.items():
        ins = [b for h,b in rows if h==y]
        outs = [(h,b-{y}) for h,b in rows if y in b]
        require(all(not b&movable.keys() and b.isdisjoint(C) for b in ins),"移动相互影响")
        for d in subsets(C):
            require({(h,(b|d)|(c-d)) for b in ins for h,c in outs} ==
                    {(h,b|c) for b in ins for h,c in outs},("移动改变可见律",y,d))
    return movable


def shift(rows, choice):
    out = {(h,b|choice[h] if h in choice else b-set().union(*(choice[x] for x in b&choice.keys())))
           for h,b in rows}
    require(len(out)==len(rows),"条件移动改变费用")
    return out


def compare(original,upper,final,solution,first):
    """固定删除的前件以及其在原表要求的后件，给出统一回接，不把未用反号添回观察范围。"""
    start = remove_markers(upper, (71977,71990,71999,72018))
    end = remove_markers(solution, (71990,71999,72018))
    visible = {x for h,b in final.values() for x in b|{h} if x}
    smaller = SupportTable(final,first)
    fixed = frozenset().union(*(original[j][1]-b for j,(h,b) in final.items()))
    add = fixed|{1628,16561}
    require(len(visible)==387 and len(fixed)==50 and add.isdisjoint(visible)
            and all(-x not in visible|add for x in add),"回接支集或肯否有误")
    for j,(h,b) in final.items():
        require(original[j][0]==h and original[j][1]-add==b, ("余律无法原样限制",j))
    for j,(h,b) in original.items():
        if b<=visible|add and h not in add:
            v = smaller.close(b-add)
            require(v is None or h in v, ("原约束在截面上新增",j))
    require(49493 not in visible and -49493 in visible and
            smaller.close({49493})=={49493} and original[35796]==(48727,{49493}),
            "未用反号的边界例改变")
    get = lambda rules,y:{b for h,b in rules if h==y}
    for y in marks(end,first):
        require({b-add for b in get(start,y)}==get(end,y),("保留标记的入口改变",y))
    a,b = common(start,first),common(end,first)
    gone = a.keys()-marks(end,first)
    fixed_groups = {y for y in a if y not in gone and not a[y]-add}
    kept = {y:c-add for y,c in a.items() if y not in gone and c-add}
    require(kept==b and all(a[y]==kept[y] for y in kept),"条件开关未能原样保留")
    counts = tuple(sum(len(a[y]) for y in part) for part in (gone,fixed_groups,kept))
    require(counts==(7,4,14),"开关分解改变")
    print("回接固定的50个前件",sorted(fixed),"另取",sorted(add-fixed))
    print("删组、固定、保留的条件数",counts,"删组",sorted(gone),"固定组",sorted(fixed_groups))
    return end


def points(old):
    """每个条件单独留空。四个模型同时给出所有有名字的可移标记的区分试验。"""
    miss = {71972:(2503,-33774),71973:(49494,55777,55778),71989:(37001,38031),
            72016:(2503,33826,33828,33829),72018:(34927,),72019:(2503,35523,36612)}
    use = {71972:36340,71973:55780,71989:34973,72016:33830,72018:34973,72019:33830}
    models = []
    for j in range(4):
        seed = set().union(*(set(c)-{c[j]}|{use[y]} for y,c in miss.items() if j<len(c)))
        v = old.close(seed)
        require(v is not None and old.close(v)==v,"四例之一不相容")
        print("有名试验",j+1,"给定",sorted(seed),"补入",sorted(v-seed))
        models.append(v)
    return models


def anonymous(old):
    """同一匿名标记逐次输出一位。用六次试验得到各个候选函数的不同六位回答。"""
    # 第一数按低位在前选择给证的试验号。其余数为在该试验给入的项。
    inputs = [(51,36340),(31,55780),(55,35505),(2,36412),(7,37283),(5,38808,39236),
              (8,39936),(6,5533,35651),(11,49491),(9,49219),(10,36131),(47,33827),
              (2,33830),(57,38033),(23,38720),(4,40304),(12,2503,38600),(13,36487),
              (1,34973),(14,40073,40074)]
    blocks = [{2503,49494,37001,34927},{-33774,55777,38031,33826,35523},{55778,33828,36612},{33829}]
    pool = set().union(*blocks)
    models = []
    for j in range(6):
        seed = {x for mask,*xs in inputs if mask & (1<<j) for x in xs}
        seed |= pool-(blocks[j] if j<len(blocks) else set())
        v = old.close(seed)
        require(v is not None and old.close(v)==v,"六例之一不相容")
        print("匿名试验",j+1,"给定",sorted(seed),"补入",sorted(v-seed))
        models.append(v)
    return models


def panel(old,rows,first,detail):
    """从最小隐闭包的全部极小支持取得单项差异。每次只撤一个可见项。"""
    Ys = marks(rows,first)
    reaches = SupportTable(dict(enumerate(rows)),first)
    inputs = {x for h,b in rows if h in Ys for x in b if x not in Ys}
    memo = {}
    def supports(y):
        if y not in Ys:
            return [{y}]
        if y not in memo:
            result = []
            for h,b in rows:
                if h!=y:
                    continue
                used = b&Ys
                for p in supports(next(iter(used))) if used else [set()]:
                    result.append((b-Ys)|p)
            memo[y] = result
        return memo[y]
    needed = {}
    for y in sorted(Ys):
        for b in sorted(supports(y),key=sorted):
            v = old.close(b)
            require(v is not None and y in reaches.close(v), ("缺激活见证",y,b))
            for x in v&inputs:
                w = v-{x}
                if old.close(w)==w and y not in reaches.close(w):
                    needed.setdefault(x,(y,sorted(v)))
    require(inputs==needed.keys(),("未证明必要",sorted(inputs-needed.keys())))
    print("可见输入单项、正反合读",len(inputs),len(set(map(abs,inputs))),sorted(inputs))
    if detail:
        for x,(y,v) in sorted(needed.items()):
            print("只撤",x,"改变",y,"起始模型",v)
    return inputs


def identify(old,rows,first,four,six,detail):
    Ys = marks(rows,first)
    C = common(rows,first)
    initial = SupportTable(dict(enumerate(rows)),first)
    # 所有试验都取原模型，逐次只读其最小扩充。
    def least(view,v):
        u = view.close(v)
        require(u is not None and u-Ys==v,"最小扩充破坏可见赋值")
        return u&Ys
    for y in sorted(Ys):
        upper = initial.close({y})
        require(upper is not None,"标记根本不可取")
        v = upper-Ys
        require(old.close(v)==v and y not in least(initial,v),"无任选标记的见证")
        if detail:
            print("同一可见行可取或不取",y,sorted(v))
    print("可任选的标记逐项见证",len(Ys),"可移组",[(y,sorted(c))for y,c in sorted(C.items())])
    require(least(initial,frozenset())==set() and initial.close({72016})=={72016},
            "空可见行的非唯一例改变")
    profiles = {}
    for y in sorted(Ys):
        c = C.get(y,frozenset())
        coded = set()
        for d in subsets(c):
            changed = SupportTable(dict(enumerate(shift(rows,{y:d}))),first)
            def bits(cases):
                out = 0
                for j,v in enumerate(cases):
                    actual = least(changed,v)
                    predicted = least(initial,v)
                    if not d<=v:
                        predicted -= {y}
                    require(actual==predicted, ("单项公式与实表不同",y,d,j))
                    out |= int(y in actual)<<j
                return out
            coded.add(bits(four))
            tag = bits(six)
            require(tag not in profiles, ("匿名回答重合",tag,y,d))
            profiles[tag] = (y,sorted(d))
        require(len(coded)==2**len(c),"四试验未能分开全部选法")
        for x in c:
            require(any(y in least(initial,v) and c-v=={x} for v in four),("缺单项区分",y,x))
    # 逐撤四份试验。每次取该标记全移与只漏一个条件的两方案，再在表上实测。
    y = 72016
    whole = SupportTable(dict(enumerate(shift(rows,{y:C[y]}))),first)
    for i,v in enumerate(four):
        x, = C[y]-v
        partial = SupportTable(dict(enumerate(shift(rows,{y:C[y]-{x}}))),first)
        require([j for j,w in enumerate(four) if least(whole,w)!=least(partial,w)]==[i],
                ("撤项未使两方案同答",i,x))
    n = sum(map(len,C.values()))
    require(max(map(len,C.values()))==len(four) and 32<len(profiles)<=64,"区分下界未取到")
    print("标记数、参数个数、联合函数向量数、单个候选函数数",len(Ys),n,2**n,len(profiles))
    for j in range(len(six)):
        keep = ((1<<len(six))-1) ^ (1<<j)
        require(len({p&keep for p in profiles})<len(profiles), "撤去一问仍能分开")
    if detail:
        print("匿名六位回答按低位在前",sorted(profiles.items()))
    atoms = panel(old,rows,first,detail)
    all_inputs = panel(old,shift(rows,C),first,detail)
    require(atoms|set().union(*C.values())==all_inputs,"统一观察范围改变")
    return n,len(profiles),len(atoms),len(all_inputs)


def run(t551,u469,t441,u378,first,detail=False):
    smaller = SupportTable(t441,first)
    plain = compare(t551,u469,t441,u378,first)
    four,six = points(smaller),anonymous(smaller)
    a = identify(smaller,plain,first,four,six,detail)
    b = identify(smaller,u378,first,four,six,detail)
    require(a==(14,52,72,81) and b==(15,56,77,87),"末表识别范围改变")
