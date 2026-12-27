"""按同一份见证计算多层律数下界。检查每一处新增和被替换的旧位置。"""
from collections import Counter
from itertools import combinations, product
from dataclasses import dataclass
from pathlib import Path
from unified_scope_cases import check_scope_cases
from unified_layer_reduction import _path_cost
from unified_irredundance import conflict
from global_ledger import require


@dataclass(frozen=True)
class Scope:
    # 已核实的原模型。被选律的前件在这份模型的最小扩充中成立。
    model: frozenset
    # 前件可读的显项上界，显后件的可选集合。0 在此仅表示给隐项。
    allowed: frozenset
    gives: frozenset
    # 前件必须从下面每个集合至少读到一项。
    reads: tuple = ()
    # 任一启动该律的扩充在另给背景后，必同时产生这组结论。
    forces: tuple = ()
    # 在指定模型最小扩充中，不允许有后件。
    absent: tuple = ()


def step(model, targets, *, visible=None, reads=(), forces=(), absent=()):
    model = frozenset(model)
    targets = frozenset(targets)
    visible = model if visible is None else frozenset(visible)
    require(visible <= model and targets and targets-{0} <= model,
            ("推导的可见范围有误",model,targets,visible))
    reads = tuple(frozenset(s)&visible for s in reads)
    require(all(reads),"必读集合没有可用项")
    return Scope(model,visible,targets,reads,
                 tuple((frozenset(d),frozenset(y)) for d,y in forces),
                 tuple(frozenset(s) for s in absent))


def excludes(t, a, b):
    """两个范围不能共用一律的充分条件。输入的强制关系须由各处证明提供。"""
    if not a.gives & b.gives:
        return True
    common = a.allowed & b.allowed
    if any(not common & s for s in a.reads+b.reads):
        return True
    for p,q in ((a,b),(b,a)):
        if any(q.model<=d for d in p.absent):
            return True
        for d,y in p.forces:
            m = t.close(d|q.model)[0]
            if conflict(m) is None and not y <= m:
                return True
    return False


def ordinary(t, row):
    """普通试验点的新增步骤，不能与两个独占双入口、三个私有入口的二十条合并。"""
    v = row.model
    t.check(v)
    k = {37284,37285,37780}
    local = {37283,37286,36563,37281,37287,37288,37289,37290,37291}
    w = t.close(k|v)[0]
    return (not {2503,33957}<=v and not {16562,33957}<=v and conflict(w) is None
            and local.isdisjoint(map(abs,w)))


def probe_possible(t, a, triple):
    """无解试验没有补回模型，须把指定输入和撤项后的隐闭包分别检查。"""
    h,s,w = triple
    if not s<=a.allowed or any(not x&w for x in a.reads):
        return False
    if h:
        if h not in a.gives and (not s or 0 not in a.gives):
            return False
        candidate = step(w|{h}, {h,0} if s else {h}, visible=w, reads=[s] if s else [])
        return not excludes(t,a,candidate)
    if a.gives<=w:
        return False
    # 不可达点读的其他显项和全部隐项均已在撤项后的扩充中。
    # 仅在强制来自某个单独前件时，才能再逐项排除。这里保留所有其他情形。
    return True


def column_prices(t, selected, pairs, U, P, close):
    """双列各项的可能触发模型。双列 27120 已由另两条取代。"""
    markers = {next(iter(s)):j for j,(_,s,_) in selected.items() if s}
    exits = {h for h,s,_ in selected.values() if not s}
    def column(r,h,i):
        ids=[j for j,w in P.items() if t.head[j]==h and all(
            p==r or (a!=h and (a or h in v)) for p,(a,s,v) in selected.items() if s&w)]
        require(i in ids and h in exits,"双列选择改变")
        used = {markers[x] for x in P[i]&markers.keys()}-{r}
        seed = set.intersection(*(set(P[j]) for j in ids))
        for j in used:
            seed.update(P[j]|{t.head[j]})
        return ids,seed
    for r,h,k,i,j,s in pairs:
        if r==27120:
            continue
        right,seed=column(r,k,j)
        options=[]
        def visible(ids,z):
            return [step(P[p]|{z},{z},visible=P[p]) for p in ids]
        def hidden(p,d):
            return step(P[p]|{t.head[p]},{0},visible=P[p],reads=[P[p]-d])
        if h in exits:
            left,D=column(r,h,i)
            D=close(D|U)
            seed.update(P[s])
            require(s in left and h not in D,"左列反例改变")
            options.extend(visible(left,h))
            options.append(hidden(i,D))
            options.append(step(P[i]|{h},{0},visible=P[i],forces=[(D,{h})],absent=[D]))
        else:
            options.extend(visible([i],h))
        E=close(seed|(P[j]&U))
        require(k not in E,"右列反例改变")
        options.extend(visible(right,k))
        options.append(hidden(j,E))
        yield r, tuple(options)


def prices(t,selected,pairs,U,P,close):
    """建立前段范围。单项、私有入口及两个面板另查，不将面板计数改写成无条件行数。"""
    head = t.head
    model = lambda j:P[j]|{head[j]}
    groups={("双列",r):opts for r,opts in column_prices(t,selected,pairs,U,P,close)}
    groups["共同入口",39531]=tuple(step(model(i),{0,head[i]},visible=P[i],
                                  reads=[{51399}] if i==43491 else [])
                                  for i in (39531,39532,43491))
    for batch in (
        ((25186,25188,23872),),((27114,27116,38497),),((27331,27332,38066),),
        ((38586,38590,38285),),((28615,28616,26887),),((27213,27214,6933),),
        ((31435,31437,38623),(31436,31438,38624)),
        ((27120,27121,38504),),((28605,33511,40306),)
    ):
        options = []
        for i,j,x in batch:
            m=model(i)
            y={head[i],head[j]}
            d=m-y-{x}
            require(model(j)<=m and close(d|{x})==m and len(y)==2,("双结论原模型",i))
            options.append(step(m,{0}|y,forces=[(d,y)]))
        groups["双结论",batch[0][0]]=tuple(options)
    # 三路的反证中，额外隐步只有读或给强项才需另计。显步仍计所有可新增项。
    groups["三路",25168]=tuple(branch for j,v in
        ((38432,{3289}),(25168,{2503,3289}),(25170,{2503,26891,33716}))
        for branch in (step(model(j),model(j)-v),
                       step(model(j),{0},forces=[({2503,26891},{34667,35713})])))
    require(len(groups)==20,"双列、共同入口、双结论、三路的不同费用数")
    return groups


def possible(t, selected, groups, scope):
    require(ordinary(t,scope),"触发模型触及独占分量")
    return ({j for j,s in selected.items() if probe_possible(t,scope,s)} |
            {label for label,branches in groups.items() if any(not excludes(t,scope,q) for q in branches)})


def apart(t, left, right):
    """比较两组可供选用的收费范围。"""
    return all(excludes(t,p,q) for p in left for q in right)


def panel_b(t, selected, pairs, U, P, close):
    fixed = {36475,36476,36492,36488,36062,38808,38857,58183,17898,56727,56802}
    keys = (6434,-2971,6917,36489,36524,-24082,39200,35505,56795,56800)
    targets = {36518,36519,36526,35745,36523,39199,58215,58217,56796,56797}
    guards = (36486,36490)
    g,h = 39200,35505
    earlier = close({33827,33830,33831,33832,34973,35028,38033,38720,38721,
                     2503,33826,33828,33829,33837,34927,35220,35523,36612,-36156,35600})
    three = close({721,2503,3515,7507,23173,33836,34927,34973,35506,36034,
                   36132,36133,36136,36365,36131,35215,36008})
    require(not set(guards)&(earlier|three) and not targets&earlier, "两条件与旧顶或列重合")
    E,J,L = _rows(close)
    paid = []
    rows = [{x:close(fixed | {v,x}) for x in keys} for v in guards]
    union = set().union(*(m for block in rows for m in block.values()))
    require(union <= U|{36490} and close(U|{36490}) == U|{36490}, "扩充的顶不闭合")
    # 对两个外来点，统一在删项侧加入两种第七行模型。仍保持指定项缺失且后件未给。
    for j,x,q in ((25404,721,36231),(27040,35505,33966)):
        y,s,w = selected[j]
        require((y,s,w)==(q,{x},P[j]) and y not in targets and
                all({a for a,m in block.items() if x in m}=={h} for block in rows),
                ("外来点或支持改变",j))
        t.check(w|{y})
        d = close((w-s)|rows[0][g]|rows[1][g]|(E|L if j==25404 else set()))
        require(w-d==s and y not in d and all(block[g] <= d for block in rows),
                ("扩大删项模型失效",j))
        print("乙，指定项、补回后件、含两份 G 的删项模型",x,y,sorted(d))
    for v,block in zip(guards,rows):
        top = set().union(*block.values())
        require(close(top)==top and set(guards)&top=={v}, "两条件未分开")
        shared = set().union(*(a&b for a,b in combinations(block.values(),2)))
        offers = {j for j,(y,s,w) in selected.items() if (not s and y in targets) or s&top}
        outside = {j for j in offers if t.head[j] not in targets}
        require(outside=={25404,27040,27514} and len(offers-outside)==21, "乙试验点数")
        paid.append(offers-outside)
        pairs_seen = Counter()
        size = 0
        for y in targets:
            n = {x for x,m in block.items() if y in m}
            # 58215 的列反模型不放三行顶。三行反向加入该列的 G、H 时取两种条件。
            seed = earlier | E | L | (set() if y==58215 else three) | (P[27514]|{t.head[27514]})
            d = close(seed | (shared-{y}) | set().union(*(m for x,m in block.items() if x not in n)))
            require(y not in d and n and (h not in n or n=={g,h}) and
                    all((m <= d) if x not in n else (y in close(m-{y}) and bool(m-d-{y}))
                        for x,m in block.items()), ("乙列反模型",v,y))
            size += len(n)
            pairs_seen.update(combinations(sorted(n),2))
        active_pairs = {a for a,n in pairs_seen.items() if n==2}
        require(size==26 and max(pairs_seen.values())==2 and len(active_pairs)==7 and
                all(len(set(i for i,m in block.items() if {y,z}<=m))<=2
                    for y,z in combinations(targets,2)), ("共享支持不再限二行二列",v))
        print("乙，条件、格、共用二行、可能重合",v,size,len(active_pairs),len(paid[-1]))
    require(paid[0]-paid[1]=={25603} and paid[1]-paid[0]=={25604}, "两组试验位置改变")
    # 删 36486 或补 35745 都给原模型。没有额外位置时，必读 36486 的律只能是 25603。
    test_rows = set()
    for j in (25597,25598,25600,25601,25603):
        b=t.body[j]
        y=35745
        require(t.head[j]==y and 36486 in b and close(b)==b|{y} and close(b-{36486})==b-{36486},
                ("可补、可撤条件",j))
        x, = (x for x,m in rows[0].items() if b<=m)
        test_rows.add(x)
        allowed={i for i,(q,s,w) in selected.items() if 36486 in w and
                 ((not s and q==y) or (s and s<=b))}
        require(allowed <= paid[0], ("另有已付位置能直读",j,allowed))
    require(len(test_rows)==5 and 36486 not in set().union(*(x for x in rows[1].values())),
            "不能以五行分开两种条件")
    print("乙，两种条件唯一不同的计费位置 25603、25604。五行都须读第一条件。合计净增至少六条。")
    return 2


def _rows(close):
    base = {37001,38031,38418}
    return (close(base | {34973}), close(base | {35505}), close({31900}))


def combined_top(t, selected, pairs, U, P, close):
    E,J,L = _rows(close)
    whole = close(U | E | J | L | {-36156,35600,33774,35979,36490})
    require(36008 not in whole, "无须并入右列的独有输入")
    require(close(whole) == whole and not {2503,33957} <= whole and not {16562,33957} <= whole,
            "三行顶与原顶或双入口不相容")
    private = {37283,37286,36563,37281,37287,37288,37289,37290,37291}
    k = {37284,37285,37780}
    require(close(whole|k) == whole|k and not private & set(map(abs,whole|k)), "与三入口重合")
    return whole


def _check(rows, labels, extra, close):
    """每个列反模型缺本列，回溯终点只属于本行。"""
    shared = set().union(*(x & y for x,y in combinations(rows,2)))
    costs = []
    for q in sorted(labels):
        mask = sum(1<<i for i,m in enumerate(rows) if q in m)
        base = extra | (shared-{q})
        d = close(base.union(*(m for m in rows if q not in m)))
        require(mask and q not in d, ("不能排除列", q))
        for m in rows:
            if q in m:
                require(q in close(m-{q}) and m-{q}-d and not (m-{q}-d) & shared,
                        ("回溯起点变化",q,m))
        costs.append(mask)
    return costs


def panel_ac(t, selected, pairs, U, P, close):
    E,J,L = _rows(close)
    C = E|J|L
    targets = {33966,38416,38417,38419}
    whole = combined_top(t,selected,pairs,U,P,close)
    def restored(j):
        return selected[j][2] | {t.head[j]}
    # 甲反模型皆含 J、L，乙反模型皆含 E、L。丙的任何计费隐步后件都在两行以上出现。
    X = (33827,33830,33831,33832,34973,35028,38033,38720,38721)
    F = {2503,33826,33828,33829,33837,34927,35220,35523,36612,-36156,35600}
    Y = {33825,-33833,-33834,35219,35221,38032,38034,38719,38722,36175}
    A = [close(F|{x}) for x in X]
    Z = set().union(*A)
    _check(A,Y,J|L|restored(25169)|restored(25382)|restored(28065),close)
    near = {y:{x for x,m in zip(X,A) if y in m} for y in Y}
    _alpha_cost(near,X)
    overlap = {i for i,(h,s,w) in selected.items() if (not s and h in Y) or s & Z}
    require(len(overlap)==23 and overlap-set(j for j in overlap if t.head[j] in Y)==
            {25169,25382,28065,25337} and 24557 in overlap and 25354 in overlap, "甲重叠点变化")
    keys = (6434,-2971,6917,36489,36524,-24082,39200,35505,56795,56800)
    fixed = {36475,36476,36486,36492,36488,36062,38808,38857,58183,17898,56727,56802}
    heads = {36518,36519,36526,35745,36523,39199,58215,58217,56796,56797}
    B = [close(fixed|{x}) for x in keys]
    require(Z.union(*B) | C <= whole and not targets & (Y|heads), "新增路径出口重合")
    _check(B,heads,E|L|Z|restored(27514),close)
    # 27073 的补回模型进入每一列反模型。原有另三处指定点采用更大的撤项模型。
    masks = _check([E,J,L],targets,restored(27073),close)
    require(masks == [7,3,3,3], "三行支持变化")
    arcs, _, cost = _path_cost(tuple(masks))
    require(arcs == 2 and cost == 7, "两条共用升弧的价格变化")
    both = B[6] | close((fixed-{36486})|{36490,39200})
    for j, more, mark in ((25404,E|L|both,721), (26852,E|J,31900), (27040,both,35505)):
        h, x, w = selected[j]
        d = close((w-x)|more)
        require(x=={mark} and w-d==x and h not in d and h in restored(j), ("撤项模型",j))
        if j != 27040:
            require(h not in targets and sum(m<=d for m in (E,J,L))>=2,
                    ("三行升弧仍可被占用",j))
    # 24557 若在丙收费便不能在甲收费，合起来仍只扣一次。六项之外无重复。
    may = {j for j,(h,x,w) in selected.items() if x & C or (not x and h in targets)}
    require(may == {23776,24557,25404,26852,27038,27040,27041,27042,27044,27073}
            and t.head[27073] not in targets and selected[24557][1] == {34973}
            and t.head[24557] in Y,"三行候选占位变化")
    left = may - {27073,25404,26852,24557}
    # 25376 按其反模型的最小隐闭包直接给 36155 选一出口。左点仍需分开。
    q = P[25337]
    r = P[25376]
    require(selected[25376][:2] == (36155, set()) and selected[25337][:2] == (36155,{-36156})
            and t.head[25337] == 36155 and t.body[25376] <= r and t.body[25337] <= q
            and q | {36155} <= whole, "两条 36155 的前件")
    beta=set().union(*B)|{36490}
    d = close(Z-{34973} | beta | J | L | {33774})
    require(36155 not in d and q-d == {34973} and q & r <= d
            and sum(m <= d for m in A) == 8 and all(m <= d for m in B), "不能隔离 E")
    touched = {j for j,(h,s,w) in selected.items() if s & q and 34973 in w}
    require(touched == {25337,24557} and all(j in overlap for j in touched)
            and [i for i,(y,s,w) in selected.items() if y == 36155 and
                 ((s & q) or not s)] == [25337,25376]
            and all(y or not s & q for y,s,w in selected.values()),
            "左点首步费用可能占别处")
    print("三行四列",cost,"另扣普通位置",sorted(left),"净增",cost-len(left))
    # 甲新增两项可能重合，36155 另收一条或必少扣一次。
    net = 25 - (len(overlap)-3) + 1 - (23-18)
    print("甲增加 CE 列与两处所指的区分，增",net,"与丙合计", net+cost-len(left))
    return net + cost-len(left) + _extra_input(t,selected,U,P,close,X,A,Y,beta,(E,J,L),d,overlap)


def three_panel_models(close):
    fixed = {721,2503,3515,7507,23173,33836,34927,34973,35506,36034,36132,36133,36136,36365}
    return {x:close(fixed|{x}) for x in (36131,35215,36008)}


def three_rows(t, selected, pairs, U, P, close):
    rows = three_panel_models(close)
    top = set().union(*rows.values())
    targets = (36130,36135,36032,36033,38278,38602)
    yset = set(targets)
    model = lambda i:P[i]|{t.head[i]}
    require(close(top)==top and not {2503,33957}<=top and not {16562,33957}<=top and
            not {37283,37286,36563,37281,37287,37288,37289,37290,37291} &
            set(map(abs,close(top|{37284,37285,37780}))), "三行与独占入口没有分离")
    # 甲的顶和乙的两行放入三行的列反模型。其余乙列反过来包含三行的顶。
    first = close({33827,33830,33831,33832,34973,35028,38033,38720,38721,
                   2503,33826,33828,33829,33837,34927,35220,35523,36612,-36156,35600})
    fixed = {36475,36476,36486,36492,36488,36062,38808,38857,58183,17898,56727,56802}
    extra, before = set(), set()
    if {37001,38031,38418,31900} <= U:
        # 三行四列若也参加计数，其整个顶收入新列反模型。乙仍合入首、末行。
        before = close({37001,38031,38418,34973}) | close({31900})
        extra = before | close({37001,38031,38418,35505})
        require(extra <= U, "三行四列未在总顶内")
    second_top, gh = set(), set()
    for selector in (36486,36490):
        second = {x:close((fixed-{36486})|{selector,x}) for x in
                  (6434,-2971,6917,36489,36524,-24082,39200,35505,56795,56800)}
        second_top.update(*second.values())
        gh.update(second[39200]|second[35505])
        shared = set().union(*(a&b for a,b in combinations(second.values(),2)))
        for y in (36518,36519,36526,35745,36523,39199,58215,58217,56796,56797):
            if y==58215:
                require({x for x,m in second.items() if y in m}=={39200,35505}, "乙列邻行变化")
                continue
            w = close(first | before | model(27514) | (shared-{y}) | top |
                      set().union(*(m for m in second.values() if y not in m)))
            require(y not in w, ("乙列不能加入三行",y))
    require(36486 in U and first|second_top<=U and not yset&U, "旧面板边界变化")
    # 409 位置中另有四条可用触发模型放入每个列反模型。再带入共同入口和三路。
    early = (39531,39532,43491,38432,25168,25170)
    always = (24557,25169,25404,42118)
    relevant = {r for r,(h,s,_) in selected.items() if s&top or (not s and h in yset)}
    retained = {25235,25236,25318,25320,25382,26499,27194,27195,27196,27197,28066}
    require(relevant==retained|set(always), "三行可能重用位置变化")
    base = first|gh|extra|{33774,35979}|set().union(*(model(r) for r in early+always))
    common = set().union(*(a&b for a,b in combinations(rows.values(),2)))
    codes = []
    for y in targets:
        d = close(base | (common-{y}) | set().union(*(m for m in rows.values() if y not in m)))
        require(y not in d and all(y in close(m-{y}) and m-{y}-d=={x} for x,m in rows.items() if y in m),
                ("三行列反模型失败",y))
        codes.append(sum(1<<j for j,m in enumerate(rows.values()) if y in m))
    require(codes==[3,3,6,6,7,7] and _path_cost(tuple(codes))==(12,1586,12), "三行路径计价变化")
    # 已计双列中 27120 已换出，另有 27195 至多重合一条。其余组的第二种隐步
    # 若在三行上启动，必读的显项已在反模型里。第三种则要从合并模型重放左结论。
    exits = {y for y,s,_ in selected.values() if not s}
    for r,h,k,i,j,s in pairs:
        if r in {27120,27195}:
            continue
        require(not {h,k}&yset and not ((P[i]|P[j])&top)-U, ("双列前件相交",r))
        if h in exits:
            col = [w for u,w in P.items() if t.head[u]==h and
                   all(p==r or y!=h and (y or h in v) for p,(y,mark,v) in selected.items() if mark&w)]
            seeds = set.intersection(*map(set,col))
            for p,(_,mark,_) in selected.items():
                if p!=r and mark&P[i]:
                    seeds.update(model(p))
            require(h not in close(seeds|U|top), ("双列第三种隐步相交",r))
    strong = ((25186,25188,23872),(27114,27116,38497),(27331,27332,38066),
              (38586,38590,38285),(28615,28616,26887),(27213,27214,6933),
              (31435,31437,38623),(31436,31438,38624),(27120,27121,38504),(28605,33511,40306))
    for i,j,x in strong:
        y = {t.head[i],t.head[j]}
        require(not y <= close((model(i)-y-{x})|top), ("三行可能重用已计强项",i))
    # 若 28066 已在面板上收费，不能直接读 35523，原单行至少还需一条读强项的律。
    D = {2503,35651,38489}
    Y = {38278,38498}
    K = model(28066)
    require(K==model(28065)==D|Y|{35523} and 35523 not in top and close(D|{35523})==K
            and selected[28066][0:2]==(38278,set()), "28066 未形成双结论")
    for w in (D,D|{38278},D|{38498}):
        t.check(w)
    def weak(m):
        return not Y<=close(D|m)
    taken = {r for r,(h,s,_) in selected.items() if s&K or (not s and h in Y)}
    require(all(t.head[r] for r in taken) and
            {r for r in taken if not weak(model(r))}=={28065,28066}, "单行强项位置变化")
    require(weak(top) and weak(second_top) and weak(P[25337]|{36155}) and all(weak(P[q]|{33825}) for q in (25191,25192,25193)) and weak(extra) and all(weak(model(r)) for r in early),
            "单行和旧面板或三路重合")
    # 旧甲的每个列反模型本已放入 28065 的补回模型。
    require(28065 in selected and selected[28065][1]=={35523} and t.head[28065] not in U,
            "甲的外部占位变化")
    for r,h,k,i,j,s in pairs:
        if r!=27120:
            require(not Y&{h,k} and weak(model(i)) and weak(model(j)), ("单行与双列重合",r))
    for i,j,x in strong:
        y = {t.head[i],t.head[j]}
        require(weak(model(i)) or not y<=close((model(i)-y-{x})|K), ("单行与强项重合",i))
    # 若 25235、25382 都在三行内收费，另考察 25382。第一项缺失的产生步骤
    # 必须直接读 36008，且不可能是面板计入的严格升弧。
    c = 36008
    x = P[25382]
    h = t.head[25382]
    require(h==36206 and c in x and h not in yset and c not in K and
            h not in close((x-{c})|rows[36131]|rows[35215]), "25382 反模型未分开")
    possible = {r for r,(q,s,w) in selected.items()
                if c in w and (s&x or not s and q==h)}
    require(possible=={25235,25382} and c not in U and
            all(c not in model(p) for p in early+tuple(i for i,_,_ in strong)),
            "25382 直接读者变化")
    require(all(c not in model(i)|model(j) and h not in {b,d} for r,b,d,i,j,s in pairs
                if r!=27120), "双列可能读到 36008")
    print("三行六列",codes,"路径至少",12,"原位置至多",len(retained),"+ 1，另计",2)
    return 2


def replay27070(t, selected, pairs, U, P, close):
    def model(i):
        return P[i] | {t.head[i]}

    a, h, k = 35508, 34667, 35114
    both = {h,k}
    m = model(27070)
    d = m - both - {a}
    require((t.head[27070],t.head[27071]) == (h,k) and m == model(27071)
            and d == {-35099,33966,38031,721,-38446,38164,31900} and
            close(d|{a}) == m, "27070 正推范围改变")
    for v in (d, d|{h}, d|{k}):
        t.check(v)

    def weak(v):
        u = t.close(d|v)[0]
        return conflict(u) is None and not both <= u

    # 27331 新计的律自身必读该组的强项，故不能在以下两个撤项模型内触发。
    b = model(27331) - both - {38066}
    require(b=={3289,16562,35863} and model(27331)==model(27332) and
            (t.head[27331],t.head[27332])==(h,k), "前组双结论改变")
    sides = (26560,27073)
    missing = []
    for j,x in zip(sides,(-35099,38031)):
        q, s, w = selected[j]
        require(s=={x} and w==P[j] and q not in both|{0} and weak(s),
                ("旧入口与撤项不符",j))
        t.check(w-s)
        require((w-s)&m<=d, ("撤项模型与本次正推可共读额外显项",j))
        require(not both<=close(b|(w-s)), ("27331 旧位可能在撤项模型触发",j))
        missing.append(w-s)

    # 其他新增隐律的触发模型可与 d 合给。双列的显出口均非本题三项。
    old = [U]+[model(j) for j in
        (39531,39532,43491,25186,27114,38586,28615,27213,31435,31436,
         38432,25168,25170,27120,28605)]
    for r,y,z,i,j,_ in pairs:
        if r!=27120:
            require(not {h,k,38452}&{y,z}, ("双列另付显出口",r))
            old.extend((model(i),model(j)))
    require(len(old)==34 and all(weak(v) for v in old), "前组已能读强项")

    # 409 位中，检查正推能否读强项。无解点的撤项与其余前件分别核。
    suspect = set()
    for j,(q,s,w) in selected.items():
        if s&m or (not s and q in both):
            if not (weak(w|{q}) if q else weak(s) and weak(w-s)):
                suspect.add(j)
    require(suspect=={26560,27071,27073} and
            {j for j in suspect if a in selected[j][2]} == {27071}
            and a not in model(27331), "直接入口或强项未隔离")

    # 从两个撤项模型取得一项强隐后件时，若用旧律，只能用 39106。
    for i,v in zip(sides,missing):
        possible=set()
        for j,(q,s,w) in selected.items():
            if s&v:
                require(q, ("撤项模型含拒绝入口",j))
                if not weak(w|{q}):
                    possible.add(j)
        require(possible=={39106}, ("强隐项来源未隔离",i,possible))

    # 39106 若给隐项且该项在 m 的隐闭包内，可在去掉 -721 的原支重放其余推导。
    y, x, v = 38452, -721, P[39106]
    require(t.head[39106]==y and selected[39106][:2]==(y,{x}) and
            x in v and y not in v and t.body[39106]<=v, "39106 不再是缺项试验")
    require(y not in close((v-{x})|m), "重放对照已含 38452")
    candidates = {j for j,(q,s,w) in selected.items()
                  if x in w and (s&v or (not s and q==y))}
    require(candidates=={39106} and all(x not in p for p in old+[model(27331)]),
            "39106 仍有其他已付位置可直接读 -721")

    # 所有用到的触发模型都与两组独占单项及三入口费用分开。
    private = {37283,37286,36563,37281,37287,37288,37289,37290,37291}
    for w in [m, model(39106), *missing]:
        u = close(w|{37284,37285,37780})
        require(not {2503,33957}<=w and not {16562,33957}<=w and
                private.isdisjoint(map(abs,u)), "与独占费用未分离")
    print("双结论",27070,27071,"撤项模型",sides,"仅可借",39106,
          "合并仍可缺",y,"另计",1)
    return 1


def scope27070(t, selected, pairs, U, P, close):
    m = P[27070]|{34667}
    y = {34667,35114}
    force = [(m-y-{35508},y)]
    return (step(m, y|{0}, forces=force),
            *(step(P[j]-selected[j][1],{0},forces=force) for j in (26560,27073)),
            step(P[39106]|{38452}, {0,38452}, visible=P[39106], reads=[{-721}]))


def six_paths(t, selected, pairs, U, P, close):
    first = (49219,49490,49491,49492,49496)
    last = 49494
    fixed = {2445,3848,23639,37184,53211,57599,57607,57608,62136,62139}
    rows = {x:close(fixed|{x}) for x in first}
    rows[last] = close({last})
    targets = {57604:set(first),57606:set(first),62141:set(first[:2]),48727:set(rows)}
    common = set().union(*(m&n for m,n in combinations(rows.values(),2)))
    # 保留两个面板的总顶和六个双列组的中心补回模型。另两组没有第三种隐步。
    groups = {1583,27195,27950,28608,28610,31405}
    old = U | selected[20172][2] | {t.head[20172]}
    old = old.union(*three_panel_models(close).values())
    old = old.union(*(P[q]|{t.head[q]} for r,_,_,i,j,_ in pairs if r in groups for q in (i,j)))
    for y,near in targets.items():
        require({x for x,m in rows.items() if y in m}==near, ("六行邻域改变",y))
        keep = old | (common-{y})
        if y!=48727:
            keep |= P[40271] | {t.head[40271]}
        D = close(keep.union(*(m for x,m in rows.items() if x not in near)))
        require(y not in D and U<=D, ("六行反模型",y))
        for x,m in rows.items():
            if x not in near:
                continue
            w = m-{y}
            require(w-D=={x} and y in close(w) and all(x not in n for z,n in rows.items() if x!=z),
                    ("六行回溯没有唯一可见起点",x,y))
            # 末列若只有一个显出口，仅取首行第一次进入含第六行支持的升弧。
            heads = {y} if y==48727 and x!=first[0] else {0,y}
            yield step(m, heads, visible=w, absent=[D])


def six_rows(t, selected, pairs, U, P, close, prior=()):
    args = t,selected,pairs,U,P,close
    paths = tuple(six_paths(*args))
    groups = prices(*args)
    require(("双列",35792) in groups and len(paths)==18, "六行所替换的位置改变")
    # 只撤下双列 35792 的额外一条。共同入口和三路的触发范围分别核对。
    for key in (("双列",35792),("共同入口",39531),("三路",25168)):
        del groups[key]
    pool = set().union(*(p.model for p in paths))
    require(close(pool)==pool and not pool & {51399,54772,59980} and
            54772 not in close(pool | (P[39531]-{51399})), "六行与共同入口未分开")
    require(not pool & {16562,35863,26891,34667,35713} and
            not {34667,35713} <= close(pool | {2503,26891}), "六行与三路未分开")
    used = set().union(*(possible(t,selected,groups,p) for p in paths))
    require(used=={35792,35793,35794,35795,35797,35799,41669,41674,45130},
            ("六行可能重合的位置改变",used))
    require(apart(t,paths,prior), "六行与新增费用未分开")
    # 五行两列和前两行一列。两条可能共用的升弧，只有开齐时覆盖数才各降一。
    costs = []
    for n in range(3):
        k,m = 5-int(n==2),2-int(n==2)
        costs.append(n + min(2*k,2+k) + m)
    require(costs==[9,10,9],"前三列的共用弧费用")
    extra = min(costs) + 2 - len(used) - 1
    print("六行四列",costs,"另付末列",2,"可重合",len(used),"取代双列35792一条，净增",extra)
    return extra


def route_scopes(t, selected, pairs, U, P, close):
    """前五种为第一条的可用范围，后五种为第二条的可用范围。"""
    def at(i, targets, reads=(), forces=()):
        return step(P[i]|{t.head[i]}, targets, visible=P[i], reads=reads, forces=forces)
    y, z, a, u, v = 37037, 38162, 1469, 55126, 55110
    return (
        at(27228,{y}), at(28600,{y}),
        at(27228,{0},[{38626,38633}]),
        at(27228,{0},forces=[({z},{y})]),
        at(28600,{0},forces=[({z},{y})]),
        at(39796,{u}), at(39787,{u}),
        at(39796,{0},[{a}]),
        at(39796,{0},forces=[({v},{u})]),
        at(28608,{0,y},[{a}]),
    )


def dual_routes(t, selected, pairs, U, P, close, prior=()):
    args = t,selected,pairs,U,P,close
    old = prices(*args)
    require((28608,55126,37037,39796,28608,39787) in pairs, "待换的双列组变化")
    del old["双列",28608]
    y, z, a, u, v = 37037, 38162, 1469, 55126, 55110
    T,R,Q,S,X = (P[i] for i in (27228,28600,39796,39787,28608))
    require([t.head[i] for i in (27228,28600,39796,39787,28608)]==[y,y,u,u,y] and
            T=={z,38626,38633} and T&R=={z} and Q=={v,a} and Q&S=={v} and a in X,
            "两组共同出口的前件变化")
    for seed,target in ((T,y),(R,y),(Q,u),(S,u),(X,y)):
        require(target not in seed and close(seed)==seed|{target}, "缺项点不能逐个补回")
    t.check({z})
    t.check({v})
    # 首个出口只可读交集处的显项，另须有隐项承担区别。
    require(y not in close((X-{a})|S), "替换输入后仍给当下")
    require(selected[27228][1]==selected[39796][1]==set() and
            selected[27229][1]=={38633} and selected[28608][1]=={a},
            "两个出口或两个指定的原位置改变")
    scopes = route_scopes(*args)
    # 两块面板收费的律都在U的最小扩充启动。显出口、必读项、强制条件逐一分开。
    t.check(U)
    require(not U & {y,u,a,38626,38633} and y not in close(U|{z}) and u not in close(U|{v}),
            "面板触发范围重叠")
    expected = ({27228},{27228},{27229},{27229},set(),
                {39796},{39796},{28608},{28608},{28608})
    for row, choices in zip(scopes,expected):
        actual = possible(t,selected,old,row)
        require(actual==choices, ("原位置的候选范围变化",row,actual,choices))
    require(apart(t,scopes[:5],scopes[5:]) and apart(t,scopes,prior),
            "两条待计律彼此或与先计的律未分开")
    print("共同出口",y,u,"对照点",27228,28600,39796,39787,28608,
          "替换双列组28608的一条，改计两条，净增1")
    return 1


def two_input_ranges(t, selected, pairs, U, P, close, prior=()):
    x, b, h, j, k, q = 55780, -6434, 45640, 55784, 55791, 37777
    C = close({49494, 55777, 55778})
    D = close(C | {k, 37764})
    A = close(C | {x})
    B = close(C | {b})
    Q = close({b, 49685})
    require(C == {49494,55777,55778,48727,16561,33957}
            and D == C | {k,37764,h} and A == C | {x,h,j,k} and B == C | {b,h,j,k}
            and Q == {b,49685,33957,q}, "两入口模型或强项背景改变")
    require(j not in close(D | {q}) and j not in close(D | U) and j in close(D | {b})
            and j in close(D | {x}), "强项或面板不分离")
    for i,model,target,input_key in ((36253,Q,q,b),(40274,B,j,b),(40271,A,h,x),(40273,A,j,x)):
        w = model-{target}
        require(t.head[i]==target and P[i]==w and t.body[i]<=w and input_key in w
                and close(w)==model and close(w-{input_key})==w-{input_key},
                ("补一项、撤一项条件变更",i))
    require(A-{j,x}<=D and B-{j,b}<=D and j not in D and h in D,"两路余项不在背景内")
    # 若强项以外的后件和原模型错位，将无法按两种方向重放。
    require(selected[40271][:2]==(h,{x}) and selected[40272][:2]==(h,{55778}) and
            selected[40273][:2]==(j,set()) and selected[36253][:2]==(q,{b}), "入口占位变化")
    force = [(D,{j})]
    checks = (
        (step(Q,{0,q},visible=Q-{q},forces=force),{36253}),
        (step(B,{0,j},visible=B-{j},reads=[{b}],forces=force),{36253,40272}),
        (step(B,{j},visible=B-{j}),{40273}),
        (step(A,{0,h},visible=A-{h},forces=force),{40271,40272}),
        (step(A,{0,j},visible=A-{j},reads=[{x}],forces=force),{40271,40273}),
    )
    old = prices(t,selected,pairs,U,P,close)
    for scope, choice in checks:
        hit=possible(t,selected,old,scope)
        require(hit==choice, ("两路交叉复用范围",hit,choice))
    scopes=tuple(s for s,_ in checks)
    require(all(apart(t,scopes,other) for other in prior), "与额外费用的分离条件不全")
    print("目标",j,"强项背景",sorted(D),"两路输入",x,b,"已有位置", [sorted(c) for _,c in checks],"另计",1)
    return scopes


def extended_pool(t, U, close):
    """先扩大两面板顶，随后再选双列及其他试验的反模型。"""
    E,J,L = _rows(close)
    whole = close(U | {36490,-36156,35600,33774,35979} | E | J | L)
    require(len(U)==60 and len(whole)==75 and close(whole)==whole,"扩充面板顶改变")
    return whole


def three_scopes(t, selected, pairs, U, P, close):
    """三行路径的所有候选计价律，以及另两处各一条的补证范围。"""
    targets = {36130,36135,36032,36033,38278,38602}
    one = tuple(step(m,{0}|(m & targets)) for m in three_panel_models(close).values())
    more = (step(P[28066]|{38278},{0,38278,38498},
                 forces=[({2503,35651,38489},{38278,38498})]),
            step(P[25382]|{36206},{0,36206},visible=P[25382],reads=[{36008}]))
    require(all(ordinary(t,x) for x in one+more), "三行补证触及独占入口")
    return one+more


def joint_increment(t, selected, pairs, U, P, close):
    """以已经核过的 458 条为起点。各处只加净数，双列 35792 和 28608 各撤一条。"""
    require(len(U)==75 and {36490,37001,38031,38418,31900} <= U,"须先把两套条件和三行纳入总顶")
    args = t,selected,pairs,U,P,close
    check_scope_cases(*args, Path(__file__).resolve().parents[1] / "MedicalHarness/Unified/LayerCosts/ScopeCases.lean")
    costs = [panel_b(*args), panel_ac(*args), three_rows(*args), replay27070(*args),
             six_rows(*args), dual_routes(*args)]
    branches = [three_scopes(*args), scope27070(*args), tuple(six_paths(*args)),
                route_scopes(*args), two_input_ranges(*args)]
    require(tuple(map(len,branches))==(5,4,18,10,5), "补证或路径的范围数变化")
    tests=0
    for (i,left),(j,right) in combinations(enumerate(branches),2):
        require(apart(t,left,right), ("不同组可能计入同一律",i,j))
        tests += len(left)*len(right)
    costs.append(1)
    require(costs==[2,3,2,1,1,1,1], "各组净增数改变")
    print("五组交叉范围逐对排重",tests,"净增",costs,"合计",sum(costs))
    return sum(costs)


def _alpha_cost(neighbors, X):
    """枚举可横跨不同邻域的共用二元升弧。只给出取等情况下必须满足的数目。"""
    groups = Counter(frozenset(xs) for xs in neighbors.values())
    a,b,c,d,e,f,g,h,i = X
    large, middle = frozenset({a,b,c,d}), frozenset({b,c,e,f})
    require(groups=={large:3,middle:2,frozenset({c,e,g}):2,frozenset({b,c,h,i}):2,
                     frozenset({c,e}):1}, "甲所需的五种行集改变")
    shared = {p&q for p,q in combinations(groups,2) if len(p&q)>1}
    require(shared=={frozenset({b,c}),frozenset({c,e})}, "甲的共用二元支持改变")
    arcs = [(v,k) for k in shared for v in k]
    prices = {}
    equal = 0
    for bits in product((False,True), repeat=4):
        chosen = {edge for yes,edge in zip(bits,arcs) if yes}
        both = {k for k in shared if all((v,k) in chosen for v in k)}
        cost = len(chosen)
        minimum = {}
        for n,m in groups.items():
            options = [{x} for x in sorted(n)]+[q for q in both if q<=n]
            k = next(k for k in range(1,len(n)+1)
                     if any(set().union(*part)==n for part in combinations(options,k)))
            minimum[n] = k,min(m*k,m+k)
            cost += minimum[n][1]
        status = (frozenset({b,c}) in both, frozenset({c,e}) in both)
        prices[status] = min(prices.get(status,cost), cost)
        if cost!=25:
            continue
        equal += 1
        k,n = minimum[large]
        require(k in (3,4) and n==k+3 and minimum[middle]==(3,5),
                "甲取等时两组费用不合")
        # p 为专属隐律数。若某列只有一个出口，四行都要先经专属步，p 至少 k。
        for p in range(n+1):
            for exits in product(range(1,n+1),repeat=3):
                if p+sum(exits)!=n or p+min(exits)<k or (min(exits)==1 and p<k):
                    continue
                require(p==k and exits==(1,1,1), "甲前三列未被迫各用一个出口")
        # 若已有两步的终点恰为 BCE，则只属于 BCEF。唯一出口还需两步到完整 BCEF。
        for p in range(2,6):
            for i,j in product(range(1,5),repeat=2):
                if min(i,j)==1 and p<4:
                    continue
                require(p+i+j>5,"甲两列可兼付两条 BCE 专属律")
    require([prices[x] for x in ((False,False),(True,False),(False,True),(True,True))]
            ==[26,25,25,25] and equal==3, "甲取等所需的共用弧改变")
    print("甲十列，共用弧十六种取法，最低费用",min(prices.values()),"取等情形",equal)


def _extra_input(t, selected, U, P, close, X, A, Y, B, C, d_left, overlap):
    """额外条件只出现在三个原前件中。分开检验直接给列和先给隐项。"""
    a,b,c,d,e,f,g,h,i = X
    z,y = 35979,33825
    reserved = {25169,25382,28065}
    r = dict(zip(X,A))
    joined = set().union(*A)
    E,J,L = C
    external = set().union(*(P[j]|{t.head[j]} for j in reserved))
    common = {2503,33829}
    origins = {b,c,e}
    require({j for j in t.all if z in t.body[j] or abs(t.head[j])==z or -z in t.body[j]}
            =={25191,25192,25193}, "35979 另有用途")
    require(selected[25193][:2]==(y,{z}) and {j for j,(_,_,w) in selected.items() if z in w}
            =={25193}, "35979 的试验位置改变")
    for j,x in ((25191,e),(25192,b),(25193,c)):
        k = common|{x}
        w = k|{z}
        require(t.head[j]==y and t.body[j]==w==P[j] and close(w)==w|{y}
                and close(k)==k and k<=r[x] and w|{y}<=U, ("新条件的三份前件",j))
    # 实际触发的计价律分属三个面板。取等时，甲的可用旧位置除 24557 与 25337
    # 外都必须确实在甲路径中使用。丙、36155 的补证和乙的直读另用各自的模型排除。
    require(all(z not in m for m in (joined,B,E,J,L,P[25337]|{36155})),
            "面板内已有额外条件")
    h_slots = {j for j,(q,s,w) in selected.items()
               if q==y and (not s or s<=P[25191])}
    require(h_slots=={23697,25193} and 23697 in overlap
            and all(q or not s & (joined|{z}) for q,s,w in selected.values()),
            "第 E 路另有可用显出口")
    # 每个列反模型同时满足甲对丙和旧触发点的要求。除 33825 外都能加上 35979。
    counter = {}
    for target in Y:
        near = {x for x,m in r.items() if target in m}
        extra = B|E|{33774} if target==y else {z}
        v = close((joined-near-{target})|external|J|L|extra)
        require(target not in v and all(
            (m-{target}-v=={x} and target in close(m-{target})) if x in near else m<=v
            for x,m in r.items()), ("甲列反模型未隔开",target))
        counter[target]=v
    # r 先给隐项时，甲首列所需的一个隐前件只在 ABCD 上有支持。
    # 其产生律若已被计费就只能在甲。甲三列共用的专属律在负列反模型中都须缺后件。
    main,other=counter[y],counter[-33833]
    require(P[25191]|{y}<=other and P[25337]|{36155}<=main
            and all(m<=main for m in (B,E,J,L,external))
            and {x for x,m in r.items() if m<=main}=={e,f,g,h,i},
            "隐项分支的触发范围未排除")
    # r 直接给 33825 时，从三路公共前件中取一个在 D* 外的隐项。该项至少在
    # B、C、E 的最小隐扩充里；丙任何计费隐后件都在 J、L 至少一行中。
    star = close((joined-{a,b,c,d,e,y})|{z}|external|J|L|B)
    require(y not in star and common|{z}<=star and all(r[x]<=star for x in (f,g,h,i))
            and all(m<=star for m in (B,J,L,external)) and r[b]<=d_left and r[c]<=d_left,
            "直接给列的分离模型失效")
    require({q for q in Y if all(q in r[x] for x in origins)}=={35219,35221},
            "BCE 的专属列组改变")
    print("35979 的两种读法，反模型大小",len(main),len(other),len(star),"另计 1")
    return 1
