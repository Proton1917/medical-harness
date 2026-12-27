"""551 律表上的反模型分配。只核给定证书，不假设已选试验或实现为最优。"""
from itertools import combinations, product
from unified_layer_reduction import _path_cost
from unified_layer_joint import extended_pool, joint_increment
from pathlib import Path
from global_ledger import require
from unified_irredundance import conflict

POINTS = Path(__file__).resolve().parents[1] / "derivations/certificates/layers.tsv"


def allocation(t, verify_points, row_bound):
    """给定余表重新计算全部反模型，证书只选用律号、方向与无解点取值。"""
    marked, pairs = {}, []
    for line in POINTS.read_text(encoding="utf8").splitlines():
        kind, *data = line.split('\t')
        require((kind == "P" and len(data) == 6) or (kind == "M" and len(data) == 3), line)
        if kind == "P":
            pairs.append(tuple(map(int, data)))
            continue
        j, x = map(int, data[:2])
        h = t.head[j]
        require((data[2] == "-") == bool(h), ("反模型字段", j))
        w = t.close(t.body[j])[0] - {h} if h else set(map(int, data[2].split(',')))
        require(j not in marked and (x or h), ("重复或空试验", j))
        marked[j] = h, ({x} if x else set()), w
    return lower(t, marked, pairs, verify_points, row_bound)


def second_panel(t, selected, previous, close):
    """十行面板。按启动集及后件支持合并相同升弧，单列的终端费用分别保留。"""
    fixed={36475,36476,36486,36492,36488,36062,38808,38857,58183,17898,56727,56802}
    keys=(6434,-2971,6917,36489,36524,-24082,39200,35505,56795,56800)
    targets={36518,36519,36526,35745,36523,39199,58215,58217,56796,56797}
    models={x:close(fixed|{x}) for x in keys}
    pool=set().union(*models.values())
    possible={j for j,(h,s,_) in selected.items() if (not s and h in targets) or s & pool}
    outside={j for j in possible if t.head[j] not in targets}
    require(outside=={25404,27040,27514} and len(possible-outside)==21, "十行面板占用范围")
    # 一条外来隐律的补回模型可同时放进每个列反模型。
    body = selected[27514][2] | {t.head[27514]}
    shared = set().union(*(a&b for a,b in combinations(models.values(),2)))
    neighborhoods = []
    for y in sorted(targets):
        n = {x for x,m in models.items() if y in m}
        require(n and all(y in close(models[x]-{y}) for x in n), ("缺列仍能满足",y))
        d = close(previous | body | (shared-{y}) |
                  set().union(*(m for x,m in models.items() if x not in n)))
        require(y not in d, ("十行反模型已含目标", y))
        neighborhoods.append(n)
    # 两个外来指定项都只在一行出现。若其律在路径中收费，只能给隐项，
    # 且启动集和后件支持只有一种严格扩大的可能。两点至多重复计一条。
    require(all(35505 not in n or n=={35505,39200} for n in neighborhoods), "单行升弧有其他去向")
    for j in (25404,27040):
        h,s,_ = selected[j]
        require(h and h not in targets and len(s)==1 and
                {x for x,m in models.items() if s<=m}=={35505}, "两点升弧不唯一")
    codes=tuple(sum(1<<i for i,x in enumerate(keys) if x in n) for n in neighborhoods)
    arcs, examined, cost=_path_cost(codes)
    require(arcs==14 and cost==26,"十行路径费用变化")
    print("十行十列",cost,"共用升弧",arcs,"已查",examined,"至多重合",len(possible-outside)+1)
    return pool, targets, cost, len(possible-outside)+1


def cross_read(t, selected, pairs, U, P, close):
    """在十组双列之后调用。U 是两面板的顶之并，P 是普通可补点挖去后件的取值。"""
    i, s, j = 39531, 39532, 43491
    h, a, k = 54772, 51399, 59980
    Q, R, Z = (P[r] for r in (i, s, j))
    require([t.head[r] for r in (i,s,j)] == [h,h,k], "交叉入口的后件变化")
    for r in (i,s,j):
        require(t.body[r] <= P[r] and t.head[r] not in P[r], ("未强制原后件", r))
        t.check(P[r] | {t.head[r]})
    require(a in Q & Z and a not in R and selected[j][1] == {a}, "共同入口变化")
    D = Q - {a}
    t.check(D)
    require(k not in close(R | (Z - {a})), "另一支不能分开右结论")
    # 在 Q、R 上给 h 的已付显律至多有同一条。Q、Z 上的隐律或显出口，
    # 若直接读 a，只有指定给 j 的位置可用。列出能按指定项进入的全部位置。
    occupied = lambda w: {r for r,(_,mark,_) in selected.items() if mark & w}
    require([occupied(w) for w in (Q, R, Z)] ==
            [{27335,43491}, {27335,39620}, {36253,43491,43493}], "指定项有增减")
    require([r for r,(y,mark,_) in selected.items() if y == h and not mark] == [i]
            and all(selected[r][0] not in (0,h) for r in occupied(Q|R)), "左显出口不唯一")
    require(all(a not in selected[r][2] for r in occupied(Q|Z)-{j}) and
            all(mark or y != k for y,mark,_ in selected.values()), "已有入口可能再读共同项")
    # 除 j 之外，Q 上可能触发的已付隐律，其触发模型逐一能与 D 并给而缺 h。
    witnesses = [U]
    for r in occupied(Q)-{j}:
        y, _, w = selected[r]
        require(y, "隐律缺少补回模型")
        witnesses.append(w | {y})
    for _, l, r, left, right, _ in pairs:
        require(not {h,k} & {l,r}, "双列显出口重合")
        witnesses.extend(P[p] | {t.head[p]} for p in (left,right))
    require(h not in U and k not in U and
            all(a not in m and h not in close(m | D) for m in witnesses), "旧占位无法分离")
    print("补回", i, s, j, "共读", a, "旧触发范围", len(witnesses), "另计", 1)
    return 1


def private_count():
    """三入口分别只计到八条时，剩下的整数条件及其必须取等的位置。"""
    cases=[]
    for i,j,k in product(range(1,9),repeat=3):
        if i>j:
            continue
        for a,b,f,g in product(range(2),range(3),range(2),range(2)):
            if (i==1 and a+b+f) or (k==1 and b+g) or i<a+b+f or k<b+g:
                continue
            n=i+j+k+5-a-b-f-g
            if n<=8:
                require(i==j and n==8 and b<=1 and
                        ((i==1 and a+b+f==0) or (i==2 and a+b+f==2)) and
                        (k,g) in {(1,0),(2,1)}, "三入口取等条件变化")
                cases.append((i,j,k,a,b,f,g))
    require(len(cases)==6,"三入口整数界")
    print("三入口八条以内的整数条件",cases)


def strong_pairs(t, selected, pairs, U, P, close):
    # 同一批内的行要求彼此不含对方输入。前批新计的律按对应正推模型逐一隔离。
    batches = (
        ((25186,25188,23872), (27114,27116,38497)),
        ((27331,27332,38066),),
        ((38586,38590,38285),),
        ((28615,28616,26887),),
        ((27213,27214,6933),),
        ((31435,31437,38623), (31436,31438,38624)),
    )
    old_groups = [(U,)]
    for _, _, _, left, right, _ in pairs:
        old_groups.append(tuple(P[p] | {t.head[p]} for p in (left,right)))
    old_groups.append(tuple(P[p] | {t.head[p]} for p in (39531,39532,43491)))
    # 27120 左列只需中心和一处对照。两点之交为空，不改变交集及左反模型。
    require((27120,38162,38498,27121,27120,33511) in pairs and
            not P[27121] & P[33511], "双列 27120 的对照或交集变化")
    reserved = U | {54772,59980} | {y for g in pairs for y in g[1:3]} - {38162,40696}
    require((31405,43505,40696,31405,31406,31634) in pairs, "双列 31405 变化")
    def anchors(index,group,Y):
        if 0 < index <= len(pairs):
            r = pairs[index-1][0]
            if r==27120 and 38162 in Y:
                return group + (P[33511]|{38162},)
            if r==31405 and 40696 in Y:
                return group + tuple(w|{40696} for p,w in P.items() if t.head[p]==40696)
        return group
    total = 0
    for batch in batches:
        done, shared = [], []
        for i,j,a in batch:
            h,k = t.head[i],t.head[j]
            Y = {h,k}
            M = P[i] | {h}
            D = M - Y - {a}
            require(M == P[j] | {k} and len(M-D)==3 and Y.isdisjoint(reserved),
                    ("双结论或先计出口变化",i))
            for w in (D,D|{h},D|{k}):
                t.check(w)
            require(close(D | {a})==M, ("双结论正推变化",i))
            def separated(m):
                v = t.close(D | m)[0]
                return conflict(v) is None and not Y <= v
            # 拒绝点的指定项本身也须非强。它的其余前件在撤项模型中可得。
            bad, direct = [], []
            for r,(q,s,w) in selected.items():
                if not (s & M or (not s and q in Y)):
                    continue
                if not (separated(w|{q}) if q else separated(w-s) and separated(s)):
                    bad.append(r)
                    if a in w:
                        direct.append(r)
            for index,old_group in enumerate(old_groups):
                group = anchors(index,old_group,Y)
                if any(not separated(m) for m in group):
                    # 前批已选的不同新增律各自只在本批相应模型内使用。
                    require(index <= len(pairs)+1, ("前批费用不能分离", i, index))
                    require(index > 0, ("两块面板不能分离", i))
                    bad.append(("双列",pairs[index-1][0]) if index <= len(pairs) else "共同入口")
                    if any(a in m for m in group):
                        direct.append(bad[-1])
            n = len(batch)
            if i in {31435,31436}:
                # 此两行只要求合计再付一条。若无新增，双列 31405 必同时直读两输入。
                require(n==2 and len(bad)<=2 and ("双列",31405) in bad,
                        ("共同占位变化",i,bad))
                shared.append(i)
            else:
                require(len(bad) <= (1 if n==2 else 2) and len(direct) <= 1,
                        ("可读强项的位置太多",i,bad,direct))
            require(all(a not in (P[p] | {t.head[p]}) for p,_,_ in batch if p!=i),
                    ("本批输入不能区分", i))
            print("双结论",i,j,"输入",a,"背景",sorted(D),"未排除",bad,"可直读",direct)
            done.append((M,))
        old_groups.extend(done)
        require(not shared or shared==[31435,31436], "末组缺行")
        total += 1 if shared else len(batch)
    return total


def three_models(t, selected, pairs, U, P, close):
    D = {2503,26891}
    Y = {34667,35713}
    inputs = ({3289},{2503,3289},D|{33716})
    models = ({3289,16562,35863}, D|{3289,16562,35863}|Y, D|{33716}|Y)
    require(all(close(v)==w and w==P[p]|{t.head[p]} for p,v,w in
                zip((38432,25168,25170),inputs,models)), "三路模型发生变化")
    def weak(m):
        return not Y <= close(D | m)
    require(all(weak({x}) for x in D|Y|{16562,35863}) and
            all(not weak({x}) for x in {3289,33716}), "强项判断变化")
    t.check({35863})
    # 只看正推中能首次给出新文字的旧律。隐律可由其启动模型同时核前件和后件。
    prior = [U] + [P[q]|{t.head[q]} for q in
            (39531,39532,43491,25186,27114,38586,28615,27213,31435,31436)]
    prior.extend(P[q]|{t.head[q]} for g in pairs for q in g[3:5])
    targets = set().union(*(w-v for w,v in zip(models,inputs)))
    require(all(weak(m) for m in prior) and targets.isdisjoint(U), "旧费用出现强项")
    # 十组双列中只可能给出一个本地新结论，且试验只用左中心。
    require({(r,h) for r,l,k,_,_,_ in pairs for h in (l,k) if h in targets}
            == {(27769,16562)} and
            all(s or y!=16562 for y,s,_ in selected.values()), "双列显出口变化")
    # 27331 新计的步骤必读该行的强项。各路完整模型都不能启动它。
    other = {3289,16562,35863}
    require(other==P[27331]-{38066,35114} and
            all(not {34667,35114} <= close(other|w) for w in models), "前一行可能重计")
    kinds = {38432:(16562,3289),25933:(35863,0),25168:(34667,0),25169:(35713,2503),
             25170:(34667,33716),53427:(26891,0),53688:(0,34667),24985:(35713,0)}
    for r,(q,x) in kinds.items():
        require(selected[r][:2]==(q,{x} if x else set()), ("试验位置变化",r))
    require(weak(P[24985]|{35713}) and weak(selected[53688][2]-{34667}) and
            all(33716 not in selected[r][2] for r in kinds if r!=25170),
            "第三路可能有其他直读或读强项的位置")
    for v,w,allowed in zip(inputs,models,({38432,25933},set(kinds)-{25170},
                                            {25168,25169,25170,53688,24985})):
        actual = {r for r,(q,s,_) in selected.items() if s&w or (not s and q in w-v)}
        require(actual==allowed, ("正推可用旧位置",v,actual))
        print("三路给定",sorted(v),"可用位置",sorted(actual))
    return 1


def two_rows(t, selected, pairs, U, P, close):
    require(sum(r==27120 for r,*_ in pairs)==1 and
            (28359,33957,40007,28359,28361,25544) in pairs and
            all(s or h!=33957 for h,s,_ in selected.values()), "双列分配变化")
    old = [U] + [P[q]|{t.head[q]} for q in
            (39531,39532,43491,25186,27114,27331,38586,28615,27213,31435,31436,
             38432,25168,25170)]
    targets = U | {y for g in pairs if g[0]!=27120 for y in g[1:3]}
    for i,a,k,expected in ((27120,38504,38498,{27117,27120}), (28605,40306,38318,{26970,28605})):
        M = P[i] | {t.head[i]}
        Y = {38162,k}
        D = M - Y - {a}
        require(len(M-D)==3 and close(D|{a})==M and not Y & targets, "两行的双结论变化")
        for v in (D,D|{38162},D|{k}):
            t.check(v)
        def weak(m):
            return not Y <= close(D | m)
        require(all(weak(w) for w in old), ("前批费用不能分离",i))
        for r,_,_,x,z,_ in pairs:
            if r==27120:
                continue
            if r==28359 and i==27120:
                # 此组无第三种计费，另计的隐步在右中心至少直接读一项。
                require(not P[z] & M, "右中心的可见前件可能共用")
            else:
                require(all(weak(P[q]|{t.head[q]}) for q in (x,z)), ("双列重合", r,i))
        bad = set()
        for q,(h,s,w) in selected.items():
            if not (s & M or (not s and h in Y)):
                continue
            if not (weak(w|{h}) if h else weak(w-s) and weak(s)):
                bad.add(q)
        require(bad==expected and {q for q in bad if a in selected[q][2]}=={i},
                ("可读强项的位置变化",i,bad))
        print("再计双结论",i,"输入",a,"背景",sorted(D),"未排除",sorted(bad),"可直读",i)
        old.append(M)
    return 2-1


def two_rows(t, selected, pairs, U, P, close):
    require(sum(r==27120 for r,*_ in pairs)==1 and
            (28359,33957,40007,28359,28361,25544) in pairs and
            all(s or h!=33957 for h,s,_ in selected.values()), "双列分配变化")
    old = [U] + [P[q]|{t.head[q]} for q in
            (39531,39532,43491,25186,27114,27331,38586,28615,27213,31435,31436,
             38432,25168,25170)]
    targets = U | {y for g in pairs if g[0]!=27120 for y in g[1:3]}
    for i,a,k,expected in ((27120,38504,38498,{27117,27120}), (28605,40306,38318,{26970,28605})):
        M = P[i] | {t.head[i]}
        Y = {38162,k}
        D = M - Y - {a}
        require(len(M-D)==3 and close(D|{a})==M and not Y & targets, "两行的双结论变化")
        for v in (D,D|{38162},D|{k}):
            t.check(v)
        def weak(m):
            return not Y <= close(D | m)
        require(all(weak(w) for w in old), ("前批费用不能分离",i))
        for r,_,_,x,z,_ in pairs:
            if r==27120:
                continue
            if r==28359 and i==27120:
                # 此组无第三种计费，另计的隐步在右中心至少直接读一项。
                require(not P[z] & M, "右中心的可见前件可能共用")
            else:
                require(all(weak(P[q]|{t.head[q]}) for q in (x,z)), ("双列重合", r,i))
        bad = set()
        for q,(h,s,w) in selected.items():
            if not (s & M or (not s and h in Y)):
                continue
            if not (weak(w|{h}) if h else weak(w-s) and weak(s)):
                bad.add(q)
        require(bad==expected and {q for q in bad if a in selected[q][2]}=={i},
                ("可读强项的位置变化",i,bad))
        print("再计双结论",i,"输入",a,"背景",sorted(D),"未排除",sorted(bad),"可直读",i)
        old.append(M)
    return 2-1


def lower(t, selected, pairs, verify_points, row_bound):
    # 四个单项入口分成两组。只计实际在对应单项模型上启动、且前件强制本组两项的律。
    roots = {36412:{2503,33957}, 36414:{2503,33957},
             39936:{16562,33957}, 39942:{16562,33957}}
    peel = {j for j in t.all if t.body[j] & roots.keys()}
    require(peel == {25544,25546,53454,53456,28298,28303,28413,28419}, "独占入口变化")
    require(peel.isdisjoint(selected), "两组入口不能按单项再计")
    # 三入口块。基点与两个条件组只作反模型试验中的给值。
    private_count()
    block = set(range(26192,26206)) | {26563,26564,26565}
    private = {37281,37287,37288,37289,37290,37291}
    local = {37283,37286,36563}
    K = {37284,37285,37780}
    require(block == {j for j in t.all if t.body[j] & local or t.head[j] in private},
            "三入口块与其余前后件相交")
    require(all(x not in t.head.values() for x in local), "入口有其他产生式")
    require(t.close(K)[0] == K, "基点已带其他后件")
    require(all(h not in {-a for a in private} and
                not any(abs(v) in private for v in t.body[j])
                for j,h in t.head.items()), "三路私有后件另有用途")
    # 两条入口接一个隐项，再给七个出口。第三入口三条直写。
    expanded = {(h,frozenset({x,37284,37285} | guard))
                for x in (37283,37286)
                for h,guard in ((37281,set()),(37287,set()),(37288,set()),(33957,set()),
                                (37289,{34973}),(37290,{34973}),(37291,{34973,37292,37293}))}
    expanded.update((h,frozenset({36563,37780})) for h in (37287,37288,16562))
    require(len(expanded)==17 and expanded=={(t.head[j],frozenset(t.body[j])) for j in block},
            "三入口十二条构造没有恢复全部十七条")
    for y in (33957, 16562):
        t.check(K | {y})
    for x in local:
        target = {37287,37288} | ({16562} if x == 36563 else {37281,33957})
        for guard, more in ((set(),set()), ({34973},{37289,37290}),
                           ({34973,37292,37293},{37289,37290,37291})):
            z = K | guard | {x}
            val = z | target | (more if x != 36563 else set())
            require(t.close(z)[0] == val, ("三入口模型",x,guard))
            t.check(val)
            t.check(z - {x})
            for y in val - z:
                t.check(val - {x,y})
    # 其余活点均能并入基点而不迫任何私终点。无解试验不借扩充，直接查其指定项。
    def separates(w):
        m = t.close(w | K)[0]
        return m == t.close(w)[0] | K and conflict(m) is None and set(map(abs,m)).isdisjoint(local | private)
    require(all(separates(t.body[j]) for j in t.all-block if t.head[j]), "外部活点接基点")
    require(block.isdisjoint(selected), "三入口已单计")
    require(len(pairs) == 10 and all(a[0] not in block and not block.intersection(a[3:])
                                     for a in pairs), "双列中心落入三入口")
    require(all(not s & (local | K | private | {34973,37292,37293,33957,16562})
                for h,s,w in selected.values() if not h), "拒绝入口重合")
    for x, targets in roots.items():
        require(separates(targets | {x}), "双入口根与三路未分离")
        model = targets | {x}
        t.check(model)
        require(t.close({x})[0] == model and all(t.close({k})[0] == {k} for k in targets),
                ("单项或分离模型变化", x))
        # 无解前件的试验用指定撤项隔离，不能假定反模型可扩充。
        require(all(not (s & model) for h,s,w in selected.values() if not h),
                ("无解点与入口重合", x))
        require(all(not targets <= t.close(t.body[j])[0] for j in t.all-peel if t.head[j]),
                ("其他可达点强制双结论", x))
    print("两组双入口各计四条，共", len(peel))
    def close(xs):
        v = t.close(xs)[0]
        t.check(v)
        return v

    def misses(xs, y):
        v = t.close(xs)[0]
        return conflict(v) is None and y not in v

    # 第一层。可撤点须至少补回或撤去一项。单计出口的点也必须有补回模型。
    first = verify_points(t, selected)
    exits = {h for h,s,_ in selected.values() if not s}
    markers = {next(iter(s)): j for j,(_,s,_) in selected.items() if s}
    require(len(exits)+len(markers)==first, '后件或指定撤项重号')
    # 第二层。九行块只和指定点发生有限重合，外来三点在列反模型中保留补回取值。
    X = {33827,33830,33831,33832,34973,35028,38033,38720,38721}
    Y = {33825,-33833,-33834,35219,35221,38032,38034,38719,38722}
    F = {2503,33826,33828,33829,33837,34927,35220,35523,36612}
    U = X | Y | F
    require(len(U) == len(X)+len(Y)+len(F) and close(U) == U, '九行边界')
    require(all(not pair <= U for pair in roots.values()), "九行模型与入口相交")
    overlap = {j for j,(h,s,_) in selected.items() if (not s and h in Y) or s & U}
    outside = {j for j in overlap if t.head[j] not in Y}
    require(all(t.head[j] for j in outside), '无解入口不能补回')
    base = set().union(*(selected[j][2] | {t.head[j]} for j in outside))
    rows = {x: close(F | {x}) for x in X}
    neighbors = {y: {x for x in X if y in rows[x]} for y in Y}
    for y, N in neighbors.items():
        d = close((U - N - {y}) | base)
        require(y not in d and N and all(m <= U and
                ((m <= d) if i not in N else ((m - {y}) - d == {i} and y in close(m - {y})))
                for i,m in rows.items()), ('列反模型', y))
    path = row_bound(neighbors)
    overlap -= outside
    print('九行九列', path, '至多重合', len(overlap), '另验', sorted(outside))

    # 第二块把第一块的所有行放入各列反模型，两块可以相加。
    side, more, count, repeat=second_panel(t,selected,U,close)
    require(not Y & more and all(not pair <= U|side for pair in roots.values()) and
            separates(U|side) and close(U|side)==U|side, "两面板与独占入口相交")
    U.update(side)
    U=extended_pool(t,U,close)
    Y.update(more)
    # 第三层。对同一指定入口，暂时不把它计进本列可用的显出口，事后由另一列强制其给隐项。
    P = {}
    for j,h in t.head.items():
        if not h or j in peel or j in block:
            continue
        v = t.close(t.body[j])[0]
        if conflict(v) is None:
            require(h not in t.body[j], ('非反模型', j))
            P[j] = v - {h}
    def column(r, h, center):
        def allowed(w):
            return all(j == r or (y != h and (y or h in v))
                       for j,(y,s,v) in selected.items() if s & w)
        col = {j for j,w in P.items() if t.head[j] == h and allowed(w)}
        if r==27120 and h==38162:
            col.intersection_update({27121,33511})
        require(h in exits and center in col and len(col)>=2, ('无唯一出口对照', r, h, center))
        w = P[center]
        used = {markers[x] for x in w & markers.keys()}
        require(r in used and all(t.head[j] for j in used), ('入口依据', r,h))
        intersection = set.intersection(*(P[j] for j in col))
        for j in used - {r}:
            intersection.update(selected[j][2] | {t.head[j]})
        return col, w, intersection

    witnesses, used = [], set(Y)
    for r,h,k,i,j,s in pairs:
        require(h != k and not {h,k} & used and t.head[r] != 0, ('重复出口', r))
        used.update((h,k))
        _, y, b = column(r,k,j)
        if h not in exits:
            x = P[i]
            require(t.head[r] == h and t.head[i] == h and selected[r][1] <= x and
                    all(a == r or v != h and (v or h in u)
                        for a,(v,mark,u) in selected.items() if mark & x), "左列出口不唯一")
            e = close(b | (y & U))
            require(k not in e,"不能排除右目标")
            witnesses.append((None, ((y,e),)))
            print("强迫显出口",r,"目标",h,k,"右中心",j)
            continue
        left, x, a = column(r,h,i)
        require(s in left and s != i, ('左列缺对照', r))
        d, e = close(a | U), close(b | P[s] | (y & U))
        require(h not in d and k not in e, ('两列反模型', r))
        witnesses.append((h, ((x,d), (y,e))))
        print('入口',r,'本身后件',t.head[r], '对照列',h,k, '中心及左对照',i,j,s)
    for (h,a),(k,b) in combinations(witnesses,2):
        require(all(u & v <= p or u & v <= q for (u,p),(v,q) in product(a,b)),
                '可见前件可复用')
        require(h is None or k is None or misses(a[0][0] | b[0][1], k) or misses(b[0][0] | a[0][1], h),
                '首次新增的隐项可复用')
        for left,right,target in ((a,b,h),(b,a,k)):
            if target is None: continue
            u,p = left[0]
            require(all(u & v <= q or misses(v | p, target) for v,q in right),
                    '首次新增隐项与另一组可见前件相交')
    total = len(peel) + 12 + first + path + count - len(overlap) - repeat + len(witnesses)
    require((first, path, count, len(overlap), repeat, len(witnesses)) ==
            (409, 23, 26, 18, 22, 10), '证书计数变化')
    print('余表下界',len(peel),'+',12,'+',first,'+',path,'+',count,'-',len(overlap),'-',repeat,'+',len(witnesses),'=',total)
    additional = [cert(t, selected, pairs, U, P, close)
                  for cert in (cross_read, strong_pairs, three_models, two_rows)]
    require(additional == [1,7,1,1],"入口分离数改变")
    print("共同入口、双结论与三组补回", additional, "合计下界",total+sum(additional))
    return total + sum(additional) + joint_increment(t,selected,pairs,U,P,close)
