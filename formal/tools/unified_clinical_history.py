"""只读整表，按同病程的既往、处置分支和结果分别核对。--detail 列受阻输入、词位和原段。"""
from argparse import ArgumentParser
from collections import Counter, defaultdict, deque
from itertools import combinations, product

from global_clinical import _eligible
from global_conflicts import legal, relevant
from global_document import load
from global_ledger import require
from global_named import joined
from global_solver_labels import rows
from unified_branches import check
from unified_classification import mapping
from unified_event_clock import (NOW, ONSET, all_obstacles, constraints, fit, inventory,
                                 labelled_cycles, sources, span, verify_clock)
from unified_inference import DATA, Examiner, TOPIC
from unified_sequence import WINDOWS


# 事件字母是针对所问的投影。同一个 H 或 P 可以由不同动作实例填入。
# U、F、G 分别系于发汗、下法、本次木防己汤的未解/未愈，保留所指。
PRIOR = {
    'H': (33827, 35052, 35057, 35920, 35959, 35977, 36008, 36202, 36333, 37182,
          37484, 38247, 38720, 40248, 57739),
    'P': (33831, 34810, 35215, 35901, 35982, 36340, 37222, 37407, 37486, 37722,
          44911, 53704, 53744, 54261, 54280, 54288, 54293, 54305),
    'T': (33830, 36131, 38262, 40071, 41329),
    'HU': (35900,), 'PF': (36447,), 'HP': (37353,), 'PH': (40845,),
    'PP': (52635,), 'M': (35942,), 'C': (39549,),
    'W': (44287,), 'WRW': (44290,), 'R': (44291,), 'WWG': (44292,),
    'D': (38287, 38288, 38292, 38294),
}
SINGLE = {k: w for w, keys in PRIOR.items() for k in keys}
ALTERNATIVES = {36267:'HTP', 37656:'TP', 38250:'TP', 38255:'TP',
                39548:'TP', 39550:'TP', 44285:'TP', 57762:'HP'}
# 第212条明确有两个“若”，其主句与承接作用域均不作合取。
SWITCH = tuple(x for x in ALTERNATIVES if x not in (38250,38255))
RESULT = {12419:'P', 34973:'H', 33262:'H', 38706:'T'}
NEVER = {-33831:'P', -33830:'T', 41349:'T', 41350:'P', 41351:'H', 35968:'H'}
CODES = set(SINGLE) | set(ALTERNATIVES) | set(RESULT) | set(NEVER)
# 只在同一片段内明定次序，不能据 H 与 P 同给而自动判某一法在先。
ORDER = {
    (35900,35901): 'HUP', (35982,35959): 'PH', (35215,35959): 'PH',
    (36447,35959): 'PFH', (37182,35901): 'HP', (37484,37486): 'HP',
    (37722,35959): 'PH', (35942,35215): 'MP', (44290,44291,44292): 'WRWG',
}
# 由单端时标或已给的一日差定位原表参照点，核实确实是所问的一次操作。
ANCHOR = {
    35052: ('course/induced_sweating','H'), 34810: ('course/下','P'),
    37486: ('course/再下','P'), 38287: ('course/已服承气汤一升','D'),
    38292: ('prior_dose','D'), 40071: ('episode/吐法','T'),
    40248: ('course/再发汗','H'), 41329: ('course/吐','T'),
    44290: ('course/复发再服木防己汤','W'), 52635: ('course/屡下','P'),
    **{x: ('course/下','P') for x in (53744,54288,54293,54305)},
}


def clauses(facts, together=()):
    """每个元组是任选一串，所有元组共用同一病史。合取读法不指定先后。"""
    past = [(SINGLE[i],) for i in sorted(facts & SINGLE.keys())]
    for i in sorted(facts & ALTERNATIVES.keys()):
        letters = ALTERNATIVES[i]
        if i in together:
            past.extend((c,) for c in letters)
        else:
            past.append(tuple(letters))
    for pair, seq in ORDER.items():
        if facts.issuperset(pair):
            past.append((seq,))
    if facts.issuperset({39548,39549,39550}):
        # “醫復吐下之，寒格，更逆吐下”。前后两次可独立采用合取读法。
        options = [("TP","PT") if i in together else ("T","P") for i in (39548,39550)]
        past.append(tuple(x+'C'+y for x,y in product(*options)))
    later = [(RESULT[i],) for i in sorted(facts & RESULT.keys())]
    avoid = {NEVER[i] for i in facts & NEVER.keys()}
    return past, later, avoid


def occurs(p, h):
    cursor = iter(h)
    return all(x in cursor for x in p)


def covers(past, h):
    return all(any(occurs(p,h) for p in choice) for choice in past)


def advance(p, a):
    return p[1:] if p[:1] == a else p


def shortest(past, later, avoid):
    """先求总次数最短，再取其中既往最短。跨过观察点无时长代价。"""
    if any(all(set(p)&avoid for p in choice) for choice in past):
        return None
    letters = sorted(set(''.join(''.join(c) for c in past+later)))
    def step(reqs, a):
        saved = (tuple(advance(p,a) for p in c) for c in reqs)
        return tuple(c for c in saved if '' not in c)
    todo = deque([(tuple(past),tuple(later),'')])
    seen = set()
    answers = []
    while todo:
        before, by_end, h = todo.popleft()
        if (before,by_end) in seen:
            continue
        seen.add((before,by_end))
        if not before:
            # 此处各结果条件都是单字，未见的每种动作只须再出现一次。
            require(all(len(c)==len(c[0])==1 for c in by_end),by_end)
            u = ''.join(sorted({c[0] for c in by_end}))
            answers.append((len(h)+len(u),len(h),h,u))
            continue
        for a in letters:
            if a not in avoid:
                todo.append((step(before,a),step(by_end,a),h+a))
    _,_,h,u = min(answers)
    require(not set(h)&avoid and covers(past,h) and covers(later,h+u), (past,later,avoid,h,u))
    return h,u


def schedule(parts, facts, h, u):
    """给每次出现一个独立位置，复用原时标的端点。只对选出的具体路径作此加强。"""
    ids = facts & parts.keys()
    if not (h or u):
        return fit(parts,ids) is None
    require(not fit(parts,ids),("原时表本已不合",ids))
    order, days, equal = [], [], set()
    for i in ids:
        lt,delta,same = parts[i]
        order.extend(lt)
        days.extend(delta)
        equal.update(same)
    prior = [f'诊前{j}' for j in range(len(h))]
    path = prior + [NOW] + [f'后续{j}' for j in range(len(u))]
    order += list(zip(path,path[1:]))
    anchor = {}
    for i in ids & ANCHOR.keys():
        name,token = ANCHOR[i]
        require(any(name in e[:2] for e in order+days),("原锚点未见",i,name))
        places = [v for a,v in zip(h,prior) if a == token]
        if i in (52635,44290):
            places = places[1:]
        require(places,("参照动作缺位",i,h))
        anchor[name] = places
    for choices in product(*anchor.values()):
        link = dict(zip(anchor,choices))
        def rep(v):
            return NOW if v in equal else link.get(v,v)
        le = [(rep(a),rep(b),1) for a,b in order]
        dates = [(rep(a),rep(b),d) for a,b,d in days] + [(a,b,0) for a,b,_ in le]
        slots, calendar = verify_clock(le), verify_clock(dates)
        if 'clock' not in slots or 'clock' not in calendar:
            continue
        def time(v):
            return calendar['clock'].get(rep(v),0), slots['clock'].get(rep(v),0)
        require(all(time(a)<time(b) for a,b in order) and
                all(time(a)[0]+d<=time(b)[0] for a,b,d in days) and
                all(time(v)==time(NOW) for v in equal) and
                all(time(a)==time(b) for a,b in link.items()), ("排时复算",ids))
        return True
    return False


def validate_sources(doc, ex, parts, detail):
    terms = {j for j in ex.active if CODES.intersection(ex.laws[j][0])}
    keys = {k for j in terms for k,m in ex.laws[j][3].items()
            if m&4 and k in doc['global']['citations']}
    original = sources(doc,keys)
    require(len(CODES)==71 and CODES <= relevant(ex.laws,ex.active)[0] and
            not any(abs(ex.laws[j][1]) in {abs(x) for x in CODES} for j in ex.active)
            and not CODES & ex.shared and CODES & parts.keys()==ANCHOR.keys(), "外给位置或时间参照变化")
    require(CODES <= {x for j in terms for x in ex.laws[j][0]} and
            all(any(k in keys for k in ex.laws[j][3]) for j in terms),"分支未齐")
    expected = {31325:('JG10.3@4','舌黃未下者，下之黃自去。'),
                29531:('JG03.5@1','百合病發汗後者'),29552:('JG03.9@1','百合病下之後者'),
                29579:('JG03.13@1','吐之後者'),29597:('JG03.17@1','不經吐、下、發汗'),
                32017:('JG12B.13@4','後與不愈者'),28006:('SH12B.18@1','寒格，更逆吐下'),
                26956:('SH08C.13@6','明日又不大便'),37088:('WB01D.26@1','發汗後')}
    for j,(k,s) in {**{j:pair[:2] for j,pair in WINDOWS.items()},**expected}.items():
        require(k in ex.laws[j][3] and s in original[k], ("原段错位",j,k,s))
    reach = set(CODES)|set(parts)
    while True:
        before = len(reach)
        for j in ex.active:
            body,head = ex.laws[j][:2]
            if head in reach:
                reach.update(body)
        if len(reach)==before:
            break
    require(not {i for i in reach if abs(i) in ex.shared} and
            not {a for o in ex.choices.values() for a,_ in o['members'] if a in reach},
            "共享量或真析取分支进入可裁减区")
    print("事件位置、所涉律、分项、行、日历重合、逆向闭包",
          len(CODES),len(terms),len(keys),len({k.split('@')[0] for k in keys}),len(ANCHOR),len(reach),
          dict(Counter(ex.laws[j][2] for j in terms)))
    for i in sorted(CODES):
        if detail:
            print("位置",i,ex.atoms[abs(i)],clauses({i}))
    if detail:
        for j in sorted(terms):
            print("原段",j,ex.laws[j][:2],[(k,original[k]) for k in ex.laws[j][3] if k in keys])


def replay_columns(g, ex, parts, detail):
    """重新补入受诊者。原给证、结论、共同量与真析取由原求解器及复核器重验。"""
    p = g['program']
    cols, branches = _eligible(g,'joint')
    patients = set().union(*branches.values())
    index = {tuple(b):i for i,b in enumerate(p['inputs'])}
    attached = {i:len(index)+n for n,i in enumerate(cols)}
    given = [sorted(ex.fixed|set(b)) for b in p['inputs']]
    given.extend(sorted(set(given[i])|{TOPIC}) for i in cols)
    mandatory = {attached.get(i,i) for i in g['profiles']['joint']['mandatory'].values()}
    branch = {}
    for j in ex.active:
        b,h,role,_ = ex.laws[j]
        if role not in ('bridge','detail','integrity'):
            i = index[tuple(b)]
            branch[j] = attached[i] if j in patients else i
    models = check(p,ex.active,given,ex.shared,ex.fixed)
    blocked = [j for j,i in branch.items() if not models[i]]
    require(len(branch)==52456 and len(mandatory)==10134 and blocked==[27001,38735,46450]
            and all(models[i] for i in mandatory) and
            all(ex.laws[j][1] in models[i] for j,i in branch.items() if models[i]), "静态分支变动")
    cache = {}
    strengthened = joint_clock(parts)
    for title,group in [('规定',sorted(mandatory)),('分支',[i for i in branch.values() if models[i]]),
                        ('受诊者分支',[i for j,i in branch.items() if j in patients and models[i]])]:
        tally = Counter()
        seen = set()
        lengths = Counter()
        for i in group:
            m = set(models[i])
            ids = frozenset((CODES|parts.keys())&m)
            seen.add(ids)
            if ids not in cache:
                weak = shortest(*clauses(ids))
                strong = shortest(*clauses(ids,SWITCH))
                require(weak is not None and strong is not None and
                        all(schedule(strengthened,ids,*r) for r in (weak,strong)),
                        ("未能接到时轴",i,ids,weak,strong))
                cache[ids] = (weak,strong)
            (h,u),(h2,u2) = cache[ids]
            has_time, has_event = bool(ids & parts.keys()), bool(ids & CODES)
            tally['含时标'] += has_time
            tally['含事件'] += has_event
            tally['两者均含'] += has_time and has_event
            tally['无两者'] += not ids
            tally['选出后段'] += bool(u)
            tally['强读增加次数'] += len(h2+u2)>len(h+u)
            # 撤掉分段，把所有操作都解释成就诊以前已经实施。
            past,later,ban = clauses(ids)
            tally['都作既往受阻'] += shortest(past+later,[],ban) is None
            if has_event:
                lengths[len(h+u)] += 1
        print(title,len(group),"去重输入",len(set(group)),"不同非空投影",len(seen-{frozenset()}),
              dict(tally),"最短事件串长度",dict(sorted(lengths.items())))
    if detail:
        for j,i in branch.items():
            ids = frozenset((CODES|parts.keys())&set(models[i]))
            if ids & CODES:
                print("路径",j,i,sorted(ids),cache[ids])
    flat = [j for j,i in branch.items() if models[i] and set(models[i]) & CODES and
            not flat_ok(set(models[i]))]
    require(flat == [31325], ("误归既往的额外受阻",flat))
    print("原受阻",blocked,"删掉先后另受阻",flat)
    return {j:frozenset((CODES|parts.keys())&set(models[i])) for j,i in branch.items()
            if j in patients and models[i]}


def flat_ok(facts):
    past,later,avoid = clauses(facts)
    return shortest(past+later,[],avoid) is not None


def subsets(items):
    values = sorted(items)
    for n in range(len(values)+1):
        yield from map(frozenset,combinations(values,n))


def obstacles(ex, together):
    """逐个阳性要求与全部明否组合。不同要求无需共用唯一一次动作。"""
    proposed = set()
    for i in SINGLE.keys()|ALTERNATIVES.keys():
        for no in subsets(NEVER):
            facts = no|{i}
            prior,_,avoid = clauses(facts,together)
            if any(all(set(w)&avoid for w in c) for c in prior):
                proposed.add(facts)
    return {k for k in proposed if legal(ex.atoms,k) and not any(k-{x} in proposed for x in k)}


def joint_clock(parts):
    changed = dict(parts)
    for i,(name,_) in ANCHOR.items():
        lt,days,same = parts[i]
        changed[i] = (lt if (name,NOW) in lt else lt+[(name,NOW)],days+[(ONSET,name,0)],same)
    return changed


def trials(g, ex, parts, detail):
    day = all_obstacles(g,2,parts,False)
    # 旧编码的“在”没有同一事件依据，保留原结果并另计纠正后的值。
    days = {k for k in day if not k & {63580,63583}}
    require(len(days)==180,"旧字面读法改变")
    augmented = joint_clock(parts)
    old_graph, graph = labelled_cycles(parts)[0],labelled_cycles(augmented)[0]
    extra = graph-old_graph
    involved = set().union(*extra)
    require(old_graph<=graph and len(extra)==47 and involved<=relevant(ex.laws,ex.active)[0]
            and not {ex.laws[j][1] for j in ex.active}&involved, "额外日窗不再是外给对")
    for c in extra:
        for seed in (c,*(c-{x} for x in c)):
            m = ex.model(set(seed))
            require(legal(ex.atoms,seed|{TOPIC}) and m and not fit(parts,m&parts.keys()) and
                    bool(fit(augmented,m&parts.keys()))==(seed==c),
                    ("发病日与前次操作",c,seed))
        if detail:
            print("起病日前不得用药",sorted(c))
    print("操作限定同病程增加",len(extra),dict(Counter(next(iter(c&ANCHOR.keys())) for c in extra)))
    allsets, observations = {}, set()
    for together in subsets(SWITCH):
        bad = obstacles(ex,together)
        require(not any(a <= b or b <= a for a in day|extra for b in bad),"已有时表阻项包含关系改变")
        observations.update(bad)
        allsets[together] = bad
        if detail or len(together) in (0,len(SWITCH)):
            print("合取",sorted(together),"新障碍",dict(sorted(Counter(map(len,bad)).items())),
                  "同字面时标合计",len(day|bad),"校正后",len(days|bad),"再限起病日",len(days|bad|extra))
    # 检查为次序另加的条件不会再要求一种原本可全避的动作。
    for together in subsets(SWITCH):
        for cond in [*ORDER, (39548,39549,39550)]:
            for mask in range(8):
                denied = {k for k,s in NEVER.items() if (1 << 'HPT'.index(s)) & mask}
                prior,_,avoid = clauses(set(cond)|denied,together)
                if any(all(set(w)&avoid for w in c) for c in prior):
                    require(any(all(set(w)&avoid for w in c) for i in cond
                                for c in clauses({i},together)[0]),("有额外顺序障碍",cond,mask))
    # 穷尽两个层次的有限切换。候选较强时，旧受阻集仍含某一新极小子集。
    weak, strong = allsets[frozenset()],allsets[frozenset(SWITCH)]
    require(all(any(k0<=k for k0 in allsets[s|{i}]) for s,v in allsets.items()
                for k in v for i in set(SWITCH)-s),"读法包含失败")
    print("读法数、不同障碍表数、各表极小组数范围、共同极小组",
          len(allsets),len({frozenset(t) for t in allsets.values()}),
          (min(map(len,allsets.values())),max(map(len,allsets.values()))),len(weak&strong))
    checked = set()
    for group in (weak,strong):
        for core in group:
            for seed in [core,*(core-{x} for x in core)]:
                model = ex.model(set(seed))
                require(model is not None and legal(ex.atoms,seed|{TOPIC}) and
                        not fit(parts,set(model)&parts.keys()) and set(model)&CODES==seed,
                        ("静态或日历受阻",seed))
                choice = SWITCH if group is strong else ()
                h = shortest(*clauses(set(model),choice))
                require((h is None)==(core==seed) and (h is None or schedule(parts,set(model),*h)),
                        ("反证或逐撤不合",seed,h))
                checked.add(seed)
            if detail:
                print("极小组", "强" if group is strong else "宽", sorted(core))
    require(observations == weak|strong,"中间读法另有未回代组")
    old = g['label_boundaries']['profiles']['joint']
    watched = set().union(*observations,*extra)
    total = 0
    for facts,_,_ in rows(old):
        data = watched.intersection(facts)
        if len(data)>=2:
            require(not any(k<=data for k in observations|extra), ("重叠旧反证",facts))
        total+=1
    require((total,len(set(old['patient'])))==(208983,67682),"旧输入数变化")
    print("新极小组并集、逐撤去重输入、旧表已核",len(observations),len(checked),total)


def mask(word):
    return sum(1<<i for i,x in enumerate('HPT') if x in word)


def minimal(values):
    return tuple(sorted(x for x in values if not any(y != x and y&x == y for y in values)))


def required(reqs):
    valid = {0}
    for options in reqs:
        valid = {s|mask(w) for w in options for s in valid}
    return minimal(valid)


def card(parts, ids, together):
    # 只有共同起病日和本诊对外开放。其余旧时间点在本片段内部存在。
    lower,upper = [0],[]
    for i in parts.keys() & ids:
        lt,days,equal = parts[i]
        require(not any(ONSET in e for e in lt) and ONSET not in equal,("起点的日内要求",i))
        for a,b,d in days:
            if a == ONSET and b == NOW:
                lower.append(d)
            elif a == NOW and b == ONSET:
                upper.append(-d)
            elif ONSET in (a,b):
                require(i in (38604,38608) and '251条初见' in (a,b),("非直接日窗",i))
    # 251条初见另有一、二日差可选，均早于本次下界。
    lo,hi = max(lower),min(upper) if upper else None
    require(hi is None or lo<=hi, ("日窗颠倒",ids))
    lag = 10 if 54305 in ids else 2 if 53744 in ids else 0
    dose = int(38292 in ids)
    prior,by_end,avoid = clauses(ids,together)
    options = {s|t for s in required(prior) if not s&mask(avoid) for t in required(by_end)}
    require(options and (not lag or all(s&2 for s in options)), ("未落在下法",ids))
    return max(lo,dose),hi,lag,mask(avoid),minimal(options)


def move(q, c, cap, fresh=False):
    day,ban,masks = q
    lo,hi,lag,no,add = c
    visit = max(day,lo,(0 if fresh else ban)+lag)
    if hi is not None and visit>hi:
        return None
    reach = minimal({old|a for old in masks if not (old&no) for a in add})
    if not reach:
        return None
    return min(visit,cap), (visit if no&2 else ban), reach


def factor(groups, table, block, cap, together):
    # 可在任意续诊合并出现的明否集合。1、2、4 分别标 H、P、T。
    tests = {0}
    for _,_,_,no,_ in groups:
        tests |= {u|no for u in tests}
    require(tests=={0,1,2,3,6,7} and cap==13, ("明否询问范围",tests,cap))
    delays = sorted({c[2] for c in groups})
    require(delays==[0,2,10], "日距范围")
    def dates(d,b):
        return tuple(min(cap,max(d,b+lag)) for lag in delays)
    def free(masks):
        return frozenset(u for u in tests if any(not u&m for m in masks))
    def label(q):
        d,b,masks=q
        return dates(d,b),free(masks)
    # 对所有可达状态的所有边，直接由 3 个截断日位和 5 个非空未作询问重建。
    labels = {q:label(q) for q in table}
    for q,transitions in table.items():
        times,allowed=labels[q]
        for (lo,hi,lag,no,add),target in transitions.items():
            day=min(cap,max(lo,times[delays.index(lag)]))
            if (hi is not None and day>hi) or no not in allowed:
                require(target is None, ("应拒绝该诊",q,lo,hi,no))
                continue
            result_days=tuple(min(cap,day+l) if no&2 else max(day,times[i])
                              for i,l in enumerate(delays))
            result_actions=frozenset(u for u in tests if (u|no) in allowed and
                                     any(not u&m for m in add))
            require(target is not None and labels[target]==(result_days,result_actions),
                    ("日期或动作传递有误",q,target))
    expected = {free((i,)) for i in range(8)}
    if 36267 not in together:
        expected.add(free((1,2,4)))
    if 57762 not in together:
        expected.update([free((1,2)),free((1|4,2|4))])
    before = {dates(d,b) for d in range(cap) for b in range(d+1)}
    wanted = set(product(before,expected))
    wanted.update([(dates(cap,0),free((2,))), (dates(cap,0),free((3,)))])
    require(len(before)==59 and set(labels.values())==wanted and
            len({(labels[q],block[q]) for q in table})==len(wanted)==len(set(block.values())),
            ("直接分解与逐轮细分不同",together))
    # 逐一检查用于恢复各坐标的观测分支确实在原菜单内。
    require(all((d,d,0,0,(0,)) in groups for d in range(cap)) and
            all((0,None,k,0,(2,)) in groups for k in (2,10)) and
            all((0,None,0,u,(0,)) in groups for u in (1,2,6,7)), "缺少恢复坐标所需的原分支")
    if not together:
        print("直读的动作类",sorted(tuple(sorted(s)) for s in expected),
              "每日时轴类",[sum(t[0]==i for t in before) for i in range(cap)])


def join_machine(cols, parts, together=(), fresh=False, quiet=False):
    """最早可达日、最近一次明否下法的最早日和累计动作集合的极小元。
    日期大于全部上界时，只要往后还有任一上界就失败，故合并为一格。"""
    groups = defaultdict(list)
    for j,ids in cols.items():
        groups[card(parts,ids,together)].append(j)
    cap = 1+max(c[1] for c in groups if c[1] is not None)
    q0 = (0,0,(0,))
    trail, todo = {q0:()},deque([q0])
    table = {}
    while todo:
        q = todo.popleft()
        table[q] = {}
        for c,js in groups.items():
            target = move(q,c,cap,fresh)
            if target is not None and target[0]==cap:
                target = (cap,0,target[2])
            table[q][c] = target
            if target is not None:
                require(target[0]>=target[1] and target[0]<=cap, ("日界越界",target))
            if target is not None and target not in trail:
                trail[target] = (*trail[q],js[0])
                todo.append(target)
    # 第 d 轮同类当且仅当至多 d 诊的每个继续选择同为可达或同为不可达。
    block = dict.fromkeys(trail,0)
    counts = [1]
    while True:
        types = {}
        updated = {}
        for q,edges in table.items():
            sign = tuple(block.get(r,-1) for r in edges.values())
            updated[q] = types.setdefault(sign,len(types))
        if len(types)==counts[-1]:
            require(updated==block,"细分未稳定")
            break
        counts.append(len(types))
        block=updated
    if not fresh and any(c[3]==1 for c in groups):
        factor(groups,table,block,cap,together)
    # 对所有不同类，构造一条确实只有一方能接的最短后续，回代每一跳。
    representative = {i:q for q,i in block.items()}
    distinguish = {}
    for length in range(1,len(counts)):
        for i,j in combinations(representative,2):
            if (i,j) in distinguish:
                continue
            for c in groups:
                a,b = (table[representative[k]][c] for k in (i,j))
                if (a is None)!=(b is None):
                    witness=(c,)
                elif a is not None and b is not None and block[a]!=block[b]:
                    suffix=distinguish.get(tuple(sorted((block[a],block[b]))))
                    if not suffix or len(suffix)>=length:
                        continue
                    witness=(c,*suffix)
                else:
                    continue
                def accepts(s):
                    for letter in witness:
                        if s is None:
                            return False
                        s=table[s][letter]
                    return s is not None
                require(accepts(representative[i])!=accepts(representative[j]), ("区分串错误",i,j,witness))
                distinguish[i,j]=witness
                break
    n=len(representative)
    require(len(distinguish)==n*(n-1)//2 and None not in table[q0].values(),"缺可达或区分证书")
    # 指定的两诊可同选同一原支，按有序分支对计数。禁止冲突和日窗冲突分开。
    pairs = Counter()
    for c,js in groups.items():
        q=table[q0][c]
        for e,ks in groups.items():
            order = e[1] is not None and max(q[0],e[0],e[2])>e[1]
            action = all(x&e[3] for x in q[2])
            require((table[q][e] is None)==(order or action), ('两诊复核',q,e))
            pairs[order,action]+=len(js)*len(ks)
    if not quiet:
        print("相连",len(together),"共用末次未下日" if not fresh else "撤末次未下日",
              "字母组、封顶日、可达、细分、最短区分长度",len(groups),cap,len(table),counts,
              dict(Counter(map(len,distinguish.values()))),"两诊受阻（日，事）",dict(pairs))
    if not together and not fresh and not quiet:
        for length in range(1,len(counts)):
            (i,j),w = next((key,w) for key,w in distinguish.items() if len(w)==length)
            print("代表前史",trail[representative[i]],trail[representative[j]],"续接",tuple(groups[c][0] for c in w))
    return groups,tuple(counts)


def coupling(cols, parts, ex):
    # 四个位置从旧分支选出。首尾为第二、第三病日，不为任何一条原文补写医案。
    chain = (3555,29597,38832,3561)
    letters = [card(parts,cols[j],()) for j in chain]
    def ok(cards,fresh=False):
        q=(0,0,(0,))
        for c in cards:
            q=move(q,c,100,fresh)
            if q is None:
                return False
        return True
    require(not ok(letters) and ok(letters,True) and
            all(ok(letters[:i]+letters[i+1:]) for i in range(4)), ("四诊极小性",chain))
    alternative = [letters[0],card(parts,cols[26848],()),*letters[2:]]
    require(not ok(alternative) and all(ok(alternative[:i]+alternative[i+1:]) for i in range(4)),
            "同病程解释下的未施吐下")
    def raw(indices):
        edges = []
        for i in indices:
            if i in (0,3):
                d = 1 if i==0 else 2
                edges.extend(span('起病',str(i),d,d))
            if i==2:
                edges.extend(span('下',str(i),2,3))
                edges.append(('起病','下',0))
                if 1 in indices:
                    edges.append(('1','下',0))
        edges.extend((str(i),str(j),0) for i,j in zip(indices,indices[1:]))
        return verify_clock(edges)
    for sub in subsets(range(4)):
        require(("cycle" in raw(sorted(sub)))==(len(sub)==4), ("日差重放",sub))
    print("四诊极小",chain,letters,[(j,ex.laws[j][0],list(ex.laws[j][3])) for j in chain])
    print("四诊原日差逐撤",[raw([j for j in range(4) if j!=i])['clock'] for i in range(4)])


def readings(cols, parts):
    grouped = {}
    for ids in set(cols.values()):
        # 禁约和时标都不变，只让 6 个原位置改变组合读法。
        touched = frozenset(ids.intersection(SWITCH))
        grouped[ids] = ({t:card(parts,ids,t) for t in subsets(touched)},touched)
    classes = {}
    for reading in sorted(subsets(SWITCH),key=lambda x:len(x)):
        letters = frozenset(group[reading&touched] for group,touched in grouped.values())
        classes.setdefault(letters,[]).append(reading)
    tally = Counter()
    outcomes = {}
    for letters,options in classes.items():
        choice = SWITCH if frozenset(SWITCH) in options else options[0]
        groups,nums = join_machine(cols,parts,choice,quiet=0<len(choice)<len(SWITCH))
        require(letters==groups.keys(),"字母分组错位")
        tally[nums]+=len(options)
        outcomes.update({s:nums for s in options})
    print("读法按可选输入种类去重、各细分组数及读法数",len(classes),dict(tally))
    require(sum(tally.values())==64,"读法遗漏")
    key = [i for i in SWITCH if any(outcomes[s]!=outcomes[s|{i}] for s in outcomes)]
    print("影响最少状态数的位置",key,[(sorted(s),outcomes[s]) for s in subsets(key)])


def examples(ex, parts):
    def facts(*js):
        return set().union(*(ex.laws[j][0] for j in js))
    def trial(*js):
        x = facts(*js)
        m = ex.model(x)
        require(m and all(ex.laws[j][1] in m for j in js) and legal(ex.atoms,x|{TOPIC}),
                ("分支不能同给",js))
        return m
    tongue = facts(31325)
    require(shortest(*clauses(trial(31325)))==('','P') and not flat_ok(trial(31325))
            and ex.status(tongue,43404)=='必然'
            and all(ex.status(tongue-{x},43404)=='两可' for x in tongue)
            and ex.status(tongue,43404,31325)=='两可', "舌黄未下与后下")
    rows0 = [29597,29531,29552,29579]
    good = []
    for subset in subsets(rows0):
        m = trial(*sorted(subset))
        yes = shortest(*clauses(m)) is not None
        require(yes==(29597 not in subset or len(subset)==1), ("百合病同次",subset))
        if yes:
            good.append(subset)
    require(len(good)==9 and ex.status({41238},41348)=='两可', "未记不是不经")
    clock = joint_clock(parts)
    first = trial(25127,25571)
    h,u = shortest(*clauses(first))
    require((len(h),u)==(5,'') and schedule(clock,first,h,u),"不解和不愈")
    strings = [''.join(w) for w in product('HPUF',repeat=5)
               if occurs('HUP',w) and occurs('PFH',w)]
    require(set(strings)=={'HUPFH','PFHUP'} and h in strings,"两个有序串同给")
    w = trial(32017)
    require(shortest(*clauses(w))==('WRWG','') and schedule(clock,w,'WRWG','')
            and ex.status(facts(32016),44289)=='两可'
            and all(ex.status(facts(32017)-{x},44289)=='两可' for x in facts(32017)),
            "复服不愈须再见")
    before,after = trial(26524),trial(26527)
    require(ex.model(facts(26524,26527)) is None and
            all(shortest(*clauses(m))==('PH','') for m in (before,after))
            and 37723 in before and 37725 in after and
            all(schedule(clock,m,'PH','') for m in (before,after)), "第164条的两诊")
    turn,still,next_day = trial(26952),trial(26953),trial(26956)
    require(all(shortest(*clauses(m))==('D','') and schedule(clock,m,'D','')
                for m in (turn,still,next_day))
            and 38286 in turn and 38290 in still and 38298 in next_day
            and ex.status(facts(26952),38298)=='两可', "第214条两次决定")
    require(ex.status(facts(37088)-{36008},51290)=='两可'
            and ex.status(facts(37088)-{35052},51290)=='两可'
            and shortest(*clauses(trial(37088)))==('H',''), "共享一次动作不补写原证")
    # 以同一笔给药为共同参照，初次观察和次日复查两处承气汤决定分开。
    for gap in (0,1,2):
        edges=span('给药','今日',0,0)+span('给药','复查',1,1)+span('今日','复查',gap,gap)
        require(('clock' in verify_clock(edges))==(gap==1),"次日窗")
    print("百合病16组同给、可达",len(good),"两处未解最短串",strings,"木防己汤及初诊、复诊已回代")


def main():
    args = ArgumentParser(description=__doc__)
    args.add_argument('--detail',action='store_true')
    detail = args.parse_args().detail
    doc = load(DATA)
    g = joined(doc['global'])
    ex = Examiner(g['program'],g['profiles']['joint']['active'],*mapping(g,False))
    idx = inventory(g,2,None)[2]
    parts,_ = constraints(g,2,idx)
    validate_sources(doc,ex,parts,detail)
    cols = replay_columns(g,ex,parts,detail)
    readings(cols,parts)
    join_machine(cols,parts,(),True)
    restricted = {j:m-{35968} for j,m in cols.items()}
    print("撤第55条同病程从未发汗的强读，细分",join_machine(restricted,parts,quiet=True)[1])
    coupling(cols,parts,ex)
    examples(ex,parts)
    trials(g,ex,parts,detail)


if __name__ == '__main__':
    main()
