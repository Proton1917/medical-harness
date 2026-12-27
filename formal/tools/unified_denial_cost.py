"""固定正向规则后，精确计算隐项正反配对和拒绝律所需的最小额外条数。"""
from functools import lru_cache
from itertools import combinations, product

from global_ledger import require
from unified_layer_reduction import _closure


def _positive_closure(rules, seed):
    """只看蕴含。拒绝前件即使推出正反两项，也先把可推出的项全部求出。"""
    value = frozenset(seed)
    while True:
        extra = {h for h, b in rules if b <= value} - value
        if not extra:
            return value
        value = value | extra


def _frontier(table, rules, first):
    """不相斥的独立隐项用互异正号表示。仅保留原模型上可能的极小可见支持。"""
    visible = {abs(a) for h, b in table.values() for a in b | {h} if a}
    hidden = sorted({a for h, b in rules for a in b | {h} if a >= first})
    require(visible and max(visible) < first and _closure(table, set()) == set(),
            "须有空模型且可见编号须与隐项分开")
    require(all(h and b and all(abs(a) in visible or a >= first for a in b | {h})
                for h, b in rules), "正向规则含拒绝、空前件、外部编号或未拆开的隐项")
    supports = {a: set() for a in hidden}

    @lru_cache(None)
    def close(seed):
        v = _closure(table, seed)
        return None if v is None else frozenset(v)

    def sources(items):
        start = frozenset(x for x in items if x < first)
        if close(start) is None:
            return
        for choices in product(*(supports[x] for x in sorted(items) if x >= first)):
            seed = start.union(*choices)
            if close(seed) is not None:
                yield seed

    # 隐项之间可有环。每轮只保留按包含极小的支持，直到不再扩大可取真集合。
    while True:
        changed = False
        for h, b in rules:
            if h < first:
                continue
            for seed in list(sources(b)):
                if any(s <= seed for s in supports[h]):
                    continue
                supports[h] = {s for s in supports[h] if not seed < s} | {seed}
                changed = True
        if not changed:
            break

    @lru_cache(None)
    def possible(items):
        return next(sources(items), None) is not None

    for h, b in rules:
        require(possible(b), ("有不可达前件，应将这一条计入拒绝部分", h, b))
        if h < first:
            require(all(h in close(s) for s in sources(b)), ("排除了原模型", h, b))
    return possible, hidden


def _minimum(eligible, pairs, free, size):
    """按剩余拒绝编号求最小覆盖。隐项只能配一次，两条不同的配对不能共用同一端。"""
    @lru_cache(None)
    def cover(mask):
        if not mask:
            return 0
        if mask in eligible:
            return 1
        bit = mask & -mask
        return 1 + min(cover(mask & ~part) for part in eligible
                       if bit & part and (part & mask) == part)

    @lru_cache(None)
    def choose(mask, start, used):
        best = cover(mask)
        for i in range(start, len(pairs)):
            a, b, hits = pairs[i]
            if a in used or b in used or not (mask & hits):
                continue
            best = min(best, choose(mask & ~hits, i+1, used | {a, b}))
            if best == 0:
                break
        return best

    remaining = ((1 << size)-1) & ~free
    return cover(remaining), choose(remaining, 0, frozenset())


def denial_cost(table, forward, first):
    """正向部分为一组单后件律，所有隐项已拆为独立新项。返回额外拒绝律最少数。"""
    rules = sorted(set(forward), key=lambda r: (r[0], sorted(r[1])))
    possible, hidden = _frontier(table, rules, first)
    denied = []
    for j, (h, b) in sorted(table.items()):
        actual = _positive_closure(rules, b)
        if h:
            expected = _closure(table, b)
            require(expected is not None and h in actual and
                    {x for x in actual if x < first} == expected,
                    ("原正向前件不可达或正向推导改变", j))
        else:
            denied.append(actual)
    k = len(denied)
    free = sum(1 << i for i, v in enumerate(denied)
               if any(x < first and -x in v for x in v))
    available = set().union(*denied).intersection(hidden)
    pairs = []
    for a, b in combinations(sorted(available), 2):
        if possible(frozenset({a,b})):
            continue
        hits = sum(1 << i for i, v in enumerate(denied) if a in v and b in v)
        if hits:
            pairs.append((a,b,hits))
    common = {}
    eligible = set()
    for mask in range(1, 1 << k):
        last = mask & -mask
        q = denied[last.bit_length()-1]
        common[mask] = q if mask == last else common[mask-last] & q
        if not possible(common[mask]):
            eligible.add(mask)
    require(all(1 << i in eligible for i in range(k)), "某条原拒绝前件可以出现在原模型中")
    plain, best = _minimum(eligible, pairs, free, k)
    separate = not free and not pairs and all(
        (1 << i | 1 << j) not in eligible for i,j in combinations(range(k), 2))
    require((best == k) == separate, "逐条计数的充要条件与配对覆盖不符")
    print("正向律", len(rules), "独立隐项", len(hidden), "拒绝前件", k,
          "显冲突", bin(free).count("1"), "可用隐配对", len(pairs),
          "一条拒绝可覆盖的非空子集", len(eligible), "/", (1 << k)-1,
          "不配对所需拒绝", plain, "配对后所需拒绝", best, "合计", len(rules)+best)
    return best


def _rules(rows):
    return {(h, frozenset(b)) for h,b in rows}


def _counterexample():
    """无拒绝时最少 17 律。加入末端拒绝后，仍有 17 律实现。"""
    a,b,c,d = range(1,5)
    x,y,p,q,r,s,u,v = range(5,13)
    l,m = 13,14
    columns = {x:{a,b,c}, y:{d}, p:{a,b}, q:{b,c},
               r:{a,b,d}, s:{a,b,d}, u:{b,c,d}, v:{b,c,d}}
    raw = [(h,frozenset({z})) for h,inputs in columns.items() for z in sorted(inputs)]
    table = dict(enumerate(raw,1))
    # 无拒绝，两个标记分别为 a 或 b、b 或 c。
    base = _rules([(l,{a}),(l,{b}),(m,{b}),(m,{c}),(x,{l}),(x,{c}),
                   (y,{d}),(p,{l}),(q,{m})] +
                  [(h,{z}) for h in (r,s) for z in (l,d)] +
                  [(h,{z}) for h in (u,v) for z in (m,d)])
    # 加拒绝后两个标记都能再读 d，p、q 改由标记和 x 共同触发。
    smaller = _rules([(x,{a}),(x,{b}),(x,{c}),(y,{d}),(p,{l,x}),(q,{m,x}),
                      (r,{l}),(s,{l}),(u,{m}),(v,{m})] +
                     [(z,{i}) for z in (l,m) for i in ({a,b,d} if z == l else {b,c,d})])
    strong = {**table, len(table)+1:(0,frozenset({x,y}))}
    require(len(base)==17 and len(smaller)==16 and denial_cost(table,base,l)==0
            and denial_cost(strong,smaller,l)==1, "四行八列构造失效")
    for mask in range(1 << 12):
        seed = frozenset(i for i in range(1,13) if mask & (1 << (i-1)))
        for original, rules in ((table,base),(strong,smaller)):
            full = _positive_closure(rules,seed)
            ok = {z for z in full if z<l} == seed and (original is table or not {x,y}<=seed)
            require((_closure(original,seed)==seed)==ok, ("四行八列逐赋值核查",mask))
    # 无拒绝下的支持集路径。共有升弧的终点仅有 ab、bc、bd 三个二元组。
    co = {frozenset(i & j) for i,j in combinations(set(map(frozenset,columns.values())),2)
          if len(i & j)>=2}
    require(co == {frozenset({a,b}),frozenset({b,c}),frozenset({b,d})}, "共有支持改变")
    bounds = []
    for ab,bc,bd in product((0,1),repeat=3):
        cost = (2*(ab+bc+bd) + (3-max(ab,bc)) + 1 + (2-ab) + (2-bc)
                + (5-max(ab,bd)) + (5-max(bc,bd)))
        bounds.append(cost)
    require(min(bounds)==17, "正向表下界改变")
    print("四行八列 4096 份赋值逐一核对。共有二元组的八种取法",bounds)


def check_denials(table, program, first):
    """核对 415 条余表和给定的 353 条构造。返回该正向部分的最少附加费用。"""
    denied = {b for h,b in table.values() if h==0}
    endpoints = set().union(*denied)
    positive = {(h,b) for h,b in program if h}
    require(len(table)==415 and len(denied)==12 and len(endpoints)==20 and
            all(len(b)==2 and min(b)>0 for b in denied) and
            all(not h or (-h not in endpoints and endpoints.isdisjoint(map(abs,b)))
                for h,b in table.values()), "拒绝端点另有用途")
    require(len(positive)==341 and denied=={b for h,b in program if not h},
            "构造的正向律或拒绝律改变")
    require(all(_positive_closure(positive,b)==b for b in denied),
            "给定正向构造在拒绝前件上有附加推导")
    best = denial_cost(table,positive,first)
    require(best==12,"给定正向构造所需的拒绝数变化")
    # 同一真实余表上的三种其他正向部分，区分合写拒绝、配对和配对端点的不能复用。
    x,z,y = 37037,12779,16562
    require({frozenset({x,y}),frozenset({z,y})}<=denied, "两条拒绝的共同端点改变")
    fresh = max(x for h,body in positive for x in body|{h})+1
    a,b,c = fresh,fresh+1,fresh+2
    require(all(not {a,b,c}.intersection(body|{h}) for h,body in positive), "新隐项编号冲突")
    shared = positive | _rules([(a,{x}),(a,{z})])
    require(denial_cost(table,shared,first)==11, "共用同一拒绝的检查失败")
    require(denial_cost(table,shared|_rules([(b,{y})]),first)==10, "一个隐配对的检查失败")
    split = positive | _rules([(a,{x}),(b,{z}),(c,{y})])
    require(denial_cost(table,split,first)==11, "一个隐项被重复配对")
    _counterexample()
    return best
