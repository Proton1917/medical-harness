"""局部最少律数。以415律和现有353律构造为输入，不预定新隐项的含义。"""
from collections import Counter, defaultdict
from contextlib import redirect_stdout
from functools import lru_cache
from io import StringIO
from itertools import combinations, product
from global_ledger import require
from unified_layers import SupportTable
from unified_denial_cost import denial_cost


def curve(table,core,first,gates,stars,detail=False):
    """按可用的正反配对数构造新语义。每个使用配对的星只写一条中心入口。"""
    sequence=[(c,x) for c in sorted(stars,key=lambda c:(-len(stars[c]),c)) for x in sorted(stars[c])]
    paired={c:(max(gates)+2*i+1,max(gates)+2*i+2) for i,c in enumerate(sorted(stars))}
    require(Counter(map(len,stars.values()))=={1:4,2:4},"星形度数改变")
    result=[]
    for d in range(13):
        selected=sequence[:d]
        heads={c for c,x in selected}
        f=set(core)|{(paired[c][0],frozenset({c})) for c in heads}|{
            (paired[c][1],frozenset({x})) for c,x in selected}
        with redirect_stdout(StringIO()):
            left=denial_cost(table,f,first)
        # 每对新符号在计价后才命名为同一隐项的两面，不读取其他标记或旧规则编号。
        extra=max((d+1)//2,d-4)
        require(len(heads)==extra and left==12-d and len(f)+left==353+extra,
                ("拒绝费用或正反配对改变",d,left))
        result.append(len(f)+left)
        if detail:
            print("去掉",d,"条直接拒绝，免费配对的中心及相邻叶",selected,
                  "新增正向律",len(f)-len(core),"另需拒绝",left)
    print("固定341正向律，规范化后的直接拒绝从12降到0，全部最少条数",result)
    return result


def check(table,construction,first,detail=False):
    old=SupportTable(table,first)
    positive={i:r for i,r in table.items() if r[0]}
    denial=[b for h,b in table.values() if not h]
    degree=Counter(x for b in denial for x in b)
    stars=defaultdict(set)
    ends=set(degree)
    require(len(table)==415 and len(construction)==353 and len(denial)==12,"规模改变")
    for e in denial:
        require(len(e)==2,"不是二元拒绝")
        center,leaf=sorted(e,key=lambda x:(-degree[x],x))
        require(degree[leaf]==1 and old.close({center})=={center} and old.close({leaf})=={leaf},
                "不是末端星形或单点不能独立成立")
        stars[center].add(leaf)
    require(len(stars)==8 and max(map(len,stars.values()))==2 and
            all(x>0 and -x not in b|{h} and x not in b
                for x in ends for h,b in positive.values()),"旧正向表读了拒绝端点")
    core=sorted((r for r in construction if r[0]),key=lambda r:(r[0],sorted(r[1])))
    gates={h for h,b in core if h>=first}
    require(len(core)==341 and len(gates)==19 and all(b and b.isdisjoint(ends) and
            all(-first<x<first or x in gates for x in b|{h}) for h,b in core),
            "旧构造形状变化")
    curve(table,core,first,gates,stars,detail)
    by_tail,by_head=defaultdict(list),defaultdict(list)
    for i,(h,b) in enumerate(core):
        require(len(b&gates)<=1 and (h not in gates or not b&gates or b<=gates),
                "检查只用于旧构造的单一标记路径")
        by_head[h].append(i)
        for y in b&gates:
            by_tail[y].append(i)
    @lru_cache(None)
    def entries(y):
        if y not in gates:
            return ((frozenset({y}),frozenset()),)
        return tuple((z,used|{i}) for i in by_head[y] for z,used in expand(core[i][1]))
    def expand(b):
        for group in product(*(entries(y) for y in sorted(b))):
            yield frozenset().union(*(u for u,r in group)),frozenset().union(*(r for u,r in group))
    @lru_cache(None)
    def exits(y):
        if y not in gates:
            return ((y,frozenset(),frozenset()),)
        return tuple((h,g|(core[i][1]-{y}),r|{i}) for i in by_tail[y]
                     for h,g,r in exits(core[i][0]))
    owner={r:i for i,r in positive.items()}
    needs=defaultdict(set)
    hits=Counter()
    for j,(h,b) in enumerate(core):
        if h in gates:
            continue
        for u,route in expand(b):
            if (h,u) not in owner:
                require(old.close(u) is None,"展开多出非空支")
                continue
            k=owner[h,u]
            hits[k]+=1
            for r in route|{j}:
                needs[r].add(k)
    require(set(hits)==set(positive) and all(n==1 for n in hits.values()) and
            len(needs)==len(core),"正向支遗漏或路径重复")
    # 只由某一端点激活的隐项沿旧路径到达显后件，必还需本路径的可见条件。
    # 这些条件单独均有原模型可缺该后件。
    outgoing=defaultdict(list)
    for y in gates:
        for h,g,route in exits(y):
            v=old.close(g)
            require(v is not None and h not in v and g.isdisjoint(ends), ("剩余条件已迫出后件",h,g))
            outgoing[h].append((y,g,route))
    W={}
    for k,(h,b) in positive.items():
        v=old.close(b)
        require(v is not None and h in v-b,"原前件失效")
        W[k]=v-{h}
        require(all(len(W[k]&(xs|{c}))<=1 for c,xs in stars.items()),
                "同一星有两端同时出现在试验点")
    # 任何一条旧正向律的缺失都可在其路径上的每个试验点察觉。
    forward=SupportTable(dict(enumerate(core)),first)
    choices,readers=defaultdict(set),defaultdict(set)
    for j,group in needs.items():
        candidates=[]
        for k in group:
            h=positive[k][0]
            v=forward.close(W[k],j)
            require(v is not None and v-gates==W[k],("单撤未隔离",j,k))
            candidates.append(({h}|{y for y,g,r in outgoing[h] if g<=W[k] and j not in r})-v)
        for y in set.intersection(*candidates):
            choices[y].add(j)
    print("拒绝、中心、叶",len(denial),len(stars),sum(map(len,stars.values())),
          "显试验、逐撤路径位置",len(W),sum(map(len,needs.values())))
    # 两处缺失仅由一条新律修复。穷尽有机会承担全部缺口的后件。
    cases=set()
    count=Counter()
    for target in sorted(choices):
        for i,j in combinations(sorted(choices[target]),2):
            cut={i,j}
            required=needs[i]|needs[j]
            if not all(any(h==positive[k][0] and not used&cut and g<=W[k]
                           for h,g,used in exits(target)) for k in required):
                continue
            cases.add((i,j))
            count["候选"]+=1
            # 只读两个旧槽已撤时的隐闭包。此时旧隐转移均为单隐前件。
            def before(w):
                return w|{y for y in gates if any(not r&cut and u<=w for u,r in entries(y))}
            cap=frozenset.intersection(*(before(W[k]) for k in required))
            bad=None
            for u,path in expand(cap):
                if path&cut:
                    continue
                for h,g,used in exits(target):
                    if used&cut:
                        continue
                    model=old.close(u|g)
                    if model is not None and h not in model:
                        bad=(h,model)
                        break
                if bad is not None:
                    break
            require(bad is not None,("有未能排除的两换一候选",i,j,target,cap))
            count["原反模型"]+=1
            if detail:
                print("撤",i,j,"拟给",target,"前件上限",sorted(cap),"原模型可缺",bad[0],sorted(bad[1]))
    print("双撤对、候选对",len(core)*(len(core)-1)//2,len(cases),dict(count))
    # 若两片叶各有一条有用新律，只能由中心一条单项律给它们提供共同的隐前提来源。
    @lru_cache(None)
    def gain(y):
        return frozenset({y}).union(*(gain(core[i][0]) for i in by_tail[y] if core[i][0] in gates))
    visible_at={k:forward.close(w)&gates for k,w in W.items()}
    for c,leaves in sorted(stars.items()):
        if len(leaves)<2:
            continue
        sub=[i for i,items in needs.items() if all(W[k]&leaves for k in items)]
        for i,j in combinations(sub,2):
            items=needs[i]|needs[j]
            if set().union(*(W[k]&leaves for k in items))!=leaves:
                continue
            readers[c].add((i,j))
            for y in gates:
                require(any(not gain(y)&visible_at[k] for k in items),
                        ("同一隐源可能支撑两片叶",c,i,j,y))
    print("两叶分别修补的待检对",[(c,len(S)) for c,S in sorted(readers.items())],
          "试过的旧隐根数",len(gates))
    require(len(core)==341 and (len(cases),count["候选"],sum(map(len,readers.values())))==(866,1229,50),
            "候选范围改变")
    return len(cases),count["候选"],sum(map(len,readers.values()))
