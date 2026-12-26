"""全表有向规则的符号闭包。在各输入命题和有来源规则的包含序上保留极小证明。

输入为一份绑定，可同时属于多个类。只允许规则真实使用的外给观测，不能把结论或禁令
当成额外观测。正反同给、同对事件互为先后、同一方次选择两种方本均不属输入域。
"""
from collections import defaultdict,Counter,deque
from itertools import product,chain
from global_closure import accepted
from global_ledger import require
from global_program import ordered_codes
from global_solver_storage import LazyModels,pack_stream

# 签名为 (atom_id ...)，负数表示明示否定，与规则序号分开。
def legal(atoms, given):
    if any(-z in given for z in given):
        return False
    selected=None
    order=set()
    days={}
    for z in given:
        a=atoms[abs(z)]
        if z>0 and a[0]=="formulation":
            if selected is not None and selected!=a[1]:return False
            selected=a[1]
        if z>0 and a[0]=="before":
            if (a[2],a[1]) in order:return False
            order.add((a[1],a[2]))
        if z>0 and a[0]=="time":
            t=dict(a[1]) if a[1] and isinstance(a[1][0],(tuple,list)) else {}
            if t.get("op") in ("day_in","day_number","day_index","course_day","day_choice"):
                xs=set(t.get("days",t.get("choices",[t.get("value",t.get("day"))])))
                origin=t.get("anchor","illness_onset")
                days[origin]=days.get(origin,xs)&xs
                if not days[origin]:return False
    return True


def relevant(laws,active):
    """从互斥及同项正反反向取闭包；保留域外无解的判断须另证。"""
    producers=defaultdict(list)
    external=set()
    for j in active:
        body,head,role,_=laws[j]
        producers[head].append(j)
        if role in ("direct","existence","record","embedded","subclaim") or any(
                s.startswith("shared/post.") and not s.startswith("shared/post.require.") for s in laws[j][3]):
            external.update(body)
    # 两个有来源的相反结论，或外部观察与结论相冲。
    both=set(producers)|external
    signed=sorted(a for a in both if a>0 and -a in both and (a in producers or -a in producers))
    todo=[0]+signed+[-a for a in signed]
    checked=set()
    relevant=set()
    while todo:
        x=todo.pop()
        if x in checked:continue
        checked.add(x)
        for j in producers.get(x,()):
            relevant.add(j)
            todo.extend(laws[j][0])
    return external,signed,checked,sorted(relevant)


class CoverIndex:
    """静态包含查询。按罕见开关分桶，每个集合只挂一次。精确命中走原集合；
    未命中时只查可能含更短集合的桶，每个候选都要再核对完整包含关系。"""
    def __init__(self,keys):
        self.keys=keys
        self.minimum=min(map(len,keys),default=0)
        self.tree=self._partition(keys,frozenset())

    def _partition(self,keys,prefix):
        if len(keys)<=24:return list(keys)
        freq=Counter(chain.from_iterable(keys))
        buckets=defaultdict(list)
        for xs in keys:
            if len(xs)==len(prefix):return [xs]
            buckets[min(xs-prefix,key=freq.__getitem__)].append(xs)
        return {x:self._partition(items,prefix|{x}) for x,items in buckets.items()}

    def _hit(self,node,query):
        if isinstance(node,list):
            return any(xs<query for xs in node)
        for x in query:
            child=node.get(x)
            if child is not None and self._hit(child,query):return True
        return False

    def smaller(self,query):
        return len(query)>self.minimum and self._hit(self.tree,query)

    def covered(self,query):
        return query in self.keys or self.smaller(query)


def minimal_keys(keys):
    index=CoverIndex(keys)
    return (xs for xs in keys if not index.smaller(xs))


class _Bucket:
    """每块只记录连续加入的若干支持。块内每项都含有公共部分，缺公共项时整块不必比较。"""
    __slots__=("tail","chunks")
    def __init__(self):
        self.tail=[]
        self.chunks=[]
    def add(self,x):
        group=self.tail
        group.append(x)
        if len(group)==24:
            self.chunks.append((frozenset.intersection(*group),min(map(len,group)),group))
            self.tail=[]
    def contains(self,x):
        if any(y<x for y in self.tail):return True
        n=len(x)
        return any(size<n and fixed<=x and any(y<x for y in keys) for fixed,size,keys in self.chunks)


class Frontier(dict):
    """按最少见的元素反查。只有证明包含关系后才删项。"""
    def __init__(self):
        super().__init__()
        self.first=defaultdict(_Bucket)
        self.containing=defaultdict(set)
        self.minimum=float("inf")
        self.maximum=0

    def covered(self,key):
        if key in self:return True
        if len(key)<=self.minimum:return False
        for x in key:
            row=self.first.get(x)
            if row and row.contains(key):return True
        return False

    def insert(self,key,proof):
        if self.covered(key):return False
        if not key:raise ValueError("缺少固定背景或外给依据")
        fewest=min(key,key=lambda a:len(self.containing.get(a,())))
        if len(key)<self.maximum:
            for q in [q for q in self.containing.get(fewest,()) if key<q]:
                del self[q]
                for x in q:self.containing[x].remove(q)
        # 子集索引可保留曾被压下的超集。如果旧项包含在新查询里，替代它的子集也仍被包含。
        self[key]=proof
        self.minimum=min(self.minimum,len(key))
        self.maximum=max(self.maximum,len(key))
        self.first[fewest].add(key)
        for a in key:self.containing[a].add(key)
        return True

def residual_indices(column):
    """输入反链中第 i 项对应整数的第 i 位。只保留 Y-X 包含极小的项，
    同一剩余条件按原序取第一条。依据是 X∪Y₁ ⊆ X∪Y₂ ↔ Y₁-X ⊆ Y₂-X。"""
    full=(1<<len(column))-1
    incidence=defaultdict(int)
    counts=[0]*max(map(len,column),default=0).bit_length()
    for i,ys in enumerate(column):
        bit=1<<i
        for y in ys:incidence[y]|=bit
        for j in range(len(ys).bit_length()):
            if len(ys)&(1<<j):counts[j]|=bit
    universe=frozenset(x for x,bits in incidence.items() if bits!=full)
    cache={}
    def select(xs):
        # 公共开关不改变包含顺序。计数按位竖排，对每个在前缀出现的开关，
        # 从所有含它的行同时减一。低位借位只进入同一行的下一列。
        given=universe & xs
        if not given:return range(len(column))
        if given in cache:return cache[given]
        sizes=counts.copy()
        affected=0
        for x in given:
            borrow=incidence[x]
            affected|=borrow
            for j,val in enumerate(sizes):
                sizes[j]=val^borrow
                borrow &= ~val
                if not borrow:break
        # 反链中未扣掉非公共开关的行不能支配其他行。先选剩余长度最小的行，
        # 再把包含其全部剩余开关的行一次移除。相同长度按原序处理。
        kept=full
        while affected:
            smallest=affected
            for plane in reversed(sizes):
                smaller=smallest & ~plane
                if smaller:smallest=smaller
            while smallest:
                bit=smallest & -smallest
                i=bit.bit_length()-1
                covered=kept
                for x in column[i]-given:
                    covered &= incidence[x]
                    if covered==bit:break
                kept &= ~(covered ^ bit)
                affected &= ~covered
                smallest &= ~covered
        ids=[]
        while kept:
            bit=kept & -kept
            ids.append(bit.bit_length()-1)
            kept-=bit
        cache[given]=tuple(ids)
        return cache[given]
    return select


def _remaining(column):
    choices=tuple(column.items())
    indices=residual_indices(tuple(column))
    return lambda xs:(choices[i] for i in indices(xs))


def _unions(curr,col):
    select=_remaining(col) if len(col)>=8 else None
    for xs,x in curr.items():
        if select:
            options=select(xs)
        elif col.covered(xs):
            y=next(v for k,v in col.items() if k<=xs)
            yield xs,x+y
            continue
        else:
            options=col.items()
        for ys,y in options:
            yield xs|ys,x+y


def conjunction(columns,*,terminal=False):
    """每个前缀保留包含极小项。拒绝律没有正向后继，最后一层直接交给全局极小集检查。
    同一律给各候选加相同标签，不改变包含；非法输入的超集仍非法。"""
    cols=sorted(columns,key=len)
    if not cols or not cols[0]:return ()
    curr=cols[0]
    for i,col in enumerate(cols[1:],1):
        pairs=_unions(curr,col)
        if terminal and i==len(cols)-1:
            return pairs
        # 同一精确支持仍取原序的第一条推导。整层齐备后一次剔除真超集。
        layer={}
        for labels,proof in pairs:layer.setdefault(labels,proof)
        curr={k:layer[k] for k in minimal_keys(layer)}
    return tuple(curr.items())


def propagate(program,active):
    laws=program["laws"]
    external,signed,targets,cone=relevant(laws,active)
    base=len(program["atoms"])
    families=defaultdict(Frontier)
    for a in sorted(external & targets):
        families[a].insert(frozenset([a]),())
    # 每条有向约束可由多处引文共同支持。保留该组的任意一处即仍有效。
    clauses=[(j,laws[j][0],laws[j][1]) for j in cone]
    clauses.extend((None,[a,-a],0) for a in signed)
    dependent=defaultdict(list)
    for i,(_,xs,_) in enumerate(clauses):
        for a in xs:dependent[a].append(i)
    # 0 表示拒绝，不能再充当前件。终点不影响工作队列，可在收齐后统一做包含比较。
    require(0 not in dependent,"拒绝项不能作为前件")
    terminal={}
    todo=deque(range(len(clauses)))
    pending=set(todo)
    while todo:
        i=todo.popleft()
        pending.remove(i)
        j,xs,h=clauses[i]
        for reason,path in conjunction([families[x] for x in xs],terminal=h==0):
            if j is not None:reason=reason|{base+j}
            if not legal(program["atoms"],{a for a in reason if a<base}):continue
            proof=tuple(dict.fromkeys(path))
            if j is not None:proof+= (j,)
            if not h:
                terminal.setdefault(reason,proof)
            elif families[h].insert(reason,proof):
                for n in dependent[h]:
                    if n not in pending:pending.add(n);todo.append(n)
    families[0]={k:terminal[k] for k in minimal_keys(terminal)}
    return families,external,cone


# 批内第 i 位始终是同一次撤项。同列合取取交集，多个来源取并集。只把完整输入送入初始列。
_BYTE_POSITIONS = [tuple(i for i in range(8) if n >> i & 1) for n in range(256)]


def _closure_rows(laws,active,keys):
    incident=defaultdict(list)
    for j in active:
        body,head=laws[j][:2]
        require(body,("缺少有来源的前件",j))
        for a in body:incident[a].append((body,head))
    # 有界批长仅控制内存；所有批都在同一份生效表上达到定点。
    width=8192
    for start in range(0,len(keys),width):
        batch=keys[start:start+width]
        length=(len(batch)+7)//8
        given=defaultdict(lambda:bytearray(length))
        for i,key in enumerate(batch):
            block,pos=divmod(i,8)
            bit=1<<pos
            for x in key:given[x][block]|=bit
        known={x:int.from_bytes(bits,"little") for x,bits in given.items()}
        queue=deque(known)
        pending=set(known)
        while queue:
            a=queue.popleft()
            pending.remove(a)
            for body,head in incident.get(a,()):
                live=known[a]
                for x in body:
                    live &= known.get(x,0)
                    if not live:break
                if not live:continue
                require(head!=0,"删项仍有冲突")
                old=known.get(head,0)
                if live | old != old:
                    known[head]=live|old
                    if head not in pending:
                        pending.add(head)
                        queue.append(head)
        rows=[[] for _ in batch]
        for x in ordered_codes(known):
            require(not known[x] & known.get(-x,0),"删项见证正负冲突")
            for j,byte in enumerate(known[x].to_bytes(length,"little")):
                if byte:
                    for offset in _BYTE_POSITIONS[byte]:rows[8*j+offset].append(x)
        for key,row in zip(batch,rows):
            yield [list(key),row]


def certificate(program,active,propagated=None,*,lazy=False):
    families,external,cone=propagate(program,active) if propagated is None else propagated
    base=len(program["atoms"])
    atoms=program["atoms"]
    laws=program["laws"]
    cores=[]
    projected={}
    for reasons,sequence in families[0].items():
        facts=ordered_codes(x for x in reasons if x<base)
        rules=tuple(sorted(x-base for x in reasons if x>=base))
        index=len(cores)
        cores.append([list(facts),list(sequence)])
        projected.setdefault(frozenset(facts),index)
        require(set(rules)==set(sequence) and legal(atoms,set(facts)),index)
    # 所有来源规则固定时，只撤输入。删除见证由全表最小闭包重放。
    numbers={}
    boundary=[]
    for key in minimal_keys(projected):
        index=projected[key]
        facts=cores[index][0]
        refs=[numbers.setdefault(tuple(facts[:i]+facts[i+1:]),len(numbers)) for i in range(len(facts))]
        boundary.append([index,refs])
    keys=list(numbers)
    del numbers,projected
    rows=_closure_rows(laws,active,keys)
    witnesses=pack_stream(cores,boundary,rows) if lazy else list(rows)
    return dict(cone=cone,external=sorted(external),cores=cores,inputs=boundary,
                models=witnesses,uncovered=0,
                scope="有限有向规则，输入须属于已声明的证据域，按同一组变量绑定。未给的观察保持未知。")


def check_core(laws, facts, steps, omitted=None):
    """空结论或一对正反项为反证。验证任意删一规则后的相容模型时不调用搜索。"""
    known=set(facts)
    for j in steps:
        if j==omitted:continue
        body,head,*_=laws[j]
        if known.issuperset(body):
            if -head in known or not head:
                return None
            known.add(head)
    return known


def _deletion_check(laws,facts,steps):
    """按反证顺序同时检查所有单项删除。低位撤输入，高位撤律；最后逐律回代。
    撤步骤时仅该律停止生效，撤输入时所有律仍须满足。"""
    full=(1<<(len(facts)+len(steps)))-1
    seen={a:full^(1<<i) for i,a in enumerate(facts)}
    rules=[]
    for i,j in enumerate(steps,len(facts)):
        needs,head=laws[j][:2]
        enabled=full^(1<<i)
        rules.append((enabled,needs,head))
        firing=enabled
        for a in needs:firing &= seen.get(a,0)
        if firing:
            if not head or firing & seen.get(-head,0):return False
            seen[head]=seen.get(head,0)|firing
    for enabled,needs,head in rules:
        missing=enabled & ~seen.get(head,0)
        for a in needs:missing &= seen.get(a,0)
        if missing:return False
    return True


def review(program,active,cert):
    """从固定的输入域和每一条生效约束复验完整性。证书缺一支立即失败。"""
    atoms=program["atoms"]
    laws=program["laws"]
    external,signed,targets,cone=relevant(laws,active)
    require(cert["external"]==sorted(external) and cone==cert["cone"] and cert["uncovered"]==0,"证明依赖闭包")
    groups=cert["cores"]
    all_inputs=cert["inputs"]
    declared=set()
    for i,_ in all_inputs:
        require(type(i) is int and 0<=i<len(groups), "固定边界反证越界")
        declared.add(frozenset(groups[i][0]))
    minima=CoverIndex(declared)
    require(len(declared)==len(all_inputs) and all(declared) and not any(map(minima.smaller,declared)),
            "极小输入重复或互相包含")
    available=set(cone)
    for i,(facts,seq) in enumerate(groups):
        require(len(facts)==len(set(facts)) and len(seq)==len(set(seq)) and set(seq)<=available and legal(atoms,set(facts)) and
                set(facts)<=external and check_core(laws,facts,seq) is None,"反证不成立")
        f=frozenset(facts)
        require(minima.covered(f),"缺少更小反证")
        require(_deletion_check(laws,facts,seq),("输入或规则不极小",i))
    del minima,declared
    # 每次撤项都必须精确命中自己的输入。允许多个边界复用同一份完整赋值。
    witnesses=cert["models"]
    used=bytearray(len(witnesses))
    get_input=witnesses.given if isinstance(witnesses,LazyModels) else lambda i:witnesses[i][0]
    for index,models in all_inputs:
        g=groups[index][0]
        require(len(g)==len(models),"少了逐项删除")
        old=set(g)
        for a,idx in zip(g,models):
            require(type(idx) is int and 0<=idx<len(witnesses) and set(get_input(idx))==old-{a},
                    "删项模型与输入不符")
            used[idx]=1
    require(all(used),"存在未回指的删项模型")
    # 每条律固定挂在一个最少出现的有符号前件。该项缺席，整组前件必不齐；
    # 该项出现，仍须检查其余前件及后件。拒绝律的后件为 0，任何合法模型都不含 0。
    frequency=(witnesses.frequencies() if isinstance(witnesses,LazyModels)
               else Counter(a for _,model in witnesses for a in model))
    incident=defaultdict(list)
    for j in active:
        need,head,_,_=laws[j]
        require(need,("遗漏常值",j))
        incident[min(need,key=frequency.__getitem__)].append((need,head,j))
    for inp,model in witnesses:
        w=set(model)
        require(w.issuperset(inp) and len(w)==len(model) and
                all(0<abs(a)<len(atoms) and -a not in w for a in w),"删项模型缺输入或正反冲突")
        for a in w:
            for need,head,j in incident.get(a,()):
                if head not in w and w.issuperset(need):
                    raise ValueError(f"删项后全表不满足 {j}")
    # 独立的饱和核验。沿反证锥中每个产生式重建必要项的单调布尔函数。
    # 不使用生成器的队列、前驱记录和删项程序。
    base=len(atoms)
    proofsets={frozenset((*given,*(base+j for j in trail))) for given,trail in groups}
    require(len(proofsets)==len(groups),"反证重复")
    support=defaultdict(Frontier)
    for a in targets&external:support[a].insert(frozenset({a}),())
    verdict=CoverIndex(proofsets)
    require(all(proofsets) and not any(map(verdict.smaller,proofsets)),"冲突支持相互包含")
    rows=[(laws[j][0],laws[j][1],(base+j,)) for j in cone]+[([n,-n],0,()) for n in signed]
    # 非终点达到定点后再查所有拒绝和正反冲突。前件支持没有改变时复用上轮结果。
    revision=Counter()
    previous={}
    while True:
        changed=False
        for i,(body,h,label) in enumerate(rows):
            if not h:continue
            current=tuple(revision[a] for a in body)
            if previous.get(i)==current:continue
            previous[i]=current
            for deps,_ in conjunction([support[a] for a in reversed(body)]):
                value=frozenset(label)|deps
                if not legal(atoms,{a for a in value if a<base}):continue
                if support[h].insert(value,()):
                    changed=True
                    revision[h]+=1
        if not changed:break
    for body,h,label in rows:
        if h:continue
        for deps,_ in conjunction([support[a] for a in reversed(body)],terminal=True):
            value=frozenset(label)|deps
            if legal(atoms,{a for a in value if a<base}) and not verdict.covered(value):
                raise ValueError(("缺少冲突",sorted(value)))
    return len(groups),len(all_inputs)
