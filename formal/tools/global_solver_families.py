"""完整生效表的整组冲突极小族。0 表示空族，1 表示仅含空集的族。
nodes[i-2]=[变量在 order 中的位置, 不取时的子图号, 取时的子图号]，i ≥ 2。
子图号总比父节点小。沿路径变量位置严格增加，跳过的变量不取。排序先不取后取。
upper 中每个 [有符号原子, 根号] 都是该原子的全部极小合法支持，不因已知冲突截断。
"""
from array import array
from collections import defaultdict
from itertools import combinations
import sys

from global_conflicts import legal,relevant
from global_ledger import require
from global_math import CONFIGS
from global_solver_provenance import grouping, _restrictions


class _ZDD:
    """节点表示不含相互真包含项的集合族。所有运算直接保持这个性质。"""
    def __init__(self,order):
        self.rank={a:i for i,a in enumerate(order)}
        self.var=array("I",[len(order),len(order)])
        self.lo=array("I",[0,0])
        self.hi=array("I",[0,0])
        self.unique={}
        self.joins={}
        self.products={}
        self.cuts={}

    def node(self,x,lo,hi):
        if not hi:return lo
        key=(x<<64)|(lo<<32)|hi
        result=self.unique.get(key)
        if result is not None:return result
        result=len(self.var)
        self.unique[key]=result
        self.var.append(x)
        self.lo.append(lo)
        self.hi.append(hi)
        return result

    def single(self,x):
        return self.node(self.rank[x],0,1)

    def without(self,a,b):
        """保留 a 中不包含 b 任一成员的集合。"""
        if not a or b==1 or a==b:return 0
        if not b or a==1:return a
        x=self.var[a]
        while self.var[b]<x:b=self.lo[b]
        if not b:return a
        if b==1 or a==b:return 0
        key=(a<<32)|b
        found=self.cuts.get(key)
        if found is not None:return found
        if x==self.var[b]:
            lo=self.without(self.lo[a],self.lo[b])
            hi=self.without(self.without(self.hi[a],self.hi[b]),self.lo[b])
        else:
            lo=self.without(self.lo[a],b)
            hi=self.without(self.hi[a],b)
        out=self.node(x,lo,hi)
        self.cuts[key]=out
        return out

    def union(self,a,b):
        """并集后去掉真超集。只有不取当前变量的一侧能压下取它的一侧。"""
        if a==b or not b or a==1:return a
        if not a or b==1:return b
        if a>b:a,b=b,a
        key=(a<<32)|b
        found=self.joins.get(key)
        if found is not None:return found
        if self.var[a]>self.var[b]:a,b=b,a
        x=self.var[a]
        if x==self.var[b]:
            lo=self.union(self.lo[a],self.lo[b])
            hi=self.without(self.union(self.hi[a],self.hi[b]),lo)
        else:
            lo=self.union(self.lo[a],b)
            hi=self.without(self.hi[a],b)
        out=self.node(x,lo,hi)
        self.joins[key]=out
        return out

    def product(self,a,b):
        """各取一项的集合并，再保留极小项。共享开关只取一次。"""
        if not a or not b:return 0
        if a==b or b==1:return a
        if a==1:return b
        if a>b:a,b=b,a
        key=(a<<32)|b
        found=self.products.get(key)
        if found is not None:return found
        if self.var[a]>self.var[b]:a,b=b,a
        x=self.var[a]
        if x==self.var[b]:
            lo=self.product(self.lo[a],self.lo[b])
            one=self.product(self.hi[a],self.union(self.lo[b],self.hi[b]))
            hi=self.union(one,self.product(self.lo[a],self.hi[b]))
        else:
            lo=self.product(self.lo[a],b)
            hi=self.product(self.hi[a],b)
        out=self.node(x,lo,self.without(hi,lo))
        self.products[key]=out
        return out

    def trim(self):
        # 仅回收已求值的运算缓存。节点本身及其编号不依赖这些缓存。
        for cache in (self.joins,self.cuts,self.products):
            if len(cache)>1_100_000:cache.clear()


def _order(laws,cone,owners,terms,signed,facts):
    """从拒绝条件及正反相遇处回溯，每个结论依次登记其外给开关和各条上游规则。"""
    prev=defaultdict(list)
    for j in cone:prev[laws[j][1]].append(j)
    order={}
    seen=set()
    def visit(x):
        if x in seen:return
        seen.add(x)
        if x in facts:order[x]=None
        for j in prev[x]:
            for k in owners[j]:order[k]=None
            for y in laws[j][0]:visit(y)
    visit(0)
    for x in signed:
        visit(x);visit(-x)
    del visit
    require(seen==terms,"冲突依赖没有全部回溯")
    return list(order)


def _invalid(atoms,facts):
    """同原点的日数均为连续整数区间，两两相交即全体相交。
    与回放共用区间检查，不能把非连续候选日期擅自补齐。其余限制均是二元排斥。
    """
    for a in sorted(facts):
        if a>0 and -a in facts:
            require(not legal(atoms,{a,-a}),"外给正反项未排斥")
            yield [a,-a]
    kinds=defaultdict(list)
    for a,k,_,_ in _restrictions(atoms,facts):kinds[k].append(a)
    for items in kinds.values():
        for x,y in combinations(items,2):
            if not legal(atoms,{x,y}):yield [x,y]


def _iterate(d,laws,cone,signed,terms,facts,owners,invalid):
    forbidden=0
    for clause in invalid:
        z=1
        for a in clause:z=d.product(z,d.single(a))
        forbidden=d.union(forbidden,z)
    out={x:d.single(x) if x in facts else 0 for x in terms if x}
    producers=[]
    denials=[]
    for j in cone:
        options=0
        for key in owners[j]:options=d.union(options,d.single(key))
        body,head=laws[j][:2]
        (producers if head else denials).append((body,head,options))
    denials.extend(([x,-x],0,1) for x in signed)
    def joint(body,start):
        for a in body:
            if not out[a]:return 0
        for a in body:start=d.product(start,out[a])
        return d.without(start,forbidden)
    rounds=0
    while True:
        rounds+=1
        changed=False
        for body,x,seed in producers:
            new=d.union(out[x],joint(body,seed))
            d.trim()
            if new!=out[x]:
                out[x]=new
                changed=True
        if not changed:break
    # 所有正向列到达定点后才计算拒绝与正反冲突。分层并集避免反复遍历长前缀。
    layer=[]
    for body,_,seed in denials:
        value=joint(body,seed)
        if value:layer.append(value)
        d.trim()
    while len(layer)>1:
        pairs=iter(layer)
        layer=[]
        for a in pairs:
            layer.append(d.union(a,next(pairs,0)))
            d.trim()
    return layer[0] if layer else 0,out,rounds


def _compact(d,root,upper):
    """从冲突根、各支持根按先低后高的后序遍历编号。只存能回指的节点。"""
    seen={0:0,1:1}
    nodes=[]
    def visit(i):
        if i not in seen:
            left=visit(d.lo[i])
            right=visit(d.hi[i])
            seen[i]=len(nodes)+2
            nodes.append([d.var[i],left,right])
        return seen[i]
    final=visit(root)
    entries=[[x,visit(i)] for x,i in sorted(upper.items())]
    del visit
    return nodes,final,entries


class Index:
    """同一份记录可复用计数表，分别按零基位置读取冲突族或任一结论的支持族。"""
    def __init__(self,record):
        self.nodes=record["nodes"]
        self.order=record["order"]
        self.root=record["root"]
        require(len(set(self.order))==len(self.order) and all(type(k) is int and k!=0 for k in self.order),
                "开关重复或编号无效")
        counts=[0,1]
        sums=[0,0]
        for x,lo,hi in self.nodes:
            i=len(counts)
            require(type(x) is int and type(lo) is int and type(hi) is int and
                    0<=x<len(self.order) and 0<=lo<i and 0<hi<i and
                    all(k<2 or self.nodes[k-2][0]>x for k in (lo,hi)),
                    ("无效的决策图分支",i))
            counts.append(counts[lo]+counts[hi])
            sums.append(sums[lo]+sums[hi]+counts[hi])
        require(type(self.root) is int and 0<=self.root<len(counts),"冲突根编号无效")
        self.counts=counts
        self.deletions=sums

    def nth(self,index,root=None):
        k=self.root if root is None else root
        require(type(k) is int and 0<=k<len(self.counts) and type(index) is int
                and 0<=index<self.counts[k],"集合或根编号越界")
        result=[]
        while k>1:
            x,lo,hi=self.nodes[k-2]
            if index<self.counts[lo]:
                k=lo
            else:
                index-=self.counts[lo]
                result.append(self.order[x])
                k=hi
        require(k==1 and not index,"无效的集合序号")
        return sorted(result)

    def rank(self,keys,root=None):
        """按整组开关反查精确集合编号，未列入时返回 None。"""
        k=self.root if root is None else root
        require(type(k) is int and 0<=k<len(self.counts),"根编号越界")
        missing=set(keys)
        require(len(missing)==len(keys) and all(type(x) is int for x in missing),"待查集合含重复或非整数项")
        index=0
        while k>1:
            x,lo,hi=self.nodes[k-2]
            key=self.order[x]
            if key in missing:
                missing.remove(key)
                index+=self.counts[lo]
                k=hi
            else:k=lo
        return index if k==1 and not missing else None


def nth(record,index):
    return Index(record).nth(index)


def _profile(g,program,name):
    active,groups,owners,grouped=grouping(program,name,g["citations"])
    laws=program["laws"]
    domain,signed,targets,cone=relevant(laws,active)
    facts=domain & targets
    invalid=list(_invalid(program["atoms"],facts))
    order=_order(laws,cone,owners,targets,signed,facts)
    d=_ZDD(order)
    root,upper,rounds=_iterate(d,laws,cone,signed,targets,facts,owners,invalid)
    nodes,root,upper=_compact(d,root,upper)
    del d
    record=dict(order=order,nodes=nodes,root=root,upper=upper,rounds=rounds,
                grouped=grouped,invalid=invalid)
    index=Index(record)
    count=index.counts[root]
    record["summary"]=dict(active=len(active),groups=len(groups),external=len(domain),
                           cone=len(cone),terms=len(upper),variables=len(order),nodes=len(nodes),
                           minimal=count,deletions=index.deletions[root],
                           first=index.nth(0) if count else None,last=index.nth(count-1) if count else None)
    return record


def build(g,program):
    """完整 program 上的实际四配置。仅生成明文证书，另由外部核验器重算。"""
    limit=sys.getrecursionlimit()
    try:
        sys.setrecursionlimit(max(12000,limit))
        profiles={k:_profile(g,program,k) for k in CONFIGS}
    finally:
        sys.setrecursionlimit(limit)
    return dict(format="minimal-group-zdd-v1",profiles=profiles,
                scope="固定完整命名表的允许输入域，外给条件和生效规则组均可撤。"
                      "upper 按有符号结论列全部合法极小支持，先从外给单项起算，按生效律序扫描到不再变化，再合并拒绝与正反冲突。"
                      "rounds 含最后一轮。order 只列冲突依赖范围内的开关。"
                      "0 为空族，1 仅含空集。nodes 第 i 行是结点 i+2 的变量位置、不取和取的子图号。"
                      "root 为极小冲突族，集合从零编号，先不取再取。deletions 为逐项撤除的位置总数。")
