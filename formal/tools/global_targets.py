"""按完整表中实际相撞的判断及对象对整组冲突作索引。一个选择可有多个拒绝目标。"""
import json
import sys
from collections import defaultdict
from functools import lru_cache

from global_math import CONFIGS,freeze
from global_ledger import require
from global_solver_provenance import grouping
from global_conflicts import relevant
from global_disputes import _goal
from global_solver_families import Index,_ZDD
from global_family_check import identified
from global_named import joined

LABELS={"norm":"同一处置","options":"析取全部受阻","order":"次序","name":"病类归属",
        "property":"同项肯否","amount":"经量同值","taste":"味所走","post":"次日资格","taxonomy":"跨书互斥"}


def _one(g,p,cfg):
    r=g["families"]["profiles"][cfg]
    ix=Index(r)
    d=_ZDD(ix.order)
    for i,(v,a,b) in enumerate(ix.nodes,2):
        require(d.node(v,a,b)==i,"证书节点重复或次序改变")
    upper=dict(r["upper"])
    active,groups,owners,_=grouping(p,cfg,g["citations"])
    _,signs,_,cone=relevant(p["laws"],active)
    families=defaultdict(int)
    def add(key,seed,terms):
        for x in terms:
            seed=d.product(seed,upper[x])
            if not seed:return
        families[key]=d.union(families[key],seed)
        d.trim()
    for j in cone:
        body,h,*_=p["laws"][j]
        if h:continue
        seed=0
        for k in owners[j]:seed=d.union(seed,d.single(k))
        add(_goal(p,[j],[]),seed,body)
    for x in signs:
        a=p["atoms"][x]
        reason={"common_amount":"amount","eligible":"post","class":"name"}.get(a[0],"property")
        add((reason,freeze(a)),1,[x,-x])
    # 已核极小族中的成员全都合法。与非法条件相遇的超集不会选中任何合法成员。
    @lru_cache(None)
    def count(root):
        if root<2:return root
        return count(d.lo[root])+count(d.hi[root])
    def first(root):
        keys=[]
        while root>1:
            if d.lo[root]:root=d.lo[root]
            else:
                keys.append(ix.order[d.var[root]])
                root=d.hi[root]
        require(root==1,"无示例")
        return keys
    uncovered=ix.root
    data=[]
    refs=dict(g["families"]["ledger"][cfg]["paths"])
    for (reason,args),term in sorted(families.items(),key=lambda x:repr(x[0])):
        without=d.without(ix.root,term)
        n=count(ix.root)-count(without)
        if not n:continue
        chosen=d.without(ix.root,without)
        require(count(chosen)==n,"同一极小族相对补集有误")
        uncovered=d.without(uncovered,term)
        keys=first(chosen)
        i=ix.rank(keys)
        require(i is not None and all(k in groups or k<len(p["atoms"]) for k in keys),"示例组不可回查")
        witness=identified(g,p,cfg,ix,i,all_deletions=False)
        sources=sorted({k for j in witness["steps"] for k in refs[j]})
        data.append([cfg,reason,LABELS[reason],json.dumps(args,ensure_ascii=False,separators=(",",":")),
                     n,i,",".join(sources),g["disputes"]["reasoning"][reason]])
        d.trim()
    require(uncovered==0 and sum(z[4] for z in data)>=ix.counts[ix.root],"仍有未归目标的极小组")
    count.cache_clear()
    return data


def collect(g):
    p=joined(g)["program"]
    prior=sys.getrecursionlimit()
    try:
        sys.setrecursionlimit(max(prior,12000))
        return {cfg:_one(g,p,cfg) for cfg in CONFIGS}
    finally:
        sys.setrecursionlimit(prior)


def render(data):
    head="配置\t目标类型\t判断\t目标参数\t命中的整组极小集\t一例组号\t该组实际推导的来源分项\t作用范围"
    rows=[head]
    for cfg in CONFIGS:
        for values in data[cfg]:
            require(all("\t" not in str(v) and "\n" not in str(v) for v in values),"非法制表符")
            rows.append("\t".join(map(str,values)))
    return "\n".join(rows)+"\n"
