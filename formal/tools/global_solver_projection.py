"""从已证的语义组极小冲突投影到固定全部规则后的输入边界。

families[i] 依次为同一输入族的语义组核心号、所含固定边界号、撤项表号和示例。
边界号指向 conflicts[配置].inputs。撤项表的元素为本族输入（按原子绝对值排序）
中应撤去的位置，各下标从零起。只改变试验输入，任何原规则、传本或允许域均不变。
"""
from collections import Counter, defaultdict
from itertools import chain
from global_ledger import require
from global_math import CONFIGS
from global_program import ordered_codes
from global_conflicts import _closure_rows
from global_solver_options import _options, search, _fan
from global_replay import invoke, emit


def _sets(g, name):
    raw=g["conflicts"][name]
    external=set(raw["external"])
    groups=[tuple(sorted(x for x in keys if x in external)) for keys,_,_ in g["provenance"][name]["cores"]]
    boundaries=[frozenset(raw["cores"][i][0]) for i,_ in raw["inputs"]]
    require(all(groups) and all(boundaries) and len(set(boundaries))==len(boundaries)
            and {tuple(sorted(b)) for b in boundaries} <= set(groups), "固定极小输入必须有恰好投影到它的组极小冲突")
    return groups,boundaries


def _incidence(boundaries):
    """每层用当前桶中最少出现的必要项分桶。所有成员都含的项先整体判断。"""
    def split(ids):
        if len(ids)<=12:return ids
        freq=Counter(a for i in ids for a in boundaries[i])
        shared=frozenset(a for a,n in freq.items() if n==len(ids))
        buckets=defaultdict(list)
        for i in ids:
            rest=boundaries[i]-shared
            if not rest:return ids
            buckets[min(rest,key=freq.__getitem__)].append(i)
        return shared,{a:split(rows) for a,rows in buckets.items()}
    root=split(list(range(len(boundaries))))
    del split
    return root


def _all_inside(facts,index,boundaries):
    hits=[]
    pending=[index]
    while pending:
        branch=pending.pop()
        if isinstance(branch,list):
            hits.extend(i for i in branch if boundaries[i]<=facts)
        else:
            shared,buckets=branch
            if shared<=facts:
                for x in facts:
                    child=buckets.get(x)
                    if child is not None:pending.append(child)
    return sorted(hits)


def _verification_index(boundaries):
    """核验方单独按全表频次排列每条边界。以共同前缀组织候选，不依赖生成方的分桶。"""
    freq=Counter(chain.from_iterable(boundaries))
    paths=[sorted(b,key=lambda a:(freq[a],-a)) for b in boundaries]
    def index(ids,depth):
        if len(ids)<=16:return ids
        tree=defaultdict(list)
        for i in ids:
            if depth==len(paths[i]):return ids
            tree[paths[i][depth]].append(i)
        return {a:index(items,depth+1) for a,items in tree.items()}
    root=index(range(len(paths)),0)
    del index,paths
    def lookup(facts):
        result=[]
        stack=[root]
        while stack:
            branch=stack.pop()
            if isinstance(branch,dict):
                for a in facts:
                    child=branch.get(a)
                    if child is not None:stack.append(child)
            else:
                for i in branch:
                    if boundaries[i].issubset(facts):result.append(i)
        return sorted(result)
    return lookup


def _repairs(edges):
    """对输入同时命中的全部极小边界求包含极小的击中集。"""
    current=[frozenset()]
    for edge in edges:
        candidates=set()
        for old in current:
            if old & edge:
                candidates.add(old)
            else:
                candidates.update(old|{x} for x in edge)
        current=[]
        for key in sorted(candidates,key=len):
            if not any(a<=key for a in current):
                current.append(key)
    return sorted(map(sorted,current),key=lambda r:(len(r),r))


def _check_repairs(edges,repairs):
    """独立检查充分、必要和穷尽。递归寻找尚未被解集覆盖的击中集。"""
    all_sets=[frozenset(r) for r in repairs]
    require(len(set(all_sets))==len(all_sets) and repairs==sorted(map(sorted,all_sets),key=lambda r:(len(r),r)),
            "撤项集合重复或未规范排序")
    for s in all_sets:
        require(all(s & b for b in edges) and all(any(s & b=={x} for b in edges) for x in s),
                "撤项后仍含冲突或撤项不极小")
    def covered(picked):
        if any(s<=picked for s in all_sets):return True
        edge=next((b for b in edges if not b & picked),None)
        return edge is not None and all(covered(picked|{x}) for x in edge)
    require(covered(set()),"漏掉了另一种包含极小撤法")


def _shape(facts, edges):
    pos={a:i for i,a in enumerate(ordered_codes(facts))}
    return tuple(sorted(tuple(sorted(pos[a] for a in b)) for b in edges))


def _remainder(facts,drop):
    positions=set(drop)
    return [a for n,a in enumerate(ordered_codes(facts)) if n not in positions]


def _examples(solutions):
    # 最短撤法给一例。若还有分头击中多条边界的极小方案，另给一个共同见证。
    other=next((j for j,r in enumerate(solutions) if len(r)>1),0)
    return [0,other] if other else [0]


def _witnesses(g,name,inputs):
    p=g["program"]
    active=g["profiles"][name]["active"]
    options=_options(p,name,active,None)[0]
    fan=_fan(p["laws"],active)
    # 按输入序取完整最小闭包。析取搜索沿用原顺序，补入表按首次见到的次序编号。
    for facts,row in _closure_rows(p["laws"],active,inputs):
        model=search(p["laws"],fan,options,set(row))
        require(model is not None,("共同撤项后无法满足析取",name))
        yield facts,sorted(model)


def _audit(g,name,inputs,models):
    p=g["program"]
    active=g["profiles"][name]["active"]
    options=_options(p,name,active,None)[0]
    require(len(inputs)==len(models),"共同撤项见证数目不符")
    # 分段建立反向索引，每段仍检查全表及全部析取。各段病例之间没有传播。
    for start in range(0,len(inputs),32768):
        column=defaultdict(set)
        for i in range(start,min(start+32768,len(inputs))):
            facts,model=inputs[i],models[i]
            m=set(model)
            require(len(m)==len(model) and m.issuperset(facts) and
                    all(type(x) is int and 0<abs(x)<len(p["atoms"]) and -x not in m for x in m),
                    ("共同撤项输入丢失或正反冲突",name,i))
            for x in m:column[x].add(i)
        for j in active:
            body,head=p["laws"][j][:2]
            require(body and set.intersection(*(column[x] for x in body))<=column[head],
                    ("撤项后全表仍有冲突",name,j))
        for opt in options.values():
            require(column[opt["trigger"]]<=set().union(*(column[x]-column[y] for x,y in opt["members"])),
                    ("撤项后析取未取成员",opt["source"]))


def _profile(g, name):
    groups,boundaries=_sets(g,name)
    index=_incidence(boundaries)
    same=defaultdict(list)
    for i,facts in enumerate(groups):
        same[facts].append(i)
    families=[]
    schemes={}
    repairs=[]
    inputs=[]
    group_count=len(groups)
    del groups
    for labels,ids in same.items():
        facts=frozenset(labels)
        hits=_all_inside(facts,index,boundaries)
        require(hits, ("冲突组未落到固定边界",name,ids))
        shape=_shape(facts,[boundaries[i] for i in hits])
        if shape not in schemes:
            schemes[shape]=len(repairs)
            repairs.append(_repairs(tuple(map(frozenset,shape))))
        rule=schemes[shape]
        samples=[]
        if facts!=boundaries[hits[0]]:
            for choice in _examples(repairs[rule]):
                inputs.append(_remainder(facts,repairs[rule][choice]))
                samples.append([choice,len(inputs)-1])
        # 边界本身的所有撤法已有完整见证，沿原表编号取回。
        families.append([ids,hits,rule,samples])
    fixed=len(boundaries)
    del same,index,boundaries
    models=_witnesses(g,name,inputs)
    deltas={}
    for ids,hits,rule,samples in families:
        for sample in samples:
            n=sample[1]
            facts,model=next(models)
            require(facts==inputs[n],"共同撤项见证顺序不符")
            supplied=set(facts)
            values=tuple(x for x in model if x not in supplied)
            sample[1]=deltas.setdefault(values,len(deltas))
    require(next(models,None) is None,"共同撤项还有未分配见证")
    stats=dict(groups=group_count,families=len(families),fixed=fixed,
               multiplicity=dict(Counter(str(len(x[1])) for x in families)),
               solutions=sum(len(repairs[i]) for _,_,i,_ in families),
               samples=len(inputs))
    return dict(families=families,repairs=repairs,additions=list(map(list,deltas)),summary=stats)


def build(g):
    return dict(profiles={k:_profile(g,k) for k in CONFIGS},
        scope="各配置分别固定全部生效规则。仅在该语义组所要求的外给输入上撤项，不反置、不删规则。"
              "以包含关系取极小，不据此裁定应当舍弃哪条依据。未改变预先声明的允许域。",
        proof="MedicalHarness.Global.Solver.Provenance.fixed_rules")


def _verify_profile(g,name,data):
    groups,boundaries=_sets(g,name)
    fixed=g["conflicts"][name]
    records=data["families"]
    used,seen,shape_ids,extra=set(),set(),{},set()
    inputs,models=[],[]
    lookup=_verification_index(boundaries)
    multiplicity=Counter()
    count=0
    for ids,hits,j,samples in records:
        require(ids and all(type(i) is int and 0<=i<len(groups) for i in ids),"冲突组越界")
        labels=groups[ids[0]]
        facts=frozenset(labels)
        require(labels not in seen and all(groups[i]==labels for i in ids)
                and len(ids)==len(set(ids)) and not used.intersection(ids),"输入族遗漏、拆分或错并")
        used.update(ids)
        seen.add(labels)
        relevant=lookup(facts)
        require(hits==relevant and hits,"投影没有覆盖全部边界")
        multiplicity[str(len(hits))]+=1
        shape=_shape(facts,[boundaries[i] for i in hits])
        require(type(j) is int and 0<=j<len(data["repairs"]),"撤项表越界")
        strategies=data["repairs"][j]
        if shape not in shape_ids:
            _check_repairs(tuple(map(frozenset,shape)),strategies)
            shape_ids[shape]=j
        require(j==shape_ids[shape],"同一撤项表重复或错位")
        count+=len(strategies)
        if facts==boundaries[hits[0]]:
            require(len(hits)==1 and not samples and
                    len(strategies)==len(fixed["inputs"][hits[0]][1]),"单边界见证不全")
        else:
            require([k for k,_ in samples]==_examples(strategies),"缺少共同撤项的见证")
            for k,idx in samples:
                require(type(idx) is int and 0<=idx<len(data["additions"]),"共同模型引用越界")
                remaining=_remainder(facts,strategies[k])
                inputs.append(remaining)
                models.append(sorted(remaining+data["additions"][idx]))
                extra.add(idx)
    require(used==set(range(len(groups))) and set(shape_ids.values())==set(range(len(data["repairs"])))
            and extra==set(range(len(data["additions"]))),"遗漏投影或冗余记录")
    require(data["summary"]==dict(groups=len(groups),families=len(records),fixed=len(boundaries),
            multiplicity=dict(multiplicity),solutions=count,samples=len(inputs)),"投影计数错误")
    del groups,boundaries,lookup,used,seen
    _audit(g,name,inputs,models)
    return inputs,models


def verify(g):
    controls()
    p=g["conflict_projection"]["profiles"]
    require(set(p)==set(CONFIGS),"投影缺少配置")
    for k,v in p.items():
        _verify_profile(g,k,v)
    return True


def _expanded(g,name,data):
    """按已核验的输入族及撤项次序重建样例，跳过复用固定输入表的撤项。"""
    external=set(g["conflicts"][name]["external"])
    cores=g["provenance"][name]["cores"]
    inputs,models=[],[]
    for ids,_,j,samples in data["families"]:
        if not samples:continue
        facts=[a for a in cores[ids[0]][0] if a in external]
        for k,idx in samples:
            remaining=_remainder(facts,data["repairs"][j][k])
            inputs.append(remaining)
            models.append(sorted(remaining+data["additions"][idx]))
    require(len(inputs)==data["summary"]["samples"],"回放样例数不符")
    return inputs,models


def replay(g,*,reviewed=False):
    """同一轮已执行 verify 时仅还原回放样例。独立入口先复核全部投影。"""
    blocks=[]
    for k,data in g["conflict_projection"]["profiles"].items():
        inputs,models=(_expanded if reviewed else _verify_profile)(g,k,data)
        if inputs:
            blocks.append((dict(g["program"],inputs=inputs),
                           dict(active=g["profiles"][k]["active"],model=models,bad=[]),None))
    if blocks:
        print(invoke(["--run","Replay.lean"],emit(blocks),len(blocks)),flush=True)


def explain(g,profile,group_id):
    """将一份组极小反证还原到输入族。位号转成有符号原子，模型另附适用撤法。"""
    data=g["conflict_projection"]["profiles"][profile]
    fixed=g["conflicts"][profile]
    cores=g["provenance"][profile]["cores"]
    require(type(group_id) is int and 0<=group_id<len(cores),"语义组编号越界")
    keys=cores[group_id][0]
    facts=ordered_codes(set(keys).intersection(fixed["external"]))
    members,hits,j,samples=next(row for row in data["families"] if group_id in row[0])
    boundaries=[fixed["inputs"][i][0] for i in hits]
    edges=[fixed["cores"][n][0] for n in boundaries]
    strategies=[[facts[i] for i in solution] for solution in data["repairs"][j]]
    examples=[]
    if samples:
        for k,idx in samples:
            rest=sorted(set(facts)-set(strategies[k]),key=abs)
            examples.append(dict(drop=strategies[k],inputs=rest,
                                 model=sorted(rest+data["additions"][idx],key=abs)))
    else:
        # 已是固定极小输入时，原表逐一撤项的全部见证可直接复用。
        models=fixed["models"]
        for a,n in zip(edges[0],fixed["inputs"][hits[0]][1]):
            rest=[x for x in edges[0] if x!=a]
            if not isinstance(models,dict):
                require(rest==models[n][0],"原始撤项位置不符")
                model=models[n][1]
            else:
                from global_solver_storage import FORMAT
                require(models["format"]==FORMAT,"未知存储版")
                parts=models["additions"][models["refs"][n]]
                extra=chain.from_iterable(models["components"][p] for p in parts)
                model=sorted([*rest,*extra],key=abs)
            examples.append(dict(drop=[a],inputs=rest,model=model))
    return dict(group=group_id,shared=members,inputs=list(facts),boundary_indices=hits,
                cores=boundaries,edges=edges,repairs=strategies,examples=examples)


def controls():
    """两条冲突共享一项，另有分别撤去两项的极小方案。"""
    from controls import reject
    edges=(frozenset([0,1]),frozenset([1,2]))
    solutions=_repairs(edges)
    require(solutions==[[1],[0,2]],"极小不等于项数最少")
    _check_repairs(edges,solutions)
    reject(lambda:_check_repairs(edges,[[1]]),"漏联合撤项")
    reject(lambda:_check_repairs(edges,[[0],[1]]),"只解第一条冲突")
    reject(lambda:_check_repairs(edges,[[1],[0,1],[0,2]]),"非极小撤项")
    # 分桶与独立核验的前缀索引均须与直接枚举一致，含重复、真包含、负项和空交。
    bounds=[frozenset({-1,2+i,20+j}) for i in range(8) for j in range(6)]
    bounds.extend([bounds[0],frozenset({-1,2})])
    tree=_incidence(bounds)
    lookup=_verification_index(bounds)
    for case in (set(),{-1,2},{2,20},{-1,2,20,22},{-1,4,5,6,21,22,23}):
        expected=[i for i,b in enumerate(bounds) if b<=case]
        require(_all_inside(case,tree,bounds)==lookup(case)==expected,"边界索引与逐条枚举不符")
