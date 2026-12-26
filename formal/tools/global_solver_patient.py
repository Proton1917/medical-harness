"""固定普通患者标记后的输入边界。原分书判断、拒绝律和外给域均不改变。

每个 clusters 项为 [保留的原 inputs 下标，被它覆盖的其他原 inputs 下标列表]。
同一旧边界可能被几个新的极小边界覆盖。撤项见证按原下标映射，只有实际改变
的分量另存，取整份模型用 witness。外给域无解与试加同诊设例的结论分开。
"""
from collections import defaultdict
from itertools import chain

from global_closure import accepted, consequences
from global_conflicts import _closure_rows, legal
from global_ledger import require
from global_math import CONFIGS, freeze
from global_program import TOPIC, ordered_codes
from global_replay import emit, invoke
from global_solver_storage import LazyModels, unpack_all
from global_solver_projection import _all_inside,_incidence
from global_solver_options import _options, _structure, search, _fan
import global_solver_derivations as derive

PROOFS=["MedicalHarness.Global.Solver.Patient."+k for k in
        ("restrict_iff","boundary_iff","projected_cover","absorbed","minimal_covered","lift_witness")]


def _raw(g,name):
    row=g["conflicts"][name]
    return unpack_all({name:row},lazy=True)[name] if isinstance(row["models"],dict) else row


def _topic(g):
    found=[i for i,x in enumerate(g["program"]["atoms"]) if x and freeze(x)==TOPIC]
    require(len(found)==1,"普通患者标记必须唯一")
    return found[0]


def _domain(raw,t):
    require(t in raw["external"] and -t not in raw["external"] and raw["uncovered"]==0,
            "患者条件须在已完整核验的外给域中，且不与外给域内其他项直接互斥")


def _boundary(raw,t):
    """原表是包含反链。先含 t 的各项去掉 t 后仍互不包含。
    未含 t 的项只能被前一类覆盖，原来两条未含 t 的边界之间不会产生新包含。"""
    _domain(raw,t)
    projected=[];owners=[];rest=[]
    for i,(j,_) in enumerate(raw["inputs"]):
        xs=raw["cores"][j][0]
        if t in xs:
            projected.append(frozenset(xs)-{t})
            owners.append(i)
        else:
            rest.append(i)
    require(all(projected),"患者背景本身已冲突")
    index=_incidence(projected)
    covering=defaultdict(list)
    retained=set(owners)
    for i in rest:
        facts=raw["cores"][raw["inputs"][i][0]][0]
        hits=_all_inside(frozenset(facts),index,projected)
        if not hits:
            retained.add(i)
        for k in hits:
            covering[owners[k]].append(i)
    return [[i,covering.get(i,[])] for i in sorted(retained)]


def _impact(p,active,t):
    """原模型加上患者条件，只有某一前件可能增加的规则才需要重新判定。"""
    fan=_fan(p["laws"],active)
    changed={t}
    todo=[t]
    rules=set()
    while todo:
        a=todo.pop()
        for j in fan.get(a,()):
            rules.add(j)
            head=p["laws"][j][1]
            if head and head not in changed:
                changed.add(head)
                todo.append(head)
    needed=changed.union(-x for x in changed)
    for j in rules:
        needed.update(p["laws"][j][0])
    return sorted(rules),needed,changed


def _classes(raw,clusters,t,scope):
    """按受影响规则实际可见的整组值去重。旧见证已经具备患者条件时直接沿用。"""
    models=raw["models"]
    parts=[scope.intersection(x) for x in models.extras] if isinstance(models,LazyModels) else None
    classes=defaultdict(list)
    seen=set()
    positions=0
    for i,_ in clusters:
        j,refs=raw["inputs"][i]
        facts=raw["cores"][j][0]
        require(len(facts)==len(refs),("撤项索引缺失",i))
        positions+=len(facts)-(t in facts)
        if t in facts:
            # 原来撤去 t 的那一项不再允许撤；其余见证中 t 一直在场。
            continue
        partial=frozenset(facts)&scope
        for x,ref in zip(facts,refs):
            if ref in seen:
                continue
            seen.add(ref)
            if parts is not None:
                known=(partial-{x})|parts[models.refs[ref]]
            else:
                known=frozenset(models[ref][1])&scope
            if t not in known:
                classes[known].append(ref)
    return classes,positions


def _origin(g,name,t):
    """所有病例共用这一份固定的有向规则表，背景模型只给普通患者标记。"""
    p=g["program"]
    active=list(accepted(p["laws"],name))
    require(active==g["profiles"][name]["active"],("患者试验规则改变",name))
    choices,_,blocks=_options(p,name,active,None)
    _structure(p,active,choices,blocks)
    raw=_raw(g,name)
    rules,scope,changed=_impact(p,active,t)
    _,base=next(_closure_rows(p["laws"],active,[[t]]))
    require(t in base and changed.issuperset(base),("背景判断超出复核范围",name))
    model=search(p["laws"],_fan(p["laws"],active),choices,set(base))
    require(model is not None and legal(p["atoms"],{t}),("固定患者背景无模型",name))
    return raw,active,rules,scope,changed,set(base),sorted(model)


def _profile(g,name,t):
    p=g["program"]
    raw,active,rules,scope,changed,base,model=_origin(g,name,t)
    clusters=_boundary(raw,t)
    classes,count=_classes(raw,clusters,t,scope)
    # 补值只涉及可改变的节点。与背景相同的补值不再逐次存储。
    patches=defaultdict(list)
    rows=_closure_rows(p["laws"],rules,[[t,*k] for k in classes])
    for (initial,extended),refs in zip(rows,classes.values()):
        added=set(extended)-set(initial)-base
        require(added<=changed,"修改了不受患者条件影响的判断")
        if added:patches[ordered_codes(added)].extend(refs)
    return dict(background=model,base=list(ordered_codes(base)),clusters=clusters,
                patches=[[list(xs),sorted(refs)] for xs,refs in sorted(patches.items())],
                summary=dict(original=len(raw["inputs"]),minimal=len(clusters),
                             absorbed=len(raw["inputs"])-len(clusters),deletions=count,
                             with_patient=sum(t in raw["cores"][raw["inputs"][i][0]][0] for i,_ in clusters),
                             affected_rules=len(rules),projections=len(classes)))


def _observation(g,name,t,record):
    """第十三条首支是一个已有完整前件。另查哪些患者边界在该输入内真正命中。"""
    p=g["program"]
    raw=g["conflicts"][name]
    key="WB02B.19@1"
    active=set(g["profiles"][name]["active"])
    js=[j for j in g["citations"][key]["laws"] if j in active and p["laws"][j][3].get(key,0)&
        (1<<CONFIGS.index(name)) and p["laws"][j][2] in ("direct","existence","record")]
    require(js,("第十三条首支没有生效前件",name))
    out=[]
    for j in js:
        given=set(p["laws"][j][0])
        with_patient=given|{t}
        original=[]
        fixed=[]
        for i,(proof,_) in enumerate(raw["inputs"]):
            if given.issuperset(raw["cores"][proof][0]):original.append(i)
        for i,_ in record["clusters"]:
            if with_patient.issuperset(raw["cores"][raw["inputs"][i][0]][0]):
                fixed.append(i)
        require(given<=set(raw["external"]) and legal(p["atoms"],with_patient),("输入域变化",key))
        # 取该条前件的全部子集，直接跑同一张规则表，独立对照补患者前后的边界命中。
        subsets=[set()]
        for a in sorted(given):
            subsets.extend([xs|{a} for xs in subsets])
        checks=subsets+[xs|{t} for xs in subsets]
        _,_,bad=consequences(p["laws"],active,checks)
        for n,xs in enumerate(checks):
            candidates=original if n<len(subsets) else fixed
            covered=any(xs.issuperset(raw["cores"][raw["inputs"][i][0]][0]) for i in candidates)
            require(covered==(n in bad),("第十三条前件子集的实际判定与边界不符",name,n))
        out.append(dict(source=key,law=j,original=original,patient=fixed))
    return out


def _queries(search,t):
    ids=search.ids
    wet=ids["patient_class","damp_patient"]
    heart=ids["class","NJ16","心"]
    triple=[ids["class","SH","阳明"],ids["class","WB","阳明温病"],heart]
    pulse,=search.producers[heart]
    extras=set(search.laws[pulse][0])-search.external
    require(all(-x in search.external and search.p["atoms"][x][0] in ("observed","exam")
                for x in extras),"不得用归属标签补足假令观察")
    result={
        "三系同诊":search.one(triple,required=[t]),
        "三系同诊设例":search.one(triple,extras,required=[t]),
    }
    for mode,title in (("advised","宜发汗"),("permitted","可发汗"),("forbidden","禁发汗")):
        goal=ids[mode,"act","induced_sweating"]
        result[title]=search.one([goal],required=[t])
        result["湿家"+title]=search.one([goal],required=[t,wet])
    return result


def _supports(g,t):
    search=derive.Search(g)
    plan=search.solve(_queries(search,t))
    # 不重复保存每一列共同的常量、已给输入、从输入已知的判断。
    common=set(plan["fixed"])|{t}
    require(all(common<=set(xs) for xs in plan["inputs"]),"试验遗漏固定患者")
    additions={}
    refs=[]
    for facts,model in zip(plan["inputs"],plan.pop("model")):
        known=set(facts)
        extra=tuple(x for x in model if x not in known)
        refs.append(additions.setdefault(extra,len(additions)))
    plan["inputs"]=[[a for a in xs if a not in common] for xs in plan["inputs"]]
    plan.update(additions=list(map(list,additions)),refs=refs)
    return plan


def _unpack(plan,t):
    failed={e["input"] for e in plan["bad"]}
    inputs=[list(ordered_codes([t,*plan["fixed"],*xs])) for xs in plan["inputs"]]
    additions=plan["additions"]
    refs=plan["refs"]
    require(len(refs)==len(inputs) and set(refs)==set(range(len(additions))),"补入列缺号")
    models=[[] if i in failed else sorted(xs+additions[refs[i]]) for i,xs in enumerate(inputs)]
    return dict(plan,inputs=inputs,model=models)


def build(g):
    t=_topic(g)
    records={}
    for name in CONFIGS:
        row=_profile(g,name,t)
        row["case"]=_observation(g,name,t,row)
        records[name]=row
    return dict(topic=t,profiles=records,derivations=_supports(g,t),proofs=PROOFS,
                scope="各读法仅对原有向理论及允许外给域固定患者条件。其他前件不改，未判定所有病例现实可见。"
                      "充分输入另按有据联合的共同参数复算，十六难假令增补单列。")


def _check_cover(raw,t,record):
    """从新边界反查每个旧边界。原边界是反链，新边界亦不得互相包含。"""
    _domain(raw,t)
    originals=[frozenset(raw["cores"][i][0])-{t} for i,_ in raw["inputs"]]
    clusters=record["clusters"]
    ids=[i for i,_ in clusters]
    require(ids==sorted(set(ids)) and all(type(i) is int and 0<=i<len(originals) for i in ids),
            "患者边界编号不符")
    new=[originals[i] for i in ids]
    require(all(new),"患者单给即矛盾")
    hosts=defaultdict(set)
    for i,rest in clusters:
        require(rest==sorted(set(rest)) and all(type(j) is int and 0<=j<len(originals) and i!=j for j in rest),
                "来源簇重复或越界")
        for j in [i,*rest]:hosts[j].add(i)
    require(len(hosts)==len(originals),"有原边界未投影")
    index=_incidence(new)
    retained=set(ids)
    for j,facts in enumerate(originals):
        # 保留项之间若有真包含，加回 t 后会违反原极小性；
        # 唯一还可能的严格覆盖来自原先含 t 的边界。
        if j in retained:
            require(hosts[j]=={j},"保留项仍被其他组覆盖")
        hit={ids[k] for k in _all_inside(facts,index,new)}
        require(hit==hosts[j],("边界未完整回指",j))


def _verification(g,name,t,record):
    """旧判据已逐删验证全表，复验只需检验可能被本次补值改变的前件及正反项。"""
    raw,active,rules,scope,changed,base,model=_origin(g,name,t)
    require(record["background"]==model and set(record["base"])==base,"患者背景模型改变")
    _check_cover(raw,t,record)
    require(record["case"]==_observation(g,name,t,record),"第十三条落点与原表不符")
    classes,count=_classes(raw,record["clusters"],t,scope)
    extra={}
    for delta,refs in record["patches"]:
        require(delta and set(delta)<=changed-base and list(ordered_codes(delta))==delta and refs,
                "无效增量")
        for i in refs:
            require(type(i) is int and i not in extra,"一份见证使用多份增量")
            extra[i]=set(delta)
    inputs,models=[],[]
    for key,refs in classes.items():
        diff=extra.get(refs[0],set())
        for ref in refs:
            require(extra.pop(ref,set())==diff,"同一前件投影补值不一致")
        inputs.append(list(ordered_codes(key|{t})))
        full=key|base|diff
        require(not diff.intersection(key) and not any(-a in full for a in full),
                "新见证有正反项或重复补值")
        models.append(sorted(full))
    require(not extra,"无对应撤项的额外见证")
    # 生成用整数位列，核验独立用病例号集合。每个受影响的输出均须与最小闭包相同。
    live,_,bad=consequences(g["program"]["laws"],rules,inputs)
    require(not bad,"患者投影有未解决的冲突")
    expected=[[] for _ in inputs]
    for a,indices in live.items():
        for i in indices:expected[i].append(a)
    require(all(sorted(xs)==ys for xs,ys in zip(expected,models)),"患者撤项不符合闭包")
    with_t=sum(t in raw["cores"][raw["inputs"][i][0]][0] for i,_ in record["clusters"])
    require(record["summary"]==dict(original=len(raw["inputs"]),minimal=len(record["clusters"]),
                absorbed=len(raw["inputs"])-len(record["clusters"]),deletions=count,
                with_patient=with_t,affected_rules=len(rules),projections=len(classes)),"投影计数不符")
    yield dict(g["program"],inputs=[[t]]),dict(active=active,model=[model],bad=[]),None
    if inputs and rules:
        yield dict(g["program"],inputs=inputs),dict(active=rules,model=models,bad=[]),None


def verify(g):
    controls()
    data=g["patient_projection"]
    t=_topic(g)
    require(t==data["topic"] and set(data["profiles"])==set(CONFIGS) and data["proofs"]==PROOFS,
            "固定患者条件或配置不符")
    for name,record in data["profiles"].items():
        list(_verification(g,name,t,record))
    plan=_unpack(data["derivations"],t)
    require(data["derivations"]==_supports(g,t),"充分输入、合法性或撤项模型发生改变")
    derive._verify(g,plan,derive.Search(g))
    return {k:r["summary"] for k,r in data["profiles"].items()}


def replay(g):
    data=g["patient_projection"]
    t=data["topic"]
    jobs=list(chain.from_iterable(_verification(g,k,t,row) for k,row in data["profiles"].items()))
    print(invoke(["--run","Replay.lean"],emit(jobs),len(jobs)),flush=True)
    derive.replay(g,_unpack(data["derivations"],t))


def witness(g,name,index,omit):
    """按原 inputs 下标和有符号撤项编号取完整赋值，含真析取的可取成员。"""
    data=g["patient_projection"]
    t=data["topic"]
    rec=data["profiles"][name]
    raw=_raw(g,name)
    require(type(omit) is int and type(index) is int and omit!=t and
            index in {i for i,_ in rec["clusters"]},"不能撤固定患者或使用非极小旧边界")
    j,refs=raw["inputs"][index]
    values=raw["cores"][j][0]
    require(omit in values,"撤项不在该边界")
    ref=refs[values.index(omit)]
    before,old=raw["models"][ref]
    require(set(before)==set(values)-{omit},"原逐删见证与撤项不符")
    delta=next((xs for xs,ids in rec["patches"] if ref in ids),[])
    given=set(before)|{t}
    full=set(old).union(rec["base"],delta)
    p=g["program"]
    active=g["profiles"][name]["active"]
    result=search(p["laws"],_fan(p["laws"],active),_options(p,name,active,None)[0],full)
    require(result and given<=result and not any(-a in result for a in result) and
            all(not result.issuperset(p["laws"][k][0]) or p["laws"][k][1] in result for k in active),
            "完整撤项见证错误")
    return dict(input=list(ordered_codes(given)),model=sorted(result),previous=ref)


def controls():
    """两条新极小边界可同时覆盖同一旧边界；第三条应当保留。"""
    from controls import reject
    sample=dict(external=[1,2,3,4,5],uncovered=0,
                cores=[[[1,2],[]],[[1,3],[]],[[2,3],[]],[[4,5],[]]],
                inputs=[[i,[]] for i in range(4)])
    t=1
    wanted=[[0,[2]],[1,[2]],[3,[]]]
    require(_boundary(sample,t)==wanted,"多个吸收关系未保存")
    _check_cover(sample,t,dict(clusters=wanted))
    reject(lambda:_check_cover(sample,t,dict(clusters=[[0,[]],[1,[2]],[3,[]]])),"漏掉第二条覆盖")
    reject(lambda:_check_cover(sample,t,dict(clusters=[[0,[]],[1,[]],[2,[]],[3,[]]])),"保留非极小项")
    reject(lambda:_check_cover(sample,t,dict(clusters=wanted[:2])),"遗漏原反证")
    reject(lambda:_boundary(dict(sample,external=[1,-1]),t),"外给域互斥性改变")
    reject(lambda:_check_cover(dict(sample,external=[2,3,4,5]),t,dict(clusters=wanted)),"遗漏患者域")
