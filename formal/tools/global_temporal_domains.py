"""从实际命题、规则和已验列回读时间。时序标记本身不证明同指或实际发生。
对齐是另给的条件。日差、日序、连续覆盖和未明时标分别处理。
"""
from collections import Counter,defaultdict
from global_ledger import require
from global_math import CONFIGS,freeze
from global_program import phase,norm

_PROOFS=["MedicalHarness.Global.Interpretation.TemporalDomains."+name for name in (
    "strict_iff","offset_iff","translation","unfixed_origin","path_bound","cycle_conflict",
    "reverse_iff","separate_episodes","ordinal_gap","discrete_days","span_iff","point_insufficient")]
_CLASSES={op:family for family,ops in {
    "ordinal":"day_number day_in day_index day_choice course_day",
    "gap":"day_gap day_offset elapsed",
    "duration":"duration span",
    "continuous":"sustained persists throughout",
    "range":"interval interval_after time_range",
    "order":"before after relative_order sequence ordinal priority",
    "calendar":"calendar cycle season season_in one_of year_branch lunar_day lunar_phase solar_term month month_number month_in day_stem qi_phase qi_range period next_season recurring",
    "count":"breaths clepsydra stations circuits age",
    "repeat":"repeat dose_number after_course after_wait",
    "point":"at simultaneous occasional onset immediate day_period stage respiration",
    "marker":"day_marker phase relative"
}.items() for op in ops.split()}
_PRIMARY={"direct","record","existence"}


def _nat(v):
    return type(v) is int and v>=0


def classify(t):
    """记录时钟种类、需要的原点及能否比较。没有参照的量只作原样约束。"""
    op=t["op"]
    family=_CLASSES.get(op,"marker")
    anchor=t.get("anchor",t.get("reference"))
    if op=="day_gap":anchor=anchor or t.get("first") or t.get("event")
    if family=="ordinal":
        days=t.get("days",t.get("choices",[t.get("day",t.get("value"))]))
        require(days and all(_nat(n) and n for n in days),"日序须为正整数")
        require(len(set(days))==len(days),("重复日位",t))
        # day_in 是析取，不把三五日补成三至五日。
        detail=("discrete" if len(days)>1 else "point")
    elif family=="gap":
        days=t.get("days",t.get("count",t.get("value")))
        require(_nat(days) and ("count" not in t or t["count"]==days),("日差不一致",t))
        if "persists" in t:
            p=t["persists"]
            require(p["days"]==days and p["through_step"]==t["step"] and
                    p["from_step"]+1==p["through_step"],("末传持续不已",t))
        detail="lower" if op=="elapsed" and t.get("comparison")=="ge" else "exact"
    elif family=="order" and "second" in t:
        require(t.get("first") and t["first"]!=t["second"],("同事件自反",t))
        detail="paired"
    elif family=="duration":
        if "amount" in t:
            q=t["amount"]
            require(q["dimension"]=="time" and _nat(q["numerator"]) and
                    _nat(q["denominator"]) and q["denominator"]>0,t)
        detail="length"
    elif family=="continuous":
        detail="coverage" if _nat(t.get("duration")) else "unspecified_length"
    elif op=="interval":
        require(("start" in t or "end" in t) and
                ("start" not in t or "end" not in t or t["start"]<=t["end"]),t)
        detail="bounded" if "start" in t and "end" in t else "one_sided"
    elif op=="recurring":
        require(t["repetitions"]*t["duration_days"]==t["total_days"],t)
        detail="repeated"
    elif op=="qi_phase":
        require(0<t["index"]<=t["period"],t)
        detail="cycle"
    elif family=="marker":detail="literal"
    else:detail=op
    if anchor=="unspecified":anchor=None
    return [family,detail,anchor]


def certificate(edges):
    """边 (x,y,d) 表示 y 至少在 x 加 d 处。返回全赋值或一条严格正权闭路。"""
    nodes=sorted({v for a,b,_ in edges for v in (a,b)})
    require(nodes and all(type(d) is int for _,_,d in edges),"时间约束必须使用同一整数格")
    at=dict.fromkeys(nodes,0)
    parent={}
    for _ in nodes:
        last=None
        for j,(a,b,d) in enumerate(edges):
            if at[b]<at[a]+d:
                at[b]=at[a]+d
                parent[b]=j
                last=b
        if last is None:return dict(clock=at)
    for _ in nodes:last=edges[parent[last]][0]
    end=last
    cycle=[]
    while True:
        j=parent[last];cycle.append(j)
        last=edges[j][0]
        if last==end:break
        require(len(cycle)<=len(nodes),"非闭路")
    return dict(cycle=cycle[::-1])


def check_certificate(edges,cert):
    if "clock" in cert:
        require(set(cert)=={"clock"} and all(type(t) is int for t in cert["clock"].values()) and
                all(cert["clock"][b]>=cert["clock"][a]+d for a,b,d in edges),"时标回代不符")
    else:
        require(set(cert)=={"cycle"} and cert["cycle"] and all(
            _nat(j) and j<len(edges) for j in cert["cycle"]),"闭路编号越界")
        path=[edges[j] for j in cert["cycle"]]
        require(all(x[1]==y[0] for x,y in zip(path,path[1:]+path[:1])) and
                sum(x[2] for x in path)>0,"闭路没有产生严格冲突")
    return True


def _form(g,k,n):
    branch="original" if n==0 else "selected"
    return g["parameters"].get(k,{}).get(branch,g["formulae"][g["citations"][k]["formula"]])


def _token(x):
    if isinstance(x,(tuple,list)):return tuple(_token(y) for y in x)
    return freeze(x)


# 这些时间成分由同组后件的合成前件承载。只取该组中实际记录的字面证据。
_PARTS={
    "JG10.41@2":["发则白汗出"],"JG10.41@3":["发则白汗出","手足厥冷"],
    "JG21.15@2":["产后七八日"],"JG22.2@1":["七八日续来寒热"],"JG22.3@4":["暮则谵语如见鬼状"],
    "WB02J.1@7":[("before","身痛","心下亦痛")],"WB02J.1@8":[("before","身痛","心下亦痛")],
    "WB02K.53@3":["久延"],"WB03A.15@1":["汗下后"],"WB03A.26@1":["下后"],
    "WB03C.21@1":["温病七八日以后"],"WB03D.15@2":["十余日不解"],
    "WB03D.21@1":["温病愈后"],"WB03D.31@1":["温病解后"],"WB03D.34@1":["温病愈后"],
    "WB03D.39@1":["温病愈后","一月至一年"],"WB03D.39@9":["病后"],
    "WB03F.5@1":["湿久不治"],"WB03F.10@1":["湿久"],"WB03G.2@1":["湿温久羁"],
    "WB03G.12@1":["浊湿久留"],"WB03G.33@1":["久而不愈"],"WB03G.33@6":["发时不渴"],
    "WB03G.38@1":["日久不已"],"WB03H.45@1":["休息痢经年不愈"]
}


def _slot(g,k,n,f):
    """逐个分支核对时间在前件或后件的实际位置。结果可通过单独的 timing 明列。"""
    p=g["program"]
    t,role=f["time"],f["time_role"]
    cite=g["citations"][k]
    use=cite["use"]
    kind=use if isinstance(use,str) else use[n]
    js=[j for j in cite.get("laws",()) if p["laws"][j][3][k]&(1<<n)]
    primary=[j for j in js if p["laws"][j][2] in _PRIMARY]
    if not primary:return "inactive",[],[]
    step=t["op"]=="before" and "second" in t
    marker=("before",norm(t["first"]),norm(t["second"])) if step else ("time",phase(t))
    def position(j):
        body=p["laws"][j][0]
        if t.get("state") and t["op"]=="phase":
            return [a for a in body if (a>0)==t["positive"] and
                    _token(p["atoms"][abs(a)])==("observed",norm(t["state"]))]
        return [a for a in body if a>0 and _token(p["atoms"][a])==marker]
    if role!="result" or kind=="parameter":
        hits=[position(j) for j in primary]
        if kind=="parameter" and k in _PARTS and not all(hits):
            from global_subjects import SCOPES
            for i,j in enumerate(primary):
                if hits[i]:continue
                scopes={term for z in p["laws"][j][3] if z in cite["joint"] for term in SCOPES.get(z,())}
                tokens=[("scope" if x in scopes else "observed",norm(x)) if type(x) is str else x for x in _PARTS[k]]
                ids={_token(p["atoms"][a]):a for a in p["laws"][j][0] if a>0}
                if all(x in ids for x in tokens):hits[i]=[ids[x] for x in tokens]
        return ("component" if kind=="parameter" else "guard") if all(hits) else "unresolved",primary,sorted({a for h in hits for a in h})
    direct=[]
    for j in js:
        head=p["laws"][j][1]
        if not head:continue
        atom=_token(p["atoms"][abs(head)])
        if atom[0]=="reports":atom=atom[1]
        if phase(t) in atom or freeze(t) in atom or (
            atom[0]=="seasonal_prediction" and atom[-1]=="next_spring" and (
                t.get("season")=="spring" and t.get("after")=="winter" or
                t.get("start")=="冬" and t.get("end")=="春")) or (
                atom[0]=="priority" and t["op"]=="priority"):
            direct.append(j)
    covered={tuple(p["laws"][j][0]) for j in direct}
    ok=all(tuple(p["laws"][j][0]) in covered and not position(j) for j in primary)
    return ("result" if ok else "unresolved"),sorted(set(primary+direct)),sorted({p["laws"][j][1] for j in direct})


def _registry(g):
    terms,index,refs=[],{},{}
    for k,c in g["citations"].items():
        main=g["formulae"][c["formula"]]
        alts=g["parameters"].get(k,{})
        if not (main["time"] or any(v["time"] for v in alts.values())):continue
        groups=defaultdict(int)
        for n in range(len(CONFIGS)):
            f=_form(g,k,n)
            t=f["time"]
            if not t:continue
            role=f["time_role"]
            require(role in ("history","guard","observation","step","result"),("时间角色",k))
            desc=[f["frame"],role,t,classify(t)]
            key=freeze(desc)
            if key not in index:
                index[key]=len(terms);terms.append(desc)
            pos,ids,atoms=_slot(g,k,n,f)
            groups[index[key],pos,tuple(ids),tuple(atoms)]|=1<<n
        refs[k]=[[mask,idx,pos,list(js),list(codes)] for (idx,pos,js,codes),mask in groups.items()]
    return terms,refs


def _pair(t,forget=False):
    def event(side):
        word=norm(t[side])
        if not forget and side+"_occurrence" in t:
            return word+"#"+str(t[side+"_occurrence"])
        return word
    return [event("first"),event("second"),1]


def _periods(g,terms,refs,n):
    """对每个相容列，只用给齐前件的严格先后。结果为宜、预期等时另保留，不当作既成事件。"""
    cfg=CONFIGS[n]
    p,profile=g["program"],g["profiles"][cfg]
    active=set(profile["active"])
    needed=set(profile["mandatory"].values())
    by_input=defaultdict(set)
    live=defaultdict(set)
    for i,xs in enumerate(profile["model"]):
        for x in xs:live[x].add(i)
    for i,extra,_ in g["option_models"][cfg]["cases"]:
        for a in extra:live[a].add(i)
    shared=g["instantiation"]["profiles"][cfg]["shared"]
    if shared["extension"]:
        for a in shared["forced_or_selected"]:
            live[a].update(needed)
    roles,forms=Counter(),Counter()
    missing=[]
    residual=[]
    orders=defaultdict(list)
    for k,entries in refs.items():
        for mask,tno,slot,js,_ in entries:
            if not mask&(1<<n):continue
            frame,role,t,desc=terms[tno]
            require(set(js)<=active,("停用规则进入时间核验",cfg,k))
            roles[slot]+=1
            forms[desc[0]]+=1
            if slot=="unresolved":missing.append(k)
            if desc[0]=="marker" or desc[1]=="unspecified_length" or (
                    desc[0] in ("gap","ordinal") and desc[2] is None):residual.append(k)
            if desc[1]!="paired" or slot not in ("guard","result"):continue
            f=_form(g,k,n)
            if slot=="result" and (f["mode"]!="陈述" or f["strength"]!="actual"):continue
            edge=_pair(t)
            for j in js:
                body,y,kind,_=p["laws"][j]
                if kind not in _PRIMARY:continue
                orders[tuple(edge)].append([k,j])
                ids=set.intersection(*(live[a] for a in body))
                require(ids<=live[y],("时间规则未回代",cfg,k,j))
                for i in ids:by_input[i,t.get("scope")].add(tuple(edge))
    grouped=defaultdict(list)
    for (i,scope),edges in by_input.items():grouped[scope,tuple(sorted(edges))].append(i)
    trials=[]
    for (scope,edges),columns in sorted(grouped.items()):
        witness=certificate(edges)
        check_certificate(edges,witness)
        trials.append(dict(scope=scope,inputs=sorted(columns),edges=[list(e) for e in edges],**witness))
    pairs=[]
    for (a,b,_),rows in sorted(orders.items()):
        if a<b and (b,a,1) in orders:
            reverse=orders[(b,a,1)]
            pairs.append(dict(events=[a,b],forward=rows,reverse=reverse))
    return dict(roles=dict(roles),families=dict(forms),unresolved=missing,residual=residual,
                ordered_inputs=len({i for i,_ in by_input}),opposing=pairs,
                orders=[dict(edge=list(e),sources=rows) for e,rows in sorted(orders.items())],
                tests=trials,cycles=[i for i,x in enumerate(trials) if "cycle" in x],
                mandatory_cycles=[i for i,x in enumerate(trials) if "cycle" in x and needed.intersection(x["inputs"])])


def _comparisons(g,refs):
    """只比较时间投影。不同配置下的启用状态另由分项回执提供。"""
    def read(k):
        ids=[i for mask,_,_,js,_ in refs[k] if mask&4 for i in js]
        require(ids,("对读项缺有据联合规则",k))
        return _form(g,k,2)["time"]
    def trial(keys,edges,assumption,expected):
        cert=certificate(edges)
        check_certificate(edges,cert)
        require(("clock" in cert)==expected,("时间对照",keys,edges))
        return dict(items=keys,edges=edges,assumption=assumption,**cert)
    repeat=["WB05C.12@20","WB05C.12@21"]
    fine=[_pair(read(k)) for k in repeat]
    coarse=[_pair(read(k),True) for k in repeat]
    require(fine[0][1]==fine[1][0] and fine[0][0]!=fine[1][1],"成胎复发未保留次别")
    steps=["SW65.5@7","SW65.5@12","SW65.5@13"]
    chain=[_pair(read(k)) for k in steps]
    require(all(a[1]==b[0] for a,b in zip(chain,chain[1:])),"先后链断裂")
    # 闭路的末边是负对照，不能当作原典断语。
    close=[chain[-1][1],chain[0][0],1]
    days=["SW17.12@1","WB04A.9@5"]
    x,y=map(read,days)
    require(x["reference"]==y["first"]=="冬至" and x["days"]==y["days"]==45,"冬至后四十五日")
    edges=[]
    for event,d in (("阴阳升降",x["days"]),(y["second"],y["days"])):
        edges.extend([["冬至",event,d],[event,"冬至",-d]])
    observations=[
        trial(repeat,fine,"成胎、堕胎后又成胎，后一次成胎有不同的事件标识。",True),
        trial(repeat,coarse,"强制两次成胎指同一次，且两处堕胎也指同一次。",False),
        trial(steps,chain,"同一发作，前后两对中提到的病和中满分别同指。",True),
        trial(steps,chain+[close],"额外试设末次烦心早于本次热，前三项保持不变。",False),
        trial(days,edges,"另设同一年、同一冬至和同一日差口径。日序吻合不表示两处所论同一事件。",True)]
    choice="WB03D.43@7"
    candidates=read(choice)["days"]
    require(candidates==[3,5],"三、五日不补中间日")
    # 中焦第八十六条是先后作为条件的回归。只给滞下不得生出两对反序。
    branches=["WB02K.7@"+str(i) for i in (21,24,25,26)]
    regress=[]
    for k in branches:
        mask,_,position,ids,marker=next(x for x in refs[k] if x[0]&4)
        require(position=="guard" and len(marker)==1,("第八十六条先后错作结果",k))
        for j in ids:
            body=g["program"]["laws"][j][0]
            base=[a for a in body if a not in marker]
            require(marker[0] in body and base and len(base)<len(body),k)
            regress.append(dict(item=k,law=j,without_time=base,condition=marker[0]))
    for i in (0,2):
        observations.append(trial(branches[i:i+2],[_pair(read(k)) for k in branches[i:i+2]],
                            "错接负对照。若把两支先后都作为同一对事件的结果，则有严格闭路。",False))
    terminal="LS08.19@10"
    notation=read(terminal)["amount"]
    require(notation["unit"]=="day" and notation["numerator"]==3 and notation["denominator"]==2,
            "一日半不能截成一日")
    observations.append(trial([terminal],[["目系绝","所述终点",3],["所述终点","目系绝",-3]],
                        "仅取本句时长。单位半日，起点未给，终点不是绝对第三日。",True))
    return dict(joint=observations,guard_regression=regress,discrete=dict(item=choice,days=candidates,
                accepts=[[d,d in candidates] for d in range(2,7)]))


def build(g):
    terms,index=_registry(g)
    profiles={cfg:_periods(g,terms,index,n) for n,cfg in enumerate(CONFIGS)}
    trials=_comparisons(g,index)
    return dict(terms=terms,items=index,profiles=profiles,trials=trials,proofs=_PROOFS,
        format=dict(term=["frame","time_role","time","classification"],
                    classification=["family","comparison","anchor"],
                    use=["mask","term","position","laws","signed_atoms"]),
        scope="每份配置按原条件和实际规则定位。只在同一输入、同一时间作用域、"
              "相同事件明确同指时比较严格先后。未标次别的同词同次是对照前提。"
              "预期和处置时序不是已实现的事件。顺序图的一格只表示严格先后。"
              "残余时标保留原词或原量，不能无据统一起点、历法、发作或持续长度。")


def verify(g):
    out=g["temporal_domains"]
    p=g["program"]
    require(all(k in g["signatures"] for k in _PROOFS),"时间域证明未接入")
    require(len(out["terms"])==len({freeze(x) for x in out["terms"]}),"时间模板重复")
    for n,cfg in enumerate(CONFIGS):
        actual=out["profiles"][cfg]
        active=set(g["profiles"][cfg]["active"])
        for k,c in g["citations"].items():
            f=_form(g,k,n)
            matches=[row for row in out["items"].get(k,()) if row[0]&(1<<n)]
            require(len(matches)==int(bool(f["time"])),("时间配置覆盖不全",cfg,k))
            if not matches:continue
            _,idx,role,ids,atoms=matches[0]
            frame,tag,t,classification=out["terms"][idx]
            require(frame==f["frame"] and tag==f["time_role"] and t==f["time"] and
                    classification==classify(t),("时间参数改变",cfg,k))
            for j in ids:
                require(j in active and j in c.get("laws",()) and p["laws"][j][3].get(k,0)&(1<<n),
                        ("时间项错引约束",cfg,k,j))
            if role in ("component","guard"):
                require(ids and atoms and all(set(atoms)<=set(p["laws"][j][0]) for j in ids),
                        ("必要时序未出现在前件",cfg,k))
            if role=="result":
                require(ids and atoms and set(atoms)<={p["laws"][j][1] for j in ids},
                        ("结果时序未进入后件",cfg,k))
        # 回代仅使用记录的起终点、最小间隔和闭路。不以求解器的成功标志替代。
        for case in actual["tests"]:
            cert={k:case[k] for k in ("clock","cycle") if k in case}
            check_certificate(case["edges"],cert)
        for row in actual["orders"]:
            for k,j in row["sources"]:
                require(_pair(_form(g,k,n)["time"])==row["edge"] and j in active,(k,j))
    for case in out["trials"]["joint"]:
        check_certificate(case["edges"],{k:case[k] for k in ("clock","cycle") if k in case})
    require(out==build(g),"时间模型与原命题、分支或实际回执不符")
    return True
