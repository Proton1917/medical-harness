"""在已给实参域上解释量词。每次只检验一项有向判断，原有闭包给出各列的证据。
代入试验的自然数是局部赋值，跨项同号不声明同一个人。引文号只作证据回指。
"""
from collections import Counter, defaultdict

from global_choices import ACTIVE
from global_instantiation import _ID, _selected, _status, environment, signature
from global_ledger import require
from global_math import CONFIGS, freeze
from global_program import content, subclaims

_PROOFS = ["MedicalHarness.Global.Interpretation.Quantifiers."+s for s in (
    "fixed_iff","as_witness","guarded_existence","empty_scope","inactive",
    "fixed_not_each","directed_only","finite_scope","count_scope")]

_SCOPE = {
    "local":"原句的一项关系，须另给当前对象。量词未明，不扩至其他对象。",
    "named":"只可查指定项。带观察前件的原例须在同一绑定读全，方、药、文本等定项不据此要求病人。",
    "witness":"可在给定域内找同时满足前件和后件的对象。未指名时不能指定任意一物，也不要求各例相异。",
    "each":"每个允许赋值都受本条前件、例外和时间限制。仅有规则不要求有例。",
    "directed":"逐项按所给方向应用。反向、互斥和该类有例各须另证。",
    "collection":"只核指定集合、单位及比较关系，保留语气。名录大小不推出病例数。",
    "question":"可查询原提问及对象，不给出肯定或否定判断。"
}


def _members(f):
    a=f["args"]
    if f["quantifier"]=="forall" and a.get("distribution") in ("each","by_pair","each_within_collection"):
        return a.get("members",[])
    return []


def evaluate(f,law,assignments,*,chosen=None,spec=None):
    """assignments 逐个给出允许的（实参，有符号证据集）。返回本域上的满足值。
    未指定局部对象或原例时返回 None。域穷尽与否须在调用处独立说明。
    """
    spec=spec or signature(f)
    mode=spec["binding"]
    if mode=="question":return None
    fixed=mode in ("local","named","collection")
    if fixed and chosen is None:return None
    selected=environment(f,chosen,spec)[0] if fixed else None
    seen=set()
    values=[]
    for point,facts in assignments:
        key,_=environment(f,point,spec)
        if members:=_members(f):
            require(point.get("member") in members,"未列成员")
            key+=(("member",freeze(point["member"])),)
        require(key not in seen,"重复赋值应先对齐同一对象的证据")
        seen.add(key)
        if fixed and key!=selected:continue
        guard=all(a in facts for a in law[0])
        head=bool(law[1]) and law[1] in facts
        if mode=="witness" or law[2]=="existence":
            values.append(guard and head)
        else:
            values.append(not guard or head)
    if fixed:return values[0] if values else None
    return any(values) if mode=="witness" else all(values)


def _point(f,spec,item):
    """试代用自由变量和原式常量分开。观察内容、前后事件名不充作事件编号。"""
    args=f["args"]
    constants=dict(work=item["id"][:2],speaker=item["speaker"],
                   claim=[item[s] for s in ("subject","relation","object","mode")])
    if spec["frame"]=="recipe":
        constants["prescription"]=f["subject"][1]
    if spec["frame"]=="material":
        constants.update(material=f["subject"][1],part=[args.get("scope"),args.get("bearer")])
    if spec["frame"]=="entity" and spec["binding"] in ("local","named","collection"):
        constants["entity"]=f["subject"]
    if args.get("witness") is not None:constants["entity"]=args["witness"]
    point={}
    for key in spec["slots"]:
        if key in _ID:point[key]=int(key=="second")
        elif args.get(key) is not None:point[key]=args[key]
        elif key in constants:point[key]=constants[key]
        else:point[key]=["variable",key,0]
    if members:=_members(f):point["member"]=members[0]
    environment(f,point,spec)
    return point


def _routes(g,k,n):
    p=g["program"]
    return [j for j in g["citations"][k].get("laws",()) if
            p["laws"][j][2] in ("direct","record","existence") and
            p["laws"][j][3].get(k,0)&(1<<n)]


def assignment(g,k,config="joint"):
    """按分项和读法取回完整的试代实参、原式及分支。停用项、提问和组内前提不另发规则。"""
    n=CONFIGS.index(config)
    ref,reg=g["citations"][k],g["instantiation"]
    f,t=_selected(k,ref,g["formulae"],g["parameters"],reg,n)
    q=g["quantifiers"]
    i=q["original"][k] if not n and k in q["original"] else q["index"][k]
    spec=reg["templates"][t]
    point=dict(zip(spec["slots"],q["values"][i]))
    if members:=_members(f):point["member"]=members[0]
    _,constants=environment(f,point,spec)
    use=_status(ref,n)
    live=use in ACTIVE and use!="parameter"
    mode=spec["binding"]
    if not live:role="premise" if use=="parameter" else "question" if mode=="question" else "inactive"
    elif mode=="named":role="observation" if f["args"].get("observations") else "specified_relation"
    else:role=mode
    return dict(formula=f,binding=mode,values=point,constants=constants,role=role,
                nonempty=role in ("witness","observation"),use=use,
                laws=_routes(g,k,n) if live else [],joint=ref.get("joint",[]))


def _count(f):
    """读出原量词比较式的一个数值参数。数量和计量单位均回指原式。"""
    a=f["args"]
    q=a.get("quantity") or {}
    if "threshold" in a and "domain_size" in a:
        bound=a["domain_size"]*a["numerator"]//a["denominator"]
        require(a["comparison"]=="gt" and a["threshold"]==bound+1,"过半界限")
        return "gt",bound
    if "days_per_year" in a and "cycles_per_year" in a:
        require(a["ten_day_periods_per_cycle"]*a["days_per_period"]==a["days_per_cycle"]
                and a["days_per_cycle"]*a["cycles_per_year"]==a["days_per_year"],"节气计数")
        return "year_days",a["days_per_year"]
    if "rows" in q:require(q["rows"]*q["per_row"]==q["total"],"行数与合计")
    if "intervals" in q:return "intervals",q["intervals"]
    v=a.get("cardinality",q.get("value",q.get("numerator",q.get("total"))))
    require(type(v) is int and v>=0 and q.get("denominator",1)==1,("计数缺少整数参数",f))
    op=q.get("comparison","eq")
    require(op in ("gt","eq"),("未处理的计数比较",op))
    return op,v


def matches_count(f,n):
    """按本项单位提供数目，分布另依原参数。比较通过不说明所给名单有据。"""
    require(f["quantifier"]=="count" and type(n) is int and n>=0,"计数实参")
    op,b=_count(f)
    return n>b if op=="gt" else n==b


def _witness(f,ref,toxicity):
    a=f["args"]
    if "witness" in a:
        evidence=toxicity[a["grade"],a["scope"],a["witness"],a["positive"]]
        require(evidence,("主药见证无据",a["witness"]))
        return dict(domain="material",name=a["witness"],evidence=evidence)
    if "witness_type" in a:
        return dict(domain=a["witness_type"],patient=a["patient_witness"],requires=a["requires"])
    if "branch" in a:
        return dict(domain="branch",branch=a["branch"],evidence=ref["joint"],
                    exhaustive=a["partition_exhaustive"])
    if "domain" in a:
        require(a.get("named") is False,"匿名见证缺少范围")
        return dict(domain=a["domain"],name=None)
    return dict(domain=f["subject"],mode=f["strength"])


def _parts(g,k,n,f,item):
    """同一出处中改换主体的各小句分别代入。"""
    p=g["program"]
    js=[j for j in g["citations"][k]["laws"] if p["laws"][j][2]=="subclaim"
        and p["laws"][j][3].get(k,0)&(1<<n)]
    parts=[]
    for sub in subclaims(f):
        term=content(k,sub)
        if _status(g["citations"][k],n)=="report":term=("reports",term)
        ids=[j for j in js if (p["laws"][j][1]>0)==(sub["mode"]!="否定") and
             freeze(p["atoms"][abs(p["laws"][j][1])])==freeze(term)]
        require(ids,("小句缺少本身的后件",k,term))
        parts.append(dict(point=_point(sub,signature(sub),item),laws=ids))
    require({j for part in parts for j in part["laws"]}==set(js),("小句覆盖",k))
    return parts


def _trials(g):
    """以实际有符号前件为基准的量词反模型。仅比较本分项，不改动联合模型。"""
    laws=g["program"]["laws"]
    trials={}
    for k,mode in (("JG03.45@1","named"),("SH08D.1@1","named"),("BC121.3@4","named"),("WB01A.7@1","each"),
                   ("SW74D.2@2","each"),("NJ57.6@2","directed"),("BC000.10@6","witness"),
                   ("WB02F.36@22","local"),("SH17.4@1","collection"),("SW74D.1@1","question")):
        row=assignment(g,k)
        f,x=row["formula"],row["values"]
        require(row["binding"]==mode,("量词试例变化",k))
        if mode=="question":
            require(not row["laws"] and evaluate(f,None,[(x,set())]) is None,k)
            trials[k]=dict(binding=mode,point=x,target=f["object"],assertion=None)
            continue
        require(len(row["laws"])==1,k)
        j=row["laws"][0]
        law=laws[j]
        need,head=set(law[0]),law[1]
        require(need and head not in need and -head not in need,k)
        full=need|{head}
        def test(rows,point=x):
            return evaluate(f,law,rows,chosen=point)
        empty=test([])
        silent=test([(x,set())])
        inverse=test([(x,{head})])
        require(empty==({"each":True,"directed":True,"witness":False}.get(mode))
                and silent==inverse==(law[2]!="existence") and not test([(x,need)])
                and test([(x,full)]),("空域、空前件或反向",k))
        trial=dict(binding=mode,role=row["role"],law=j,first=x,empty=empty,silent=silent,head_only=inverse)
        if row["role"]=="specified_relation":
            require(x["material"]=="干姜" and not row["nonempty"] and silent,"主药定项")
            trials[k]=trial
            continue
        if mode!="collection":
            y=dict(x,person=1) if "person" in x else dict(x,entity=["variable","entity",1])
            rows=[(x,full),(y,need)]
            first=test(rows)
            second=test(rows,y)
            require(first==(mode not in ("each","directed")) and second==(mode=="witness"),
                    ("同前件下换元",k))
            split=[(x,full-{law[0][0]}),(y,{law[0][0]})]
            # 单前件移至乙时，乙已满足整个前件，全称仍要求乙有后件。
            split_ok=law[2]!="existence" and (mode=="local" or len(need)>1)
            require(test(split)==split_ok,("跨人拼凑见证",k))
            require(not test([(y,need)],y),("单取无后件的乙",k))
            trial.update(second=y,first_only=first,second_alone=False,split=test(split))
            if mode in ("named","local"):trial["choose_second"]=second
            if "person" in x:
                axis="observation" if "observation" in x else "time"
                z=dict(x,**{axis:1})
                require(test([(x,full),(z,need)])==first and test([(x,full),(z,need)],z)==second,
                        ("同人异次误并",k))
                trial.update(same_person_change=axis)
        trials[k]=trial
    return trials


def _distribution(f,point,law):
    """列举成员是额外的量词坐标。检查漏掉任意一个成员的后件都会破坏全称。"""
    members=_members(f)
    require(len(set(map(freeze,members)))==len(members),"成员重列")
    needs=set(law[0])
    full=needs|{law[1]}
    rows=[(dict(point,member=x),full) for x in members]
    require(evaluate(f,law,rows),"逐项分配失败")
    for i,(values,_) in enumerate(rows):
        require(not evaluate(f,law,rows[:i]+[(values,needs)]+rows[i+1:]),("全称漏项",values))
    return len(rows)


def _named_counts(g):
    """只对给出明确名录与计数单位的例子核对实数。总数本身不生成成员名称。"""
    k="NJ57.6@1"
    row=assignment(g,k)
    children=[assignment(g,v)["formula"]["args"]["child"] for v in row["joint"] if v!=k]
    require(matches_count(row["formula"],len(set(children))) and len(children)==len(set(children)),k)
    key="SH05B.4@1"
    f=assignment(g,key)["formula"]
    rx=g["recipes"][f["recipe"]]
    require(key in rx["clauses"] and matches_count(f,len(rx["members"])),key)
    return {k:dict(unit="分类",members=children),key:dict(unit="列味",recipe=f["recipe"],
           size=len(rx["members"])),"SH17.4@1":dict(unit="证",size=_count(assignment(g,"SH17.4@1")["formula"])[1],
           members=None)}


def _profiles(g,items,q):
    reg=g["instantiation"]
    p=g["program"]
    laws=p["laws"]
    inputs={tuple(xs):i for i,xs in enumerate(p["inputs"])}
    result={}
    for n,name in enumerate(CONFIGS):
        profile=g["profiles"][name]
        failed={row["input"] for row in profile["bad"]}
        active=set(profile["active"])
        classes,checks,excluded=Counter(),Counter(),Counter()
        required,unreachable={},[]
        for k in items:
            ref=g["citations"][k]
            use=_status(ref,n)
            f,t=_selected(k,ref,g["formulae"],g["parameters"],reg,n)
            spec=reg["templates"][t]
            mode=spec["binding"]
            if use not in ACTIVE or use=="parameter":
                excluded[use]+=1
                if mode=="question":require(not _routes(g,k,n),("问句被采纳",k))
                continue
            require(mode!="question",("设问误作断言",k))
            classes[mode]+=1
            i=q["original"][k] if not n and k in q["original"] else q["index"][k]
            point=dict(zip(spec["slots"],q["values"][i]))
            if members:=_members(f):point["member"]=members[0]
            js=_routes(g,k,n)
            require(js and all(j in active for j in js),("量词未送验",k,name))
            for j in js:
                law=laws[j]
                col=inputs[tuple(law[0])]
                require((law[2]=="existence")==(mode=="witness" or bool(f["args"].get("observations"))),
                        ("非空要求变化",k,name,j))
                if law[2]=="existence":
                    require(mode in ("named","witness") and
                            profile["mandatory"]["instance/"+str(j)]==col,("应给出同次见证",k))
                    required.setdefault(k,[]).append([j,col])
                if col in failed:
                    unreachable.append([k,j,col])
                    continue
                facts=profile["model"][col]
                require(all(a in facts for a in law[0]) and
                        evaluate(f,law,[(point,facts)],chosen=point,spec=spec),("实参回代",k,j,col))
                checks[mode]+=1
        require(sum(classes.values())+sum(excluded.values())==len(items),("量词对账",name))
        result[name]=dict(active=dict(classes),outside=dict(excluded),checked=dict(checks),
                          required=required,blocked=unreachable)
    return result


def build(g,research):
    """值表按实参模板的槽序压缩。原读与采用读共享不变的代入，改动项分别记录。"""
    reg=g["instantiation"]
    items={it["id"]:it for loc in research["locations"] for it in loc["items"]}
    require(set(items)==set(g["citations"]),"量词分母")
    pool,index,original=[],{},{}
    counts=Counter()
    seen={}
    parts,witnesses,distribution,collections={},{},{},{}
    toxicity=defaultdict(list)
    def read(k,n):
        return _selected(k,g["citations"][k],g["formulae"],g["parameters"],reg,n)
    for k in items:
        if k.startswith("BC"):
            f,_=read(k,2)
            a=f["args"]
            if f["predicate"]=="toxicity" and a.get("scope")=="main" and a.get("material"):
                toxicity[a["grade"],a["scope"],a["material"],a["positive"]].append(k)
    for k,item in items.items():
        for n in ([2,0] if k in g["parameters"] else [2]):
            f,t=read(k,n)
            spec=reg["templates"][t]
            mode=spec["binding"]
            point=_point(f,spec,item)
            vals=[point[x] for x in spec["slots"]]
            code=freeze(vals)
            if code not in seen:
                seen[code]=len(pool)
                pool.append(vals)
            i=seen[code]
            if not n:
                if i!=index[k]:original[k]=i
                continue
            index[k]=i
            counts[mode]+=1
            if mode=="collection":
                op,b=_count(f)
                require(matches_count(f,b+int(op=="gt")) and not matches_count(f,b+int(op!="gt")),
                        ("数值边界",k))
                collections[k]=[op,b]
            if mode=="witness":
                witnesses[k]=_witness(f,g["citations"][k],toxicity)
            if f["args"].get("clauses"):
                parts[k]=_parts(g,k,n,f,item)
            if _members(f):
                ids=_routes(g,k,n)
                if ids:distribution[k]=[_distribution(f,point,g["program"]["laws"][j]) for j in ids]
    q=dict(scope=_SCOPE.copy(),counts=dict(counts),index=index,values=pool,original=original,
           subclaims=parts,witnesses=witnesses,distribution=distribution,collections=collections,
           proofs=list(_PROOFS),basis="值表按模板槽序读取，成员分配另取原式的成员表。零和一只作局部试代。"
           "回代列按规则的完整有符号前件定位。列可达与原文明定非空分开，受阻列不作见证。"
           "反例只判单项量词，证据缺项不转为否定。双对象试验中甲乙前件相同，只有甲有后件。"
           "first_only 取该双对象模型的满足值，指定项默认指甲。second_alone 限乙一项。"
           "split 把甲的首个前件单独移给乙，甲保留后件。")
    q["profiles"]=_profiles(g,items,q)
    bound=dict(g,quantifiers=q)
    q["trials"]=_trials(bound)
    q["enumerated"]=_named_counts(bound)
    return q


def verify(g,research):
    q=g["quantifiers"]
    require(freeze(q)==freeze(build(g,research)),"量词赋值或见证被改动")
    for n,cfg in enumerate(CONFIGS):
        row=q["profiles"][cfg]
        counts=g["instantiation"]["profiles"][cfg]["quantifiers"]
        by_mode={s["quantifier"]:s["binding"] for s in g["instantiation"]["templates"]}
        require({by_mode[k]:v for k,v in counts.items()}==row["active"],("量词启用对账",cfg))
        for k,refs in row["required"].items():
            data=assignment(g,k,cfg)
            f=data["formula"]
            require((data["binding"]=="witness" or bool(f["args"].get("observations"))) and
                    set(data["laws"])=={j for j,_ in refs},("无来源的非空要求",k))
            for j,i in refs:
                law=g["program"]["laws"][j]
                require(g["program"]["inputs"][i]==law[0],("实参未带全同次前件",k))
                if [k,j,i] in row["blocked"]:continue
                values=g["profiles"][cfg]["model"][i]
                require(law[1] in values and all(a in values for a in law[0]),("缺见证",k))
    return True
