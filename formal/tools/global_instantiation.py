"""把模板的变量绑定到对象。同一条规则内的证据必须来自同一个允许的绑定。
模板索引只为压缩输出，分项、量词、实参值与读法仍从公式及配置读回。
"""
from collections import Counter, defaultdict

from global_ledger import require
from global_math import CONFIGS, VARIABLES, PAIRED, freeze
from global_choices import ACTIVE
from global_program import STOPS, ORIENTED, norm

_ROLES = {"guard", "history", "step", "observation", "result"}
_BIND = {"forall": "each", "instance": "named", "exists": "witness",
         "unspecified": "local", "query": "question", "count": "collection",
         "definition": "directed"}
_ID = {"person","course","episode","time","decision","observation","first","second","dose_event"}
_PRIMARY = {"direct","record","existence"}
_PROOFS = ["MedicalHarness.Global.Interpretation."+name for name in (
    "specialization", "instance_iff", "guard_iff", "registry_exact", "registry_combined",
    "witness_projection", "fixed_uniform_iff", "joint_table_iff", "replay_joint", "stop_iff",
    "event_iff", "shared_extension", "shared_signed", "shared_coherent",
    "bound_guard_iff", "decision_separation", "same_decision_ban")]


def signature(f):
    frame, q, t, role, args = f["frame"], f["quantifier"], f["time"], f["time_role"], f["args"]
    require(frame in VARIABLES and q in _BIND, ("未定义的实参类型",frame,q))
    require((t is None and role is None) or (t and role in _ROLES), ("时间与角色不配",t,role))
    slots = list(VARIABLES[frame])
    if patient:=args.get("patient_frame"):
        require(frame=="recipe" and patient=="decision",("制本与诊次实参",f))
        slots.extend(VARIABLES[patient])
    if (frame=="decision" and f["predicate"] in ("repeat_dose","increase_dose","stop_dosing")) or (
            args.get("dose_event_required") and "person" in slots):
        slots.append("dose_event")
    if frame=="event_pair":
        require(t and t["op"]=="before" and t.get("first") and t.get("second"),("事件不全",t))
    return dict(frame=frame,quantifier=q,binding=_BIND[q],slots=slots,
                parameters=sorted(args),recipe="recipe" in f,
                time_role=role, time_op=t["op"] if t else None)


def environment(f, values, spec=None):
    """生成带类型实参。values 由输入或指明的见证提供，不能从原文号构造患者。"""
    spec = spec or signature(f)
    keys = spec["slots"]
    require(all(k in values and values[k] is not None for k in keys),("实参缺失",keys))
    for k in keys:
        if k in _ID:
            require(type(values[k]) is int and values[k]>=0,("非法事件或病例参数",k,values[k]))
    if spec["frame"]=="event_pair" and spec["time_role"]!="result":
        require(values["first"]!=values["second"],"同一事件不可严格先于自身")
    constants = {k:f["args"][k] for k in spec["parameters"]}
    for name in ("material","part","process","prescription","preparation"):
        if name in keys and constants.get(name) is not None:
            require(freeze(constants[name])==freeze(values[name]),("绑定对象与原式不符",name))
    if spec["recipe"]:constants["recipe"]=f["recipe"]
    # 方后禁令与实际用药分开，固定的是所选方剂与本次给药事件。
    key = tuple((k,freeze(values[k])) for k in keys)
    if "dose_event" in keys and "prescription" not in keys:
        key += (("prescription",freeze(constants.get("prescription",f["subject"][1]))),)
    if "dose_event" in keys or f["args"].get("patient_frame"):
        key += (("recipe",constants.get("recipe")),)
    return key,constants


def specialize(f, law, values, *, chosen=None, spec=None):
    """只给出一个实参下的规则。存在、实例和未明量词必须有预先指定的对象。
    返回的每项均为 (绑定, 有符号原子编号)，空后件不转换成普通事实。
    """
    spec = spec or signature(f)
    key,_ = environment(f,values,spec)
    if spec["binding"]=="question":return None
    if spec["binding"] in ("named","local","witness","collection"):
        if chosen is None or key!=environment(f,chosen,spec)[0]:return None
    needs,head = law[:2]
    return [(key,a) for a in needs], (key,head) if head else None


def _templates(forms,parameters):
    pool,ids=[],{}
    def add(f):
        spec=signature(f)
        code=freeze(spec)
        if code not in ids:
            ids[code]=len(pool)
            pool.append(spec)
        return ids[code]
    index=[add(f) for f in forms]
    variants={k:{branch:add(f) for branch,f in row.items()} for k,row in parameters.items()}
    return dict(templates=pool,formula=index,parameters=variants)


def _selected(k,c,forms,parameters,registry,n):
    branch="selected" if n else "original"
    if branch in parameters.get(k,{}):
        return parameters[k][branch],registry["parameters"][k][branch]
    return forms[c["formula"]],registry["formula"][c["formula"]]


def _status(c,n):
    use=c["use"]
    return use if isinstance(use,str) else use[n]


def _substitution(f,spec,item,law):
    """校验代入与投影。两个不同的变量取值只用于换元测试，不进入病例或事实表。"""
    args=f["args"]
    known=dict(entity=f["subject"],work=item["id"][:2],speaker=item["speaker"],
               claim=(item["subject"],item["relation"],item["object"],item["mode"]))
    if f["frame"]=="material":
        known["part"]=(args.get("scope"),args.get("bearer"))
    env={}
    for key in spec["slots"]:
        if key in _ID:
            env[key]=int(key=="second")
        elif args.get(key) is not None:
            env[key]=args[key]
        else:
            env[key]=known.get(key,("variable",key))
    needs,head=specialize(f,law,env,chosen=env,spec=spec)
    require(head and head[1]==law[1] and [a for _,a in needs]==law[0] and
            all(key==head[0] for key,_ in needs),("实参反向投影",item["id"]))
    if spec["binding"] in ("named","local","witness","collection"):
        require(specialize(f,law,env,spec=spec) is None,("无指定对象仍可用",item["id"]))
        if "person" in env:
            require(specialize(f,law,dict(env,person=1),chosen=env,spec=spec) is None,
                    ("实例跨人转用",item["id"]))


def _coverage(forms,citations,items,program,profiles,parameters,registry):
    """按实际来源、配置和变体逐项复算。一个前件分项只回指合成规则。"""
    laws,atoms=program["laws"],program["atoms"]
    result={}
    checked=set()
    for n,config in enumerate(CONFIGS):
        mask=1<<n
        live=set(profiles[config]["active"])
        counts,quantities,temporal=Counter(),Counter(),Counter()
        links=defaultdict(set)
        parts=0
        witnesses={}
        for k,c in citations.items():
            reason=_status(c,n)
            if reason not in ACTIVE:continue
            f,t=_selected(k,c,forms,parameters,registry,n)
            spec=registry["templates"][t]
            require(spec["binding"]!="question",("启用设问",k,config))
            js=[j for j in c.get("laws",[]) if laws[j][3].get(k,0)&mask and laws[j][2] in _PRIMARY]
            require(js and all(j in live for j in js),("绑定后漏验",config,k))
            if reason=="parameter":
                require(c.get("joint") and c["role"]=="premise",("缺少所附命题",k))
                parts+=1
                continue
            counts[t]+=1
            quantities[spec["quantifier"]]+=1
            if spec["time_role"]:temporal[spec["time_role"]]+=1
            for j in js:
                links[j].add(t)
                key=(k,j,t)
                if key not in checked:
                    _substitution(f,spec,items[k],laws[j])
                    checked.add(key)
                if spec["time_role"] and spec["time_role"]!="result":
                    require(any(atoms[abs(a)][0] in ("before","time") or
                            (f["time"].get("state") and list(atoms[abs(a)])==["observed",f["time"]["state"]]
                             and (a>0)==f["time"]["positive"]) for a in laws[j][0]),
                            ("时间前件丢失",config,k,j))
            if spec["binding"]=="witness":
                require(all(laws[j][2]=="existence" for j in js),("存在项错作通例",k))
                marked=[]
                for j in js:
                    i=profiles[config]["mandatory"]["instance/"+str(j)]
                    require(program["inputs"][i]==laws[j][0],("存在见证前件",k,i))
                    if i not in {b["input"] for b in profiles[config]["bad"]}:
                        require(laws[j][1] in profiles[config]["model"][i],("存在见证遗漏",k,i))
                    marked.append([j,i])
                witnesses[k]=marked
        result[config]=dict(templates=[[t,counts[t]] for t in sorted(counts)],
            quantifiers=dict(quantities),time_roles=dict(temporal),parts=parts,
            laws=len(links),different_bindings=[[j,sorted(ts)] for j,ts in sorted(links.items()) if len(ts)>1],
            existence=witnesses)
    return result


def _one(program,citations,k,n):
    mask=1<<n
    ids=[j for j in citations[k].get("laws",()) if program["laws"][j][2] in _PRIMARY
         and program["laws"][j][3][k]&mask]
    require(len(ids)==1,("分支非唯一",k,ids))
    return ids[0]


def _trials(forms,citations,program,parameters):
    """只从已送验的规则取前件和后件。错次对照保留全部词项，仅移动其中一项。"""
    atoms,laws=program["atoms"],program["laws"]
    def form(k):
        return parameters.get(k,{}).get("selected",forms[citations[k]["formula"]])
    def obs(x):
        return ("observed",norm(x))
    codes={tuple(a):i for i,a in enumerate(atoms) if a and a[0]=="observed"}
    def signed(a):
        return a>0,tuple(atoms[abs(a)])
    def matches(bound,inputs):
        return bound is not None and all(a in inputs for a in bound[0])
    def decision(k,n):
        f=form(k)
        j=_one(program,citations,k,n)
        spec=signature(f)
        require(spec["frame"]=="decision" and spec["binding"]=="each",("处置实参",k))
        # 取任意两个不同的自然数作身份对照，不给医学对象或时点命名。
        point={key:0 for key in spec["slots"]}
        bound=specialize(f,laws[j],point)
        need,head=bound
        require(head and matches(bound,set(need)),k)
        altered=[]
        for axis in point:
            other=specialize(f,laws[j],dict(point,**{axis:1}))
            require(other[1]!=head,("跨次共用处置",k,axis))
            for i in range(len(need)):
                changed=need[:i]+[other[0][i]]+need[i+1:]
                require(not matches(bound,set(changed)),("跨次拼接",k,axis,i))
            altered.append(axis)
        return j,bound,dict(source=k,law=j,changed=altered,rejected=len(need)*len(altered))
    stops=[]
    for k,rx in STOPS.items():
        f=form(k)
        j,bound,report=decision(k,2)
        slot=bound[1][0]
        fact=f["recipe"]
        words=["呕止","一服汗出","病瘥"]
        # 回归以原文指定条件独立判定，避免从编译后的公式反推期望结果。
        expected=words[1:] if rx=="桂枝汤" else words[:1]
        require(f["args"]["prescription"]==rx and f["when"]==["and",*expected] and
                f["args"]["requires"]==expected and "dose_event" in dict(slot),k)
        require({signed(x) for x in laws[j][0]}==
                {(True,("formulation",fact)),*((True,obs(v)) for v in expected)} and
                signed(laws[j][1])==(True,("forbidden","repeat",norm(rx),
                        "after_first" if rx=="桂枝汤" else "after_dose")),k)
        selector=next(x for x in laws[j][0] if atoms[x][0]=="formulation")
        results=[]
        for m in range(8):
            evidence={(slot,codes[obs(w)]) for i,w in enumerate(words) if m&(1<<i)}
            require(not matches(bound,evidence),("缺少选方",rx,m))
            fired=matches(bound,evidence|{(slot,selector)})
            require(fired==(m&6==6 if rx=="桂枝汤" else bool(m&1)),(k,m))
            results.append(fired)
        stops.append(dict(**report,prescription=rx,formulation=fact,fired=results))
    require(stops[0]["formulation"]!=stops[1]["formulation"],"两处停服同方误并")
    wet="JG02B.7@2"
    a,advice,arp=decision(wet,2)
    b,ban,brp=decision(PAIRED[0],3)
    require(_one(program,citations,PAIRED[1],3)==b and laws[b][3][PAIRED[0]]==8 and
            laws[b][3][PAIRED[1]]==8 and laws[a][3][wet]==15,"湿家转引范围")
    require({signed(x) for x in laws[a][0]}=={(True,("patient_class","damp_patient")),
              (True,obs("身烦疼"))} and {signed(x) for x in laws[b][0]}==
              {(True,("patient_class","damp_patient")),(False,obs("兼寒"))},"湿家条件作用域")
    require(signed(laws[a][1])==(True,("advised","act","induced_sweating")) and
            signed(laws[b][1])==(True,("forbidden","act","induced_sweating")),"湿家语气或处置")
    denial=[j for j,l in enumerate(laws) if not l[1] and set(l[0])=={laws[a][1],laws[b][1]}]
    require(len(denial)==1,"缺少同次宜禁互斥")
    point={key:0 for key in VARIABLES["decision"]}
    forbid=specialize(form(wet),laws[denial[0]],point)
    require(matches(forbid,{advice[1],ban[1]}) and not matches(ban,set(advice[0])),
            "湿家同处置或例外未知")
    for key in point:
        altered=specialize(form(PAIRED[0]),laws[b],dict(point,**{key:1}))
        require(not matches(forbid,{advice[1],altered[1]}),("湿家异次误冲突",key))
    events=[]
    for k in sorted(ORIENTED):
        f=form(k)
        j=_one(program,citations,k,2)
        t=f["time"]
        require(f["frame"]=="event_pair" and f["time_role"]=="guard" and
                t["first"]==f["args"]["first_event"] and t["second"]==f["args"]["second_event"],k)
        point=dict(person=0,course=0,episode=0,first=1,second=2)
        need,head=specialize(f,laws[j],point)
        order=next(x for x in need if atoms[abs(x[1])][0]=="before")
        require(signed(order[1])==(True,("before",norm(t["first"]),norm(t["second"]))),k)
        def eligible(clock):
            facts=set(need)-{order}
            left,right=point["first"],point["second"]
            if left in clock and right in clock and clock[left]<clock[right]:facts.add(order)
            return matches((need,head),facts)
        require(eligible({1:2,2:4}) and not eligible({1:4,2:2}) and not eligible({1:2}) and
                not eligible({1:2,2:2}),("时间补全",k))
        for axis in point:
            other=specialize(f,laws[j],dict(point,**{axis:3}))
            changed=next(x for x in other[0] if x[1]==order[1])
            require(not matches((need,head),set(need)-{order}|{changed}),("错次事件",k,axis))
        events.append(dict(source=k,law=j,ordered=[t["first"],t["second"]],changed=list(point)))
    return dict(stops=stops,stop_bits=words,wet=dict(advice=arp,ban=brp,also=PAIRED[1],
                denial=denial[0],different=list(VARIABLES["decision"])),
                events=events)


def _boundary(program):
    """共享量在病例列之外。只有明确无本地后继的子系统可用并集回代。"""
    support=set()
    for name,row in program["shared"].items():
        if not name.startswith(("amount.","taste.")):continue
        need,head,*_=program["laws"][row["law"]]
        support.update(map(abs,need))
        if head:support.add(abs(head))
    require(support and all(program["atoms"][a][0] in ("channel","common_amount")
                or "走" in program["atoms"][a] for a in support),"公共量边界变化")
    return support


def _shared(program,profile,keys):
    """对规定共存的列合并同一参数、同一方向。尚不能满足的列不准删除。"""
    required=set(profile["mandatory"].values())
    require(required,"无规定共存实例")
    bad={case["input"] for case in profile["bad"]}&required
    rules=program["laws"]
    values=set()
    for i in required:
        values.update(a for a in profile["model"][i] if abs(a) in keys)
        values.update(a for a in program["inputs"][i] if abs(a) in keys)
    shared=[]
    for j in profile["active"]:
        need,head,*_=rules[j]
        if any(abs(a) in keys for a in need):
            require(all(abs(a) in keys for a in need) and (not head or abs(head) in keys),
                    ("公共量存在未连接的局部后继",j))
            shared.append(j)
    # 正常时每列都有完整模型。已有局部反证时仅补推由输入本身强制的公共后件。
    if bad:
        missing=[set(program["inputs"][i]) for i in bad]
        for j in profile["active"]:
            need,y,*_=rules[j]
            if abs(y) in keys and any(x.issuperset(need) for x in missing):values.add(y)
    while True:
        size=len(values)
        for j in shared:
            need,y,*_=rules[j]
            if y and values.issuperset(need):values.add(y)
        if len(values)==size:break
    opposite=sorted(a for a in values if a>0 and -a in values)
    denied=[j for j in shared if not rules[j][1] and values.issuperset(rules[j][0])]
    return dict(required_columns=len(required),rejected_columns=sorted(bad),laws=shared,
                forced_or_selected=sorted(values),opposite=opposite,denied=denied,
                extension=not (bad or opposite or denied))


def instantiate(forms,citations,items,program,profiles,parameters=None):
    parameters=parameters or {}
    require(citations.keys()==items.keys(),"实参表与原分项范围不等")
    registry=_templates(forms,parameters)
    coverage=_coverage(forms,citations,items,program,profiles,parameters,registry)
    keys=_boundary(program)
    for cfg in CONFIGS:
        coverage[cfg]["shared"]=_shared(program,profiles[cfg],keys)
    return dict(**registry,profiles=coverage,shared_atoms=sorted(keys),
        trials=_trials(forms,citations,program,parameters),proofs=_PROOFS,
        scope="每个分项经公式号取得实参模板，异读优先取相应分支。实例限指定对象，存在项须另给见证，未明量词限当前对象。"
              "跨列固定经量与苦咸走向。其余对象共指仍需额外证据。错次对照只检查本条能否触发。")


def verify_instantiation(g,research):
    """独立从分项和所验各列回核实参。只在保持原赋值的情况下增加指定公共项。"""
    out=g["instantiation"]
    params=g["parameters"]
    formulas,cites=g["formulae"],g["citations"]
    p,profiles=g["program"],g["profiles"]
    items={it["id"]:it for loc in research["locations"] for it in loc["items"]}
    require(set(cites)==set(items) and len(out["formula"])==len(formulas),"实参读回分母")
    require(all(out["templates"][out["formula"][i]]==signature(f)
                for i,f in enumerate(formulas)),"实参模板与原式不符")
    require(set(params)==set(out["parameters"]),"实参原读分支缺失")
    for k,variants in params.items():
        require({branch:out["templates"][t] for branch,t in out["parameters"][k].items()}==
                {b:signature(f) for b,f in variants.items()},("实参异读",k))
    require(out["shared_atoms"]==sorted(_boundary(p)),"共享原子清单")
    fixed=set(out["shared_atoms"])
    for n,cfg in enumerate(CONFIGS):
        row=out["profiles"][cfg]
        profile=profiles[cfg]
        grouped=Counter()
        for k,ref in cites.items():
            use=_status(ref,n)
            if use in ACTIVE and use!="parameter":
                branch="selected" if n else "original"
                selected=params.get(k,{}).get(branch,formulas[ref["formula"]])
                grouped[selected["quantifier"]]+=1
        require(grouped==row["quantifiers"],("采纳量词不符",cfg))
        joint=row["shared"]
        require(joint==_shared(p,profile,fixed),("跨列绑定变化",cfg))
        if not joint["extension"]:continue
        chosen=set(joint["forced_or_selected"])
        require(not any(-x in chosen for x in chosen),("共享实参肯否冲突",cfg))
        # 反向逐条核验。触及固定参数的前件必须全部固定，否则不能据此分解。
        for j in profile["active"]:
            need,head,*_=p["laws"][j]
            if any(abs(a) in fixed for a in need):
                require(all(abs(a) in fixed for a in need) and
                        (not chosen.issuperset(need) or head in chosen),("跨列回代失败",cfg,j))
        for i in set(profile["mandatory"].values()):
            support=profile["model"][i]
            require(all(a in chosen for a in support if abs(a) in fixed),("跨列遗漏已知",cfg,i))
    require(out["trials"]==_trials(formulas,cites,p,params),"处置实参错列")
    require(out["profiles"]=={k:dict(v,shared=out["profiles"][k]["shared"])
          for k,v in _coverage(formulas,cites,items,p,profiles,params,out).items()},"实参适用域读回不符")
    require(out["proofs"]==_PROOFS,"实参证明引用")
    return True
