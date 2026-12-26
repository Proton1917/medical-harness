"""规范的实参、原有拒绝条件与额外同指试验。动作词只生成候选。
直接结论保留原判定，不把病名相同、缺少限定或同一次命中当作动作同一证明。
"""
from collections import Counter,defaultdict
from itertools import product
from global_ledger import require
from global_math import CONFIGS,freeze
from global_program import APPLIED,ordered_codes
from global_closure import consequences
from global_conflicts import legal

_PREFIX="MedicalHarness.Global.Interpretation.ActionDomains."
_PROOFS=[_PREFIX+n for n in ("key_iff","valid_iff","actual_open","pair_iff","activation_iff",
    "universal_transfer","existential_transfer","wrong_directions","scoped_iff","result_not_action","strengthened_iff","joint_refutation")]
_AXES=["patient","course","episode","decision","instant","operation","target","method"]
_VERB={"针刺":"刺","刺":"刺","深刺":"深刺","灸刺":"灸刺","发汗":"发汗","汗解":"汗解",
       "下法":"下法","下":"下","攻":"攻","攻里":"攻里","攻表":"攻表","汗":"汗","久留":"久留","留":"留"}
_ADMIN={"服用","再服","后服","停服","续服"}
_SPECIFIC=("site","limb","channel","part","target_site","material","ingredient","target",
           "prescription","medication","point","organ","dose","quantity","method","route",
           "operation","preparation","prior_dose","position","added","removed","duration","sites","retained","duration_term","until")


def _form(g,k,n):
    return g["parameters"].get(k,{}).get("original" if n==0 else "selected",
                                        g["formulae"][g["citations"][k]["formula"]])


def _applies(f):
    return f["mode"] in ("宜","可","禁") or f["strength"] in APPLIED


def identify(k,f):
    """返回动作层结构和未知字段。仅把明确的对象带进动作，不由疾病主语代指操作对象。"""
    a=f["args"]
    rel,op,s,v=f["relation"],f["predicate"],f["subject"][1],f["object"][1]
    operand=None
    tracked="explicit"
    if op=="prescribed":
        act,operand="选方",["prescription",v,sorted(a.get("added",[])),sorted(a.get("removed",[]))]
    elif v in _ADMIN and (a.get("prescription") or "recipe" in f or s.endswith(("汤","散","膏","丸"))):
        act,operand=v,["prescription",a.get("prescription") or s]
    elif rel=="刺" or op=="needling_site":
        act,operand="刺",["site",v]
    elif rel in ("停","重复") and v=="针刺":
        act,operand=rel,["procedure",v]
    elif a.get("retained"):
        act,operand="留",["object",a["retained"]]
    elif k=="LS60.3@5":
        act,operand="留",["object","邪"]
    elif v in ("留","久留") and k.startswith("LS"):
        act,operand="留",["object","针"]
        tracked="contextual"
    elif k in ("SW70B.31@1","LS08.12@4"):
        act,operand="取治",["region","下方"]
    elif v in ("泻","补","吐","灸","砭石") and rel in ("处置","治法","用","禁忌"):
        act=v
    elif v in _VERB and rel in ("处置","治法","用","用药","用法","禁忌","动作","施"):
        act=_VERB[v]
        if v in ("针刺","刺","深刺","灸刺"):
            operand=["procedure","针刺"]
        if v in ("下","攻","汗"):tracked="sense_open"
    elif op in ("add_material","remove_material","pairing_use"):
        act,operand=rel,["material" if op!="pairing_use" else "pairing",a.get("material",v)]
    elif rel in ("补","泻","取穴","所取","取治"):
        act,operand=rel,["target",v]
    else:
        # 粗粒度的其余取值只作检索入口，保留原关系与宾项，不据此做等价替换。
        act=rel
        operand=[f["object"][0],v]
        tracked="literal"
    fields=[field for field in _SPECIFIC if a.get(field) is not None]
    method=[name for name in fields if name in ("method","route","dose","quantity","preparation","prior_dose","duration","duration_term","until")]
    sites=[name for name in fields if name in ("limb","channel","part","site","point","target_site","organ","sites")]
    if v in ("深刺","久留"):method.append("object")
    return dict(operation=act,target=operand,resolution=tracked,arguments=fields,
                method=method,sites=sites,recipe=f.get("recipe"),time_role=f.get("time_role"))


def _catalogue(g,items):
    types=[]
    index={}
    entries={}
    for k,c in g["citations"].items():
        if items[k]["mode"] not in ("宜","可","禁") and not any(
                _applies(f) for f in [g["formulae"][c["formula"]],*g["parameters"].get(k,{}).values()]):
            continue
        cases=defaultdict(int)
        for n in range(len(CONFIGS)):
            f=_form(g,k,n)
            spec=identify(k,f)
            key=freeze(spec)
            if key not in index:
                index[key]=len(types)
                types.append(spec)
            cases[index[key],f["strength"]]|=1<<n
        entries[k]=[[mask,idx,mode] for (idx,mode),mask in cases.items()]
    return types,entries


def _rows(g,n,entries):
    p=g["program"]
    active=set(g["profiles"][CONFIGS[n]]["active"])
    rows=[]
    counts=Counter()
    primary={"direct","existence"}
    for k,terms in entries.items():
        c=g["citations"][k]
        spec,mode=next((i,v) for mask,i,v in terms if mask&(1<<n))
        use=c["use"] if isinstance(c["use"],str) else c["use"][n]
        if mode not in APPLIED:
            counts["other_force"]+=1
            continue
        if use in ("parameter","report","record"):
            counts[use]+=1
            continue
        branches=[]
        for j in c.get("laws",[]):
            need,y,kind,cites=p["laws"][j]
            if kind not in primary or not cites.get(k,0)&(1<<n):continue
            require(j in active,("规范未送验",k,n,j))
            if y>0 and p["atoms"][y][0]==mode:
                branches.append(j)
        if branches:
            counts["active"]+=1
            rows.append((k,spec,mode,branches))
        elif any(p["laws"][j][3].get(k,0)&(1<<n) for j in c.get("laws",[])):
            counts["embedded"]+=1
        else:
            counts["inactive"]+=1
    require(sum(counts.values())==len(entries),"规范分母")
    return rows,dict(counts)


def _qualifiers(spec,f):
    a=f["args"]
    return dict(operation=spec["operation"],target=freeze(spec["target"]),recipe=f.get("recipe"),
        sites=tuple((name,freeze(a[name])) for name in spec["sites"]),
        method=tuple((name,freeze(a[name]) if name!="object" else f["object"][1]) for name in spec["method"]),
        time=freeze(f["time"]),subject=freeze(f["subject"]))


def _pairs(g,n,types,entries):
    p=g["program"]
    laws,atoms=p["laws"],p["atoms"]
    active=g["profiles"][CONFIGS[n]]["active"]
    rows,counts=_rows(g,n,entries)
    denies={frozenset(laws[j][0]):j for j in active if "norms" in laws[j][3]}
    groups=defaultdict(lambda:[[],[]])
    operators=defaultdict(lambda:[Counter(),Counter()])
    params={}
    for k,t,m,js in rows:
        f=_form(g,k,n)
        params[k]=_qualifiers(types[t],f)
        side=int(m=="forbidden")
        # 同谓词分组仅计候选。不同宾项不因同一动作名称而合并。
        operators[f["predicate"]][side][(params[k]["operation"],params[k]["target"])]+=1
        for j in js:
            code=laws[j][1]
            for signature in [("compiled",freeze(atoms[code][1:])),("word",f["object"][1])]:
                groups[signature][side].append((k,j))
    broad=[]
    for op,(yes,no) in sorted(operators.items()):
        if not yes or not no:continue
        total=sum(yes.values())*sum(no.values())
        matched=sum(a*no.get(target,0) for target,a in yes.items())
        unresolved=sum(a*no.get(target,0) for target,a in yes.items() if target[1] is None)
        yp,yn=Counter(),Counter()
        for (a,_),amount in yes.items():yp[a]+=amount
        for (a,_),amount in no.items():yn[a]+=amount
        same_action=sum(v*yn[a] for a,v in yp.items())
        broad.append([op,total,matched-unresolved,unresolved,same_action-matched,total-same_action])
    pair_ids={}
    inputs={}
    for (kind,_),(left,right) in groups.items():
        if not left or not right:continue
        for (a,i),(b,j) in product(left,right):
            key=a,i,b,j
            if key not in pair_ids:
                facts=ordered_codes(laws[i][0]+laws[j][0])
                direct=sorted(x for x in facts if x>0 and -x in facts)
                den=denies.get(frozenset([laws[i][1],laws[j][1]]))
                changed=[name for name,x in params[a].items() if x!=params[b][name]]
                if direct:status="opposite_guards"
                elif not legal(atoms,facts):status="outside_input"
                else:status="probe"
                idx=None
                if status=="probe":
                    if facts not in inputs:inputs[facts]=len(inputs)
                    idx=inputs[facts]
                pair_ids[key]=[0,den,changed,status,idx,direct]
            pair_ids[key][0]|=1 if kind=="compiled" else 2
    # 对每个可同给的最小前件在全体生效律中传播。共用边界由总模型另行复核。
    _,hits,errors=consequences(laws,active,list(inputs))
    pair_rows=[]
    effects=Counter()
    for (a,i,b,j),info in pair_ids.items():
        flags,den,changed,state,idx,direct=info
        if idx is not None:
            require(idx in hits[i] and idx in hits[j],("遗漏规范分支",a,b))
            if den is not None:
                require(["denial",den] in errors.get(idx,[]),("同动作拒绝律未回代",a,b))
                state="compiled_denial"
            elif idx in errors:state="prior_conflict"
            else:state="requires_alignment"
        effects[state]+=1
        pair_rows.append([a,i,b,j,flags,den,changed,state,direct])
    open_fields={field:sum(not types[t][field] for _,t,_,_ in rows)
                 for field in ("target","method","sites","time_role")}
    return dict(scope=counts,not_specified=open_fields,branches=sum(len(x[3]) for x in rows),predicates=broad,
                pairs=pair_rows,outcomes=dict(effects),probes=len(inputs))


# 仅在这些原句上试验把两个处置强作同一项的后果。不修改基本规则或采纳表。
_CASES=[
    ("LS19.5@3","LS60.3@5","留针与留邪"),
    ("SH11B.59@15","WB01I.53@15","通脉四逆汤与霹雳散"),
    ("JG18.16@9","WB01I.53@15","王不留行散与霹雳散"),
    ("WB06B.14@21","WB01D.41@3","加味清营汤与上焦原条"),
    ("WB06B.14@21","WB01D.42@13","加味清营汤与上焦注文"),
    ("WB06B.14@21","WB02C.13@3","加味清营汤与中焦原条"),
    ("WB06B.25@14","WB03A.26@4","加减复脉汤与便溏甚支"),
]
_CONTROL=[
    ("SH06A.45@2","SH06C.16@1","同次发汗许可与咽喉干燥禁汗"),
    ("SH06A.44@2","SH06A.44@3","汗解与发汗"),
    ("SH08C.8@6","SH08C.8@9","试后转矢气与明确不转"),
    ("BC000.8@28","BC000.8@30","相畏有毒与明否"),
    ("LS33.12@31","LS42.3@53","停针与禁刺"),
    ("LS33.12@32","LS42.3@53","重刺与禁刺"),
    ("SW70B.31@1","SH20.19@1","上病取下与禁下"),
    ("LS08.12@4","SH20.19@1","下取与禁下"),
    ("SH08E.31@1","SH08B.19@1","下与攻"),
]


def _direct(g,k):
    p=g["program"]
    ids=[j for j in g["citations"][k].get("laws",()) if p["laws"][j][2]=="direct"
         and p["laws"][j][3].get(k,0)&4]
    require(len(ids)==1,("对照需唯一有据联合规则",k,ids))
    return ids[0]


def _local_combinations():
    """固定已经给齐的两支，试设完整行动键合并。不同对象用不同可取值见证。"""
    axes=[*_AXES,"positive_guard","negative_guard","exclusive"]
    bad=[]
    deleted=[]
    for bits in product((True,False),repeat=len(axes)):
        left=(0,)*len(_AXES)
        right=tuple(0 if b else 1 for b in bits[:len(_AXES)])
        permit={left} if bits[-3] else set()
        ban={right} if bits[-2] else set()
        if bits[-1] and not permit.isdisjoint(ban):bad.append(list(bits))
        elif sum(not x for x in bits)==1:
            deleted.append([axes[bits.index(False)],[list(x) for x in permit],[list(x) for x in ban]])
    require(bad==[[True]*len(axes)] and len(deleted)==len(axes),"行动同指撤项")
    return dict(axes=axes,total=2**len(axes),conflicting=bad,removed=deleted,
                scope="限一对已触发的正负规范。各撤一项时保留允许的不同绑定或缺证情形。"
                      "不能由这些概念上的取值断定某个复合病例具有全部前提。")


def _probes(g):
    from global_solver_trials import _solve
    p=g["program"]
    laws,atoms=p["laws"],p["atoms"]
    active=g["profiles"]["joint"]["active"]
    shared=g["instantiation"]["profiles"]["joint"]["shared"]["forced_or_selected"]
    ids={}
    def probe(xs):
        facts=ordered_codes([*xs,*shared])
        if facts not in ids:ids[facts]=len(ids)
        return ids[facts]
    trials=[]
    for a,b,basis in _CASES+_CONTROL:
        i,j=_direct(g,a),_direct(g,b)
        left,positive=laws[i][:2]
        right,negative=laws[j][:2]
        require(atoms[positive][0] in ("advised","permitted") and
                atoms[negative][0]=="forbidden",("语气错位",a,b))
        # 先检查两组明示前件本身，再查它们合并后是否还与原背景相容。
        needs=ordered_codes(left+right)
        blocked=sorted(x for x in needs if x>0 and -x in needs)
        item=dict(label=basis,sources=[a,b],laws=[i,j],heads=[positive,negative],
                  shared_code=freeze(atoms[positive][1:])==freeze(atoms[negative][1:]),
                  opposite_guards=blocked,columns=[probe(left),probe(right),probe(needs)],
                  omissions=[[x,probe([t for t in needs if t!=x])] for x in needs])
        trials.append(item)
    # 《温病条辨》喜汗解与禁发汗实际能同见。另查观察到汗出是否要求已经施行发汗。
    event=next(i for i,x in enumerate(atoms) if x and tuple(x)==("happened","induced_sweating"))
    different=[]
    for keys in (["WB01D.17@7","WB01D.17@8"],["SH01.12@2"]):
        rows=[_direct(g,k) for k in keys]
        need=[a for j in rows for a in laws[j][0]]
        different.append(dict(sources=keys,laws=rows,actual=event,columns=[probe(need+[event]),probe(need+[-event])]))
    inputs=[list(xs) for xs in ids]
    checked=_solve(p,active,inputs)
    errors={x["input"] for x in checked["bad"]}
    for item in trials:
        i,j=item["laws"]
        pair=item["columns"][2]
        a,b=item["heads"]
        if pair in errors:
            item["status"]="guard_conflict" if item["opposite_guards"] else "joint_rejection"
        else:
            require({a,b}<=set(checked["model"][pair]),item["sources"])
            item["status"]="coexist"
        # 逐项撤去外给量后仍可能经其余规则恢复，须回代而非按表长猜测。
        for row in item["omissions"]:
            idx=row[1]
            facts=set(checked["model"][idx])
            row.append(None if idx in errors else [facts.issuperset(laws[k][0]) for k in (i,j)])
    for case in different:
        for n,x in enumerate(case["columns"]):
            facts=set(checked["model"][x])
            require(x not in errors and facts.issuperset(laws[j][1] for j in case["laws"])
                    and (event if n==0 else -event) in facts,("行为与结果混同",case))
    return dict(tests=trials,sweating=different,inputs=inputs,**checked)


def _strong_program(g,case):
    # 只在本次相同决定中额外认定这对完整动作同指且正反相斥。
    # 该项不替换原有用方、时点和证据。若删除条件后另有路径再触发，仍可检出。
    p=g["program"]
    trial=[list(ordered_codes(case["heads"])),0,"integrity",{"hypothesis/action_alignment":4}]
    return dict(p,laws=p["laws"]+[trial]),[*g["profiles"]["joint"]["active"],len(p["laws"])]


def _strong(g,probes):
    from global_solver_trials import _solve
    runs=[]
    for pair,case in enumerate(probes["tests"][:len(_CASES)]):
        require(not case["shared_code"] and case["status"]=="coexist",
                ("实参分开后原规则仍有冲突，须先归因",case["sources"]))
        p,active=_strong_program(g,case)
        indices=case["columns"]+[row[1] for row in case["omissions"]]
        inputs=[probes["inputs"][i] for i in indices]
        proof=_solve(p,active,inputs)
        rejected={e["input"] for e in proof["bad"]}
        require(2 in rejected and any(["denial",active[-1]] in row["reason"] for row in proof["bad"]
                if row["input"]==2),("强合未产生指定拒绝",case["sources"]))
        runs.append(dict(test=pair,base=indices,removed_alignment=case["columns"][2],
                         excluded=sorted(rejected),restored=[x[0] for i,x in enumerate(case["omissions"],3)
                         if i not in rejected],**proof))
    return runs


def _scope_controls(g):
    # 只在本试验把深刺当作刺的一种，另有至少一种非深刺。
    # 真值表考察全域断语及存在某做法两个量词，未用见证替临床选择。
    terms=["LS01.25@10","LS08.11@33","SW05.34@1"]
    records=[_form(g,k,2) for k in terms]
    require([x["object"][1] for x in records]==["深刺","深刺","刺"],"针刺范围对照")
    table=[]
    for deep,other in product((False,True),repeat=2):
        all_large=deep and other
        some_large=deep or other
        require((not all_large or deep) and (not deep or some_large),"范围转用方向")
        table.append(dict(deep=deep,other=other,all_large=all_large,some_large=some_large))
    return dict(items=terms,laws=[_direct(g,k) for k in terms],table=table,
        scope="只试深刺属于刺。整类禁令向子类传，存在一种许可做法向大类传，"
              "不从可刺推出可深刺，不从禁深刺推出禁一切刺。三条不假定是同一患者。")


def build(g,research):
    items={i["id"]:i for loc in research["locations"] for i in loc["items"]}
    types,entries=_catalogue(g,items)
    plans={cfg:_pairs(g,n,types,entries) for n,cfg in enumerate(CONFIGS)}
    probe=_probes(g)
    counts=Counter(k[:2] for k in entries)
    return dict(types=types,entries=entries,books=dict(counts),profiles=plans,
                probes=probe,alignments=_strong(g,probe),local=_local_combinations(),
                transfer=_scope_controls(g),proofs=_PROOFS,
                fields=dict(entry=["mask","type","strength"],
                         predicate=["predicate","source_pairs","same_role_and_explicit_target",
                                    "same_role_unstated_target","same_role_different_target","different_role"],
                         pair=["positive_source","positive_law","negative_source","negative_law",
                               "match","denial","different_fields","status","opposite_literals"]),
                scope="按语义公式和原语气并集登记。原式提供动作参数值与原有条件，局部对照不改变采纳表。"
                      "match 位一为编译键同形，位二为宾项同字。不同病名不能排除同人，"
                      "缺少对象、时点或方法不能证其同一。仅在给齐前件并另有同一行动、规范互斥前提时判对立。"
                      "同谓词按来源对计，候选明细按规则分支对计。不得把分支对数当作原文矛盾总数。",
                status=dict(opposite_guards="同一输入需要肯否两值",outside_input="超出当前输入限制",
                    compiled_denial="同一编译键及原互斥律下，合并前件触发拒绝",
                    prior_conflict="前件合并已在其他约束中受阻",requires_alignment="原表未判互斥，另需同指和范围依据"))


def _blocks(g,data):
    panel=data["probes"]
    yield g["program"],g["profiles"]["joint"]["active"],panel
    for trial in data["alignments"]:
        n=trial["test"]
        case=panel["tests"][n]
        p,active=_strong_program(g,case)
        selected=[panel["inputs"][i] for i in trial["base"]]
        yield p,active,dict(trial,inputs=selected)


def verify(g,research):
    from global_solver_trials import _audit
    data=g["action_domains"]
    require(all(n in g["signatures"] for n in _PROOFS),"行为同指定理未注册")
    source={x["id"]:x for row in research["locations"] for x in row["items"]}
    p=g["program"]
    atoms,laws=p["atoms"],p["laws"]
    expected={k for k,item in source.items() if item["mode"] in ("宜","禁","可") or
              _applies(g["formulae"][g["citations"][k]["formula"]]) or
              any(_applies(x) for x in g["parameters"].get(k,{}).values())}
    require(set(data["entries"])==expected,"规范与其他内嵌语气未核齐")
    for n,cfg in enumerate(CONFIGS):
        active=set(g["profiles"][cfg]["active"])
        for k,rows in data["entries"].items():
            matches=[(code,mode) for mask,code,mode in rows if mask&(1<<n)]
            f=_form(g,k,n)
            require(len(matches)==1 and data["types"][matches[0][0]]==identify(k,f)
                    and matches[0][1]==f["strength"],("规范对象绑定改变",k,cfg))
        for a,i,b,j,flags,den,changed,state,direct in data["profiles"][cfg]["pairs"]:
            require(i in active and j in active and laws[i][3][a]&(1<<n) and
                    laws[j][3][b]&(1<<n),("未启用规则进入比较",a,b))
            left,right=laws[i][1],laws[j][1]
            require(atoms[left][0] in ("advised","permitted") and atoms[right][0]=="forbidden",
                    ("对立语气变化",i,j))
            require(bool(flags&1)==(freeze(atoms[left][1:])==freeze(atoms[right][1:])) and
                    bool(flags&2)==(_form(g,a,n)["object"][1]==_form(g,b,n)["object"][1]),
                    ("同字与同键混淆",i,j))
            if den is not None:
                require(den in active and not laws[den][1] and set(laws[den][0])=={left,right},
                        ("错引互斥条件",i,j))
            if state=="opposite_guards":
                union=set(laws[i][0])|set(laws[j][0])
                require(direct and all(x in union and -x in union for x in direct),("未见显式反面",a,b))
    for block,active,proof in _blocks(g,data):_audit(block,active,proof)
    tests=data["probes"]["tests"]
    require(len(data["alignments"])==len(_CASES),"强合试验数量")
    for j,case in enumerate(tests[:len(_CASES)]):
        a,b=case["sources"]
        x,y=(atoms[h] for h in case["heads"])
        require([a,b]==list(_CASES[j][:2]) and x[1:]!=y[1:],("不同处置误合并",a,b))
        if j==0:
            require(tuple(x[1:3])==("retain","针") and tuple(y[1:3])==("retain","邪"),"留邪混作留针")
        elif j in (1,2):
            require(x[1]==y[1]=="administer" and x[2]!=y[2] and
                    x[3]==_form(g,a,2).get("recipe") and y[3]==_form(g,b,2).get("recipe"),
                    ("服用丢失处方",a,b))
        else:
            require(x[1]==y[1]=="prescribe" and x[2]==y[2] and len(y)==3,"同名加减原方范围")
            removed,added=([],["钩藤","丹皮","羚羊角"]) if a=="WB06B.14@21" else (
                ["参","桂","姜","枣"],["丹参","丹皮","犀角"])
            require(dict(x[3:]).keys()=={"add","remove"} and
                    sorted(dict(x[3:])["add"])==sorted(added) and sorted(dict(x[3:])["remove"])==sorted(removed),
                    ("丢失加减药味",a))
        row=data["alignments"][j]
        require(row["excluded"]==[2] and len(row["restored"])==len(case["omissions"])
                and data["probes"]["model"][row["removed_alignment"]],
                ("强合后仍缺撤项见证",a,b))
    require(tests[len(_CASES)]["status"]=="joint_rejection" and
            all(tests[i]["status"]=="guard_conflict" for i in (8,9,10)),"发汗或明否条件对照改变")
    require(data==build(g,research),"行动实参、强合或撤项未能从原表复原")
    return True


def replay(g):
    """用原有 Lean 回放入口检查全表赋值与每条强合反证。"""
    from global_replay import emit,invoke
    blocks=[]
    for p,active,plan in _blocks(g,g["action_domains"]):
        blocks.append((dict(p,inputs=plan["inputs"]),dict(active=active,model=plan["model"],
                                                        bad=plan["bad"]),None))
    print(invoke(["--run","Replay.lean"],emit(blocks),len(blocks)),flush=True)
