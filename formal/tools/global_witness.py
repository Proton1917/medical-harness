"""总模型用共同量加局部列的形式保存。所有病例共用同一套规则、校读、药条及方剂属性。
可选项补值只用于一份存在见证。对没有模型的配置不得使用任意结论。
"""
from collections import defaultdict,Counter
from global_math import CONFIGS,BOOKS,freeze,PAIRED
from global_ledger import require
from global_replay import invoke,emit
from global_closure import accepted
from global_conflicts import legal
from global_bridges import schema
from global_accounting import status

ROOT="MedicalHarness.Global."
PROOFS={
    "all":["Acceptance.model_iff","Acceptance.checked","Acceptance.rejected",
           "Acceptance.parameter_conflict","Binding.projection","Binding.exact_registry",
           "Interpretation.signed_iff","Interpretation.coherent_iff",
           "Interpretation.shared_extension","Interpretation.shared_signed","Joint.corpus_exact",
           "Combined.structural_iff","Combined.full_iff","Replay.sound","Replay.trace_sound"],
    "choice":["Solver.Options.conservative","Solver.Options.reachability","Solver.Options.witness_sound"],
    "minimal":["Solver.Provenance.exact_cover","Solver.Provenance.fixed_rules",
               "Solver.Provenance.deletions_sound","Solver.Provenance.redundant_citation"],
    "extension":["Joint.reachable_iff","Joint.unsafe_extension","Combined.uniform_refuted",
                 "Acceptance.dry_float","Acceptance.no_uniform","Acceptance.both_extensions"],
    "boundaries":["Interpretation.Objects.object_projection","Interpretation.Alternatives.compatible_projection",
                  "Books.NJ.Volumes.common_iff","Books.NJ.Volumes.releases","Acceptance.exact_total_impossible"],
}
PROOFS={k:[ROOT+s for s in ns] for k,ns in PROOFS.items()}

def branches(g,profile,k):
    i=CONFIGS.index(profile)
    p=g["program"]
    return [j for j in g["citations"][k].get("laws",[]) if p["laws"][j][3][k]&(1<<i)]

def outcome(g,profile,name):
    """输入可能已冲突。只返回局部正向结果，不从有矛盾的背景作全局推论。"""
    p=g["program"]
    n=p["named"][name]
    plan=g["profiles"][profile]
    if any(r["input"]==n for r in plan["bad"]):return None
    return {freeze(p["atoms"][v]) for v in plan["model"][n] if v>0}

def wet(g):
    p=g["program"]
    adv,fire,rx="JG02B.7@2","JG02B.7@3","JG02B.7@1"
    cold="WB06C.6@8"
    keys=[rx,adv,fire,*PAIRED,cold]
    runs={}
    for cfg in CONFIGS:
        used={k:branches(g,cfg,k) for k in keys}
        enabled=set(g["profiles"][cfg]["active"])
        for k in keys:
            require(set(used[k])<=enabled,k)
        require(all(used[k] for k in (rx,adv,fire,cold)),cfg)
        require(used[PAIRED[0]]==used[PAIRED[1]] and len(used[PAIRED[0]])==int(cfg=="strict"),cfg)
        # 引述由两个不同的原切片支持。采纳试验才将禁令解释到同一决定。
        observations=[]
        for label in ("湿家","湿家身烦疼","湿家身烦疼兼寒","湿家身烦疼不兼寒"):
            y=outcome(g,cfg,label)
            if y is None:
                require(cfg=="strict" and label.endswith("不兼寒"),(cfg,label))
            else:
                for val in [("advised","act","induced_sweating"),("forbidden","act","火攻"),
                            ("permitted","prescribe","麻黄加术汤")]:
                    require((val in y)==("身烦疼" in label),(cfg,label,val))
                require(("happened","induced_sweating") not in y and
                        ("forbidden","act","induced_sweating") not in y,(cfg,label))
            observations.append(dict(input=p["named"][label],conflict=y is None))
        runs[cfg]=dict(laws=used,observations=observations)
    return dict(sources=keys,profiles=runs,assumptions=["wet.endorse","wet.samePatient","wet.sameAction",
                "wet.sameDecision","wet.exclusive","wet.notCold"],
                quoted=list(PAIRED),reading="WBBEnd.wetSweat",
                trial="withColdException",absolute="unrestricted",
                proofs=[ROOT+"Moisture."+n for n in ("decision_iff","cold_branch","no_converse","action_open")])

def expand(g,cfg):
    p,profile=g["program"],g["profiles"][cfg]
    shared=g["instantiation"]["profiles"][cfg]["shared"]
    require(shared["extension"],"不相容配置不能构造共同赋值")
    cols=sorted(set(profile["mandatory"].values()))
    extra={i:added for i,added,_ in g["option_models"][cfg]["cases"]}
    fixed=set(shared["forced_or_selected"])
    models=[sorted(fixed.union(profile["model"][i],extra.get(i,()))) for i in cols]
    select=dict(p,inputs=[p["inputs"][i] for i in cols])
    # 对带人实参的指定实例使用同一受诊者延拓，不能靠缺少一般病者变量通过主验。
    from global_clinical import unpack
    personal=g["clinical"]["profiles"][cfg]
    extended=unpack(g,cfg)
    back={n:i for i,n in enumerate(personal["columns"])}
    for j,n in enumerate(cols):
        if n not in back:continue
        i=back[n]
        select["inputs"][j]=extended["inputs"][i]
        models[j]=extended["model"][i]
    return cols,select,dict(active=profile["active"],model=models,bad=[])

def check_expanded(g,cfg):
    cols,p,run=expand(g,cfg)
    facts=defaultdict(set)
    require(cols and len(cols)==len(set(cols)),"共同模型不能为空")
    for i,(row,model) in enumerate(zip(p["inputs"],run["model"])):
        truth=set(model)
        require(truth.issuperset(row) and 0 not in truth and all(-a not in truth for a in model),
                ("赋值正反或缺观察",cfg,i))
        for a in model:facts[a].add(i)
    shared=g["instantiation"]["shared_atoms"]
    for a in shared:
        require(len(facts[a]) in (0,len(cols)) and len(facts[-a]) in (0,len(cols)),("共同量不一致",a))
    # 重新检查每条法则。这里用加入了共用量和析取分支的同一个模型。
    for j in run["active"]:
        body,head,_,_=p["laws"][j]
        require(set.intersection(*(facts[x] for x in body))<=facts[head],("合并后未满足",cfg,j))
    mask=1<<CONFIGS.index(cfg)
    for row in p["options"]:
        if not row["mask"]&mask or row["operator"]!="any":continue
        witnesses=set().union(*(facts[a]-facts[b] for a,b in row["members"]))
        require(facts[row["trigger"]]<=witnesses,("缺析取见证",cfg,row["source"]))
    return sum(map(len,run["model"]))

def components(g,cfg):
    n=CONFIGS.index(cfg)
    program=g["program"]
    by_key={k:branches(g,cfg,k) for k in g["citations"]}
    enabled=set(g["profiles"][cfg]["active"])
    # 按各分量的实际来源列回指，不将证书个数相加充作独立规则数。
    selected={r["id"] for r in g["calendar"]["rules"] if r["mask"]&(1<<n)}
    cells={k for row in g["volumes"]["sources"].values() for k in row["sources"] if k in by_key}
    parts=dict(calendar=selected,courses=set(g["courses"]["projections"]),volumes=cells,
               wind=set(g["wind"]["rules"]),open_models=set(g["open_models"]["items"]),
               materials={k for z in g["materials"]["links"] for k in z["sources"]})
    out={}
    for name,keys in parts.items():
        ids=sorted({j for k in keys for j in by_key[k]})
        require(set(ids)<=enabled,("联立时合并到未启用规则",name))
        out[name]=dict(items=sorted(keys),laws=ids,not_asserted=sorted(k for k in keys if not by_key[k]))
    return out

def choose(g,cfg):
    plan=g["profiles"][cfg]
    m=g["instantiation"]["profiles"][cfg]["shared"]
    v=g["volumes"]["profiles"][cfg]
    objects=g["objects"]["profiles"][cfg]
    choices=g["open_models"]["product"]
    # 各案的选择并非每个病例的变量。肝重与两书计量方程共用 NJ.249.1。
    i=choices["coordinates"].index("NJ.249.1")
    assignment=choices["fixed_projection"]
    for c in choices["allowed"][i]:
        branch=v["branches"][c]
        alt=g["open_models"]["cases"]["NJ.249.1"]["choices"][c]
        require(c==branch["assignment"]["NJ.249.1"] and
                branch["liver"]==alt["value"]["amount"]*24 and
                branch["five_mass"]==alt["derived"]["total"]*24,"肝重选位在两模型间不一致")
    failures=[]
    if not m["extension"]:failures.append("columns")
    if not v["satisfiable"]:failures.append("volume")
    if not objects["functional"] or objects["missing_slots"]:failures.append("objects")
    if g["temporal_domains"]["profiles"][cfg]["mandatory_cycles"]:failures.append("temporal")
    if plan["impossible"]:failures.append("required")
    if g["clinical"]["profiles"][cfg]["summary"]["required_failures"]:failures.append("patient")
    if choices["compatible"]==0:failures.append("readings")
    if failures:return None,failures
    return dict(columns=sorted(set(plan["mandatory"].values())),
        common=m["forced_or_selected"],choice_branch=assignment,
        fixed_volume=v["branches"][assignment[i]]["selected"],
        remaining_slots="open_models.cases",object_table="objects.index",
        month_end=[3,6,9,12] if cfg!="original" else None,
        chosen_laws=plan["checked"],total_facts=check_expanded(g,cfg)),[]

def assess(g,cfg):
    p,profile=g["program"],g["profiles"][cfg]
    name="脉浮且咽喉干燥"
    idx=p["named"][name]
    case=next(r for r in profile["bad"] if r["input"]==idx)
    inputs=set(p["inputs"][idx])
    require(inputs<=set(g["conflicts"][cfg]["external"]) and legal(p["atoms"],inputs),"反例不在先定输入域")
    reasons={k for j in case["derivation"] for k,b in p["laws"][j][3].items() if b&(1<<CONFIGS.index(cfg))}
    require({"SH06A.45@2","SH06C.16@1"}<=reasons,"缺少第51、83条的同次反证")
    fixed,obstruction=choose(g,cfg)
    minima=g["conflicts"][cfg]
    witness=[i for i,_ in minima["inputs"] if set(minima["cores"][i][0])==inputs]
    require(len(witness)==1,"同次反例必须有固定全表逐删见证")
    labels=Counter(p["laws"][j][2] for j in profile["active"])
    clinical=g["clinical"]["profiles"][cfg]["summary"]
    return dict(overall="model" if fixed else "incompatible",common_model=fixed,blocked_by=obstruction,
        cases=len(set(profile["mandatory"].values())),impossible=profile["impossible"],
        reachable=clinical["reachable"] if fixed else None,local_reachable=clinical["local_reachable"],
        inaccessible=clinical["combined"],unbound_reachable=profile["reachable"],all_inputs_extend=False,
        uniform_counterexample=dict(input=idx,core=witness[0],sources=sorted(reasons)),
        nonempty=dict(classes=[p["named"][k] for k in p["named"] if k.startswith(("NJ/","WB/"))],
            courses=[p["named"][k] for k in ("先渴后呕","先呕后渴")],
            prescription_events=[p["named"]["JG17A.60@11/1"],p["named"]["JG17B.17@18/6"]],
            materia_medica=len({v[0] for v in g["objects"]["index"]["herbs"] if v[1]=="main"}),
            prescriptions=len(g["recipes"]),years=len(g["calendar"]["calendar"])),
        assertions=dict(labels),components=components(g,cfg),
        direct=[*PROOFS.keys()])

def build(g):
    return dict(proofs=PROOFS,wet=wet(g),profiles={cfg:assess(g,cfg) for cfg in CONFIGS},
        scope="共同赋值按同一处置或事件对取列，另固定有证共用的量、制本、药条和读法。"
              "未指明同人、同刻、同方的记录不强制同一。试验输入不冒充原文实例。",
        reconstruction="按 columns 取 profiles 的 model，并入 option_models.cases 同一列的补值及 common。"
                       "凡在 clinical.columns 中的规定列，按该表补入受诊者并用 clinical.deltas 取代原析取补值。"
                       "全部列使用同一有据关系表、同一制本属性表和同一份读法变量。")

def verify(g):
    data=g["joint_witness"]
    require(data==build(g),"总模型或阻断原因不一致")
    require(all(n in g["dependencies"] for names in [*PROOFS.values(),data["wet"]["proofs"]]
                for n in names),"联合判据缺少已审计证明")
    for cfg,summary in data["profiles"].items():
        plan=g["profiles"][cfg]
        require(sum(summary["assertions"].values())==plan["checked"],"参与闭包的约束未全部回代")
        if summary["common_model"]:
            cols=set(summary["common_model"]["columns"])
            req=summary["nonempty"]
            require(cols==set(plan["mandatory"].values()) and
                    all(set(req[k])<=cols for k in ("classes","courses","prescription_events")) and
                    req["materia_medica"]==365 and req["prescriptions"]==524 and req["years"]==60,
                    ("对象非空或共存",cfg))
        else:require(summary["blocked_by"] and summary["reachable"] is None,"不可满足配置不能给出可达结论")
    return True

def replay(g):
    jobs=[]
    for cfg,row in g["joint_witness"]["profiles"].items():
        if row["overall"]=="model":
            _,program,assignment=expand(g,cfg)
            jobs.append((program,assignment,None))
    if jobs:print(invoke(["--run","Replay.lean"],emit(jobs),len(jobs)),flush=True)
