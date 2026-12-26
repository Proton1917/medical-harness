"""临床分支的同人延拓。受诊者、现病与当次诊断有不同的证据。
以对象槽预先确定试验范围。不把体现在论说、平人、岁运中的人一律作在病者。
"""
from collections import defaultdict
from global_ledger import require
from global_math import CONFIGS, VARIABLES, freeze
from global_program import TOPIC,ordered_codes
from global_closure import accepted,consequences
from global_solver_trials import _solve,_audit
from global_replay import emit,invoke
from global_people import ILL,DIET
import global_carriers
from global_books import sw_patient,ls_patient,sh_patient,jg_patient,jg_reports,jg_anaphora,wb_anaphora,wb_named
from global_books import wb_gains_extra,shjg_forecast

_PROOFS=["MedicalHarness.Global.Interpretation.Patients."+s for s in (
    "add_iff","projection","reachable_iff","encoded_iff","registry_iff","already_known",
    "rejection_iff","failure_iff","together_iff","extend_iff","merge_iff","separate_not_joint",
    "same_observation","person_not_patient")]
PRIMARY=("direct","existence","record","embedded","subclaim")
STUDIES=(sw_patient,ls_patient,sh_patient,jg_patient,jg_reports,jg_anaphora,wb_anaphora,
         wb_named,global_carriers,wb_gains_extra,shjg_forecast)


def _eligible(g,cfg):
    p=g["program"]
    n=CONFIGS.index(cfg)
    mask=1<<n
    rules=p["laws"]
    index={tuple(xs):j for j,xs in enumerate(p["inputs"])}
    branches=defaultdict(set)
    for k,cite in g["citations"].items():
        if cite["use"]=="parameter":continue
        form=g["parameters"].get(k,{}).get("original" if n==0 else "selected",g["formulae"][cite["formula"]])
        if "person" not in VARIABLES[form["frame"]] and not form["args"].get("patient_frame"):continue
        for j in cite.get("laws",()):
            needs,_,role,refs=rules[j]
            if role in PRIMARY and refs[k]&mask:branches[index[tuple(needs)]].add(j)
    return sorted(branches),branches


def _seeds(g,cfg):
    p=g["program"]
    shared=g["instantiation"]["profiles"][cfg]["shared"]
    fixed=shared["forced_or_selected"] if shared["extension"] else []
    cols,branches=_eligible(g,cfg)
    ids={freeze(x):i for i,x in enumerate(p["atoms"]) if i}
    t=ids[TOPIC]
    def terms(k):
        j,=[j for j in g["citations"][k]["laws"] if p["laws"][j][2] in PRIMARY]
        return set(p["laws"][j][0])
    yawn=terms("SH02.7@1")
    groan=terms("SH02.7@2")
    normal=terms("SW62.46@4")
    clinical=terms("WB02B.19@1")
    known_ill=ids[ILL]
    special={
        "仅受诊":{t},"已病":{t,known_ill},"无现病":{t,-known_ill},
        "持脉而欠":yawn,"持脉而呻":groan,"同次兼欠呻":yawn|groan,
        "阴阳匀平九候若一":normal|{t},"撤阴阳匀平":normal-{ids["observed","阴阳匀平"]}|{t},
        "五十八难总称":{t,ids["class","NJ","伤寒总称"]},
        "对照仅见脉浮":{t,ids["observed","floating_pulse"]},
        "温病下后无汗脉浮":clinical|{t},"实际另给有病":clinical|{t,known_ill},
        "两脉等而未断病":terms("LS74.5@1")-{known_ill},"已病且两脉等":terms("LS74.5@1"),
    }
    inputs=[list(ordered_codes([t,*p["inputs"][j],*fixed])) for j in cols]
    named={k:len(cols)+i for i,k in enumerate(special)}
    inputs.extend(list(ordered_codes([*facts,*fixed])) for facts in special.values())
    return dict(columns=cols,topic=t,common=fixed,named=named,shared_possible=shared["extension"],
                extra=inputs[len(cols):]),inputs,branches


def _compress(g,cfg,spec,trials):
    rows=[]
    base=g["profiles"][cfg]["model"]
    fixed=set(spec["common"])
    for i,m in enumerate(trials["model"]):
        prior=base[spec["columns"][i]] if i<len(spec["columns"]) else []
        require(not m or set(m).issuperset(prior),"临床延拓丢失旧后件")
        rows.append(sorted(set(m)-fixed-set(prior)))
    return rows


def unpack(g,cfg,data=None):
    d=g["clinical"]["profiles"][cfg] if data is None else data
    p,origin=g["program"],g["profiles"][cfg]
    inputs=[list(ordered_codes([d["topic"],*p["inputs"][j],*d["common"]])) for j in d["columns"]]+d["extra"]
    failed={row["input"] for row in d["bad"]}
    rows=[origin["model"][i] for i in d["columns"]]+[[] for _ in d["extra"]]
    models=[[] if i in failed else sorted([*set(original).union(d["common"],d["deltas"][i])])
            for i,original in enumerate(rows)]
    return dict(inputs=inputs,model=models,bad=d["bad"],active=origin["active"])


def _results(g,cfg,meta,tests,branches):
    p=g["program"]
    original=g["profiles"][cfg]
    dead={r["input"] for r in tests["bad"]}
    before={r["input"] for r in original["bad"]}
    required=set(original["mandatory"].values())
    cols=meta["columns"]
    failed={cols[i] for i in dead if i<len(cols)}
    mandatory=sorted(set(cols)&required)
    new=failed-before
    blocked=sorted(j for i in failed for j in branches[i])
    inaccessible=sorted(set(blocked)|set(original["unreachable"]))
    additional=sorted(j for i in new for j in branches[i])
    require(not (before & set(cols))-failed,"原受阻病例被正面补入后消失")
    summary=dict(columns=len(cols),branches=sum(map(len,branches.values())),required=len(mandatory),
        blocked=blocked,added=additional,original=original["unreachable"],combined=inaccessible,
        all_branches=original["branches"],local_reachable=original["branches"]-len(inaccessible),
        required_failures=sorted(failed&required),same_parameters=meta["shared_possible"])
    summary["reachable"]=summary["local_reachable"] if meta["shared_possible"] and not summary["required_failures"] else None
    return summary


def acquired(g,spec,test):
    p=g["program"]
    run=g["profiles"]["joint"]
    base=run["model"]
    live,fired,errors=consequences(p["laws"],test["active"],test["inputs"])
    gained=defaultdict(set)
    for j in run["active"]:
        body,h,role,refs=p["laws"][j]
        if not h or role not in ("direct","subclaim","existence"):continue
        for i in fired.get(j,()):
            if i>=len(spec["columns"]) or i in errors:continue
            col=spec["columns"][i]
            if h in base[col]:continue
            for k,mask in refs.items():
                if mask&4 and g["citations"][k]["use"]!="parameter":gained[k].add(col)
    return {k:sorted(v) for k,v in sorted(gained.items())}


def gain_studies(g,research):
    from global_bridges import schema
    read=schema(g["formulae"],g["citations"])
    return {k:detail for m in STUDIES for k,detail in m.gains(research,read,g["parameters"]).items()}


def build(g,research):
    profiles={}
    for cfg in CONFIGS:
        meta,inputs,branches=_seeds(g,cfg)
        result=_solve(g["program"],g["profiles"][cfg]["active"],inputs,cfg)
        profiles[cfg]=dict(meta,bad=result["bad"],deltas=_compress(g,cfg,meta,result),
                          summary=_results(g,cfg,meta,result,branches))
    gains=acquired(g,profiles["joint"],unpack(g,"joint",profiles["joint"]))
    reviewed=gain_studies(g,research)
    return dict(profiles=profiles,proofs=_PROOFS,acquired=gains,reviewed=reviewed,
        no_longer_gained=sorted(reviewed.keys()-gains.keys()),pending=sorted(gains.keys()-reviewed.keys()),
        scope="仅对含人实参的原分支补同一受诊者。受诊者仍须另证现病。原始名录、方本、药条、"
              "历法等适用域不变。需共存的临床列使用原非空列和同一份共用量；合并失败时只报局部结果。",
        reconstruction="按 columns 取原 profiles.model 的同号集合，并入 common、deltas。extra 为追加试验，"
                        "只有 common 和本行 deltas。反证行没有模型。")


def verify(g,research):
    d=g["clinical"]
    require(d["proofs"]==_PROOFS and all(k in g["dependencies"] for k in _PROOFS),"同人投影定理缺失")
    p=g["program"]
    require(d["reviewed"]==gain_studies(g,research) and
        d["acquired"]==acquired(g,d["profiles"]["joint"],unpack(g,"joint")) and
        d["no_longer_gained"]==sorted(d["reviewed"].keys()-d["acquired"].keys()) and
        d["pending"]==sorted(d["acquired"].keys()-d["reviewed"].keys()),"同诊增量回指不符")
    ids={freeze(x):i for i,x in enumerate(p["atoms"]) if i}
    def target(k):
        h,={p["laws"][j][1] for j in g["citations"][k]["laws"] if p["laws"][j][2] in PRIMARY}
        return h
    diet=set(map(target,DIET))
    for cfg in CONFIGS:
        group=d["profiles"][cfg]
        meta,inputs,branches=_seeds(g,cfg)
        require(all(group[k]==v for k,v in meta.items()) and len(group["deltas"])==len(inputs),"同诊输入域差异")
        test=unpack(g,cfg)
        require(test["active"]==list(accepted(p["laws"],cfg)) and inputs==test["inputs"] and
                group["summary"]==_results(g,cfg,meta,test,branches),"同诊未完整回代")
        _audit(p,test["active"],test,cfg)
        require(_compress(g,cfg,meta,test)==group["deltas"],"重复或无效的病例补值")
        if meta["shared_possible"]:
            shared=set(g["instantiation"]["shared_atoms"])
            require(all({j for j in row if abs(j) in shared}==set(meta["common"])
                for row in test["model"] if row),"同一病人试验偷换全书常量")
        def facts(key):return set(test["model"][meta["named"][key]])
        ill=ids[ILL]
        for k in ("仅受诊","无现病","持脉而欠","阴阳匀平九候若一"):
            require(facts(k) and not diet.intersection(facts(k)) and ill not in facts(k),("误从人推出病者",cfg,k))
        for k in ("已病","持脉而呻","五十八难总称"):
            require(diet|{ill}<=facts(k),("已病未转用",k))
        require(-ill in facts("持脉而欠") and -ill in facts("阴阳匀平九候若一") and
            -ill not in facts("撤阴阳匀平") and not facts("同次兼欠呻") and
            target("LS74.5@1") not in facts("两脉等而未断病") and
            target("LS74.5@1") in facts("已病且两脉等"),"同病、平人或诊脉范围")
        require(not facts("温病下后无汗脉浮") and not facts("实际另给有病") and facts("对照仅见脉浮"),
                "下后无汗脉浮失去同次对照")
        # 直接反证核验之外，再从所有有向规则找真正必到的端点，防止用任意补值冒充推论。
        live,_,errs=consequences(p["laws"],test["active"],inputs)
        require(set(errs)=={row["input"] for row in test["bad"]},"受诊条件与不相容判定不同")
        require(all(meta["named"][k] in live[ill] for k in ("持脉而呻","已病","五十八难总称")) and
                all(meta["named"][k] in live[-ill] for k in ("持脉而欠","阴阳匀平九候若一")),"未给诊断证据")
        controls=[k for k in ("SH06A.45@2","WB01A.20@1") if meta["named"]["温病下后无汗脉浮"] in live[target(k)]]
        require(len(controls)==2,"两书的同一发汗判断没有实际进入反证")
    return True


def replay(g):
    jobs=[]
    for cfg in CONFIGS:
        result=unpack(g,cfg)
        jobs.append((dict(g["program"],inputs=result["inputs"]),result,None))
    print(invoke(["--run","Replay.lean"],emit(jobs),len(jobs)),flush=True)
