"""静态阅读页。只提取已回放行，不在页面另造一个推理器。"""
from pathlib import Path
import json
from global_queries import TITLES
from global_ledger import require
from global_program import STOPS

QUERIES=("B_and_C","F_N_T","F_N_not_B","F_T_not_C","I_not_P","dry_P")
CASES=("三系同诊","另有渴","另有不渴","撤内实","撤面目俱赤","只给面赤","脐上换脐左","无十六难假令",
       "湿温未明","上焦未清已入中焦","病初上焦","两书伤寒分读","另给吴氏伤寒",
       "阳明已知","伤寒明否少阴","少阴同次对齐试验","表未解","表解后")


def data_for(g):
    p=g["program"]; run=g["profiles"]["joint"]; current=g["state_space"]
    def phrase(a):
        atom=p["atoms"][abs(a)]
        op,*args=atom
        if op=="class":return {"WB":"吴氏","SH":"仲景","NJ":"难经"}.get(args[0],args[0])+" · "+args[1]
        if op=="case_domain":return "十六难假令"
        if op=="exam":return "按诊 · "+args[1]+args[2]
        if op=="time":
            t=dict(args[0])
            if t.get("days")==[5,6]:return "时序 · 五六日"
            return "时序 · "+str(t.get("event") or t.get("phase") or t)
        if op=="pulse_feature":return "诊脉 · "+str(args)
        if op=="scope" and args[0]=="patient":return "同一受诊者"
        if op=="scope":return "主体 · "+args[0]
        if op=="observed":return {"aversion_cold":"恶寒","thirst":"渴","fever":"发热",
            "floating_pulse":"脉浮"}.get(args[0],args[0])
        return str(atom)
    cases={}
    for row in current["cases"]:
        k=row["name"]
        facts=[n for n in current["inputs"][row["input"]] if n not in current["fixed"]]
        cases[k]=dict(signs=[["明否" if n<0 else "给定",phrase(n)]for n in facts],
            results=current["summary"][k]["status"],sides=row["sides"],column=row["column"])
    require(tuple(cases)==CASES,"页面试例序列有变")
    reg=g["regions"]; experiments={}
    total=valid=0
    for code,title in TITLES.items():
        shapes=g["relation_shapes"]["families"][code]
        exp=reg["experiments"][code];pf=exp["proof"]
        total+=shapes["summary"]["total"];valid+=shapes["summary"]["feasible"]
        rows=[]
        for i,(trial,relations) in enumerate(zip(pf["rows"],shapes["rows"])):
            require(i==trial["mask"]==relations["mask"] and bool(relations["joint"])==(trial["status"]=="sat"),
                    "不能混用互不兼容的关系投影")
            rows.append(dict(m=trial["model"],
                q=[[trial["targets"][k][z] for z in ("yes","no")] for k in QUERIES],
                combinations=[x for x,_ in relations["joint"]],
                h=[v["status"] for v in trial["hypotheses"].values()]))
        require(len(rows)==256,"八假设未查全")
        experiments[code]=dict(title=title,note=exp["description"],rows=rows,feasible=pf["sat"],
            blocked=pf["conflicts"],models=[[exp["points"][i] for i in m["points"]] for m in pf["models"]])
    stop={}
    for key,rx in STOPS.items():
        heads={p["laws"][j][1] for j in g["citations"][key]["laws"]}
        table=[int(any(v in heads for v in run["model"][p["named"][key+"/"+str(i)]])) for i in range(8)]
        require(sum(table)==(2 if rx=="桂枝汤" else 4),"展示读回错接")
        stop[rx]=dict(key=key,rows=table)
    methods=[dict(scope=x["scope"],reading=x["reading"],
        cells={k:x["table"][k] for k in ("原证","里通欲汗未能","另给该读条件","同诊另给数")})
        for x in g["patient_methods"]["runs"]]
    expect=g["clinical"]["profiles"]["joint"]["summary"]
    # 按联合表已实际核过的输入展示每个前件的作用。只问本条是否命中，不从缺证推出相反结果。
    trials=g["naming"]["tests"]
    row,=[x for x in trials["rows"] if x["item"]=="WB01F.2@1"]
    def direct(k):
        j,=[i for i in g["citations"][k]["laws"] if p["laws"][i][2]=="direct"]
        return j
    sequence=[row["source"],row["rule"],direct("WB01A.3@6"),direct("WB01A.20@1")]
    effects=[]
    variants=[("保留全部条件",row["full"])]
    variants.extend(("撤去"+phrase(a),i) for a,i in zip(p["laws"][row["source"]][0],row["omit"]))
    for title,i in variants:
        values=set(trials["model"][i])
        require(values,("撤证后基础输入已冲突，不能展示推断",i))
        hit=[values.issuperset(p["laws"][j][0]) and p["laws"][j][1] in values for j in sequence]
        effects.append(dict(title=title,number=i,hits=hit))
    require(len(effects)==9 and all(effects[0]["hits"]) and
        all(not x["hits"][0] for x in effects[1:]),"湿温命名观察不齐")
    return dict(cases=cases,fields=reg["fields"],names=reg["hypotheses"],pulse=experiments,
        wet=dict(laws=sequence,trials=effects),
        n=total,valid=valid,stops=stop,methods=methods,conditions=g["patient_methods"]["conditions"],
        full=expect["all_branches"],reachable=expect["reachable"],laws=run["checked"])


def render(g):
    obj=data_for(g)
    raw=json.dumps(obj,separators=(",",":"),ensure_ascii=False,allow_nan=False).replace("<","\\u003c")
    template=Path(__file__).with_suffix(".html").read_text(encoding="utf-8")
    require(template.count("@@DATA@@")==1,"阅读页数据入口")
    return template.replace("@@DATA@@",raw)
