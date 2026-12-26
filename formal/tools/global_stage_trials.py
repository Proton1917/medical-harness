"""第181、148、283条释读的全表替换。每次试验明确列出代入式和全部未变的背景。
同一病程的前情用 history 输入，既不由复诊补造前情，也不假定一次转属永远有效。"""
from itertools import product
from global_books import sh_stages as sh
from global_bridges import schema
from global_ledger import require
from global_math import freeze
from global_program import ordered_codes,content,circumstances
from global_solver_trials import _solve,_audit
from global_replay import invoke,emit
from global_state_space import BASE

GROUPS=(("base","ym_context","ym_subtypes"),("base","sy_fine"),("base","sy_cold"))
TITLES={"base":"本条分项","ym_context":"同病程亡津、胃燥与末三候","ym_subtypes":"第179条与金鉴三分配读",
        "sy_fine":"第148条按校者改沉细","sy_cold":"第283条另采无热之注"}


def layout(g):
    p=g["program"]
    active=g["profiles"]["joint"]["active"]
    read=schema(g["formulae"],g["citations"])
    ids={freeze(a):i for i,a in enumerate(p["atoms"]) if i}
    extra=[]
    def term(symbol):
        code=freeze(symbol)
        if code not in ids:
            ids[code]=len(p["atoms"])+len(extra)
            extra.append(list(symbol))
        return ids[code]
    laws={}
    indexes={}
    for choice,changes in sh.variants(read).items():
        entries=[]
        for k,f in changes.items():
            j,=g["citations"][k]["laws"]
            old,y,role,origins=p["laws"][j]
            require(role=="direct" and set(origins)=={k} and j in active and
                    y==ids[freeze(content(k,f))]*(-1 if f["mode"]=="否定" else 1),
                    ("改变前件却偷换结论或共用出处",k))
            indexes[k]=j
            for branch in circumstances(k,f):
                body=list(ordered_codes(term(a)*(1 if yes else -1) for a,yes in branch))
                entries.append([j,k,body,y])
        laws[choice]=entries
    common=g["instantiation"]["profiles"]["joint"]["shared"]["forced_or_selected"]
    seeds={}
    def named(name,facts):
        seeds[name]=list(ordered_codes([*common,*facts]))
    def base(k):
        return set(p["laws"][indexes[k]][0])
    def given(s):
        return set(p["inputs"][p["named"][BASE+s]])
    all_three=given("三系同诊")
    triad=base(sh.NAME)
    past=set(laws["ym_context"][0][2])-triad
    require(past=={ids["history","same_course",word] for word in sh.HISTORY},"181 条前情")
    named("同诊含前情",all_three|past)
    named("同诊仅三候",all_three)
    named("同诊缺内实",given("撤内实")|past)
    named("同诊仅前情",all_three-triad|past|{ids["scope","patient"]})
    for x in sorted(past):
        named("同诊撤"+extra[x-len(p["atoms"])][2],all_three|past-{x})
    for i,(_,k,row,_) in enumerate(laws["ym_subtypes"]):
        named("三分/"+str(i),row)
        for j,x in enumerate(row):
            named("三分/"+str(i)+"/撤"+str(j),set(row)-{x})
    for n in ("两书伤寒分读","另给吴氏伤寒","脐上换脐左","无十六难假令","只给面赤","湿温未明"):
        named(n,given(n)|past)
    for label,key in (("原脉",base(sh.NO)),("沉细",set(next(row for _,k,row,_ in laws["sy_fine"] if k==sh.NO)))):
        for positive in ("未见证","反汗出","另有无热"):
            more=set() if positive=="未见证" else base(sh.YES) if positive=="反汗出" else set(laws["sy_cold"][0][2])
            named(label+"/"+positive,key|more)
    for label in ("三系同诊","伤寒明否少阴","少阴同次对齐试验"):named("对照/"+label,given(label))
    return dict(forms=sh.variants(read),changes=laws,labels=TITLES,extra=extra,seeds=seeds,
         targets=[ids["class","SH","阳明"],ids["class","SH","少阴"],ids["class","WB","阳明温病"],
                  ids["class","NJ16","心"]],history=sorted(past),fixed=common)


def extension(g,d,choices):
    p=g["program"]
    rules=p["laws"].copy()
    touched=set()
    for choice in choices:
        for j,k,body,head in d["changes"].get(choice,[]):
            new=[body,head,*p["laws"][j][2:]]
            if j not in touched:
                rules[j]=new
                touched.add(j)
            else:
                rules.append(new)
    active=g["profiles"]["joint"]["active"]+list(range(len(p["laws"]),len(rules)))
    return dict(p,laws=rules,atoms=p["atoms"]+d["extra"]),active


def samples(d):
    rows={}
    def add(values):
        return rows.setdefault(tuple(ordered_codes(values)),len(rows))
    labels={}
    for name,facts in d["seeds"].items():
        i=add(facts)
        labels[name]=[i,*[add([*facts,a]) for y in d["targets"] for a in (y,-y)]]
    return dict(inputs=[list(v) for v in rows],columns=labels)


def verdict(d,run):
    failed={x["input"] for x in run["bad"]}
    outputs={}
    for k,(i,*sides) in d["columns"].items():
        values=[]
        for j in range(0,len(sides),2):
            a,b=sides[j:j+2]
            if i in failed:
                require(a in failed and b in failed,"前提不相容时仍输出单边判断")
                values.append("输入冲突")
            else:
                require(a not in failed or b not in failed,"正反都不能补却标可解")
                values.append("必然" if b in failed else "被排除" if a in failed else "未定")
        outputs[k]=values
    return outputs


def build(g):
    d=layout(g)
    d.update(samples(d))
    runs=[]
    for config in product(*GROUPS):
        p,active=extension(g,d,config)
        result=_solve(p,active,d["inputs"])
        runs.append(dict(result,configuration=list(config),laws=len(active),results=verdict(d,result)))
    return dict(d,runs=runs,scope="有据联合全表上分别代入三处释读。核验所列同诊和补值，未以局部试验重判所有病例。"
      "前情和额外脉词作为声明的试设给出。各读法不同时采纳。")


def verify(g):
    d=g["stage_trials"]
    spec=layout(g)
    spec.update(samples(spec))
    require(all(d[k]==x for k,x in spec.items()) and len(d["runs"])==12,"时点试验输入丢失")
    for config,run in zip(product(*GROUPS),d["runs"]):
        p,active=extension(g,d,config)
        require(run["configuration"]==list(config) and run["laws"]==len(active),"同一试验偷换读法")
        _audit(p,active,dict(run,inputs=d["inputs"]))
        r=verdict(d,run)
        require(r==run["results"],"替换后的两侧模型与结论不一致")
        ym,fine,cold=config
        expected="未定" if ym=="ym_subtypes" else "必然"
        require(r["同诊含前情"]==[expected,"未定","必然","必然"] and
                r["同诊仅三候"][0]==("必然" if ym=="base" else "未定") and
                r["同诊缺内实"][0]==r["同诊仅前情"][0]=="未定","三候、类型与前史混用")
        for pulse,same in (("原脉",fine=="base"),("沉细",fine=="sy_fine")):
            for given,on in (("未见证",False),("反汗出",cold=="base"),("另有无热",True)):
                need="输入冲突" if same and on else "被排除" if same else "必然" if on else "未定"
                require(r[pulse+"/"+given][1]==need,("少阴否定与时间范围",config,pulse,given))
    return True


def replay(g):
    d=g["stage_trials"]
    blocks=[]
    for run in d["runs"]:
        p,active=extension(g,d,run["configuration"])
        blocks.append((dict(p,inputs=d["inputs"]),dict(run,active=active),None))
    print(invoke(["--run","Replay.lean"],emit(blocks),len(blocks)),flush=True)
