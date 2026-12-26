"""主体、当次观察与共同论域的有据对应。相同显示文字只产生候选，不是编译依据。"""
from global_ledger import require
from global_books import sw_subject_use,lsnj_subject_use,shjg_subject_use,wb_subject_use

MODULES=(sw_subject_use,lsnj_subject_use,shjg_subject_use,wb_subject_use)
BOOKS=dict(SW=sw_subject_use,LS=lsnj_subject_use,NJ=lsnj_subject_use,SH=shjg_subject_use,
           JG=shjg_subject_use,WB=wb_subject_use)
OBSERVATIONS={k:s for m in MODULES for k,s in m.BIND.items()}
SCOPES={k:terms for m in MODULES for k,terms in m.CONDITIONS.items()}
CLASSES={**wb_subject_use.CLASS_CONDITIONS,**shjg_subject_use.CLASS_CONDITIONS}
DECISIONS={k:note for m in MODULES for k,note in m.BASIS.items()}
require(len(DECISIONS)==sum(len(m.BASIS) for m in MODULES) and
        OBSERVATIONS.keys()|SCOPES.keys()|CLASSES.keys()<=DECISIONS.keys(),"主体对读失去定位")


def bind(loc,it,out):
    k=it["id"]
    if k not in DECISIONS:return out
    mod=BOOKS[k[:2]]
    require(k in mod.BASIS,k)
    out=mod.bind(loc,it,out)
    if DECISIONS[k] not in out.get("basis",""):
        out["basis"]=" ".join(filter(None,(out.get("basis"),DECISIONS[k])))
    args=out.setdefault("bind",{})
    if k in OBSERVATIONS:
        args["observed_subject"]=OBSERVATIONS[k]
    if k in SCOPES:
        require(not set(SCOPES[k]).intersection(CLASSES.get(k,())) and
                OBSERVATIONS.get(k) not in SCOPES[k],("同一词位重复转换",k))
        args["scope_conditions"]=list(SCOPES[k])
    if k in CLASSES:args["class_conditions"]=list(CLASSES[k])
    return out


def index(g):
    from global_math import freeze
    from global_program import norm
    refs=g["citations"]
    p=g["program"]
    where={freeze(t):n for n,t in enumerate(p["atoms"]) if n}
    repeated=[]
    for k in sorted(DECISIONS):
        c=refs[k];f=g["formulae"][c["formula"]]
        require(DECISIONS[k] in c.get("basis",""),("漏掉主体或条件的释义依据",k))
        if k in OBSERVATIONS:
            require(f["subject"][1]==f["args"]["observed_subject"]==OBSERVATIONS[k],k)
        if k in SCOPES:
            require(f["args"]["scope_conditions"]==list(SCOPES[k]),k)
        if k in CLASSES:
            require(f["args"]["class_conditions"]==list(CLASSES[k]),k)
        if f["subject"][1] in SCOPES.get(k,()):
            token=where["scope",norm(f["subject"][1])]
            for j in c["laws"]:
                xs,_,role,origins=p["laws"][j]
                if role=="direct" and origins[k]&4:
                    require(xs.count(token)==1 and
                          not any(list(p["atoms"][abs(a)])==["observed",norm(f["subject"][1])] for a in xs),
                          ("同一题域在同一前件重复取证",k,j))
                    repeated.append([k,j,token])
    return dict(items=sorted(DECISIONS),observed=OBSERVATIONS,scopes=SCOPES,classes=CLASSES,shared=repeated,
        retained=dict(SW=sw_subject_use.SEPARATE,LS_NJ=lsnj_subject_use.SEPARATE,
                      SH_JG=shjg_subject_use.RETAINED,WB=wb_subject_use.HELD,
                      BC={"干姜、升麻":"序录药名与各品主条号指向目录。食禁和方药配伍须另给实物、作用和所需条件。"}),
        scope="按分项回查实际用作主体的原子及复用的条件。shared 列出有据联合表中主体与同名条件只取一次证的分项、律号、原子号。")


def verify(g,research):
    data=g["subject_use"]
    require(data==index(g),"同一受事的归并丢失或另加")
    for mod in MODULES:mod.verify(g,research)
