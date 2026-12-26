"""受诊者、现病、平人和诊脉三部的人部。四者不按字面合并。"""
from global_ledger import require
from global_math import freeze
from global_books import sw_patient,ls_patient,sh_patient,jg_patient,wb_patient

BOOKS=(sw_patient,ls_patient,sh_patient,jg_patient,wb_patient)
ILL=("observed","病")
RECEIVING=("scope","patient")
DIET=("JG25.57@1","JG25.57@2")
CURRENT={*DIET,"LS74.5@1","LS47.31@14",
    *[f"NJ16.{i}@{j}" for i,n in ((12,3),(13,2),(14,2),(15,3),(16,2))
                               for j in range(2 if i==12 else 1,n+1)]}
DENIES=("SW17.39@5","LS08.8@21","SH02.7@1")
AFFIRMS=("NJ14.9@2","NJ14.23@9","NJ14.25@9","NJ14.27@9","NJ14.29@9","SH02.7@2")
LABELS={*("person."+k for k in (*DENIES,*AFFIRMS)),"person.normal","person.current"}
# 五十八难总称作为本次疾病分类，不能把单纯文字分类表当作实际病人。
NAN=["NJ57.6@"+str(j) for j in range(2,7)]


def qualify(k,f):
    if k in CURRENT:
        f["args"].update(requires_current_illness=True,subject_domain="current_illness")
    if k in ("SH02.7@1","SH02.7@2"):
        f["args"].update(subject_domain="examinee",diagnostic_time="持脉")
    if k in ("SW25.45@8","SW25.45@9","SW25.45@10"):
        f["args"].update(subject_domain="three_divisions",division=f["subject"][1])


def register(t,read,links):
    def link(name,keys,body,y,scope):
        label="person."+name
        j=t.add(body,y,"link/"+label,15,"bridge")
        links.append(dict(id=label,sources=keys,law=j,scope=scope,configs=15))
    def head(k):
        h,={t.rules[j][1] for j in t.routes[k] if t.sources[j][k]==15 and
            t.rules[j][2] in ("direct","existence","record")}
        return h
    for k in (*DENIES,*AFFIRMS):
        require(read(k)["object"][1] in ("病","无病","适得病"),k)
        link(k,[k],[head(k)],t.code(ILL,k in AFFIRMS),
             "当次得病判断才用于病人条件。平人不病和持脉时欠、呻之断分开，不能仅凭有诊察而知有病。")
    link("normal",["SW62.46@4","SW17.39@5"],[head("SW62.46@4")],head("SW17.39@5"),
        "在同次九候与阴阳条件满足后，按平人者不病。未将单一时令平脉作无病。")
    link("current",NAN,[t.code(RECEIVING),t.code(("class","NJ","伤寒总称"))],t.code(ILL),
        "五十八难五类作本次所诊疾病时才能取得现病判断，分类表本身不给患者。")


def verify(g):
    p=g["program"]
    q={freeze(a):i for i,a in enumerate(p["atoms"]) if i}
    links={x["id"]:x for x in g["correspondences"] if x["id"] in LABELS}
    def head(k):
        h,={p["laws"][j][1] for j in g["citations"][k]["laws"] if p["laws"][j][2] in
            ("direct","record","existence") and p["laws"][j][3].get(k)==15}
        return h
    for key,x in links.items():
        k=key[7:]
        guard,y,role,src=p["laws"][x["law"]]
        if k=="normal":
            require(x["sources"]==["SW62.46@4","SW17.39@5"] and
                    guard==[head("SW62.46@4")] and y==head("SW17.39@5"),k)
        elif k=="current":
            require(x["sources"]==NAN and set(guard)=={q[RECEIVING],q["class","NJ","伤寒总称"]} and y==q[ILL],k)
        else:
            require(x["sources"]==[k] and guard==[head(k)] and y==(-1 if k in DENIES else 1)*q[ILL],k)
    for k in CURRENT:
        for j in g["citations"][k]["laws"]:
            if p["laws"][j][2]=="direct":
                require({q[ILL],q[RECEIVING]}<=set(p["laws"][j][0]),("漏掉当次病者",k))
    for k in ("SH02.7@1","SH02.7@2"):
        j,=g["citations"][k]["laws"]
        require(q[ILL] not in p["laws"][j][0] and q[RECEIVING] in p["laws"][j][0],"受诊与现病混同")
    return True
