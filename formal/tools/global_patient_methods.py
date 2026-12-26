"""同一受诊者的温病下后脉浮。分别改动第51条的许可域与方剂、治法的关系。
每次重建后的整表都用同样的第十三条证候与公共量回放。不同医家的限定不相加。
"""
from itertools import product
from global_books.wb_patient import SCOPES
from global_program import TOPIC,ordered_codes,sign
from global_pulse_terms import A,I,P,BAN
from global_math import freeze
from global_solver_trials import _audit,_solve
from global_replay import emit,invoke
from global_ledger import require

SOURCES=["SH06A.45@1","SH06A.45@2","SH06A.45@3","WB01A.20@1","WB02B.19@1"]
SCOPE={"正文":[],"仅无汗":["无汗"],**SCOPES}
READINGS=("同一发汗","仅作指征")
METHODS=("麻黄汤","银翘汤")


def _data(g):
    p=g["program"]
    codes={freeze(a):i for i,a in enumerate(p["atoms"]) if i}
    more=[]
    def put(t):
        if t not in codes:
            codes[t]=len(p["atoms"])+len(more)
            more.append(list(t))
        return codes[t]
    def word(s):
        if s=="伤寒论伤寒":return codes["class","SH","伤寒"]
        if s=="不紧":return -put(("pulse_feature","examined","tight"))
        a,yes=sign(s)
        return put(a)*(1 if yes else -1)
    index={}
    for k in SOURCES:
        j,=[n for n in g["citations"][k]["laws"] if p["laws"][n][2]=="direct"]
        require(set(p["laws"][j][3])=={k},("读法替换牵动其他来源",k))
        index[k]=j
    where,grant,ma,ban,silver=[p["laws"][index[k]] for k in SOURCES]
    require(set(where[0])==set(grant[0])==set(ma[0])=={codes[A],codes[TOPIC]} and
            grant[1]==codes[P] and ban[1]==codes[BAN] and ban[0]==[codes["class","WB","温病"]] and
            {ma[1],silver[1]}=={codes["advised","prescribe",s] for s in METHODS},"发汗与两方对应错接")
    shared=g["instantiation"]["profiles"]["joint"]["shared"]
    require(shared["extension"],"比较须有相容共用量")
    first=set(silver[0])|{codes[TOPIC]}
    limits={k:[word(s) for s in words] for k,words in SCOPE.items()}
    switches=[put(("assumption","advice_implies_same_permission",s)) for s in METHODS]
    indication=put(I)
    return dict(laws=index,extra=more,background=shared["forced_or_selected"],
                first=list(ordered_codes(first)),switches=switches,limits=limits,
                advice=[ma[1],silver[1]],permit=codes[P],ban=codes[BAN],indication=indication,
                additional_sign=word("里通欲汗未能"),rapid=codes["pulse_feature","examined","rapid"])


def _cases(data,scope):
    guard=set(data["limits"][scope])
    original=set(data["first"])
    variants={"原证":original,"里通欲汗未能":original|{data["additional_sign"]},
        "另给该读条件":original|guard,"同诊另给数":original|{data["rapid"]}}
    for n in sorted(guard-original):variants["撤"+str(n)]=(original|guard)-{n}
    for n in data["first"]:variants["原证撤"+str(n)]=original-{n}
    ids={}
    names={}
    for label,values in variants.items():
        row=[]
        for mask in range(4):
            switches=[a if mask&(1<<i) else -a for i,a in enumerate(data["switches"])]
            point=ordered_codes([*values,*switches,*data["background"]])
            row.append(ids.setdefault(point,len(ids)))
        names[label]=row
    return names,[list(xs) for xs in ids]


def _program(g,d,scope,reading):
    p=g["program"]
    laws=p["laws"].copy()
    active=g["profiles"]["joint"]["active"].copy()
    # 保留脉浮为表的判断。只改变“可发汗”及同条“宜麻黄汤”的解释，其他条文仍按原配置生效。
    for k in SOURCES[1:3]:
        j=d["laws"][k]
        body,head,role,origins=laws[j]
        if k==SOURCES[1] and reading=="仅作指征":head=d["indication"]
        laws[j]=[list(ordered_codes([*body,*d["limits"][scope]])),head,role,origins]
    for tag,rx,marker in zip(METHODS,d["advice"],d["switches"]):
        active.append(len(laws))
        laws.append([[rx,marker],d["permit"],"bridge",{"method/"+tag:4}])
    return dict(p,atoms=p["atoms"]+d["extra"],laws=laws),active


def _table(d,cfg,solution):
    blocked={row["input"] for row in solution["bad"]}
    return {k:[i not in blocked for i in idx] for k,idx in cfg.items()}


def build(g):
    data=_data(g)
    scans=[]
    for scope,reading in product(SCOPE,READINGS):
        p,active=_program(g,data,scope,reading)
        names,inputs=_cases(data,scope)
        trial=_solve(p,active,inputs)
        scans.append(dict(scope=scope,reading=reading,checked=len(active),columns=names,inputs=inputs,
                          table=_table(data,names,trial),**trial))
    return dict(data,runs=scans,order=list(METHODS),conditions=SCOPE,source=SOURCES,
        limit="四列依次为不加方剂转用、仅麻黄汤、仅银翘汤、两方同时转用。"
              "每个开关另假定宜方给出许可、许可正是吴氏所禁的方法且同次。"
              "未开启不表示该方不能使人出汗。第52条原许可独立保留，另给同次同位数脉会改变结果。")


def verify(g):
    d=g["patient_methods"]
    require(all(d[k]==v for k,v in _data(g).items()) and d["conditions"]==SCOPE and
        len(d["runs"])==len(SCOPE)*len(READINGS),"同诊试设遗漏")
    for (scope,reading),r in zip(product(SCOPE,READINGS),d["runs"]):
        p,active=_program(g,d,scope,reading)
        names,inputs=_cases(d,scope)
        require(r["scope"]==scope and r["reading"]==reading and r["checked"]==len(active)
             and r["columns"]==names and r["inputs"]==inputs and r["table"]==_table(d,names,r),
             "试换解释未在同一输入上检验")
        _audit(p,active,r)
        for i,m in enumerate(r["model"]):
            if m:
                require({x for x in m if abs(x) in d["switches"]}=={x for x in inputs[i] if abs(x) in d["switches"]},
                        "模型擅加方法等同")
        table=r["table"]
        require(not any(table["同诊另给数"]),"第52条的独立许可被第51条解释覆盖")
        for k in ("原证","里通欲汗未能","另给该读条件"):
            direct=reading=="同一发汗"
            matched=k=="另给该读条件" or scope in ("正文","仅无汗")
            flags=[not (matched and (direct or m&1) or m&2) for m in range(4)]
            require(table[k]==flags,("同法或许可推导不符",scope,reading,k,table[k],flags))
    return True


def replay(g):
    d=g["patient_methods"]
    entries=[]
    for r in d["runs"]:
        p,active=_program(g,d,r["scope"],r["reading"])
        entries.append((dict(p,inputs=r["inputs"]),dict(r,active=active),None))
    print(invoke(["--run","Replay.lean"],emit(entries),len(entries)),flush=True)
