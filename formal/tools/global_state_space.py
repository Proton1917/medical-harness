"""用相同病程观察检查多体系能否共同延拓。改名、条件替换和追加同诊是不同试验。"""
from collections import defaultdict
from itertools import product
from global_books import sh_stages
from global_class_keys import PROJECTIONS, ORGAN_CASES, SAME_NAME, NJ_CONTEXT, TAGS
from global_bridges import schema
from global_ledger import require
from global_math import freeze
from global_program import TOPIC, norm, ordered_codes, circumstances, content
from global_replay import emit, invoke
from global_solver_trials import _solve, _audit

PREFIX="MedicalHarness.Global.StateSpace."
PROOFS=[PREFIX+x for x in ("joint_projection","necessary","family_iff","change_exact",
        "invariant","descends","indistinguishable","agreement_iff","three_sources","one_way","two_sites")]
BASE="共同状态/"
# Q 为本状态要核的问题，不能预填为输入。一个当前部位不消除其余部位。
Q=(("class","SH","阳明"),("site","WB","current","中焦"),("class","WB","阳明温病"),
   ("class","NJ16","心"),("site","WB","current","上焦"),("class","SH","少阴"),
   ("observed","表解"),("observed","面赤"))
CASES=("三系同诊","另有渴","另有不渴","撤内实","撤面目俱赤","只给面赤","脐上换脐左",
       "无十六难假令","湿温未明","上焦未清已入中焦","病初上焦","两书伤寒分读",
       "另给吴氏伤寒","阳明已知","伤寒明否少阴","少阴同次对齐试验","表未解","表解后")


def _functions(g):
    p=g["program"]
    ids={freeze(a):i for i,a in enumerate(p["atoms"]) if i}
    read=schema(g["formulae"],g["citations"])
    def direct(k):
        return [j for j in g["citations"][k].get("laws",[]) if p["laws"][j][2]
                in ("direct","record","existence") and p["laws"][j][3].get(k,0)&4]
    def head(k):
        h,={p["laws"][j][1] for j in direct(k)}
        return h
    return p,ids,read,direct,head


def endpoints(g):
    """由分书实参重建正反端点。不能拿来源名或掩码相等代替论元检查。"""
    p,ids,read,direct,head=_functions(g)
    rows={r["id"][6:]:r for r in g["correspondences"] if r["id"].startswith("state.")}
    used={}
    def test(key,source,body,y,mask=15):
        r=rows[key]
        j=r["law"]
        b,h,role,s=p["laws"][j]
        require(r["sources"]==source and r["configs"]==mask and
                b==list(ordered_codes(body)) and h==y,("分类关系的实际端点不符",key))
        if key.startswith("pulse.excluded."):
            require(j in direct(source[0]) and role=="direct",key)
        else:
            require(role=="bridge" and s["link/state."+key]==mask,key)
        used[key]=j
    for k,tag in PROJECTIONS.items():
        f=read(k)
        test(k,[k],[head(k)],ids[tag]*(-1 if f["mode"]=="否定" else 1))
    if "offset" in g and "links" in g:
        for link in g["links"]:
            source,=link["sources"]
            test("name."+source,[source],[head(source)],ids[tuple(link["target"])])
    test("exterior",["SH07B.40@1","SH07B.40@2","SH07B.40@4"],[head("SH07B.40@1")],-ids["observed","表解"])
    for site in ("上焦","中焦"):
        test("coexisting."+site,["WB02B.2@1"],[head("WB02B.2@1")],ids["site","WB","current",site])
    test("face",["WB02A.3@1","NJ16.6@1"],[ids["observed","面目俱赤"]],ids["observed","面赤"],12)
    for row,name,pos,site in ORGAN_CASES:
        key=row+"@"+str(pos)
        neg=row+"@"+str(pos+1)
        parts=[k for k in g["citations"][key]["joint"] if k not in (key,neg)]
        signs=[read(k)["object"][1] for k in parts]
        require(signs==read(key)["args"]["required_signs"] and read(key)["mode"]=="设例",key)
        common=[ids[NJ_CONTEXT],ids["observed","得"+name+"脉"]]
        evidence=[ids["exam","pressure",site,s] if s=="按之牢若痛" else ids["observed",norm(s)] for s in signs]
        target=ids["class","NJ16",name]
        test("pulse."+name,parts+[key],common+evidence,target)
        test("pulse.excluded."+name,[neg],common+[-v for v in evidence],-target)
    for x,y,keys in SAME_NAME:
        for a,b in ((x,y),(y,x)):
            test("align."+a[1]+"."+a[2],keys,[ids[a]],ids[b],8)
    require(set(used)==set(rows),"分类清单未穷尽")
    return used


def _given(g):
    """首例按原句拆开给，独立于用来生成主表输入的反向取前件方法。"""
    p,ids,_,_,_=_functions(g)
    yes=("不更衣","内实","大便难","面目俱赤","语声重浊","呼吸俱粗","大便闭","小便涩","苔老黄",
         "但恶热","日晡加重","得心脉","口干","喜笑","脐上有动气","烦心","心痛","掌中热而啘")
    facts={ids[TOPIC],ids[NJ_CONTEXT],ids["exam","pressure","脐上","按之牢若痛"],
           ids["class","WB","温病"],-ids["observed","aversion_cold"]}
    facts.update(ids["observed",x] for x in yes)
    facts.update(-ids["class","WB",x] for x in ("暑温","湿温","温疟"))
    require(set(p["inputs"][p["named"][BASE+"三系同诊"]])==facts,"三系病例擅加或遗漏前提")
    require(not any(abs(i) in {ids[t] for t in Q} for i in facts),"将目标预填为病历")
    return facts


def _choice(g):
    p,ids,_,_,_=_functions(g)
    _given(g)
    run=g["profiles"]["joint"]
    fixed=g["instantiation"]["profiles"]["joint"]["shared"]["forced_or_selected"]
    q=[ids[t] for t in Q]
    legal=set(g["conflicts"]["joint"]["external"])
    probes={}
    def add(xs):
        signature=ordered_codes([*fixed,*xs])
        return probes.setdefault(signature,len(probes))
    items=[]
    for name in CASES:
        i=p["named"][BASE+name]
        facts=set(p["inputs"][i])
        items.append(dict(name=name,column=i,input=add(facts),
            outside=sorted(facts-legal),ordinary_patient=add(facts|{ids[TOPIC]}),
            sides=[[add(facts|{y}),add(facts|{-y})] for y in q]))
    return dict(fixed=fixed,targets=q,cases=items,inputs=[list(t) for t in probes])


def _summary(g,d):
    bad={row["input"] for row in d["bad"]}
    pairs={}
    for r in d["cases"]:
        base=r["input"]
        verdict=[]
        for y,(a,b) in zip(d["targets"],r["sides"]):
            if base in bad:
                require(a in bad and b in bad,"矛盾背景下允许补真")
                result="输入冲突"
            else:
                require(a not in bad or b not in bad,"未给判断两侧均不可补，须单查")
                result="被排除" if a in bad else "必然" if b in bad else "未定"
            verdict.append(result)
        pairs[r["name"]]=dict(status=verdict,model=base not in bad,as_patient=r["ordinary_patient"] not in bad)
    return pairs


def _label_rename(g,d):
    """在全表中同步重排同体系标签，独立重算病例及正反补值。"""
    p=g["program"]
    groups=defaultdict(list)
    for i,a in enumerate(p["atoms"]):
        if a and a[0] in ("class","site"):groups[tuple(a[:-1])].append(i)
    move={i:j for ns in groups.values() for i,j in zip(ns,ns[1:]+ns[:1])}
    inv={v:k for k,v in move.items()}
    require(len(move)==len(inv) and set(move)==set(inv) and any(i!=j for i,j in move.items()),"标签非双射")
    def f(n,table=move):
        return (1 if n>=0 else -1)*table.get(abs(n),abs(n))
    rules=[[[f(a) for a in xs],f(y),kind,src] for xs,y,kind,src in p["laws"]]
    cols=[[f(a) for a in row] for row in d["inputs"]]
    options=[dict(x,trigger=f(x["trigger"]),members=[[f(a),None if b is None else f(b)]
             for a,b in x["members"]]) for x in p["options"]]
    target=dict(p,laws=rules,inputs=cols,options=options)
    active=g["profiles"]["joint"]["active"]
    result=_solve(target,active,cols)
    _audit(target,active,dict(result,inputs=cols))
    require({q["input"] for q in d["bad"]}=={q["input"] for q in result["bad"]} and
        all(set(a)=={f(n,inv) for n in b} for a,b in zip(d["model"],result["model"])),"按病名重排后状态或判断改变")
    return dict(pairs=[[i,j] for i,j in move.items()],laws=len(active),probes=len(cols))


def build(g):
    d=_choice(g)
    d.update(_solve(g["program"],g["profiles"]["joint"]["active"],d["inputs"]))
    return dict(d,profile="joint",views=TAGS,links=endpoints(g),rename=_label_rename(g,d),
        summary=_summary(g,d),proofs=PROOFS,
        keys=["person","course","examination","instant","site","method","decision"],
        meaning="一行绑定一名病人的同一次诊察。不同分类可多值。病初、传后、不同按诊部位分列。"
                "十六难另给假令，问本次受病归脏，不否认所得脉本身。试加目标及其明否只检验后果。",
        boundary="这些组合是预定的扩展试验，不并入原非空分母。outside 是超出普通外给域的设例证据。"
                 "基线保留同一读法与整组公共量，任何无模型行均不产生必然结论。")


def verify(g):
    d=g["state_space"]
    p=g["program"]
    require(d["links"]==endpoints(g) and all(d[k]==x for k,x in _choice(g).items()),"共同状态证据不符")
    require(all(x in g["dependencies"] for x in PROOFS) and d["proofs"]==PROOFS and
        d["views"]==TAGS and d["profile"]=="joint","缺少分类证明或适用域")
    _audit(p,g["profiles"]["joint"]["active"],d)
    shared=set(g["instantiation"]["shared_atoms"])
    require(all({x for x in row if abs(x) in shared}==set(d["fixed"]) for row in d["model"] if row),
            "分类试验逐人更换共同解释")
    require(_label_rename(g,d)==d["rename"] and d["summary"]==_summary(g,d),"临床见证或改名不符")
    s={k:v["status"] for k,v in d["summary"].items()}
    require(s["三系同诊"][:4]==["必然"]*4 and s["撤内实"][0]=="未定" and
            s["只给面赤"][:4]==["必然","未定","未定","必然"] and
            all(s[k][3]=="未定" for k in ("脐上换脐左","无十六难假令","撤面目俱赤")) and
            s["湿温未明"][1:3]==["未定","未定"] and
            s["上焦未清已入中焦"][1]==s["上焦未清已入中焦"][4]=="必然" and
            s["伤寒明否少阴"][5]=="被排除" and s["少阴同次对齐试验"]==["输入冲突"]*len(Q)
            and s["两书伤寒分读"][0]!="输入冲突" and s["另给吴氏伤寒"][0]=="输入冲突",
            "临床分类、反向替换或未知处理改变")
    results={r["name"]:set(d["model"][r["input"]]) for r in d["cases"]}
    left,right=results["另有渴"],results["另有不渴"]
    named=lambda xs:{j for j in xs if p["atoms"][abs(j)][0] in ("class","site")}
    thirst=p["atoms"].index(["observed","thirst"])
    require(left and named(left)==named(right) and thirst in left and -thirst in right,
            "未提供同标签异观察的实际见证")
    return True


def replay(g):
    d=g["state_space"]
    prog=dict(g["program"],inputs=d["inputs"])
    print(invoke(["--run","Replay.lean"],emit([(prog,dict(d,active=g["profiles"]["joint"]["active"]),None)]),1),flush=True)
