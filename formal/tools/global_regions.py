"""复合脉候不是数值。先行声明观察域、比较的同一性和规则口径，再求有证据的模型。
F、N、T 是同一诊察点的特征，A、B、C 是脉名。只对目标域做有限归约。
"""
from collections import defaultdict, Counter
from itertools import product
from global_bridges import schema
from global_math import freeze
from global_program import TOPIC,ordered_codes
from global_ledger import require
from global_pulse_terms import A,B,C,F,N,T,THIN,CHI,PAST,I,P,BAN,PERMIT
from global_replay import invoke,emit
from global_solver_trials import _solve, _audit
import global_solver_regions as solver

HYPOTHESES={
    "H1":"B ⊆ A", "H2":"C ⊆ A", "H3":"B ∩ C = ∅", "H4":"B = F ∩ N", "H5":"C = F ∩ T",
    "H6":"D₅₁ = F", "H7":"∅ ≠ D₅₁ ⊊ F", "H8":"I = P"}
FEATURES={"A":"脉浮原称","B":"脉浮数原称","C":"脉浮紧原称","F":"浮特征","N":"数特征",
          "T":"紧特征","I":"一般可汗指征","P":"本次最终许可"}
FIELDS=[A,B,C,F,N,T,I,P]
FAMILIES={
    "open":("components",False,"unreported","仅保留各有例证的局部分释，连书的普遍分解未定。"),
    "projection":("components",True,"unreported","另试浮数、浮紧均可逐项投影，不预设逆推。"),
    "retained":("components",False,"named","加一例下后仍诊为浮数。是否分解仍待验。"),
    "reexamined":("components",False,"features","另给下后仍称浮数且同次同位浮、数均有的复诊例。"),
    "same_label":("named",False,"named","把第52条前件按浮数合名读，并给下后仍浮数的对照例。"),
    "qualified":("qualified",True,"features","《医宗金鉴》伤寒无汗表实之释。给复诊浮数，不擅补表实。"),
    "without_alignment":("components",False,"other_site","不额外要求第50条浮紧与一般规则的脉位对齐。禁令保留，另有分部对照。"),
    "dry_float":("components",False,"dry_float","另给同次脉浮原称与咽喉干燥的共现。"),
    "rapid_only":("components",False,"rapid_only","复诊给同一次浮与数两项，不据此补写浮数合名。"),
}
EVIDENCE=("SH06A.43@2","SH06A.44@3","SH06A.45@2","SH06A.46@1","SH06C.16@1")
SH_CONDITIONS={
    "SH06A.43@2":[TOPIC,PAST,("observed","after_purgation"),("observed","身重"),("observed","心悸")],
    "SH06A.44@3":[TOPIC,C,CHI],
    "SH06A.45@2":[TOPIC,A],
    "SH06A.46@1":[TOPIC,F,N],
    "SH06C.16@1":[TOPIC,("observed","咽喉干燥")]}
PHASES=("ordinary","after","chi","dry")
# 每项均给另一个能区别取值的模型或排除证明。不存在未提及即否定的输入。
TARGETS=("B_and_C","only_B","only_C","F_N_T","F_N_not_B","F_T_not_C",
         "B_without_features","C_without_features","I_not_P","P_not_I","A_not_P",
         "B_not_P","C_not_P","F_not_D51","after_F_N","after_not_F","chi_F","chi_not_F",
         "dry_A","dry_F","dry_I","dry_P","C_F_not_A","B_F_not_A")


def codes(p):
    return {freeze(x):i for i,x in enumerate(p["atoms"]) if i}


def primary(g,k):
    p=g["program"]
    matches=[j for j in g["citations"][k]["laws"] if p["laws"][j][3][k]&4 and
             p["laws"][j][2] in ("direct","existence","record")]
    require(len(matches)==1,(k,matches))
    return matches[0]


def change(g,reading):
    """同一表内保留每条规则和证据，仅在列明的分项上切换语义。"""
    p=g["program"]
    laws=p["laws"].copy()
    atoms=p["atoms"].copy()
    code=codes(p)
    if I not in code:code[I]=len(atoms);atoms.append(list(I))
    def term(t):
        if t not in code:code[t]=len(atoms);atoms.append(list(t))
        return code[t]
    diagnosis=[term(("class","SH","伤寒")),-term(("observed","perspiration")),term(("observed","表实"))]
    attr={}
    for k,req in SH_CONDITIONS.items():
        j=primary(g,k)
        body,head,kind,refs=laws[j]
        require(set(body)=={code[x] for x in req} and head==code[P if k in PERMIT else BAN],("原文约束",k))
        attr[k]=j
    edits=[]
    flat=reading in ("flat","only51","only52","separate49","separate50")
    for prefix in ("SH06A.43","SH06A.44","SH06A.45","SH06A.46"):
        for k,c in g["citations"].items():
            if not k.startswith(prefix+"@"):continue
            for j in c.get("laws",()):
                body,head,kind,refs=laws[j]
                if not refs.get(k,0)&4:continue
                need=set(body)
                if flat:
                    if prefix=="SH06A.43" and code[PAST] in need and reading!="separate49":
                        need.remove(code[PAST]);need.update((code[A],code[N]))
                    if prefix=="SH06A.44" and code[C] in need and reading!="separate50":
                        need.remove(code[C]);need.update((code[A],code[T]))
                    if prefix=="SH06A.46":
                        need.remove(code[F]);need.add(code[A])
                    if (reading=="only51" and k==PERMIT[1]) or (reading=="only52" and k==PERMIT[0]):
                        head=code[I]
                elif prefix in ("SH06A.45","SH06A.46"):
                    if reading=="qualified":need.update(diagnosis)
                    if reading=="named" and prefix=="SH06A.46":
                        need.difference_update([code[F],code[N]]);need.add(code[B])
                    if k in PERMIT and reading!="direct":head=code[I]
                new=[list(ordered_codes(need)),head,kind,refs]
                if laws[j]!=new:
                    require(set(refs)=={k},("语义切换波及同律其他引文",k))
                    laws[j]=new
                    edits.append([k,j,new[0],head])
    if reading=="both_layered":
        w="WB01D.17@2"
        j=primary(g,w)
        body,head,kind,refs=laws[j]
        require(set(refs)=={w} and freeze(atoms[head])==("advised","act","induced_sweating"),w)
        value=term(("general_advice","act","induced_sweating"))
        laws[j]=[body,value,kind,refs]
        edits.append([w,j,body,value])
    contexts=[[code[TOPIC]],list(laws[attr[EVIDENCE[0]]][0]),
              [code[TOPIC],code[CHI]],list(laws[attr[EVIDENCE[4]]][0])]
    if reading=="qualified":
        # 同一复诊情景可具三项限定，也可另有明确反证。未提及不当作表实的反面。
        contexts=[[*row,*diagnosis] for row in contexts]+[[*row,-diagnosis[2]] for row in contexts]
    return dict(p,laws=laws,atoms=atoms),code,contexts,dict(sources=attr,edits=edits)


def equation(bits,scope):
    a,b,c,f,n,t,i,p=bits
    d=a and scope
    return (not b or a,not c or a,not(b and c),b==(f and n),c==(f and t),
            d==f,True,i==p)


def goals(bits,stage,scope):
    a,b,c,f,n,t,i,p=bits
    return (b and c,b and not c,c and not b,f and n and t,
        f and n and not b,f and t and not c,b and not(f and n),c and not(f and t),
        i and not p,p and not i,a and not p,b and not p,c and not p,f and not (a and scope),
        stage=="after" and f and n,stage=="after" and not f,stage=="chi" and f,stage=="chi" and not f,
        stage=="dry" and a,stage=="dry" and f,stage=="dry" and i,stage=="dry" and p,
        c and f and not a,b and f and not a)


def inputs(g,reading):
    program,ids,contexts,meta=change(g,reading)
    field=[ids[t] for t in FIELDS]
    active=g["profiles"]["joint"]["active"]
    # 明确的总赋值是模型中的补全，不是从输入的缺记得到的明否。
    # 全域共同参数在全表回代，不在某个候选点按需替换。
    required=g["joint_witness"]["profiles"]["joint"]["common_model"]
    require(required is not None,"主配置未具备共同基础模型")
    fixed=required["common"]
    rows=[]
    for ctx in contexts:
        for m in range(256):
            row=[n if m>>j&1 else -n for j,n in enumerate(field)]
            rows.append(list(ordered_codes([*fixed,*ctx,*row])))
    meta.update(fields=field,contexts=contexts,active_count=len(active))
    return dict(program,inputs=rows),active,meta


def candidates(g,reading):
    program,active,meta=inputs(g,reading)
    solved=_solve(program,active,program["inputs"])
    # 对照：所有非试设的必需实例在相同规则解释下仍须可共存。
    from global_witness import expand
    cols,p,required=expand(g,"joint")
    required_models=required["model"]
    extended=[]
    basis=meta["fields"][6]
    require(all(basis not in program["laws"][j][0] and -basis not in program["laws"][j][0]
                for j in active),"指征产生额外后继，须重新合并全部规定列")
    for n,m in zip(cols,required_models):
        v=set(m)
        for _,j,b,h in meta["edits"]:
            if set(b)<=v and h not in v:
                require(h==basis and -basis not in v,("固定见证尚未延展",reading,n,j))
                v.add(basis);extended.append(n)
    return dict(meta,**solved,common_inputs=len(cols),extended=extended)


def table(data,family):
    reading,project,retained,description=FAMILIES[family]
    masks=[];parameters=[];points=[]
    requests=defaultdict(list)
    targets={k:[] for k in TARGETS}
    # 对照组的非空要求必须在搜索以前声明。不能先看哪一行可满足再改分母。
    for key in ["name_A","name_B_with_features","name_C_with_features","applies51","applies52",
                "history49","conditional50","dry83","width"]:
        requests[key]=[]
    if retained!="unreported":requests["followup"]= []
    for r,model in enumerate(data[reading]["model"]):
        if not model:continue
        stage=PHASES[(r//256)%len(PHASES)]
        bits=tuple(bool(r>>i&1) for i in range(8))
        a,b,c,f,n,t,i,p=bits
        if project and (b and not(f and n) or c and not(f and t)):continue
        within=reading!="qualified" or r//256<len(PHASES)
        d=a and within
        applies52=within and (b if reading=="named" else f and n)
        require((not a or f) and (not (d or applies52) or i) and
                (not p or (stage not in ("dry","after") and not(stage=="chi" and c))),
                ("脉候全表回代",reading,r))
        for narrow in (False,True):
            if not narrow and d!=f:continue
            s=len(masks)
            points.append(r)
            values=list(equation(bits,within))
            # H7 要求至少一个 F 而不在 D 的点，另由 width 的非空见证担保。
            values[6]=narrow
            masks.append(sum(1<<j for j,y in enumerate(values) if y))
            parameters.append(int(narrow))
            required={"name_A":a and stage=="ordinary","name_B_with_features":b and f and n and stage=="ordinary",
                 "name_C_with_features":c and f and t and stage=="ordinary","applies51":d,
                 "applies52":applies52,"history49":stage=="after","conditional50":stage=="chi" and
                      (c or retained=="other_site"),
                 "dry83":stage=="dry","width":not narrow or (f and not d)}
            if retained!="unreported":
                required["followup"]={"named":stage=="after" and b,"features":stage=="after" and b and f and n,
                    "rapid_only":stage=="after" and f and n,"dry_float":stage=="dry" and a,
                    "other_site":stage=="chi"}[retained]
            for name,on in required.items():
                if on:requests[name].append(s)
            for name,on in zip(TARGETS,goals(bits,stage,within)):
                if on:targets[name].append(s)
    return dict(masks=masks,domains=dict(requests),targets=targets,parameters=parameters),points


def variants(g):
    """完整的直接读法、分层读法和旧平铺读法均回算所有前件，保留改变的规则号及模型。"""
    out={}
    for name in ("flat","separate49","separate50","only51","only52","direct",
                 "components","named","qualified","both_layered"):
        p,ids,contexts,meta=change(g,name)
        active=g["profiles"]["joint"]["active"]
        paths=[j for j in active if p["laws"][j][2] in ("direct","record","existence","embedded","subclaim")]
        given={tuple(x):i for i,x in enumerate(p["inputs"])}
        for j in paths:
            row=tuple(p["laws"][j][0])
            if row not in given:given[row]=len(given)
        tests={label:given.setdefault(ordered_codes(xs),len(given))
            for label,xs in {"49_after":contexts[1],"49_still_B":[*contexts[1],ids[B]],
              "49_seen_FN":[*contexts[1],ids[F],ids[N]],"50_chi":[*contexts[2],ids[C]],
            "51_dry":[*contexts[3],ids[A]], "52_dry":[*contexts[3],ids[F],ids[N]],
            "wind":[ids["class","WB","伤寒"],ids["observed","自汗"],ids["observed","兼风"]]}.items()}
        rows=list(map(list,given))
        trial=_solve(p,active,rows)
        bad={x["input"] for x in trial["bad"]}
        dead=[j for j in paths if given[tuple(p["laws"][j][0])] in bad]
        actual=[k for j in dead for k in p["laws"][j][3] if k.startswith("SH")]
        mandatory=set(g["profiles"]["joint"]["mandatory"].values())
        require(not bad&mandatory,("试验与必需实例冲突",name,bad&mandatory))
        out[name]=dict(meta,tests=tests,new_inputs=rows[len(p["inputs"]):],
            unreachable=dead,shanghan=actual,bad=trial["bad"],
            models=[[i,m]for i,m in enumerate(trial["model"])
                    if i>=len(p["inputs"]) or m!=g["profiles"]["joint"]["model"][i]])
    return out


def build(g):
    data={r:candidates(g,r) for r in ("components","named","qualified")}
    tests={}
    for name,(reading,project,retained,description) in FAMILIES.items():
        args,xs=table(data,name)
        proof=solver.build(**args)
        tests[name]=dict(rule52=reading,forward=project,followup=retained,description=description,
                         points=xs,proof=proof)
    return dict(hypotheses=HYPOTHESES,fields=FEATURES,phases=list(PHASES),
            pools=data,experiments=tests,comparisons=variants(g),
            scope="一次脉候要求同人、同病程、同发作、同诊次、同脉位及同取法。第50条尺中迟为同诊另给的部位读数。"
                  "每份解释共用一套读法。试验包含脉名及局部分释、非空常例、下后例、尺中迟支与咽干例。"
                  "未声明所有组合在临床可达，也未以同形作跨书同义。")


def blocks(g):
    reg=g["regions"]
    active=g["profiles"]["joint"]["active"]
    for reading,r in reg["pools"].items():
        p,js,m=inputs(g,reading)
        require(js==active and all(r[k]==v for k,v in m.items()),"试验对象未固定")
        yield p,dict(r,active=js),None
    for name,x in reg["comparisons"].items():
        p,ids,_,meta=change(g,name)
        require(x["edits"]==meta["edits"],name)
        model=g["profiles"]["joint"]["model"].copy()
        for n,values in x["models"]:
            if n==len(model):model.append(values)
            else:model[n]=values
        yield dict(p,inputs=p["inputs"]+x["new_inputs"]),dict(model=model,bad=x["bad"],active=active),None


def verify(g):
    group=g["regions"]
    require(group["phases"]==list(PHASES) and group["fields"]==FEATURES and
            group["hypotheses"]==HYPOTHESES and set(group["experiments"])==set(FAMILIES),"脉候假设清单")
    for p,decision,_ in blocks(g):
        _audit(p,decision["active"],dict(decision,inputs=p["inputs"]))
    for name,exp in group["experiments"].items():
        args,xs=table(group["pools"],name)
        require(exp["points"]==xs,("候选点被替换",name))
        solver.verify(**args,cert=exp["proof"])
        for model in exp["proof"]["models"]:
            codes=[xs[i] for i in model["points"]]
            readings=[(bool(j&1),bool(j&8),j//256)for j in codes]
            strict=any(f and not(a and (exp["rule52"]!="qualified" or s<len(PHASES)))for a,f,s in readings)
            require(strict==bool(model["parameter"]),("仅称较窄而无真子集见证",name))
    for tag in ("components","named","qualified"):
        require(candidates(g,tag)==group["pools"][tag],("遗漏候选状态",tag))
    require(group["comparisons"]==variants(g),"全体规则对照未回代")
    # 第223条另有一支因“渴欲饮水”且明否“渴”而不可达。分别核实原有问题与脉候平铺的增量。
    flat=group["comparisons"]["flat"]
    direct=group["comparisons"]["direct"]
    baseline=["SH08D.3@1"]
    old=[f"SH06A.{r}@{i}" for r,positions in ((43,(2,4,5,6)),(44,(3,5,6))) for i in positions]
    require(direct["shanghan"]==baseline and flat["shanghan"]==old+baseline and
            set(flat["unreachable"])==set(direct["unreachable"])|
            {j for k in old for j in g["citations"][k]["laws"] if
             g["program"]["laws"][j][2] in ("direct","existence","subclaim","embedded")},
            "旧七支、原有例外分支或其余分支的差异不符")
    solver.controls()


def replay(g):
    jobs=list(blocks(g))
    print(invoke(["--run","Replay.lean"],emit(jobs),len(jobs)),flush=True)
    for key,exp in g["regions"]["experiments"].items():
        args,_=table(g["regions"]["pools"],key)
        solver.replay(**args,cert=exp["proof"])
