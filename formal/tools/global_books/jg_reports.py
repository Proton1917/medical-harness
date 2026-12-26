"""同诊中病人说了什么、检查所见、据此所作判断各自保留。
病人的话只作本例的报告证据，不能由受诊者身份、脉候或实测内容代替。
"""
from collections import Counter
from global_ledger import require

REPORT="JG16.11@10"
DIAGNOSIS="JG16.11@11"
NAME="腹不满且自言满"
_OBS=tuple(f"JG16.11@{i}" for i in range(1,10))
_SIGNS=("胸满","唇痿","舌青","口燥","只欲漱水","不欲咽","无寒热","脉微大来迟","腹不满")
_PARTS={"唇痿舌青":["唇痿","舌青"],"口燥只欲漱水不欲咽":["口燥","只欲漱水","不欲咽"]}
_REPORTS={
    REPORT:("腹不滿，其人言我滿，為有瘀血。","我满","自言满",_SIGNS,
            "自言满是本例病人的话。“唇痿舌青”和“口燥，但欲漱水不欲嚥”依同条前九项细分。检查所见仍是腹不满。"),
    "SH02.8@5":("病人云：實咽中痛。","咽痛","自述咽痛",(),
            "只取病人所说咽痛。此前若脉微弱的预测、非喉痹及后文欲下利均不由报告直接断定。"),
    "SH15.21@1":("夫病脈浮大，問病者，言但便鞕爾，","但便硬","但便硬",("浮大",),
            "前项脉浮大取本例脉候。但便硬承问病者，是所说的内容，与后文汗解的自述前件同指。"),
}
REPORTS=frozenset(_REPORTS)
_EXISTING="SH12A.19@1"


def bind(loc,it,b):
    """在分书与语境释义完成后接回同一个受诊者，不改原分项与已有诊断前件。"""
    k=it["id"]
    if k not in REPORTS:return b
    phrase,claim,said,observed,reason=_REPORTS[k]
    require(it["quote"]==phrase and it["object"]==claim and it["speaker"]=="病人"
            and it["mode"]=="陈述" and b["attribution"]=="reported_observation"
            and b["attributed_to"]=="病人",("自述原句",k))
    args=dict(b.get("bind",{}))
    if k==REPORT:
        expanded=[x for v in args["observations"] for x in _PARTS.get(v,[v])]
        require(expanded==[*observed,said] and "唇痿舌青，口燥，但欲漱水不欲嚥" in loc["text"],
                ("自言满前件细分",k))
        args["parts"]=_PARTS.copy()
    args.update(observations=[*observed,said],reported=said,speaker="病人",bearer="$patient",
                claim=claim,diagnostic_assertion=False,subject_variable="patient")
    return dict(b,subject="病人",quantifier="instance",role="observation",joint=[k],
                basis=reason,bind=args)


def _codes(program):
    return {tuple(a):i for i,a in enumerate(program["atoms"]) if a and a[0] in ("scope","observed")
            and len(a)==2 and isinstance(a[1],str)}


def _facts(codes,terms):
    from global_program import TOPIC,sign,ordered_codes
    from global_polarity import resolve
    xs=[codes[TOPIC]]
    for term in terms:
        atom,pos=resolve(REPORT,term) or sign(term)
        xs.append(codes[atom] if pos else -codes[atom])
    return list(ordered_codes(xs))


def probe(program):
    return _facts(_codes(program),[*_SIGNS,"自言满"])


def _main(g,k):
    rules=g["program"]["laws"]
    js=[j for j in g["citations"][k]["laws"] if rules[j][2] in ("direct","existence")]
    require(len(js)==1,("报告与相邻判断应各有一条主规则",k,js))
    return js[0]


def _survey(g,research):
    """按说话人和实际送验状态复核。个案、假令和作者的经历分别计。"""
    from global_math import CONFIGS
    rows=g["citations"]
    laws,atoms=g["program"]["laws"],g["program"]["atoms"]
    speakers=Counter()
    patients=[]
    hypothetical=[]
    live=Counter()
    for loc in research["locations"]:
        for it in loc["items"]:
            k=it["id"]
            c=rows[k]
            status=c["use"]
            uses=[status]*len(CONFIGS) if isinstance(status,str) else status
            reported=c.get("attribution")=="reported_observation"
            if it["speaker"]=="病人":
                if it["mode"]=="设例":
                    require(set(uses)=={"example"},("假令当成实述",k))
                    hypothetical.append(k)
                else:
                    require(reported and c["attributed_to"]=="病人",("病人所说漏记",k))
                    patients.append(k)
            require(reported==("report" in uses),("署名与采纳不符",k))
            if not reported:continue
            speakers[c["attributed_to"]]+=1
            require(it["quote"]==loc["text"][it["start"]:it["end"]],("报告位置",k))
            for n,use in enumerate(uses):
                if use!="report":continue
                heads=[laws[j][1] for j in c["laws"] if laws[j][2] in ("direct","existence","subclaim")
                       and laws[j][3][k]&(1<<n)]
                require(heads and all(atoms[abs(a)][0]=="reports" for a in heads),("署名内容被改成事实",k))
                live[CONFIGS[n]]+=1
    require(set(patients)==REPORTS|{_EXISTING},"病人报告范围有变，须复核同诊")
    return dict(speakers=dict(speakers),active=dict(live),patients=patients,hypothetical=hypothetical)


def _binding(g):
    """一个受诊者，九项诊察和一句自述。沿用九项各自的原前件。"""
    from global_math import CONFIGS
    from global_quantifiers import assignment
    from global_instantiation import specialize
    p=g["program"]
    codes=_codes(p)
    full=probe(p)
    col=p["named"][NAME]
    require(p["inputs"][col]==full,"具名同诊输入未实际送验")
    ids={k:_main(g,k) for k in (*_OBS,REPORT,DIAGNOSIS)}
    heads={k:p["laws"][j][1] for k,j in ids.items()}
    for k,j in ids.items():
        need,y,role,_=p["laws"][j]
        require(need==(_facts(codes,_SIGNS) if k in _OBS else full)
                and role==("direct" if k==DIAGNOSIS else "existence"),("原九候与自言满分界",k))
        require((y<0)==(k in (_OBS[5],_OBS[6],_OBS[8])),("原句肯否",k))
    require(tuple(p["atoms"][-heads[_OBS[-1]]])==("actual","表现","$patient","腹满",None),
            "腹不满不得作无观察")
    for cfg in CONFIGS:
        profile=g["profiles"][cfg]
        key=None
        seen=set()
        for k,j in ids.items():
            record=assignment(g,k,cfg)
            f,x=record["formula"],record["values"]
            require(f["frame"]=="episode" and f["subject"][1]=="$patient" and j in record["laws"],
                    ("当次受诊者",k,cfg))
            bound=specialize(f,p["laws"][j],x,chosen=x)
            _,head=bound
            if key is None:key=head[0]
            require(head[0]==key,("同次观察实参",k))
            if k==REPORT:
                require(f["args"]["reported"]=="自言满" and f["object"][1]=="我满"
                        and f["args"]["diagnostic_assertion"] is False,("自述与诊察混淆",k))
            seen.add(head[1])
        require(profile["mandatory"]["instance/"+str(ids[REPORT])]==col and
                seen.issubset(profile["model"][col]),("自述、诊察、瘀血诊断未共现",cfg))
    return dict(name=NAME,column=col,laws=ids,outcomes=heads)


def _controls(g,binding):
    """同一份外给资料只改报告和所见，逐行在有据联合的全部生效律上重求。"""
    from global_program import ordered_codes,sign
    from global_solver_trials import _solve,_audit
    from global_instantiation import specialize
    from global_quantifiers import assignment
    p=g["program"]
    codes=_codes(p)
    active=g["profiles"]["joint"]["active"]
    common=set(g["clinical"]["profiles"]["joint"]["common"])
    trials=[]
    inputs=[]
    reports={k:row[2] for k,row in _REPORTS.items()}
    reports[_EXISTING]="自言不结胸"
    measured={REPORT:"腹满","SH15.21@1":"便硬","SH02.8@5":"咽痛",_EXISTING:"结胸"}
    def code(word):
        from global_polarity import resolve
        atom,pos=resolve(k,word) or sign(word)
        return codes[atom] if pos else -codes[atom]
    for k,word in reports.items():
        j=_main(g,k)
        law=p["laws"][j]
        facts=set(law[0])
        token=code(word)
        require(token in facts and p["atoms"][abs(law[1])][0]=="reports",("自述前件",k))
        # 第16.10条本例反见腹不满。不以同名肯定项覆盖它。
        sign_only=code(measured[k])*(-1 if k==_EXISTING else 1)
        ix={}
        def add(name,values):
            ix[name]=len(inputs)
            inputs.append(list(ordered_codes(common|values)))
        add("stated",facts)
        add("silent",facts-{token})
        if k!=REPORT:
            add("measured",facts-{token}|{sign_only})
            add("both",facts|{sign_only})
        else:
            add("without_exam",facts-{code("腹不满")})
        if k=="SH15.21@1":
            # 答语还明说脉浮。只在这一对照里补入，不由浮大跨项自动转成脉浮。
            answer=p["laws"][_main(g,"SH15.21@6")]
            require(set(answer[0])=={token,code("浮大"),code("脉浮")},"汗解原前件")
            add("answer",facts|set(answer[0]))
            add("answer_silent",(facts|set(answer[0]))-{token})
        if k=="SH02.8@5":
            next_row=assignment(g,"SH02.8@6")
            require(next_row["use"]=="conjecture" and not next_row["laws"] and
                    next_row["formula"]["when"]==["and",word],"自述咽痛后推测")
        if k in REPORTS:
            row=assignment(g,k)
            f,x=row["formula"],row["values"]
            require(f["args"]["speaker"]=="病人" and f["args"]["reported"]==word and
                    f["args"]["claim"]==f["object"][1] and not f["args"]["diagnostic_assertion"]
                    and row["role"]=="observation",("病人自述实参",k))
            needs,_=specialize(f,law,x,chosen=x)
            for axis in ("person","observation"):
                other=dict(x,**{axis:x[axis]+1})
                moved,_=specialize(f,law,other,chosen=other)
                changed={u for u in needs if u[1]!=token}|{u for u in moved if u[1]==token}
                require(not set(needs)<=changed,("借用别人的报告或另次报告",k,axis))
        trials.append(dict(source=k,law=j,statement=token,reported=law[1],observed=sign_only,rows=ix))
    result=_solve(p,active,inputs)
    _audit(p,active,dict(result,inputs=inputs))
    require(not result["bad"],"自述与实测对照不应以矛盾取得结论")
    for tr in trials:
        k=tr["source"]
        for name,i in tr["rows"].items():
            m=set(result["model"][i])
            require((tr["reported"] in m)==(name in ("stated","both","answer")),("报告是否命中",k,name))
            require((tr["observed"] in m)==(name in ("measured","both")),("报告冒充所见",k,name))
            if k=="SH15.21@1" and name.startswith("answer"):
                # 第116条单凭脉浮也说宜以汗解。撤去本例自述只影响本条援引。
                hits=sorted(source for j in active if p["laws"][j][1]==answer[1]
                            and m.issuperset(p["laws"][j][0])
                            for source,mask in p["laws"][j][3].items() if mask&4)
                require(("SH15.21@6" in hits)==(name=="answer") and
                        "SH06D.29@8" in hits and answer[1] in m,"本条与第116条汗解来源")
                tr.setdefault("answer_sources",{})[name]=hits
            if k==REPORT:
                for source,y in binding["outcomes"].items():
                    expected=name=="stated" or name=="silent" and source in _OBS
                    require((y in m)==expected,("同诊撤证",source,name))
    return dict(cases=trials,inputs=inputs,model=result["model"],profile="joint")


def build(g,research):
    overview=_survey(g,research)
    binding=_binding(g)
    checks=_controls(g,binding)
    return dict(overview=overview,joint=binding,controls=checks,
        scope="本例明确自述及检查所见共用受诊者和观察实参。自述的内容不自动成为诊断。"
              "撤证后模型未取某项只说明它不由剩余证据强制，不判为明否。")


def verify(g,research):
    data=g["reported_case"]
    require(data==build(g,research),"自述与所见的同诊回执不符")
    joint=data["joint"]
    col=joint["column"]
    actual=g["clinical"]["profiles"]["joint"]
    i=actual["columns"].index(col)
    require(col in g["joint_witness"]["profiles"]["joint"]["common_model"]["columns"]
            and i not in {x["input"] for x in actual["bad"]},"同诊存在未入共同模型")
    values=set(g["profiles"]["joint"]["model"][col])|set(actual["common"])|set(actual["deltas"][i])
    require(set(joint["outcomes"].values())<=values,"共同模型缺少诊察、自述或诊断")
    return True


def gains(research,read,overrides):
    """补入同一受诊者后，本例报告须仍有明确的问答依据。"""
    from outline import FORMAL
    k="SH15.21@1"
    loc=next(row for row in research["locations"] if row["key"]=="SH15.21")
    item=loc["items"][0]
    require(item["id"]==k and item["quote"]==loc["text"][item["start"]:item["end"]]
            and item["quote"]==_REPORTS[k][0],"但便硬问答")
    for f in [read(k),*overrides.get(k,{}).values()]:
        require(f["subject"][1]=="$patient" and f["args"]["observations"]==["浮大","但便硬"]
                and f["args"]["reported"]=="但便硬" and not f["args"]["diagnostic_assertion"],k)
    evidence=[]
    for title,n,q,why in (
        ("註解傷寒論",1740,"夫病脈浮大，問病者言，但便硬爾。","所录正文有问及答，便硬由病人说出。"),
        ("醫宗金鑑·訂正仲景全書傷寒論註",2323,"夫病脈浮大，問病者，言但便硬耳。","所录正文同样先问病者，再载其言。"),
        ("醫宗金鑑·訂正仲景全書傷寒論註",2324,"脈浮大，屬表未解，雖有便硬裏實，亦不可利下，",
         "表未解、里实是注文解释，未写为本次额外诊察结果。")):
        line=(FORMAL/".lake"/"tmp"/"library"/(title+".txt")).read_text(encoding="utf-8").splitlines()[n-1]
        require(q in line,("但便硬书证",title,n))
        evidence.append(dict(archive=title,line=n,start=line.index(q),quote=q,scope=why))
    return {k:dict(line=loc["line"],chapter=loc["chapter"],clause=loc["clause"],quote=item["quote"],
        scope="同段所给浮大及但便硬齐备时，补受诊者身份可接回本人自述。但便硬取本段所报告的内容。"
              "只有浮大或仅见便硬均不推出曾有该报告。第116条另有单据脉浮的汗解判断。",
        evidence=evidence)}
