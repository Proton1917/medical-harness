"""在同一临床观察上解释多种分类。仅将已经明列的分书判据编译成有向关系。
结构化事实为［系统、角色、值、限定、肯否］。观察事实不参与类别更名。
"""
from itertools import product,combinations
from collections import defaultdict
from global_ledger import require
from global_math import freeze
from global_bridges import schema
from global_books import sh_classes,wb_classes,nj_classes

_LEAN="MedicalHarness.Global.Interpretation.Classification."
_PROOFS=[_LEAN+n for n in ("clinical_projection","observation_preserved","joint_labels",
    "recover_iff","no_recovery","transfer_iff","conflict_iff","distinct_stages",
    "relabel_member","rename_projection","restore_change","verdict_unchanged","observation_iff","rejects_unique")]


def _fact(word,site="",positive=True):
    # 第277条的“不渴”和《温病条辨》上焦第三条在这个对读中按口渴明否区分。
    # 未逐处核对的同形词不依靠“不”字机械分解。
    if word=="不渴":word,positive="口渴",not positive
    return ("exam","sign",word,site or "",positive)


def _sh(label,positive=True):
    return ("sh","six",label,"current",positive)


def _wb(word,positive=True,role="classification",phase="current"):
    return ("wb",role,word,phase,positive)


def _nj(word):
    return ("nj","disease",word,"current",True)


def _compile(groups):
    rules=[]
    def rule(key,body,result):
        require(body and len(set(body))==len(body),("分类前件重复或空缺",key))
        rules.append((key,tuple(sorted(body,key=repr)),result))
    for r in groups["sh"]["rules"]:
        body=[_fact(w) for w in r["conditions"]]
        if r["subject"][1]!="$patient":
            body.append(("exam","subject",r["subject"][1],"",True))
        if r["phase"]!="current":
            body.append(("exam","phase",r["phase"],freeze(r["time"]),True))
        rule(r["item"],body,_sh(r["category"],r["positive"]))
    # 《温病条辨》太阴命名后可使用病初定位；不由起点倒推当前所在。
    typed={"温病","太阴病","上焦病","中焦病","暑温","湿温","温疟"}
    def wb_input(v,sign):
        return _wb(v,sign) if v in typed else _fact(v,positive=sign)
    for r in groups["wb"]["rules"]:
        body=[wb_input(v,True) for v in r["present"]]+[wb_input(v,False) for v in r["absent"]]
        rule(r["source"],body,_wb(r["value"],r["positive"],r["relation"],r["scope"]))
    for row in groups["nj"]["classes"]:
        for positive in (True,False):
            items=nj_classes.criteria(row,positive)
            rule(row["positive" if positive else "negative"],
                 [_fact(w,site,pol) for w,site,pol in items],
                 ("nj","pulse_owner",row["label"],"current",positive))
    for child,record in groups["nj"]["profiles"].items():
        rule(record["id"],[_nj(child)],_nj(record["parent"]))
    return rules


def derive(rules,given):
    facts=set(given)
    if _fact(wb_classes.PULSE) in facts:
        facts.update(_fact(x) for x in ("脉不缓","脉不紧","动数"))
    trace={}
    while True:
        before=len(facts)
        for code,body,head in rules:
            if facts.issuperset(body):
                facts.add(head)
                trace.setdefault(head,[]).append(code)
        if len(facts)==before:break
    opposites=[f for f in facts if f[-1] and (*f[:-1],False) in facts]
    return facts,sorted(opposites,key=repr),{k:sorted(set(v)) for k,v in trace.items()}


def _classification(facts):
    return {x for x in facts if x[0]!="exam"}


def _display(facts):
    return [[x[0],x[1],x[2],list(map(list,x[3])) if isinstance(x[3],tuple) else x[3],x[4]]
            for x in sorted(facts,key=repr)]


def _basis(rules,key):
    matches=[set(body) for k,body,_ in rules if k==key]
    require(len(matches)==1,("本例需唯一一支",key))
    return matches[0]


def _witness(rules,given):
    facts,conflicts,trace=derive(rules,given)
    require(not conflicts,("相容见证含对立判断",conflicts))
    return dict(given=_display(given),labels=_display(_classification(facts)),
                sources=sorted({k for ks in trace.values() for k in ks}))


def _projections(rules):
    # 同一患者、同一次观察，十六难始终在设例域。合并分书条件是试设。
    six=["SH09.4@1","SH10.7@1"]
    sample=["SH08A.5@5","WB02A.27@2","NJ16.5@12"]
    combine=lambda ids:set.union(*(_basis(rules,k) for k in ids))
    pairs=combine(six)
    two=_witness(rules,pairs)
    require(all(k in two["sources"] for k in six),"少阳太阴同次多标签")
    shared=combine(sample)
    dry=_witness(rules,shared|{_fact("口渴")})
    not_dry=_witness(rules,shared|{_fact("不渴")})
    require(dry["labels"]==not_dry["labels"] and dry["sources"]==not_dry["sources"] and
            set(sample)<=set(dry["sources"]) and {x[0] for x in dry["labels"]}=={"sh","wb","nj"},
            "同分类异观察的反例失效")
    # 分别去掉三份判据中的一个必要项，其余两书的阳性判断必须保留。
    drops=[]
    for k,atom in zip(sample,[_fact("大便难"),_fact("连声"),_fact("按之牢若痛","脐左")]):
        require(atom in shared,k)
        witness=_witness(rules,shared-{atom})
        require(k not in witness["sources"] and set(sample)-{k}<=set(witness["sources"]),k)
        drops.append(dict(source=k,removed=list(atom),remaining=witness["sources"]))
    wrong=_witness(rules,shared-{_fact("按之牢若痛","脐左")}|{_fact("按之牢若痛","脐上")})
    require("NJ16.5@12" not in wrong["sources"] and "NJ16.5@13" not in wrong["sources"],
            "异处按诊混入原处")
    # 确认同一套标签赋值在两个输入上都能同时满足所有方向与明否。
    for witness in (dry,not_dry):
        assignment={freeze(x) for x in witness["given"]+witness["labels"]}
        require(all(not assignment.issuperset(body) or head in assignment for _,body,head in rules)
                and not any((*x[:-1],not x[-1]) in assignment for x in assignment),
                "同标签见证未满足完整分书分类表")
    return dict(overlap=two,common=[dry,not_dry],changed=drops,wrong_site=wrong,
                assumption="同次同人，取第181条末段的命名条件、第八条连声哕的分句读法与十六难假令得肝脉的设例。"
                           "仅用于考察所列分类能否恢复完整观察。")


def _same_name(rules,groups):
    # 给足《温病条辨》第三条复合脉支。在已有名称处仅试一个方向的转用。
    warm=next(set(body) for k,body,_ in rules if k=="WB01A.10@1" and _fact(wb_classes.PULSE) in body)
    presence={"nj":{_nj("温病")},"wb":warm}
    table=[]
    for side,enabled,domain in product(("nj","wb"),(False,True),(False,True)):
        # 对应只从《难经》的温病指向吴氏本段所说温病，须明示还在可转用的范围。
        trial=list(rules)
        if enabled:
            trial.append(("hypothesis/nj_to_wb",(_nj("温病"),("exam","scope","符合转用条件","",True)),_wb("温病")))
        given=presence[side]|({("exam","scope","符合转用条件","",True)} if domain else set())
        case=_witness(trial,given)
        seen={tuple(x) for x in case["labels"]}
        require((_wb("上焦",True,"site","onset") in seen)==(side=="wb" or enabled and domain)
                and (_nj("温病") in seen)==(side=="nj"),"跨书转用越过方向或适用域")
        table.append(dict(origin=side,link=enabled,within=domain,**case))
    return dict(sources=[groups["nj"]["profiles"]["温病"]["id"],"WB01A.10@1","WB01A.7@1"],
                trials=table,scope="同一名称不生成对应。另试从五十八难温病到上焦篇所说温病，"
                                   "起点判断仍限病初，反向与其他病类均不转用。")


def _inverse(rules,groups):
    # 提纲和按类给出的脉候各按实有资料读回。试加逆向时不改变其他规则。
    rows=[]
    def trial(system,mode,label,terms,items):
        if not terms:
            rows.append(dict(system=system,mode=mode,label=list(label),items=items,
                             status="未列本表脉候，不能用空合取反推"))
            return
        given=set(terms)
        _,_,trace=derive(rules,given)
        reversed_rule=("hypothesis/reverse",tuple(terms),label)
        _,_,changed=derive([*rules,reversed_rule],given)
        require(label not in trace and label in changed and
                all(label not in derive([*rules,reversed_rule],given-{term})[2] for term in terms),
                ("误用分类逆命题",system,mode,label))
        rows.append(dict(system=system,mode=mode,label=list(label),given=_display(terms),
                         items=items,without_reverse=label in trace,with_reverse=label in changed,
                         status="只在增加逆向条件后有此归属依据"))
    for category,signs in groups["sh"]["signs"].items():
        trial("sh","heading",_sh(category),[_fact(x["feature"]) for x in signs],
              [x["item"] for x in signs])
    for name,group in groups["nj"]["profiles"].items():
        for mode in ("original","adopted"):
            profiles=group[mode]
            terms=[_fact("".join(x["qualities"]),x["division"]) for x in profiles]
            trial("nj",mode,_nj(name),terms,[x["id"] for x in profiles])
    outcome=next(r for r in groups["wb"]["rules"] if r["source"]=="WB02A.27@3")
    claim=_wb(outcome["value"],True,outcome["relation"],outcome["scope"])
    alone=derive(rules,[claim])[0]
    require(all(_fact(x) not in alone for x in outcome["present"]),"下焦倒推哕的三项前件")
    return dict(tests=rows,location_only=dict(given=list(claim),missing=outcome["present"],
               source=outcome["source"]),boundary="无触发仅指未获归属依据，不把该标签判为假。"
               "五十八难只核各读法给出的脉候，不从分称反推全部症候，也不替病例补脉。")


def _stages(rules):
    stages=["SH13.5@6","SH13.5@13"]
    earlier,later=[_witness(rules,_basis(rules,k)) for k in stages]
    plus,minus=_sh("阳明"),_sh("阳明",False)
    require(list(plus) in earlier["labels"] and list(minus) in later["labels"],"前后诊归属未保留")
    both=derive(rules,_basis(rules,stages[0])|_basis(rules,stages[1]))[1]
    require(plus in both,"抹去复核时点未检出误并")
    # 同义同刻同对象的归属冲突。与第384条不同时段的对照另算。
    pair=["SH11A.4@2","SH07A.45@9"]
    pos,neg=[_basis(rules,k) for k in pair]
    selected=_sh("少阴")
    full=derive(rules,pos|neg)
    require(selected in full[1] and not any(x[0]=="exam" for x in full[1]),"少阴对立未定位")
    # 只检验本次解释是否已具备两个前件。临床上能否同见仍须独立检验。
    omitted=[]
    for side,source in enumerate((pos,neg)):
        for term in sorted(source,key=repr):
            v=derive(rules,(pos|neg)-{term})
            require(selected not in v[1],("原条件未起作用",term))
            omitted.append([pair[side],list(term)])
    axes=["patient","course","episode","instant","subject","meaning","positive_guard","negative_guard"]
    clashes=[]
    focus=(_fact("反汗出"),_fact("虽见沉紧"))
    require(focus[0] in pos and focus[1] in neg,"少阴对照项缺少原据")
    for bits in product((False,True),repeat=len(axes)):
        left=(0,0,0,0,0,0)
        right=tuple(0 if same else 1 for same in bits[:6])
        forward=derive(rules,pos if bits[6] else pos-{focus[0]})[2]
        reverse=derive(rules,neg if bits[7] else neg-{focus[1]})[2]
        yes={left} if selected in forward else set()
        no={right} if _sh("少阴",False) in reverse else set()
        if yes & no:clashes.append(list(bits))
        else:
            # 正向闭包即一份允许的见证。撤项时仍允许未知值。
            require(yes.isdisjoint(no),"缺少相容补全")
    require(clashes==[[True]*len(axes)],"标签冲突超出同一判断的限定")
    return dict(stages=dict(sources=stages,earlier=earlier,later=later,collapsed=_display(both)),
        comparison=dict(sources=pair,axes=axes,configurations=2**len(axes),clashes=clashes,
                        required=[_display(pos),_display(neg)],withheld=[list(f) for f in focus],omissions=omitted),
        assumptions="同一患者不同阶段可以改变归属。少阴比较仅在两项完整语境同时成立并指同一判断时相斥。"
                    "这里未认定各组脉候在同次观察中能够共现。")


def _bijection(names,mapping):
    require(all(len({mapping.get(code,{}).get(v,v) for v in values})==len(values)
                for code,values in names.items()),"非双射合并不得算作换名")


def _rename(rules,tests,groups):
    # 逐系统做全部两两换名，连同规则的类别前件和目标同步改变。
    names=defaultdict(set)
    for _,xs,y in rules:
        for system,_,value,_,_ in (*xs,y):
            if system!="exam":names[system].add(value)
    names["sh"].update(groups["sh"]["signs"])
    require(len(names["sh"])==6,"六经标签未全部进入换名域")
    for name in rules:
        require(not name[0].startswith("hypothesis/"),"试验假设混入原表")
    def trials(mapping):
        _bijection(names,mapping)
        def rename(term):
            system,role,value,stage,sign=term
            return (system,role,mapping.get(system,{}).get(value,value),stage,sign)
        changed=[(k,tuple(map(rename,xs)),rename(y)) for k,xs,y in rules]
        for given,(claims,conflicts,trace) in tests:
            fresh=derive(changed,map(rename,given))
            require(set(map(rename,claims))==fresh[0] and
                    set(map(rename,conflicts))==set(fresh[1]) and
                    {rename(t):source for t,source in trace.items()}==fresh[2],"重命名改变判断")
    records=[]
    for system,values in sorted(names.items()):
        labels=sorted(values)
        for a,b in combinations(labels,2):
            trials({system:{a:b,b:a}})
        records.append(dict(system=system,labels=labels,swaps=len(labels)*(len(labels)-1)//2))
    independent={k:{v:("renamed",i) for i,v in enumerate(sorted(vs))} for k,vs in names.items()}
    trials(independent)
    return dict(systems=records,states=len(tests),simultaneous=True,
                operations=1+sum(x["swaps"] for x in records),
                preservation="每次比较全部肯否、触发依据与冲突。各系统可使用相同的新符号，系统身份仍保留。")


def _load(g,research):
    files={"sh":sh_classes,"wb":wb_classes,"nj":nj_classes}
    if research is not None:
        source=schema(g["formulae"],g["citations"])
        regenerated={k:x.generate(research,source,g["parameters"]) for k,x in files.items()}
        if "classifications" in g:
            require(all(freeze(g["classifications"][k])==freeze(v) for k,v in regenerated.items()),"分书分类与正式表不一致")
        return regenerated
    return g["classifications"]


def build(g,research=None):
    groups=_load(g,research)
    rules=_compile(groups)
    examples=_projections(rules)
    states={frozenset(body) for _,body,_ in rules}
    states.update(frozenset(set(body)-{x}) for _,body,_ in rules for x in body)
    for case in [examples["overlap"],*examples["common"],examples["wrong_site"]]:
        states.add(frozenset(freeze(x) for x in case["given"]))
    for pair in (("SH11A.4@2","SH07A.45@9"),("SH13.5@6","SH13.5@13")):
        states.add(frozenset(_basis(rules,pair[0])|_basis(rules,pair[1])))
    states.update(frozenset([_sh(label)]) for label in groups["sh"]["signs"])
    for example in groups["sh"]["joint_examples"]:
        states.add(frozenset(_sh(label) for label in example["positive"]))
    tests=[(x,derive(rules,x)) for x in states]
    reform=_rename(rules,tests,groups)
    source={}
    sources={k for k,_,_ in rules}
    sources.update(x["item"] for xs in groups["sh"]["signs"].values() for x in xs)
    sources.update(x["item"] for x in groups["sh"]["joint_examples"])
    sources.update(x["id"] for row in groups["nj"]["profiles"].values()
                   for mode in ("original","adopted") for x in row[mode])
    sources.update(x["id"] for row in groups["nj"]["classes"] for x in row["signs"])
    for k in sorted(sources):
        ref=g["citations"][k]
        source[k]=dict(formula=ref["formula"],use=ref["use"],laws=ref.get("laws",[]))
    return dict(rules=[[k,_display(body),list(head)] for k,body,head in rules],
        fields=["system","relation","value","scope_or_site","positive"],
        provenance=source,projections=examples,stages=_stages(rules),names=_same_name(rules,groups),
        inverse=_inverse(rules,groups),renaming=reform,proofs=_PROOFS,
        scope="同一患者的同一次给定观察可有多项归属。保留分书分类及其时序、肯否、限定和语气。"
              "设例按设例检验，分书间转用是另加的条件，不将同名词自动对齐。"
              "这里的可满足性限所列分类判据，不替代全部医学约束的验算。")


def verify(g,research=None):
    data=g["classification_laws"]
    groups=_load(g,research)
    # 由导出的规则重算，不能靠缓存中的标签全集或只比计数。
    rules=[(k,tuple(freeze(x) for x in body),tuple(y)) for k,body,y in data["rules"]]
    require(rules==_compile(groups),"分类方向和实际前件改变")
    for x in data["provenance"].values():
        require(all(0<=j<len(g["program"]["laws"]) for j in x["laws"]),"分类规则越界")
    for key,ref in data["provenance"].items():
        require(all(key in g["program"]["laws"][j][3] for j in ref["laws"]),("分类引用错误",key))
    for side in ("common","overlap","wrong_site"):
        witnesses=data["projections"][side]
        for row in witnesses if side=="common" else [witnesses]:
            facts={freeze(x) for x in row["given"]}
            require(_witness(rules,facts)==row,("重建分类证据失败",side))
    u,v=data["projections"]["common"]
    require(u["given"]!=v["given"] and u["labels"]==v["labels"],"误称可由标签唯一还原")
    require(set(k for k,_,_ in rules if k.startswith("SH"))=={x["item"] for x in groups["sh"]["rules"]},
            "六经提纲被误作逆向分类")
    # 已知同一患者和诊次时，逐一复现十六难的正反判据。
    for case in groups["nj"]["classes"]:
        for positive in (True,False):
            given={_fact(*x) for x in nj_classes.criteria(case,positive)}
            labels=_classification(derive(rules,given)[0])
            require(labels=={("nj","pulse_owner",case["label"],"current",positive)},
                    ("十六难肯否",case["label"]))
    for test in groups["wb"]["tests"]:
        given=set()
        terms={x[2] for _,body,_ in rules for x in body if x[0]=="wb"}
        for values,polarity in ((test["present"],True),(test["absent"],False)):
            for v in values:
                given.add(_wb(v,polarity) if v in terms else _fact(v,positive=polarity))
        trace=derive(rules,given)[2]
        require({k for xs in trace.values() for k in xs if k.startswith("WB")}==set(test["trace"]),
                ("三焦归属轨迹",test["test"]))
    require(all(n in g["signatures"] for n in _PROOFS),"共同分类证明未注册")
    expected=build(g,research)
    require(freeze(data)==freeze(expected),"分类变换或反例证书发生变化")
    return True
