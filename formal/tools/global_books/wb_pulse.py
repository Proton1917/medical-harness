"""浮脉合见、发汗依据和复合病机。所有跨条对齐均写明比较范围。"""
from itertools import product
from global_ledger import require

LEAN="MedicalHarness.Global.Books.WB.Pulse."
PROOFS=[LEAN+k for k in ("no_splicing","fits_iff","song_projection","warm_transfer",
    "different_licenses","white_case","not_floating","incomplete","upper","lower_paths",
    "later_paths","components","paired_models","converse_cost","two_branches_iff","two_readings")]
ASSUMPTIONS=[
    "同人同发作同诊次同脉位，才合读该次脉的不同性质。脉浮洪可分出浮和洪，未给数时不判为不数。",
    "伤寒论第51、52条原句没有另写病名。限制在本书论域与外推到同次太阴温病是比较的两个读法。直接适用伤寒论整组时，禁例也生效。",
    "同一次决定可与禁相斥。方名、汗解、自汗、期望微汗均不直接推出主动发汗许可。",
    "列出的输入是有来源的比较例与假设对照，未证明每组脉象实际同现。撤去一项表示失去这项证据。",
]
PERMIT=("SH06A.45@2","SH06A.46@1")
BANS=("SH06A.43@2","SH06A.44@3",*(f"SH06C.{j}@1" for j in range(16,21)))
WARM="WB01C.1@1"
UPPER=["温毒","暑温","湿温","温疟"]
MIDDLE=["暑温","湿温","温疟"]
SIGN=["面目俱赤","语声重浊","呼吸俱粗","大便闭","小便涩","苔老黄","但恶热","不恶寒","日晡加重"]
# 逐项标记肯定与否定，保留浮、洪、促等性质。左右比较不把两个脉位并成一个。
FEATURES={
    "WB01A.10@1":("脈不緩不緊而動數",["动","数"],["缓","紧"],"脉象首支，另支为两寸独大"),
    "WB01B.9@1":("脈浮洪",["浮","洪"],[],"太阴温病白虎汤支"),
    "WB01B.15@1":("脈浮大而芤",["浮","大","芤"],[],"白虎加人参汤支"),
    "WB01B.19@2":("脈浮弦而細",["浮","弦","细"],[],"禁白虎汤"),
    "WB01D.2@3":("但右脈洪大而數",["洪","大","数"],[],"右脉，另有左脉反小于右"),
    "WB01D.3@24":("對傷寒之脈浮緊而言也",["浮","紧"],[],"注文所对照的伤寒，不是暑温的脉"),
    "WB02A.3@4":("脈浮洪躁甚",["浮","洪","躁甚"],[],"中焦首条例内"),
    "WB02A.11@1":("脈浮而促",["浮","促"],[],"阳明温病"),
    "WB02B.19@1":("下後無汗脈浮",["浮"],[],"银翘汤支"),
    "WB02B.19@2":("脈浮洪",["浮","洪"],[],"白虎汤支"),
    "WB02B.19@3":("脈洪而芤",["洪","芤"],[],"白虎加人参汤支"),
    "WB02B.24@1":("脈不浮而數",["数"],["浮"],"清燥汤支"),
    "WB03F.25@3":("脈緊",["紧"],[],"秋湿冬寒，脉紧未言浮"),
}
DAN={
    "SH06A.21@3":("脈但浮者","十日已去","太阳病中脉但浮支，不由浮数或浮紧反推但浮。"),
    "WB01A.12@2":("但熱不惡寒而渴者","但热","但热仍需不恶寒和渴。初起直限前支。"),
    "WB01A.13@3":("但惡熱不惡寒而渴者","但恶热","吴氏引仲景，主语太阳病，不当作第四条的但热。"),
    "WB01D.2@3":("但右脈洪大而數","右脉洪大而数","与形似伤寒对举，左小、渴甚、面赤、大汗同需。"),
    "WB01D.9@7":("汗不出而但熱者","但热","禁清暑益气汤还需汗不出。"),
    "WB01D.10@1":("但汗不出者","无汗","承形似伤寒等共同证候，在有汗与否处分支。"),
    "WB01D.31@1":("但咳無痰","但咳无痰","兼须声清高，方后加味限这一支。"),
    "WB02A.3@2":("但惡熱，不惡寒","但恶热","限定中焦阳明温病的本条证群，未省略脉以外其余观察。"),
}
MIXED=("WB00B.10@8","WB01E.3@1","WB01E.3@2","WB01E.3@5","WB01E.3@8","WB01F.8@5",
       "WB01F.32@1","WB01F.32@2","WB02F.2@1","WB02F.2@2","WB02F.3@2","WB02F.3@9",
       "WB02F.3@10","WB02F.5@1","WB02H.51@4","WB02H.51@5","WB02I.12@3","WB02I.12@4")
OTHER=("WB01A.12@1","WB01A.13@24","WB01D.11@1","WB01D.11@6","WB02A.3@1","WB02A.3@5",
       "WB02A.4@27","WB02A.4@29","WB02A.17@1","WB02B.20@4","WB02B.20@10","WB02B.20@12",
       "WB02B.25@2","WB02B.25@3","WB03F.25@14","SH06A.44@2",
       *(f"WB01A.12@{i}" for i in range(4,8)),*(f"WB02A.3@{i}" for i in range(6,9)))


def sources(research,read,overrides):
    locs={l["key"]:l for l in research["locations"]}
    refs={}
    for k in dict.fromkeys([*PERMIT,*BANS,WARM,*FEATURES,*DAN,*MIXED,*OTHER]):
        code,j=k.split("@")
        loc=locs[code]
        it=loc["items"][int(j)-1]
        quote=loc["text"][it["start"]:it["end"]]
        f=read(k)
        require(it["id"]==k and quote==it["quote"] and it["mode"]==f["mode"],k)
        refs[k]=dict(quote=quote,layer=it["layer"],speaker=it["speaker"],clause=loc["clause"],
                     chapter=loc["chapter"],book=loc["book"],line=loc["line"])
        if k in FEATURES:require(FEATURES[k][0] in quote,k)
        if k in DAN:require(DAN[k][0] in quote and DAN[k][1] in f["when"],k)
    require(read(WARM)["subject"][1]=="太阴温病" and read(WARM)["mode"]=="禁" and
            read(WARM)["object"][1]=="发汗" and "不可發汗" in refs[WARM]["quote"],WARM)
    require(read("WB01B.9@1")["when"]==["and","脉浮洪","舌黄","渴甚","大汗","面赤","恶热"] and
            read("WB01B.9@1")["subject"]==read(WARM)["subject"],"太阴温病同一次观察")
    require(read("SH06A.21@3")["when"]==["and","十日已去","浮",["not","细"]] and
            read("SH06A.21@3")["object"][1]=="麻黄汤","脉但浮")
    require(read("WB01D.2@3")["when"]==["and","形似伤寒","右脉洪大而数","左脉小于右","口渴甚","面赤","汗大出"],
            "暑温左右脉")
    require(read("WB01A.13@3")["subject"][1]=="太阳病" and refs["WB01A.13@3"]["layer"]=="引文" and
            read("WB01A.13@24")["strength"]=="expected","吴引与解肌")
    require("濕與寒水之氣相搏" in refs["WB02F.3@2"]["quote"] and
            "熱與濕搏而為暑" in refs["WB00B.10@8"]["quote"] and
            "暑兼濕熱" in refs["WB01E.3@1"]["quote"],"寒湿与暑兼湿热")
    require(read("WB01E.3@8")["when"]==["and","湿热平等"] and
            overrides["WB01E.3@8"]["original"]["when"]==["and","温热平等"],"WBA.268.a")
    return refs


def merged_rules(research,read):
    findings={x["id"]:x["data"] for g in research["studies"] for x in g["findings"]
              if x["id"] in ("WB02A.branches","WB02B.branches")}
    require([x["requires"] for x in findings["WB02A.branches"] if x["line"]==444][-3:]
            ==[[a] for a in MIDDLE],"中焦首条例外")
    require([x["requires"] for x in findings["WB02B.branches"] if x["line"] in (497,502)]
            ==[["下后无汗",a] for a in ("脉浮","脉浮洪","脉洪而芤","脉不浮而数")],"下后旧表")
    out={}
    for n,when in ((1,["恶风寒"]),(2,["但热","不恶寒","渴"])):
        key=f"WB01A.12@{n}"
        f=read(key)
        require(f["unless"]==["or",*UPPER] and f["when"]==["and",*when] and
                f["args"]["classes"]==["风温","温热","温疫","冬温"] and
                bool(f["time"])==(n==1),key)
        out[key]=dict(when=["and","太阴",["or",*f["args"]["classes"]],*(["初起"] if n==1 else []),*when],
                      unless=f["unless"],formula=f["object"][1])
    for n,p in ((1,[]),(2,[]),(4,["脉浮洪躁甚"]),(5,[["or","脉沉数有力","甚时脉反小而实"]])):
        key=f"WB02A.3@{n}"
        f=read(key)
        require(f["when"]==["and",*SIGN,*p] and f["unless"]==["or",*MIDDLE],key)
        out[key]=dict(subject=f["subject"][1],when=f["when"],unless=f["unless"],result=f["object"][1])
    for k,tail in (("WB02B.19@1",["脉浮"]),("WB02B.19@2",["脉浮洪"]),
                   ("WB02B.19@3",["脉洪而芤"]),("WB02B.24@1",["脉不浮","脉数"])):
        f=read(k)
        require(f["when"]==["and","下后","无汗",*tail] and f["time"]["op"]=="after" and
                f["time"]["event"]=="下",k)
        out[k]=dict(subject=f["subject"][1],when=f["when"],time=f["time"],formula=f["object"][1])
    return out


def _rules(read):
    # 这些分解属于第49至52条的脉候读法，不作全书同字自动替换。
    expected=[["脉浮"],["脉浮","数"],["脉浮","数","下后","身重","心悸"],
              ["脉浮","紧","尺中迟"],["咽喉干燥"],["淋家"],["疮家"],["衄家"],["亡血家"]]
    out={}
    for k,need in zip((*PERMIT,*BANS),expected):
        f=read(k)
        # 此专题复现把各分量合在同一时点、同一脉位的试设，不改变联合主模型。
        inputs=([f["subject"][1]] if f["subject"][1]!="$patient" else [])+f["args"].get("comparison_flat",f["when"][1:])
        require(f["mode"]==("可" if k in PERMIT else "禁") and f["object"][1]=="发汗" and
                inputs==need and f["unless"]==["or"],k)
        out[k]=inputs
    require(read("SH06A.44@2")["unless"]==["or","尺中迟"] and
            read("SH06A.44@2")["object"][1]=="汗解","汗解与发汗")
    return out


def _decision(rules,scope,evidence):
    # 只接收同一次观察、同一脉位上的性质。转用许可、承认整组适用分别试验。
    g=set(evidence)
    enabled=set(scope)
    permits=[k for k in PERMIT if ("伤寒组适用" in enabled or k in enabled) and set(rules[k])<=g]
    bans=[k for k in BANS if "伤寒组适用" in enabled and set(rules[k])<=g]
    if WARM in enabled:bans.append(WARM)
    bad=bool(permits and bans)
    return dict(scope=list(scope),evidence=list(evidence),permits=permits,bans=bans,conflict=bad,
                model=None if bad else dict(permitted=bool(permits),forbidden=bool(bans)))


def _transfer(read):
    rules=_rules(read)
    # 只把第七条的脉浮洪分出浮。数、紧两项的补值另列，不能把补值当作原文。
    inputs=[("第七条原有脉候",["脉浮","洪"]),("另给同诊次脉数",["脉浮","洪","数"])]
    probes=[]
    for label,obs in inputs:
        for a,b in product((False,True),repeat=2):
            scope=[WARM]+([PERMIT[0]] if a else [])+([PERMIT[1]] if b else [])
            probes.append(dict(input=label,**_decision(rules,scope,obs)))
    cores=[]
    for key in PERMIT:
        causes=[WARM,key,*rules[key]]
        def test(kept):
            return _decision(rules,[k for k in kept if k in (WARM,key)],
                             [v for v in kept if v in rules[key]])
        cores.append(dict(causes=causes,conflict=test(causes),released={
            k:test([v for v in causes if v!=k]) for k in causes}))
    # 直接适用整组时逐一给出原禁条见证。末五例加脉浮是比较输入。
    local=[_decision(rules,["伤寒组适用"],list(dict.fromkeys(["脉浮",*rules[k]]))) for k in BANS]
    return dict(rules=rules,warm=WARM,anchor="WB01B.9@1",anchor_guard=read("WB01B.9@1")["when"],
                tests=probes,cores=cores,local=local,
                joint_case=_decision(rules,["伤寒组适用",WARM],["脉浮","洪"]),
                distinction="若浮洪同次含浮，转用第51条即可与太阴温病禁汗相冲。只试借第52条仍需另给数。未给数不判为不数，表中未获支持的补值只作见证。",
                scope="最小集按一个发汗决定、宜禁规范固定，以第十六条适用、借用许可和已给脉候为开关。去掉脉候的见证不再要求满足第七条。")


def _mixtures(read,overrides):
    fields=["湿","热","寒水之气","热与湿搏","湿与寒水之气相搏","暑","湿热","寒湿"]
    models=[[fields[i] for i in bits] for bits in ((0,1,3,5,6),(0,1),(0,2,4,7),(0,2))]
    return dict(
        links=[
            dict(source=["WB00B.10@8"],premise="热与湿搏",requires=["湿","热","暑"],
                 scope="原病篇第四条注后夏至、热盛湿动的成暑解释"),
            dict(source=["WB01E.3@1"],premise="暑",requires=["湿热"],scope="卷一伏暑第三十五条"),
            dict(source=["WB01E.3@1","WB01E.3@2","WB01E.3@5"],premise="湿热",requires=["湿","热"],
                 scope="在偏热偏湿比较中解释两种成分，不从分量推出偏胜"),
            dict(source=["WB02F.3@2"],premise="寒湿",requires=["湿与寒水之气相搏"],
                 scope="按中焦总纲者也句作定义读，此方向为解释"),
            dict(source=["WB02F.3@2"],premise="湿与寒水之气相搏",requires=["湿","寒水之气","寒湿"],
                 scope="寒湿命名的反向采用定义读，不把形寒当作寒水之气")],
        fields=fields,models=models,
        counterexamples=[dict(pair=["湿","热"],target="湿热",positive=0,negative=1),
                         dict(pair=["湿","寒水之气"],target="寒湿",positive=2,negative=3)],
        summer=dict(heat=read("WB01E.3@2")["when"],damp=read("WB01E.3@5")["when"],
                    original=overrides["WB01E.3@8"]["original"]["when"],
                    selected=read("WB01E.3@8")["when"],case="WBA.268.a"),
        other_readings=[
            dict(items=["WB02F.2@2","WB02F.3@9","WB02F.3@10"],word="热湿",
                 weather="长夏盛热蒸湿",body="人身湿郁日久生热",same_as_heat_mix=None),
            dict(items=["WB02F.5@1","WB01F.32@1","WB01F.32@2"],word="寒湿",
                 compare="湿温",criterion="形寒脉缓且不渴、经络拘束，舌淡或白滑",equivalent=False),
            dict(items=["WB02I.12@3","WB02I.12@4"],word="寒湿",
                 criterion="既兼雨湿中寒邪，本条应入寒湿类",generalized=False)],
        limit="四个点共用所列蕴涵，给出成分同见不能反推相搏的反模型。未作所有性质可任意组合的假设。热湿、湿热、湿温不作跨篇等价。")


def generate(research,read,overrides):
    rules=merged_rules(research,read)
    return dict(sources=sources(research,read,overrides), assumptions=list(ASSUMPTIONS),
                pulses={k:dict(positive=p,negative=n,scope=s) for k,(_,p,n,s) in FEATURES.items()},
                restrictive={k:dict(expression=q,scope=s) for k,(q,_,s) in DAN.items()},
                merged=rules, controls=guard_controls(rules), overlap=overlap(read), transfer=_transfer(read),
                mixtures=_mixtures(read,overrides),proofs=list(PROOFS))


def verify(research,read,overrides,data):
    """独立按原约束回代见证，排除生成器漏检、跨病转用及删去脉候仍然触发。"""
    require(data==generate(research,read,overrides),"温病脉候与分支读回")
    for row in data["controls"]:
        rule=data["merged"][row["source"]]
        present=set(row["present"])
        absent=set(row["absent"])
        def applies(yes,no):
            return all((any(v in yes for v in t[1:]) if isinstance(t,list) else t in yes)
                       for t in rule["when"][1:]) and set(rule.get("unless",["or"])[1:])<=no and not yes&no
        require(applies(present,absent) and
                all(not applies(present-{x},absent-{x}) for x in row["missing"]) and
                all(not applies(present|{x},absent-{x}) for x in row["blocked_by"]),row["source"])
    for t in data["overlap"]["trials"]:
        options=[dict(yinqiao=a,white=b) for a,b in product((False,True),repeat=2)
                 if (not t["covers"] or a) and b and not (t["exclusive"] and a and b)]
        require((not options)==t["conflict"] and (t["model"] in options if options else
                t["model"] is None),"中焦两方并列")
    transfer=data["transfer"]
    rows=[*transfer["tests"],*transfer["local"],transfer["joint_case"]]
    for core in transfer["cores"]:
        rows.extend([core["conflict"],*core["released"].values()])
        require(core["conflict"]["conflict"] and set(core["causes"])==set(core["released"]),"转用最小集")
        for k,w in core["released"].items():
            require(set(w["scope"]+w["evidence"])==set(core["causes"])-{k} and not w["conflict"],k)
    for row in rows:
        scope=set(row["scope"])
        obs=set(row["evidence"])
        sh="伤寒组适用" in scope
        positive="脉浮" in obs and (sh or PERMIT[0] in scope or PERMIT[1] in scope and "数" in obs)
        negative=WARM in scope or sh and (
            {"脉浮","数","下后","身重","心悸"}<=obs or {"脉浮","紧","尺中迟"}<=obs or
            bool({"咽喉干燥","淋家","疮家","衄家","亡血家"}&obs))
        witnesses=[dict(permitted=p,forbidden=b) for p,b in product((False,True),repeat=2)
                   if (not positive or p) and (not negative or b) and not(p and b)]
        require((bool(witnesses)!=row["conflict"]) and (row["model"] in witnesses if witnesses else
                row["model"] is None),"跨病发汗相容性")
    mix=data["mixtures"]
    for point in mix["models"]:
        facts=set(point)
        for link in mix["links"]:
            require(link["premise"] not in facts or set(link["requires"])<=facts,"复合病机模型")
    for row in mix["counterexamples"]:
        yes,no=(set(mix["models"][row[k]]) for k in ("positive","negative"))
        require(set(row["pair"])<=yes&no and row["target"] in yes-no,"复合病机反模型")
    require(data["pulses"]["WB02B.24@1"]["negative"]==["浮"] and
            data["pulses"]["WB02B.24@1"]["positive"]==["数"],"不浮而数")


def overlap(read):
    """同一脉浮洪例，比较“浮者”的涵盖范围和两支建议是否互斥。"""
    first,second=(read("WB02B.19@"+j) for j in ("1","2"))
    require(first["object"][1]=="银翘汤" and second["object"][1]=="白虎汤","中焦两方")
    trials=[]
    for covers,exclusive in product((False,True),repeat=2):
        trials.append(dict(covers=covers,exclusive=exclusive,conflict=covers and exclusive,
                           model=None if covers and exclusive else dict(yinqiao=covers,white=True)))
    return dict(items=["WB02B.19@1","WB02B.19@2","WB02B.20@9","WB02B.20@10"],
                input=["温病","下后","无汗","脉浮洪"],trials=trials,
                basis="第十三条原句仅说脉浮者，未写但浮。注文另说若浮而且洪，非白虎不可。将第一支限于浮而不洪是对举读法，要求显式区分；两方建议必互斥也是附加假设。",
                limit="并列两方的依据不能推出必须同时使用。洪而且芤另有加参支。")


def guard_controls(rules):
    """给定完整检查输入，再逐一撤证。现有类别未明时不能直接排除全部例外。"""
    rows=[]
    for key,form in rules.items():
        yes=form["when"][1:]
        no=form.get("unless",["or"])[1:]
        for selected in product(*[t[1:] if isinstance(t,list) else [t] for t in yes]):
            rows.append(dict(source=key,present=list(selected),absent=no,
                             missing=[*selected,*no],blocked_by=no))
    return rows
