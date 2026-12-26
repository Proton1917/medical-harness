"""同一病者能否兼得两段判断。把观察相容、归类对应、当次处置的同指分开试验。"""
from itertools import product
from pathlib import Path
from global_ledger import require
from global_books.wb_limits import _case_valid,_refuted

# 分项只用于抓取原句与已编译条件。模型内不按章、句新增患者属性。
SOURCES="""
WB02A.3@4 WB02A.4@29 WB02A.16@1 WB02A.17@2 SH20.31@3 SH08E.29@1
WB01A.8@3 WB01A.8@32 WB01A.8@33 WB01A.8@41 WB01A.8@42 WB04A.9@76 WB04A.9@78
WB01A.10@1 WB01A.11@1 WB01A.11@2 WB01A.11@8 WB01A.11@24 WB01A.11@25
WB01D.3@16 WB01D.3@18 WB01D.3@24 WB01D.17@1 WB01D.17@2 WB01D.17@3
WB01D.17@4 WB01D.17@5 WB01D.17@6 WB01D.17@7 WB01D.17@8 WB01D.17@10
WB01D.17@11 WB01D.17@12 WB01D.17@13 WB01D.17@15 WB01A.13@24
WB01D.54@9 WB01D.54@10 WB06C.6@2 WB06C.6@48 WB06C.6@49
SH05A.3@1 SH05A.4@1 SH05A.7@1 SH05B.11@6 SH05B.11@7 SH05B.48@1
SH06A.16@1 SH06A.22@1 SH06A.26@1 SH06A.44@2 SH06A.44@3 SH06A.47@6 SH06A.47@7
SH06A.48@2 SH06A.48@3 NJ57.6@2 NJ57.6@3 NJ57.6@6
""".split()
CM="溫病條辨_1"
CHENG="註解傷寒論"
JI="傷寒論輯義"
JIAN="醫宗金鑑·訂正仲景全書傷寒論註"
# 页内行号为项目所存文本的辅助定位，另给书名和相关条次。
PARALLELS=[
 (CM,397,"中焦第一条注","或用白虎，或用承氣者，證同而脈異也。浮洪躁甚，邪氣近表，脈浮者不可下，凡逐邪者，隨其所在，就近而逐之，"),
 (CHENG,1822,"辨可下病脉证并治，宿食","寸以候外，尺以候內；浮以候表，沉以候里。寸口脈浮大者，氣實血虛也；按之反澀，尺中亦微而澀者，胃有宿食裡氣不和也。"),
 (JI,33,"太阳篇第2、3条辨名","其表虛泄而汗出者。名為中風。其表實閉而無汗者。名為傷寒。"),
 (CHENG,520,"太阳篇第29条","陰陽血氣俱虛，則不可發汗，若與桂枝湯攻表，則又損陽氣，故為誤也。"),
 (JIAN,2055,"伤寒脉浮自汗出条注，对应第29条","傷寒脈浮，自汗出，中風證也；小便數，心煩，裏無熱之虛煩也；"),
 (CHENG,571,"太阳篇第38条","此中風見寒脈也。"),
 (CHENG,571,"太阳篇第38条","與大青龍湯發汗，以除榮衛風寒。"),
 (CHENG,577,"太阳篇第39条","此傷寒見風脈也。傷寒者身疼，此以風勝，故身不疼；中風者身重，此以兼風，故乍有輕時；"),
 (JIAN,669,"太阳中风脉浮紧条注，对应第38条","中風當身不痛，汗自出，今身疼痛，不汗出，是中風之病而兼傷寒之證也。"),
 (CHENG,542,"太阳篇第31条","表虛宜解肌，表實宜發汗，是以葛根湯發之也。"),
 (CHENG,617,"太阳篇第54条","所謂先其時者，先其發熱汗出之時，發汗則愈。"),
 (JIAN,57,"常自汗出条集注，魏荔彤说","前以桂枝解肌者，和其衛而時發熱之熱止；此以桂枝發汗者，和其衛而常自汗之汗止。"),
]


def _texts(research):
    ids=set(SOURCES)
    rows={}
    for v in research["locations"]:
        for x in v["items"]:
            k=x["id"]
            if k not in ids:continue
            require(x["quote"] and x["quote"]==v["text"][x["start"]:x["end"]],k)
            rows[k]=dict(book=v["book"],chapter=v["chapter"],clause=v["clause"],line=v["line"],
                         layer=x["layer"],speaker=x["speaker"],quote=x["quote"])
    require(rows.keys()==ids,"同人观察原句覆盖")
    return rows


def _conditions(f,yes,no=()):
    return _case_valid(f["when"],yes,no) and _refuted(f["unless"],yes,no)


def _pulse(read):
    # 第255条与宿食条均为当下，避免把某方名直接解释成下法。
    full=read("WB02A.3@4")
    details=full["when"][1:]
    absent=full["unless"][1:]
    meal=read("SH20.31@3")["when"][1:]
    cases=[
        ("宿食分部",meal,[],False,True),
        ("补同诊脉浮",[*meal,"脉浮"],[],False,True),
        ("寸浮大径作脉浮",meal,[],True,True),
        ("腹满不减",["腹满","不减","脉浮"],[],False,True),
        ("兼见首条",["腹满","不减","脉浮",*details],absent,False,True),
        ("分次决策",["腹满","不减","脉浮",*details],absent,False,False),
        ("首条漏排温疟",["腹满","不减","脉浮",*details],absent[:-1],False,True),
        ("先浮后不浮",["诸证悉有而微","脉不浮","脉浮"],[],False,False),
        ("同刻同位浮与不浮",["诸证悉有而微","脉不浮","脉浮"],[],False,True),
    ]
    trials=[]
    for name,yes,no,flatten,same in cases:
        floating="脉浮" in yes or (flatten and "寸浮大" in yes)
        coherent=not (same and floating and "脉不浮" in yes)
        # 分次对照时，下法证据在后一次，浮脉与禁令在前一次。只检验两次各自所给的资料。
        down=[k for k in ("SH20.31@3","SH08E.29@1","WB02A.17@2") if _conditions(read(k),yes,no)]
        limited=floating and _conditions(full,yes,no)
        trials.append(dict(name=name,present=yes,absent=no,position_erased=flatten,same_decision=same,
            coherent=coherent,purgation=down,ban=[floating,limited],
            conflict=[same and bool(down) and b for b in (floating,limited)] if coherent else None))
    return dict(order=["脉浮字面读","中焦首条限读"],trials=trials,
        assumption="限读另给阳明温病归类，并明给本次脉浮，不借浮洪躁甚的字面自动代入。分次只比较本次明确举出的两个决定。",
        basis="两本都以上句证同而脉异、邪气近表引出脉浮禁下。限首条有上下文依据，但紧随凡逐邪者又支持把原则说宽。异本未裁定范围。寸口浮大、按涩、尺微涩各有取法，成注分别解释，不能自动抹去部位、轻重取法。",
        limit="兼见首条还要另有腹满不减，才与第255条直接对比。例子检验给定证据是否相容，未举古人实有此例。")


def _patterns(read):
    # 两套命名仍以各书不同的病类作前件。只试同一诊次的观察项，不反向强制脉候。
    w=read("WB01A.10@1")
    sh=[read(k) for k in ("SH05A.3@1","SH05A.4@1")]
    trials=[]
    for branch,other,same in product(w["when"][1][1:],range(2),(False,True)):
        values=sh[other]["when"][1:]
        observed=[v if isinstance(v,str) else v[1] for v in values]
        warm=[branch,*w["when"][2:]]
        joint=list(dict.fromkeys([*warm,*observed]))
        excluded=branch=="脉不缓不紧而动数" and same
        trials.append(dict(warm_pulse=branch,other=sh[other]["object"][1],same_exam=same,
               supplied=[joint] if same else [warm,observed],
               met=[_conditions(w,warm),_conditions(sh[other],observed)],
               incompatible=["脉不缓","脉缓"] if excluded and not other else
                            ["脉不紧","脉阴阳俱紧"] if excluded else []))
    return dict(trials=trials,
        assumption="同一人另给温病条辨太阴病和伤寒论太阳病，病名未设互斥。两处脉候同诊同部同取法时才检查正反。分诊取各自所列的脉和观察，不推其持续。",
        basis="吴注写头痛、恶风寒、身热自汗与太阳中风无异，随即言最足以相混，举不缓、不紧作别。只以同见四候作局部对照。两寸独大分支未明说兼缓或紧，未检出反向条件不能作共病实证。")


def _cold(read):
    # 第3条给的是命名的充分条件。先做一向检验，再显示若把它强作定义的逆向会发生什么。
    named=read("SH05A.4@1")
    cold=read("WB06C.6@2")
    observations=[
        ("第3条已发热","SH05A.4@1",["已发热","恶寒","体痛","呕逆","脉阴阳俱紧"]),
        ("第3条未发热","SH05A.4@1",["未发热","恶寒","体痛","呕逆","脉阴阳俱紧"]),
        ("第3条兼卷六正条","SH05A.4@1",["已发热","恶寒","体痛","呕逆","脉阴阳俱紧","脉紧","无汗"]),
        ("第29条用桂枝攻表误","SH05B.48@1",["脉浮","自汗","小便数","心烦","微恶寒","脚挛急","与桂枝攻表"]),
        ("第35条兼卷六正条","SH06A.16@1",["头痛","发热","身疼","腰痛","骨节疼","恶风","无汗","喘","脉紧"]),
        ("第38条中风见寒脉","SH06A.22@1",["浮紧","发热","恶寒","身疼","不汗","烦躁"]),
        ("第39条伤寒见风脉","SH06A.26@1",["浮缓","身不疼","但重","乍轻","无少阴证"]),
    ]
    tests=[]
    for title,k,signs in observations:
        f=read(k)
        require(_conditions(f,signs),k)
        tests.append(dict(name=title,key=k,subject=f["subject"][1],observed=signs,
                      meets_naming_guard=_conditions(named,signs),
                      meets_wu_guard_if_also_cold=_conditions(cold,signs),
                      explicit_limit="同次自汗与无汗不可并给" if "自汗" in signs else
                                     "若体痛与身疼同指，第39条明说身不疼" if "身不疼" in signs else None))
    return dict(tests=tests,levels=[
        dict(keys=["WB01D.3@16","WB01D.3@18","SH05A.4@1"],
             support="吴氏明引仲景已发热或未发热之文。足以对读这两种发热状态。先恶寒而后发热是吴氏说明，不由第3条有或字便强定两次观察的次序。"),
        dict(keys=["WB06C.6@2","SH06A.16@1","SH05B.11@7"],
             support="卷六脉紧无汗用麻黄汤与第35条同有无汗与方名。第35条另有头身腰骨节痛等，未明说脉紧。两证齐备且另给各自归类方可共享一次选方。第16条禁桂枝不等于已选麻黄汤。"),
        dict(keys=["WB01A.8@3","SH05A.4@1","NJ57.6@2","NJ57.6@3","NJ57.6@6"],
             support="起病经脉、太阳病下所命名的伤寒、难经包中风温病的总名与其中的分称分别保存。没有从伤寒总名到吴氏卷一最喜发汗的全称推导。"),
        dict(keys=["SH05B.48@1","SH06A.22@1","SH06A.26@1"],
             support="第29条兼自汗，成注从阴阳血气俱虚释误，医宗金鉴称中风证。第38条有中风之名却不汗出，第39条有伤寒之名却身不疼。成注分别以见寒脉和见风脉释之。伤寒论辑义的表虚表实分名可读提纲，不能倒推所有名下证候。")],
        limit="每项只核本条所给条件。未满足另一条的全部前件表示证据不足。明示相反的才另列不相容。温病条辨所说的伤寒与伤寒论有局部对读与方证交集，未得全域等价。")


def _wind(read):
    # 第38条的病名、作者用方、成氏解释和跨书认同是不同的证据。
    f=read("SH06A.22@1")
    supplied=["浮紧","发热","恶寒","身疼","不汗","烦躁"]
    require(_conditions(f,supplied) and f["subject"][1]=="太阳中风" and
            f["object"][1]=="大青龙汤","第38条所举")
    thirty_eight=[]
    for independent,identify,method in product((False,True),repeat=3):
        # 与中风并有吴氏伤风可以直接另给，不需要先认定全部中风就是伤风。
        applicable=independent or identify
        choices=[dict(dose=d,induction=h) for d,h in product((False,True),repeat=2)
            if d and (not method or h) and (not applicable or not h)]
        thirty_eight.append(dict(wu_wind_also_given=independent,equate_names=identify,
            same_method=method,ban=applicable,compatible=bool(choices),witness=next(iter(choices),None)))
    g=read("SH06A.26@1")
    second=["浮缓","身不疼","但重","乍轻","无少阴证"]
    require(_conditions(g,second) and g["subject"][1]=="伤寒","第39条所举")
    thirty_nine=[]
    for same_cold,wind_present,self_sweat in product((False,True),repeat=3):
        signs=second+(["兼风"] if wind_present else [])+(["自汗"] if self_sweat else [])
        thirty_nine.append(dict(wu_cold_also_given=same_cold,accept_cheng_wind=wind_present,
            self_sweat_observed=self_sweat,
            ban=same_cold and _conditions(read("WB06C.6@48"),signs)))
    return dict(first=dict(source="SH06A.22@1",observed=supplied,trials=thirty_eight),
                second=dict(source="SH06A.26@1",observed=second,trials=thirty_nine),
                scope="同人同次。模型中用方与发汗两值均表示该处置可取，不表示已经实施。第38条须另证吴氏伤风或假定中风均属伤风，又据成注把大青龙汤所取发汗纳入吴氏所禁的同一方法，才与吴氏伤风禁发汗冲突。第39条即采成注兼风，也未明说自汗；只有另给同属吴氏伤寒门与当次自汗，才够卷六所列的禁汗条件。")


def _policies(read,overrides):
    # 按“主条另有明确例外”解释时，只有明排例外才沿主条取得建议。
    # 这比直接给最喜发汗以无条件最终效力多一个解释步骤，不修改原分项。
    advice=read("WB01D.17@2")
    ban=read("WB06C.6@48")
    wind=read("WB01D.17@4")
    main=read("WB06C.6@2")
    old=overrides["WB06C.6@48"]["original"]
    cases=[
        ("卷六正条",["伤寒","脉紧","无汗"],["自汗"]),
        ("仅有主名",["伤寒"],[]),
        ("只有兼风",["伤寒","兼风"],[]),
        ("只有自汗",["伤寒","自汗"],[]),
        ("兼风自汗",["伤寒","兼风","自汗"],[]),
        ("另证寒门",["伤寒","寒门","兼风","自汗"],[]),
        ("另证伤风",["伤寒","伤风","自汗"],[]),
        ("兼风但明无自汗",["伤寒","兼风"],["自汗"]),
        ("时点误并",["伤寒","脉紧","无汗","兼风","自汗"],[]),
    ]
    trials=[]
    for name,p,n in cases:
        coherent=not ("无汗" in p and "自汗" in p)
        on=advice["subject"][1] in p
        skip=_refuted(ban["when"],p,n)
        proto=on and _conditions(main,p,n)
        # 三个比较项是三种额外解释。正条例示的是具体方，不能反推只有此方能发汗。
        independent=wind["subject"][1] in p
        by_reading={}
        for tag,rule in (("original",old),("selected",ban)):
            excepted=rule["subject"][1] in p and _conditions(rule,p,n)
            released=rule["subject"][1] in p and skip
            advice_modes=[on,on and released,proto]
            by_reading[tag]=dict(specific_ban=excepted,wind_ban=independent,
                advice=advice_modes,conflict=[a and (independent or excepted) for a in advice_modes] if coherent else None)
        trials.append(dict(name=name,present=p,absent=n,coherent=coherent,readings=by_reading))
    return dict(order=["最喜发汗直接作最终建议","主条另排兼风自汗例外","限脉紧无汗正条"],trials=trials,
        evidence="卷六既称麻黄汤正条，又点出兼风自汗即禁汗。按采用的移读，支持把最喜发汗限作一般原则。把卷一精确限成只有脉紧无汗才可发汗，则仅为另试，正条两字不证明其余情形都禁止。",
        uncertainty="兼风与自汗两者同须；明排其中一项才排除此禁例。旧读是寒门，未作伤寒与寒门同义，主条排例的旧读试验须先给同属寒门。即便排除此例，也没有排除其他条的禁令。",
        wind_scope="卷一第二条注对举伤寒论中风的寒风和本论伤风的温风。暑温第二十五条注又就麻桂分法言伤风，卷四风论称伤寒书内桂枝所治风兼寒。两处风有不同限定。不能把兼风、自汗、伤风、仲景中风任意互换。")


def _methods(read):
    # 同一人。对同一受禁动作的建议与禁令才互斥。自然汗解仅表示所期，既往发汗是另一种事实。
    patterns=[
        ("温病通常支","WB01D.17@8",[],["暑温","湿温"],"自然得汗"),
        ("未辨暑湿","WB01D.17@8",[],[],"自然得汗"),
        ("暑温另支","WB01D.17@8",["暑温"],["湿温"],"香薷发之另须暑证"),
        ("小儿暑痫","WB01D.54@10",[],[],"自然汗出而解"),
        ("伤风","WB01D.17@4",[],[],"解肌而汗解"),
    ]
    trials=[]
    for name,k,p,n,goal in patterns:
        f=read(k)
        applies=_conditions(f,p,n)
        trials.append(dict(name=name,subject=f["subject"][1],key=k,present=p,absent=n,aim=goal,
                           ban=applies,compatible=[(not applies or not identify) for identify in (False,True)]))
    prior=read("SH06A.48@2")
    decisions=[]
    for action,when in product((False,True),repeat=2):
        decisions.append(dict(same_action=action,same_decision=when,conflict=action and when))
    return dict(order=["保留解肌或汗解的区别","另设所期即建议主动发汗"],trials=trials,
        cross=dict(keys=["SH06A.47@6","SH06A.47@7","SH06A.48@2","SH06A.48@3","WB01D.17@4","WB01D.17@5"],
            premise=prior["when"][1:],tests=decisions,
            limit="另给伤风与第54条全证。先其时依成注在发热汗出之前，不能把已经自汗与将发之前当成一个观察刻。只有再给两条适用同次决定且发汗所指同一，才比较宜禁。第53条常自汗另计，魏荔彤以两条桂枝所用有别。"),
        evidence="吴氏明确要求解肌而忌发汗，小儿暑痫又同句说自然汗出而解与断断不可发汗。把喜汗解直接换成宜主动发汗会造成额外冲突。另遇香薷发之仍须本支依据，不由排出一般禁令就得到许可。")


def generate(research,read,overrides):
    return dict(sources=_texts(research),
        parallels=[dict(book=book,line=line,section=section,quote=quote) for book,line,section,quote in PARALLELS],
        pulse=_pulse(read),patterns=_patterns(read),cold=_cold(read),wind=_wind(read),
        policies=_policies(read,overrides),methods=_methods(read),
        limit="按文本给定的观察与额外假设分别检验，不把推拟的同一人当成古案，不判临床疗效。冲突限于相同病者、相同处置决定、同一动作的最终建议与禁令。")


def verify(research,read,overrides,data):
    require(data==generate(research,read,overrides),"温病同人观察读回")
    library=Path(__file__).resolve().parents[2]/".lake"/"tmp"/"library"
    for name in (CM,CHENG,JI,JIAN):
        lines=(library/(name+".txt")).read_text(encoding="utf-8").splitlines()
        for ref in data["parallels"]:
            if ref["book"]==name:
                require(ref["quote"] in lines[ref["line"]-1],ref["section"])
    for k,anchor in {
        "WB01A.11@8":"與太陽中風無異","WB01D.3@18":"有已發熱或未發熱之文",
        "WB01A.8@33":"寒風","WB01A.8@42":"溫風","WB04A.9@76":"風兼寒",
        "WB06C.6@2":"傷寒脈緊無汗","WB01D.17@6":"此麻桂之異其治",
        "WB01D.17@11":"自然得汗","WB01D.54@10":"自然汗出而解，斷斷不可發汗也",
        "SH05B.48@1":"自汗出","SH06A.22@1":"不汗出","SH06A.26@1":"身不疼",
        "SH06A.48@2":"先其時發汗","SH20.31@3":"當下之"
    }.items():
        require(anchor in data["sources"][k]["quote"],k)
    for k,mode in (("WB02A.4@29","禁"),("SH20.31@3","宜"),("SH08E.29@1","宜"),("WB02A.17@2","宜")):
        require(read(k)["object"][1]=="下" and read(k)["mode"]==mode,k)
    # 各独立决策可以取施、不施两值。仅当前件相容才以枚举检验宜禁有无共同赋值。
    pulses=data["pulse"]["trials"]
    require([_conditions(read("SH08E.29@1"),facts) for facts in
             (["腹满","不减"],["腹满","减不足言"],["腹满"],["不减"],["减不足言"])]==
            [True,True,False,False,False],"第255条两支同需腹满")
    require([x["ban"] for x in pulses]==[[False,False],[True,False],[True,False],[True,False],
            [True,True],[True,True],[True,False],[True,False],[True,False]],"脉浮两种适用域")
    for x in pulses:
        require(x["purgation"],x["name"])
        if not x["coherent"]:
            require(x["conflict"] is None and x["same_decision"] and
                    {"脉浮","脉不浮"}<=set(x["present"]),x["name"])
            continue
        for ban,conflict in zip(x["ban"],x["conflict"]):
            possible=any((not x["same_decision"] or a==b) and (not ban or not a) and b
                         for a,b in product((False,True),repeat=2))
            require(possible!=conflict,x["name"])
    require(read("WB01A.10@1")["when"][1]==["or","脉不缓不紧而动数","两寸独大"] and
            read("SH05A.4@1")["when"][1]==["or","已发热","未发热"],"同一临床观察的替代分支")
    require([bool(x["incompatible"]) for x in data["patterns"]["trials"]]==[False,True,False,True]+[False]*4
            and all(all(x["met"]) for x in data["patterns"]["trials"]),"同诊缓紧与分次")
    cold=data["cold"]["tests"]
    require([x["meets_naming_guard"] for x in cold]==[True,True,True,False,False,False,False]
            and [x["meets_wu_guard_if_also_cold"] for x in cold]==[False,False,True,False,True,False,False],
            "伤寒命名与卷六麻黄汤正条分别取证")
    for k in ("WB01D.17@2","WB01D.17@4","WB01D.17@8","WB01D.54@10","WB06C.6@48"):
        require(read(k)["object"][1]=="发汗" and read(k)["mode"]==("宜" if k=="WB01D.17@2" else "禁"),k)
    for x in data["wind"]["first"]["trials"]:
        ok=not (x["same_method"] and (x["equate_names"] or x["wu_wind_also_given"]))
        require(x["compatible"]==ok and bool(x["witness"])==ok,"中风与伤风同指的附加条件")
        if ok:
            a=x["witness"]
            require(a["dose"] and (not x["same_method"] or a["induction"]) and
                    not (a["induction"] and x["ban"]),"第38条处置赋值")
    for x in data["wind"]["second"]["trials"]:
        require(x["ban"]==(x["wu_cold_also_given"] and x["accept_cheng_wind"] and
                            x["self_sweat_observed"]),"第39条兼风不得补自汗")
    for trial in data["policies"]["trials"]:
        p,n=set(trial["present"]),set(trial["absent"])
        for variant,rule in trial["readings"].items():
            door="寒门" if variant=="original" else "伤寒"
            neg={door,"兼风","自汗"}<=p or "伤风" in p
            recommended=["伤寒" in p, {"伤寒",door}<=p and bool(n&{"兼风","自汗"}),
                         {"伤寒","脉紧","无汗"}<=p]
            require(rule["advice"]==recommended and
                    rule["conflict"]==([v and neg for v in recommended] if trial["coherent"] else None),trial["name"])
    methods=data["methods"]
    require([x["ban"] for x in methods["trials"]]==[True,False,False,True,True],"通常温病与暑湿另支")
    for x in methods["trials"]:
        require(x["compatible"]==[True,not x["ban"]],x["name"])
    for x in methods["cross"]["tests"]:
        same=x["same_action"] and x["same_decision"]
        require(x["conflict"]!=any(a and not b and (not same or a==b)
                    for a,b in product((False,True),repeat=2)),"先其时与同一处置")
