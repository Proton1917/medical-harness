"""伤寒、金匮：同条病例所见、适用条件、处置及其后果。旧证据项不作全称发病律。"""
from collections import Counter
from itertools import product

# 位置为正文已有分项。前件分项、承接结果和对照原字逐组列明。
# 同组的前件只参加有明文根据的后件；不把同一行其余判断全都并入。
GROUPS = {
    "SH05B.27": (range(1,7),range(7,16),"八九日，如瘧狀","八九日所举如疟等候先限定本例，欲愈为推测，脉微与面反有热色分支另验。"),
    "SH06D.39": (range(2,5),[5],"今自汗出","今见自汗出等候才追断吐误。后文分日吐的两例不并入。"),
    "SH08C.18": (range(1,8),range(8,12),"若自汗出者","发汗、下之、自汗出分别接原列七候。"),
    "SH08D.14": (range(1,14),[14],"外不解，病過十日","此条有整组观察、刺后小差、外不解及病过十日、脉续浮。"),
    "SH11A.21": (range(1,5),[5],"汗出不煩","初有汗出不烦，五六日自利后复烦躁，勿将两段合为同时。"),
    "SH11B.56": (range(1,6),range(6,12),"或腹痛，或乾嘔","沿 SH11B.conditions，面赤与前段同需，四个或支不必齐具。"),
    "SH12A.18": (range(1,6),[6,7],"熱少微厥","热除及欲食而愈用前五候，末句厥而呕另支。"),
    "SH15.15": (range(1,5),range(5,13),"形象中風，常微汗出","形象中风是比拟，常微汗不是主动发汗。自呕另接不同处置。"),
    "JG02B.1": (range(1,5),[6],"關節疼痛而煩","太阳病见关节疼痛、烦、脉沉细才有湿痹之名，缓另作异读。"),
    "JG02B.6": (range(1,11),[11],"病在頭中寒濕","本条以身疼至腹中和无病一组定所病，脉经省文另录。"),
    "JG02B.26": (range(1,9),[11],"或身微腫者","身微肿只是或见，近之痛剧另需。"),
    "JG02B.35": (range(1,5),[5,7],"此以夏月傷冷水","太阳中暍在此以身热疼重、脉微弱限定。"),
    "JG05.21": (range(1,6),[6],"此皆飲酒汗出當風所致","此皆指盛人以下所列五候，不能从盛人推出历节痛。"),
    "JG06.3": (range(1,7),[7],"外證身體不仁","阴阳、寸口关上、尺中分别列入血痹本例，保留如风痹状。"),
    "JG10.41": (range(1,4),[4],"若發則白汗出","发作时白汗出属病史，不能从寒疝一词推出。"),
    "JG13.6": ([1,2],[3,4,5],"脈浮，小便不利，微熱消渴者","第13.4条者字收束四候。小便不利、微热、消渴与明见脉浮合取，分别承接两法和方证。《伤寒论》第71条另有太阳病和发汗后，本篇第13.5条水入则吐另支。"),
    "JG14B.36": (range(1,4),[4,5],"邊如旋杯","水饮所作及方治都限本处心下坚大如盘等候。"),
    "JG15.37": (range(1,4),[4,5,6],"自汗出，此為表和裏實","本例腹满、小便不利而赤、自汗出，表和里实仍为用方所需。"),
    "JG17B.11": (range(1,5),range(5,10),"汗出而解","限脉沉迟、面少赤、微热、下利清谷。解还须汗出。"),
    "JG18.4": (range(1,8),[8,9],"其身甲錯","前列诸候按七项展开，身无热限本次观察。"),
    "JG18.8": (range(1,7),range(7,13),"時時發熱，自汗出","其脉承本段少腹肿痞以下六候，成脓与否另分脉，方治依统承读法。"),
    "JG19.9": ([1,2],[3],"偏有小大，時時上下","蜘蛛散前件并取两项。"),
    "JG19.14": (range(1,5),[5],"毒藥不止","吐涎、心痛及发作时态随方证给出。"),
    "JG20.2": (range(1,6),[6,7],"無寒熱，名妊娠","本条妇人五候是判名及方证的前件，六十日法当另列。"),
    "JG20.21": (range(1,5),[5],"起即頭眩","妊娠有水气且具四候才援用本支。"),
    "JG21.15": (range(2,8),range(8,14),"再倍發熱","不大便至日晡烦躁须并见，不食与若食后谵语分开。"),
    "JG21.16": (range(1,8),[8,9],"陽旦證續在耳","阳旦证续在与本方承数十日不解等七项，方名另据括注。"),
    "JG22.2": (range(1,4),[4,7],"經水適斷","七八日续寒热、发作有时、经水适断为本支，方治另承热入血室。"),
    "JG22.3": (range(1,5),range(5,9),"暮則譫語如見鬼狀者","白昼与暮时两项均需，戒犯胃气及上二焦限于这个热入血室分支。"),
    "JG22.10": (range(1,4),[4],"數欠伸","妇人脏躁之下，本方仍须三项所见。"),
    "JG22.28": (range(1,4),[4,5],"生後者","产后另有少腹满如敦状、小便微难而不渴，继判水血俱结。"),
    "JG22.36": (range(1,5),[5],"臟堅癖不止","前四项给出矾石丸所需条件，子脏释义按读法切换。"),
}

# 保留旧表已经列出的限定。下列补足的是代词、承前分支或其上文已列出的前件。
PREFIX = {
    "SH15.15": ("头痛",),
    "SH06D.39": ("自汗出","不恶寒发热","关上脉细数"),
    "JG05.21": ("脉涩小","短气","自汗出","历节痛","不可屈伸"),
    "JG14B.36": ("心下坚","大如盘","边如旋杯"),
    "JG15.37": ("腹满","小便不利而赤","自汗出"),
    "JG17B.11": ("脉沉迟","面少赤","身有微热","下利清谷"),
    "JG18.4": ("身甲错","腹皮急","按之濡","如肿状","腹无积聚","身无热","脉数"),
    "JG18.8": ("少腹肿痞","按痛如淋","小便自调","时时发热","自汗出","复恶寒"),
    "JG19.9": ("偏有小大","时时上下"),
    "JG20.2": ("平脉","阴脉小弱","渴","不能食","无寒热"),
    "JG21.15": ("产后七八日","无太阳证","少腹坚痛","不大便","烦躁发热","脉微实","再倍发热","日晡烦躁"),
    "JG21.16": ("数十日不解","头微痛","恶寒","时时有热","心下闷","干呕","汗出"),
    "JG22.3": ("发热","经水适来","昼日明了","暮则谵语如见鬼状"),
    "JG22.10": ("喜悲伤欲哭","象如神灵所作","数欠伸"),
    "JG22.28": ("少腹满如敦状","小便微难","不渴"),
}
# 限本条将缩写还原，拒绝全书据此合并术语。
LOCAL = {"SH11B.56":{"清谷":"下利清谷"},"SH15.15":{"微汗":"常微汗出","发热":"翕翕发热"},
         "JG18.4":{"如肿":"如肿状","前列诸候":None},
         "JG18.8":{"自汗":"自汗出"},"JG22.3":{"昼明暮谵":None,"此热入血室证":"热入血室"}}


def _conditions(key,item):
    local=LOCAL.get(key,{})
    terms=[local.get(x,x) for x in item["conditions"]]
    return list(dict.fromkeys(x for x in [*PREFIX.get(key,()),*terms] if x))


def bind(loc,item,b):
    key=loc["key"]
    pos=int(item["id"].split("@")[1])
    if key in GROUPS:
        before,then,phrase,why=GROUPS[key]
        if pos in before or pos in then:
            b["joint"]=[key+"@"+str(j) for j in [*before,*then]]
            b["basis"]=why
            args=b.setdefault("bind",{})
            if key=="JG13.6":
                require(item["subject"]=="脉浮者",item["id"])
                b["subject"]="脉浮"
                args["source_subject"]=item["subject"]
            if pos in before:
                b["role"]="premise"
                args.update(premise=item["object"],component=item["object"],polarity=item["mode"]!="否定")
            else:
                b["role"]="result"
                if key=="JG13.6":
                    require(item["conditions"]==["小便不利","微热消渴"],item["id"])
                    b.update(conditions=["小便不利","微热","消渴"],guard=["and","小便不利","微热","消渴"])
                if key in PREFIX or key in LOCAL:
                    b["conditions"]=_conditions(key,item)
                    if b["conditions"]!=item["conditions"]:
                        b.pop("guard",None)
                if key=="SH11B.56" and 7<=pos<=10:
                    out_choice=["腹痛","干呕","咽痛","利止脉不出"]
                    args.update(possible_signs=out_choice)
                    b["strength"]="possible"
                if key=="JG21.15":
                    if pos==10:
                        b["conditions"].append("食则谵语")
                        b["time_role"]="result"
                        args["resolved"]="谵语"
                    if pos==11:
                        b["conditions"].extend(["不食","食则谵语","至夜谵语愈"])
                        args.update(conditional_event=dict(if_food="谵语",resolution="至夜"))
                if key=="JG05.21":
                    b.update(subject="盛人",predicate="cause")
                if key=="SH15.15":
                    b.update(subject="伤寒",basis="伤寒为病类，头痛为本例所见，形象中风仍为比拟。")
                if key=="JG20.2" and pos==7:
                    b["conditions"]=list(PREFIX[key])
                if key=="SH08C.18" and pos==8:
                    b.update(time=dict(op="after",event="发汗",scope="episode"),time_role="result")
                    args["prior_state"]="谵语"
    if key=="JG20.2" and pos==9:
        b.update(subject="妊娠",basis="于法六十日当有此证承上文妊娠，未说所有妇人。")
    if key=="JG14B.30" and pos==4:
        b.update(subject="病者",conditions=["食已汗出","常暮盗汗"],basis="食后汗出原在主体中，显式与常暮盗汗并取。")
    if key=="JG14B.30" and pos==6:
        b.update(conditions=["汗出已反发热"],basis="发热不止者接前句汗出已反发热。")
    if key=="JG21.3" and pos==10:
        b.update(subject="产妇",conditions=["汗出"],basis="本处阴阳乃复承产妇喜汗之论。")
    if key=="JG02B.6" and pos==12:
        b.update(subject="湿家",conditions=["鼻塞","身疼","发热","面黄","喘","头痛","烦",
                                    "脉大","自能饮食","腹中和无病"],basis="头中寒湿解释本例鼻塞，普通鼻塞不能直接套用。")
    if key=="SH12A.18" and pos==8:
        b.update(time=dict(op="after",event="厥而呕、胸胁烦满",scope="episode"),time_role="result",
                 basis="其后指厥而呕、胸胁烦满之后，便血是结果。")
    if item["layer"]=="方文" and item["time"] in ("食前","每日食前") and any(
            t in item["quote"] for t in ("先食","食前服")):
        b.update(time_role="result",basis="食前服限定方后所述服药次序，不要求援用本句前已服。")
        if item["time"]=="每日食前":
            b.update(time=dict(op="before",first="服",second="食",scope="course",repeat="daily"))
    return b


def require(ok,key):
    if not ok:
        raise ValueError(f"伤寒与金匮病例语境不符，{key}")


def _support(f,facts):
    """只检查同一观察、同一主体、其余时限已给定时的证据，不从缺证生成反面。"""
    def known(tree,neg=False):
        if isinstance(tree,str):
            return (tree,not neg) in facts
        op,*parts=tree
        if op=="not":
            return known(parts[0],not neg)
        require(op in ("and","or"),tree)
        quantifier=all if (op=="and")!=neg else any
        return quantifier(known(x,neg) for x in parts)
    return known(f["when"]) and known(f["unless"],True)


def _witnesses(f):
    from global_math import normal_forms
    return [set(a+b) for a,b in product(normal_forms(f["when"]),normal_forms(f["unless"],True))]


def _checks(f,key):
    checked=0
    for facts in _witnesses(f):
        require(facts and _support(f,facts) and not _support(f,set()),key)
        for term in facts:
            require(not _support(f,facts-{term}),key)
            checked+=1
    return checked


def _sweat(read):
    # 发汗系人为处置，自汗是观察；即使同次给出也不添加等价或全局排他关系。
    common={"腹满","身重","难以转侧","口不仁","面垢","谵语","遗尿"}
    indexed={j:read(f"SH08C.18@{j}") for j in (8,9,10,11)}
    steps=[]
    for induced,purged,spontaneous in product((False,True),repeat=3):
        extra={term for term,ok in zip(("发汗","下","自汗出"),(induced,purged,spontaneous)) if ok}
        given={(x,True) for x in common|extra}
        selected=[n for n,f in indexed.items() if _support(f,given)]
        require(selected==([8] if induced else [])+([9,10] if purged else [])+([11] if spontaneous else []),extra)
        steps.append(dict(additions=sorted(extra),supported=[f"SH08C.18@{n}" for n in selected]))
    forbid,absence=read("SH15.7@1"),read("SH15.7@2")
    require(forbid["mode"]=="禁" and absence["object"][1]=="无汗" and
            _support(absence,{("发汗",True)}) and not _support(absence,set()),"动气在下")
    labor=read("JG14B.30@4")
    require(labor["object"][1]=="劳气" and _checks(labor,"劳气")==2 and
            _support(labor,{("食已汗出",True),("常暮盗汗",True)}),"黄汗与劳气")
    return dict(fixed=sorted(common),trials=steps,
                failed_induction=dict(subject="动气在下",ban="SH15.7@1",outcome="SH15.7@2",
                    conditional_input="发汗",sweat=False,actual_induction=None),
                distinct_times=dict(item="JG14B.30@4",conditions=["食已汗出","常暮盗汗"],alternative="营气"),
                limit="三阳合病的同一病例中，发汗后谵语、下后额汗、自汗支方治分别检验。举证不证明各输入在临床可同见。")


def _abscess(read):
    # 旧句“身无热”与“时时发热”既非同一时刻证据，也未直接规定同一患者的分类互斥。
    a,b=read("JG18.4@8"),read("JG18.8@12")
    missing={"身甲错","腹皮急","按之濡","如肿状","腹无积聚","身无热","脉数"}
    warm={"少腹肿痞","按痛如淋","小便自调","时时发热","自汗出","复恶寒"}
    tests=[]
    for s in (set(),missing,warm):
        reached=[k for k,f in (("JG18.4@8",a),("JG18.8@12",b)) if _support(f,{(q,True) for q in s})]
        require(reached==([] if not s else ["JG18.4@8"] if s==missing else ["JG18.8@12"]),"肠痈分支")
        tests.append(dict(known=sorted(s),supported=reached))
    models=[]
    # 强读：病名推出每段全部所见，再将两种发热判断对齐到同一时点，才产生此一冲突。
    for first,second,aligned in product((False,True),repeat=3):
        witnesses=[[now,later] for now,later in product((False,True),repeat=2)
                   if (not first or not now) and (not second or later) and (not aligned or now==later)]
        require(bool(witnesses)==(not(first and second and aligned)),"发热观察范围")
        models.append(dict(generalize_first=first,generalize_second=second,
                           align_observations=aligned,fever_witnesses=witnesses))
    return dict(subject="肠痈",trials=tests,comparison=models,
                fever_items=["JG18.4@6","JG18.8@4"],
                scope="两位真值依次表示无热句和时热句所指观察的发热取值。对齐以时时发热的实际发作时点为比较点。是否同人同刻必须另证，未据注家猜测指定大小肠。")


def _shaoyang(read):
    """第264条原有两项后果共用同一组所见。另两读只核处置与后果的局部对应。"""
    effects=["SH09.3@3","SH09.3@4"]
    actions=["吐","下"]
    fixed=["两耳无闻","目赤","胸满","烦"]
    rows=[read(k) for k in effects]
    require([f["object"][1] for f in rows]==["悸","惊"] and
            all(f["subject"][1]=="少阳中风" and f["when"]==["and",*fixed,["or",*actions]]
                and f["unless"]==["or"] for f in rows),"第264条吐下与两项后果")
    choices=[
        ("版本3宽读",[f["when"] for f in rows]),
        ("成注、程知分叙",[["and",*fixed,w] for w in actions]),
        ("汪琥合读",[["and",*fixed,*actions] for _ in rows])]
    tests=[]
    for bits in product((False,True),repeat=2):
        given=[w for w,yes in zip(actions,bits) if yes]
        results=[]
        for _,guards in choices:
            seen={(w,True) for w in fixed+given}
            results.append([k for k,f,cond in zip(effects,rows,guards) if _support(dict(f,when=cond),seen)])
        require(results==[effects if any(bits) else [],[k for k,yes in zip(effects,bits) if yes],
                          effects if all(bits) else []],"吐下不能据未记判另一术为否")
        tests.append(dict(given=given,supported=results))
    return dict(subject=rows[0]["subject"],effects=effects,actions=actions,
                readings=[dict(basis=why,guards=guards,active=i==0) for i,(why,guards) in enumerate(choices)],
                trials=tests,scope="本段四候齐备，只核本句的后果方向。未采读法不另加断言，注家中间病机不回填正文。")


def _citations():
    from outline import FORMAL
    from witnesses import index
    cases=[
        ("SH09.3","註解傷寒論",1280,"以吐除煩，吐則傷氣，氣虛者悸；以下除滿，下則亡血，血虛者驚。","成注分叙两条因果，所列伤气、亡血不倒填为底本必要前件。"),
        ("SH09.3","醫宗金鑑·訂正仲景全書傷寒論註",1209,"若吐、下則虛其中，神志虛怯，則悸而驚也。","注家将两种处置和后果合说，不能由标点断定唯一逻辑连接。"),
        ("SH09.3","醫宗金鑑·訂正仲景全書傷寒論註",1210,"若吐之則虛其陽而悸，下之則虛其陰而驚。","程知将吐、下分别接至悸、惊。"),
        ("SH09.3","醫宗金鑑·訂正仲景全書傷寒論註",1211,"誤吐且下，則津液衰耗，神志虛怯，故悸而驚也。","汪琥将误吐且下合读。"),
        ("SH08C.8","註解傷寒論",1139,"潮熱者實，得大便微硬者，便可攻之；若便不硬者，則熱未成實，雖有潮熱亦未可攻。","微硬与不硬对举。限本次便质取微硬到硬的包含方向。"),
        ("SH08C.8","醫宗金鑑·訂正仲景全書傷寒論註",920,"此但初頭硬後必溏，是尚未成硬也","初头与后来分开。不能从一部硬扩到全次。"),
        ("JG13.6","金匱要略心典",740,"脈浮。小便不利。微熱消渴者。宜利小便發汗。五苓散主之。","者字统领前列诸候。"),
        ("JG13.6","金匱要略心典",741,"故小便不利。而微熱消渴也。","热与渴均在本支，分项取证参《伤寒论》第71条。"),
        ("JG13.30","金匱要略心典",775,"脈浮發熱。渴欲飲水。小便不利者。豬苓湯主之。","发热与脉浮同为方证条件。"),
        ("JG13.30","金匱要略心典",777,"其水入則吐者。亦用五苓。為其熱消而水停也。","同方另有水逆一支。注文辨病机不倒填为新的原文必要条件。"),
        ("SH08C.18","註解傷寒論",1161,"若發汗攻表，則燥熱益甚，必愈譫語","成注解释为原谵语加甚，原句仅存发汗则谵语。"),
        ("SH08C.18","註解傷寒論",1161,"其自汗出者，三陽經熱甚也。","自汗出不充当已经发汗处置。"),
        ("JG14B.30","金匱玉函要略輯義",1739,"其食已汗出。為胃氣外泄。暮而盜汗。為榮氣內虛。","程氏并释两个出汗时段。"),
        ("JG14B.30","金匱要略心典",852,"食已汗出。又身嘗暮盜汗出者。此營氣也。","营气异读单存，未取代本地劳气。"),
        ("JG18.4","金匱玉函要略輯義",2312,"腹無積聚。身無熱脈數。此為腸內有癰膿。","无热与脉数同见。"),
        ("JG18.8","金匱玉函要略輯義",2326,"小便自調。時時發熱。自汗出。復惡寒。","本段时热有自汗与复恶寒。"),
        ("JG18.8","金匱要略心典",1160,"疑即腸癰之在下者。蓋前之癰在小腸。而此之癰在大腸也。","疑字提示部位不宜强定。"),
        ("JG20.2","金匱要略心典",1208,"其人渴。不能食。無寒熱。名妊娠。桂枝湯主之。","同组前件限制诊断及方治。"),
        ("JG21.15","金匱要略心典",1279,"產後七八日。少腹堅痛。惡露不盡。","前段恶露不尽未给齐后段方证。"),
        ("JG21.16","金匱要略心典",1285,"此條表邪不解。雖數十日之久。與陽旦湯而不慮其散。","病程虽长仍须本条表证。"),
    ]
    out=[]
    books={}
    urls=index(FORMAL/".lake"/"tmp")
    for key,book,n,q,why in cases:
        url="https://jicheng.tw/tcm/book/"+book.replace("·","/")+"/index.html"
        if book not in books:
            path=FORMAL/".lake"/"tmp"/"library"/(book+".txt")
            require(urls.get(url)==path,("书证地址与本地存档不符",book,url))
            books[book]=path.read_text(encoding="utf-8").splitlines()
        line=books[book][n-1]
        require(q in line,key)
        out.append(dict(location=key,archive=book,line=n,quote=q,start=line.index(q),reading=why,
                        url=url))
    return out


def generate(research,read,overrides):
    source={l["key"]:l for l in research["locations"] if l["batch"][:2] in ("SH","JG")}
    counts=Counter()
    for l in source.values():
        for i in l["items"]:
            counts["examined"]+=1
            if i["layer"]=="正文" and i["mode"] in ("陈述","否定","宜","禁","可"):
                counts["main"]+=1
                if not i["conditions"] and not i["exceptions"]:
                    counts["no_explicit_guard"]+=1
                if "汗" in i["quote"]:counts["sweat_context"]+=1
    groups=[]
    for key,(before,then,phrase,why) in GROUPS.items():
        l=source[key]
        require(phrase in l["text"],key)
        ids=[f"{key}@{j}" for j in [*before,*then]]
        checks=[]
        for j in before:
            k=f"{key}@{j}"
            f=read(k)
            old=l["items"][j-1]
            require(f["args"]["component"]==old["object"] and
                    f["args"]["polarity"]==(old["mode"]!="否定"),k)
            counts["parameters"]+=1
        for j in then:
            k=f"{key}@{j}"
            f=read(k)
            amount=_checks(f,k)
            checks.append(dict(item=k,branches=len(_witnesses(f)),withdrawals=amount))
            counts["withdrawals"]+=amount
            counts["results"]+=1
            if "original" in overrides.get(k,{}):
                _checks(overrides[k]["original"],k)
        groups.append(dict(key=key,premises=ids[:len(before)],conclusions=checks,why=why))
    premeal=[i["id"] for loc in source.values() for i in loc["items"]
             if i["layer"]=="方文" and i["time"] in ("食前","每日食前")]
    require(len(premeal)==8 and "SH06D.13@8" in premeal and all(
            read(k)["time_role"]=="result" and read(k)["time"]["first"]=="服" and
            read(k)["time"]["second"]=="食" for k in premeal),"先食温服")
    return dict(counts=dict(counts),premeal=premeal,groups=groups,sweat=_sweat(read),abscess=_abscess(read),
                shaoyang=_shaoyang(read),
                citations=_citations(),
                limit="逐项统计旧表未列条件的明断仅用作筛查。每组列出采用的病例读法，不将病类提纲、通论和所有相邻段统一缩作病例。")


def verify(research,read,overrides,data):
    require(generate(research,read,overrides)==data,"病例核验结果被改动")
    for g in data["groups"]:
        require(all(not _support(read(z["item"]),set()) for z in g["conclusions"]),g["key"])
    require(data["sweat"]["trials"][1]["supported"]==["SH08C.18@11"] and
            data["sweat"]["trials"][4]["supported"]==["SH08C.18@8"],"汗出方向")
    require(sum(not t["fever_witnesses"] for t in data["abscess"]["comparison"])==1,"肠痈额外假设")
