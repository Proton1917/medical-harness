"""《灵枢》《难经》脉诊对读。组内同见须共用观察点；深浅取法和所见征象分开。
附加的注家限制只用于明列的对照模型，不回写底本或把举例当穷尽。"""
from itertools import product

from global_ledger import require

_NS="MedicalHarness.Global.Books.LS.Pulse."
_PROOFS=[_NS+s for s in ("conjunction","no_splicing","separate_methods","separate_sites",
         "paired_model","listed","occasional","fits","triple_open","forbidden_pair",
         "no_synonym","distinct_examples","expected_only","changes","editions_iff","each_reading")]
_WITNESSES=(
    ("黃帝內經太素","黄帝内经太素","人迎脉口诊","其脈口滑而浮者，病日損；"),
    ("黃帝內經太素","黄帝内经太素","人迎脉口诊注","滑浮皆陽，在於陰位而得二陽，其氣以和，故病日日瘳損也。"),
    ("黃帝內經靈樞註證發微","黄帝内经灵枢注证发微","五色第四十九","其脈口浮滑者，病日進；"),
    ("黃帝內經靈樞註證發微","黄帝内经灵枢注证发微","五色第四十九注","雖滑而帶浮者，亦病必日進也。"),
    ("黃帝內經太素","黄帝内经太素","人迎脉口诊","人迎盛緊者，傷於寒"),
    ("靈樞識","灵枢识","五色","甲乙二堅字並作緊。"),
    ("難經本義","难经本义","四难","脈見於三部者，不單至也。惟其不單至，故有此六脈相兼而見。"),
    ("難經本義","难经本义","五难引庐陵谢氏","此寸、關、尺所主臟腑，各有分位。而一部之中，脈又自有輕重。"),
    ("難經經釋","难经经释","四难","此六脈互見之象也。然此舉其例而言，亦互相錯綜，非一定如此也，但浮沉可以相兼，而滑澀短長不得並見，亦所當曉也"),
    ("難經古義","难经古义","第六","浮之（輕取）損小。（不足）沉之（重取）實大。"),
)
# 段落号、前件所在脉位、同一观察明列的条件。保留浮、沉、紧、盛等词的原角色。
_SITE_ROWS = (
    ((4,5),"脉口",("脉口滑","小","紧","沉"),"滑小紧沉"),
    ((6,7),"人迎",("人迎气大","紧","浮"),"大紧浮"),
    ((8,),"脉口",("脉口浮","滑"),"浮滑"),
    ((9,),"人迎",("人迎沉","滑"),"沉滑"),
    ((10,11),"脉口",("脉口滑","沉"),"滑沉"),
    ((12,13),"人迎",("人迎滑","盛","浮"),"滑盛浮"),
    ((18,),"人迎",("人迎盛","坚"),"盛坚"),
    ((19,),"气口",("气口盛","坚"),"盛坚"),
)
_EXAMPLES=(
    ("一阴一阳","沉滑",""),("一阴二阳","沉滑长",""),("一阴三阳","浮滑长","沉"),
    ("一阳一阴","浮涩",""),("一阳二阴","长沉涩",""),("一阳三阴","沉涩短","浮"),
)
_ASSUMPTIONS=(
    "共同观察以人、病程、发作、本次诊察、脉位、取法和观测次序定位。脉口、气口、寸口保留原称。",
    "兼见按同一脉诊描述内的合取读。时一不指定实际间隔；按浮取与沉取对读时仅固定同一诊察和脉位。",
    "长短、滑涩各不并见只按《难经经释》试读。没有将相反词一律设成互斥或把其余脉象假定为独立。",
    "假令、应见、反见、诊法、疾病所主各守原角色。未见某字不补阴性判断，强合试验不作实发病例。",
)


def _id(location,n):
    return f"{location}@{n}"


def _frame(research,read):
    lines={p["key"]:p for p in research["locations"] if p["batch"][:2] in ("LS","NJ")}
    references={}
    def source(k):
        head,num=k.split("@")
        loc=lines[head]
        i=loc["items"][int(num)-1]
        f=read(k)
        require(i["id"]==k and loc["text"][i["start"]:i["end"]]==i["quote"] and
                f["mode"]==i["mode"] and f["object"][1]==i["object"] and f["relation"]==i["relation"],k)
        references[k]=dict(line=loc["line"],chapter=loc["chapter"],mode=i["mode"],layer=i["layer"])
        return f
    return source,references,lines


def _mixtures(source):
    require(source("NJ04.8@7")["mode"]=="设问" and source("NJ04.9@1")["mode"]=="否定"
            and source("NJ04.9@1")["object"][1]=="六脉俱动","四难六脉")
    kinds=[source(_id("NJ04.9",j))["object"][1] for j in range(2,8)]
    polarity={source(_id("NJ04.9",j))["subject"][1]:source(_id("NJ04.9",j))["object"][1]
              for j in range(8,14)}
    require(set(polarity)==set(kinds)==set("浮沉长短滑涩") and
            {x for x in kinds if polarity[x]=="阳"}==set("浮长滑"),"四难阴阳")
    examples=[]
    pos=14
    for n,(name,features,occasional) in enumerate(_EXAMPLES,1):
        index=_id("NJ04.8",n)
        require(source(index)["object"][1]==name,index)
        refs=[_id("NJ04.9",pos)]
        if occasional:
            refs.append(_id("NJ04.9",pos+1))
        pos+=len(refs)
        expected=[features]+(["时一"+occasional] if occasional else [])
        require([source(k)["object"][1] for k in refs]==expected and
                all(source(k)["subject"][1]==name for k in refs),name)
        named=list(features+occasional)
        examples.append(dict(label=name,declaration=index,items=refs,principal=list(features),
                             occasional=occasional or None,
                             yin=sum(polarity[q]=="阴" for q in named),
                             yang=sum(polarity[q]=="阳" for q in named)))
    return dict(question="NJ04.8@7",denial="NJ04.9@1",qualities=kinds,polarity=polarity,
                examples=examples,closed_catalogue=False)


def _exam(source):
    # 十八难九候为脉位与取法的笛卡尔积，只枚举诊察位置，不枚举脉象赋值。
    places=[source(_id("NJ16.21",j))["object"][1] for j in range(1,4)]
    levels=[source(_id("NJ16.21",j))["object"][1] for j in range(4,7)]
    require(places==["寸","关","尺"] and levels==["浮","中","沉"],"十八难三部九候")
    groups=[]
    for idx in ((1,2,3,4),(8,9,11,12),(15,16,18,19)):
        ids=[_id("NJ16.19",n) for n in idx]
        groups.append(dict(items=ids,channels=[source(k)["subject"][1] for k in ids]))
    for k,n in (("NJ16.18@1","三部"),("NJ16.18@2","四经")):
        require(source(k)["object"][1]==n,k)
    # 上、中、下的经部归属据原段，不能拿九个取法位置充作九种脉象。
    for idx,section,where in ((0,"下部",7),(1,"上部",14),(2,"中部",21)):
        k=_id("NJ16.19",where)
        require(source(k)["object"][1]==section,k)
        groups[idx].update(section=section,basis=k)
    finger=[]
    for j,(weight,tissue,organ) in enumerate(((3,"皮毛","肺部"),(6,"血脉","心部"),
            (9,"肌肉","脾部"),(12,"筋","肝部")),1):
        k=_id("NJ04.12",j)
        f=source(k)
        word=["三","六","九","十二"][j-1]
        require(f["object"][1]==organ and f["when"]==["and",word+"菽重",
                "与"+tissue+("平" if j==4 else "相得")],k)
        finger.append(dict(id=k,weight=weight,unit="菽",tissue=tissue,region=organ))
    bone=source("NJ04.12@5")
    require(bone["when"]==["and","按之至骨","举指来实"] and
            source("NJ04.12@6")["mode"]=="异文","NJ.27.1")
    depths=[]
    for j,(shallow,deep) in enumerate((("损小","实大"),("实大","损小")),1):
        k=_id("NJ04.15",j)
        f=source(k)
        require(set(f["when"][1:])=={"浮"+shallow,"沉"+deep} and f["when"][0]=="and",k)
        depths.append(dict(id=k,same_exam=True,readings=[dict(method="浮取",state=shallow),
                      dict(method="沉取",state=deep)],conclusion=f["object"][1]))
    return dict(places=[dict(site=a,method=b) for a,b in product(places,levels)],sections=groups,
                weights=finger,bone=dict(id="NJ04.12@5",method="按至骨",lift="实",variant="疾",
                   variant_id="NJ04.12@6",weight=None,region=bone["object"][1]),paired=depths)


def _sites(source):
    rows=[]
    for indices,site,terms,qualities in _SITE_ROWS:
        ids=[_id("LS47.31",j) for j in indices]
        require(all(source(k)["when"]==["and",*terms] and source(k)["unless"]==["or"] for k in ids),ids)
        rows.append(dict(site=site,method=None,all_of=list(qualities),items=ids,
                         consequences=[source(k)["object"][1] for k in ids]))
    compared=[]
    for k in ("LS47.31@14","LS74.5@1"):
        f=source(k)
        require(len(f["when"])==3 and f["object"][1]=="难已" and
                all(word in "".join(f["when"][1:]) for word in ("人迎","寸口","浮沉","大小")),k)
        compared.append(dict(item=k,sites=["人迎","寸口"],equal_on=["大小","浮沉"],result="难已"))
    # 人迎四倍且大且数为溢阳；寸口四倍为内关，内关的大与数及后果另见后句。
    high=source("LS47.26@19")
    require(high["when"]==["and","人迎较寸口四倍","脉大","脉数"] and high["object"][1]=="溢阳","人迎")
    low=source("LS47.27@29")
    require(low["when"]==["and","寸口较人迎四倍"] and low["object"][1]=="内关" and
            [source(_id("LS47.27",j))["object"][1] for j in (30,31)]==["大","数"],"内关")
    return dict(conjoined=rows,comparisons=compared,
                relative=[dict(site="人迎",than="寸口",factor=4,also=["大","数"],label="溢阳",
                               items=["LS47.26@19"]),
                          dict(site="寸口",than="人迎",factor=4,label="内关",subsequent=["大","数"],
                               items=["LS47.27@29","LS47.27@30","LS47.27@31"])])


def _distinctions(source,overrides):
    # 四十八难按病言缓急，不能因对举便与九难的脉迟数全局相换。
    response=[]
    for place,n in (("LS04.6",range(4,10)),("NJ08.19",range(1,6))):
        for j in n:
            k=_id(place,j)
            f=source(k)
            word=f["subject"][1][0] if place=="LS04.6" else f["when"][1][-1]
            response.append(dict(id=k,pulse=word,chi_skin=f["object"][1]))
    bearing=[dict(id=k,pulse=source(k)["subject"][1][-1],conclusion=source(k)["object"][1])
             for k in [_id("NJ08.6",n) for n in range(1,5)]]
    require([(x["pulse"],x["conclusion"]) for x in bearing]==[
            ("数","腑病"),("迟","脏病"),("数","热"),("迟","寒")],"九难")
    degree=[]
    for j in range(3,66):
        k=_id("LS04.7",j)
        f=source(k)
        if f["mode"]=="异文":
            continue
        cond=f["when"][1]
        q=cond.strip("微甚")
        require(q in list("急缓大小滑涩") and cond in ("微"+q,q+"甚"),k)
        degree.append(dict(id=k,pulse=f["subject"][1],quality=q,
                           degree="微" if cond.startswith("微") else "甚",result=f["object"][1]))
    require(len({(x["pulse"],x["quality"],x["degree"]) for x in degree})==60,"五脏六变微甚")
    choices=[]
    for j in range(8,12):
        k=_id("NJ08.20",j)
        f=source(k)
        require(f["mode"]=="设例" and f["when"][:2]==["and","色青"] and
                f["when"][2].startswith("脉"),k)
        choices.append(dict(id=k,requires="色青",all_of=list(f["when"][2][1:]),group=f["object"][1]))
    order=[]
    for k in ("NJ57.7@8","NJ57.7@9"):
        f=source(k)
        raw=overrides[k]["original"]
        require(raw["subject"][1]=="温病" and f["subject"][1]=="热病" and
                raw["object"]==f["object"] and raw["relation"]==f["relation"],k)
        order.append(dict(id=k,method=f["relation"],all_of=list(f["object"][1]),
                          original_owner=raw["subject"][1],adopted_owner=f["subject"][1]))
    expected=source("NJ16.13@1")
    contrary=source("NJ16.13@2")
    require(expected["strength"]=="expected" and expected["object"][1]=="紧实数" and
            expected["when"]==["and","开目而渴","心下牢"] and
            contrary["when"]==[*expected["when"],"反沉涩微"],"十七难")
    ten=[]
    for j in range(2,12):
        k=_id("NJ08.9",j)
        f=source(k)
        word=f["when"][1]
        require(f["mode"]=="设例" and word.startswith("心脉") and len(word)==4,k)
        ten.append(dict(id=k,pulse="心脉",quality=word[2:].strip("微甚"),
                        degree="微" if word[2]=="微" else "甚",
                        origin=f["subject"][1],relation=f["relation"],target=f["object"][1]))
    require(source("NJ08.8@1")["mode"]=="设问" and source("NJ08.9@12")["object"][1]=="一脉十变","一脉十变")
    return dict(skin=response,by_organ=degree,speed=bearing,examples=choices,ten_examples=ten,
                choice_scope="相胜两例取其一，相生两例取其一。每例中的脉形按同一报告解释。",
                disease_reading=order,opposite=dict(items=["NJ16.13@1","NJ16.13@2"],
                    when=expected["when"][1:],expected=list(expected["object"][1]),
                    contrary=list(contrary["when"][-1][1:]),result=contrary["object"][1]))


def _additional(source):
    # “紧”可以是脉状，另有结络、脉管形态、邪气来势等对象，均不借词并入。
    pairings=[]
    for k in ("NJ04.5@1","NJ04.5@2","NJ04.7@1","NJ04.7@2"):
        f=source(k)
        terms=f["when"][1:]
        methods=[]
        if k=="NJ04.7@2":
            require(terms==["按之濡","举指来实"],k)
            methods=[dict(method="按",found="濡"),dict(method="举指",found="实")]
            terms=[]
        pairings.append(dict(id=k,reported_depth=f["subject"][1][0],cofeatures=list("".join(terms)),
                             paired_methods=methods,target=f["object"][1]))
    context=[]
    for k,role,terms in (
        ("NJ01.10@3","关前常候","浮"),("NJ01.10@11","关后常候","沉"),
        ("NJ04.17@3","阳明之至引文","浮大短"),("NJ04.17@5","太阴之至引文","紧大长"),
        ("NJ04.17@6","少阴之至引文","紧细微"),("NJ04.17@7","厥阴之至引文","沉短敦"),
        ("NJ48.14@15","心病饮食劳倦假令","浮大缓"),
        ("NJ57.7@1","中风阳脉","浮滑"),("NJ57.7@2","中风阴脉","濡弱"),
        ("NJ57.7@3","湿温阳脉","濡弱"),("NJ57.7@4","湿温阴脉","小急"),
        ("NJ57.7@6","伤寒分称阴阳脉","盛紧涩"),("NJ57.7@7","热病阴阳脉","浮")):
        f=source(k)
        require(f["object"][1].removeprefix("脉").removeprefix("俱")==terms,k)
        context.append(dict(id=k,role=role,subject=f["subject"][1],mode=f["mode"],
                            all_of=list(terms)))
    require(source("NJ57.7@5")["mode"]=="异文","湿温异文")
    require(source("NJ16.16@2")["when"]==["and","大腹而泄","反紧大滑"],"反脉")
    require(source("LS13.22@2")["when"]==["or",["and","浮","坚"],["and","明","大"]],"骨度")
    # 脉的虚实，病的虚实，诊的虚实分别记；缓、急本处归病。
    scopes=[]
    for j in (4,5,10,11,12,13):
        k=_id("NJ48.3",j)
        f=source(k)
        scopes.append(dict(id=k,scope="脉" if j<=5 else "病" if j<=11 else "诊",
                           premise=f["subject"][1],conclusion=f["object"][1]))
    require(source("LS66.4@4")["object"][1]=="孙络浮缓不能拘止","孙络之积")
    require(source("LS47.16@6")["when"]==["and","皮缓"],"脉缓")
    require(source("LS47.26@9")["when"]==["and","人迎紧"] and
            source("LS47.27@14")["when"]==["and","寸口紧"],"两脉位紧候")
    for j in (7,15):
        require(source(_id("LS08.9",j))["when"]==["and","大","数"],"四盛条件")
    return dict(organ_attribution=pairings,contexts=context,domains=scopes,
                contrary=dict(id="NJ16.16@2",condition="大腹而泄",all_of=list("紧大滑")),
                bone_measure=dict(id="LS13.22@2",any_of=[["浮","坚"],["明","大"]],scope="经脉所见"),
                exclude_from_pulse=["LS66.4@4","LS47.16@6"],
                named_tight=["LS47.26@9","LS47.27@14"],fourfold=["LS08.9@7","LS08.9@15"])


def _matches(observations,needs):
    """同一个观察点才允许合取。只有明确给出的记录能提供依据。"""
    by_sample={}
    for entry in observations:
        key=tuple(entry[k] for k in ("person","course","episode","visit","site","method","occasion"))
        by_sample.setdefault(key,set()).update(entry["qualities"])
    return any(set(needs)<=qs for qs in by_sample.values())


def _trials():
    a=dict(person=1,course=1,episode=1,visit=1,site="人迎",method="切",occasion=1,qualities=["浮"])
    b=dict(a,qualities=["数","紧"])
    cases=[]
    for change,value in (("unchanged",None),("person",2),("course",2),("episode",2),("visit",2),
                         ("site","脉口"),("method","沉取"),("occasion",2)):
        observations=[dict(a),dict(b,**({change:value} if value is not None else {}))]
        cases.append(dict(change=change,observations=observations,matched=_matches(observations,"浮数紧")))
    # 同一报告内，叠加注家明确的两对限制。只补所询的数，绝非任意脉的组合空间。
    models=[]
    for rapid in (False,True):
        present=list("大紧浮")+["数"]*int(rapid)
        blocked=any(set(both)<=set(present) for both in ("滑涩","短长"))
        models.append(dict(present=present,denied=[] if rapid else ["数"],fits=not blocked,
                           triple=set("浮数紧")<=set(present)))
    return dict(join=cases,extension=models,
                basis=["LS47.31@6","LS47.31@7"],scope="只固定人迎大紧浮一支及两对注家限制，数为模型补值。",
                conclusion="两侧均相容，浮紧不能推出数。不同次、不同取法或不同部位的证据不能拼接。")


def _scan(lines):
    # 逐行统计只定位原字，连“次数”的数也不先排除。不得由未同现推出互斥。
    return dict(lines=len(lines),together=[k for k,l in lines.items() if set("浮數緊")<=set(l["text"])],
                tight_rapid=[k for k,l in lines.items() if set("緊數")<=set(l["text"])],
                reading="禁服两段的大且数与紧则痛痹分支不同，大数为引语题名；十七难紧实而数是应见。")


def _editions(lines,source):
    text=lines["LS47.31"]["text"]
    require("其脈口浮滑者，病日進。" in text and source("LS47.31@8")["object"][1]=="日进"
            and "人迎盛堅者" in text,"五色底本")
    tests=["取五色日进","取太素日损","浮滑与滑而浮同指本次脉口观察","同病程同阶段同一目标","日进日损相斥"]
    trials=[]
    for on in product((False,True),repeat=5):
        a,b,c,d,e=on
        selected=[tests[i] for i,v in enumerate(on) if v]
        stage=0 if d else 1
        rising=[0] if a else []
        falling=[stage] if b and c else []
        conflict=e and bool(set(rising).intersection(falling))
        model=None if conflict else dict(corresponding=c,other_stage=stage,rising=rising,falling=falling)
        trials.append(dict(active=selected,conflict=conflict,witness=model))
    return dict(item="LS47.31@8",site="脉口",qualities=["浮","滑"],local="日进",parallel="日损",
                minimal=tests,trials=trials,
                decision="本地与马注取日进，太素经、注均取日损。传本并列，不能在原书中同时加入两条。",
                spelling=dict(local="坚",parallel="紧",items=["LS47.31@18","LS47.31@19"],
                              scope="太素与甲乙异文只支持本段对读，不授权坚紧全局互换。"))


def generate(research,read,overrides):
    source,refs,lines=_frame(research,read)
    result=dict(assumptions=list(_ASSUMPTIONS),mixtures=_mixtures(source),exam=_exam(source),
                sites=_sites(source),distinctions=_distinctions(source,overrides),
                contrasts=_additional(source),trials=_trials(),scan=_scan(lines),
                sources=refs,editions=_editions(lines,source),proofs=list(_PROOFS))
    result["witnesses"]=[dict(book=title,section=section,quote=quote,
                         url=f"https://jicheng.tw/tcm/book/{name}/index.html")
                         for name,title,section,quote in _WITNESSES]
    return result


def verify(research,read,overrides,data):
    require(data==generate(research,read,overrides),"两书脉诊分项读回")
    edition=data["editions"]
    tests=edition["minimal"]
    require(len(edition["trials"])==32 and len({tuple(x["active"]) for x in edition["trials"]})==32,
            "浮滑异文覆盖")
    for row in edition["trials"]:
        active=row["active"]
        a,b,c,d,e=(k in active for k in tests)
        if row["conflict"]:
            require(row["witness"] is None and active==tests,"异文反证")
            continue
        m=row["witness"]
        require((not a or 0 in m["rising"]) and
                (not b or not m["corresponding"] or m["other_stage"] in m["falling"]) and
                (not c or m["corresponding"]) and (not d or m["other_stage"]==0) and
                (not e or set(m["rising"]).isdisjoint(m["falling"])),"日进日损模型")
    require(sum(row["conflict"] for row in edition["trials"])==1,"异文最小冲突")
    ten=data["distinctions"]["ten_examples"]
    require({(row["quality"],row["degree"]) for row in ten}==set(product("急大缓涩沉","微甚")),
            "十难假令五组两程度")
    examples=data["mixtures"]["examples"]
    require([(x["yin"],x["yang"]) for x in examples]==[(1,1),(1,2),(1,3),(1,1),(2,1),(3,1)],
            "阴阳计数")
    require(len({tuple(x["principal"]) for x in examples})==6 and
            [(x["label"],x["occasional"]) for x in examples if x["occasional"]]==
            [("一阴三阳","沉"),("一阳三阴","浮")],"六组脉形")
    require(len({(p["site"],p["method"]) for p in data["exam"]["places"]})==9,"三部九候")
    require(len({c for a in data["exam"]["sections"] for c in a["channels"]})==12,"经部")
    require([r["matched"] for r in data["trials"]["join"]]==[True]+[False]*7,"观察点约束")
    require(all(r["fits"] for r in data["trials"]["extension"]) and
            {r["triple"] for r in data["trials"]["extension"]}=={False,True},"浮数紧两模型")
    require(not data["scan"]["together"] and set(data["scan"]["tight_rapid"])==
            {"LS47.26","LS47.27","LS47.28","NJ16.13"},"数紧同现范围")
    for row in data["sites"]["conjoined"]:
        terms=row["all_of"]
        require(len(set(terms))==len(terms),row)
        for j in range(len(terms)):
            require(not set(terms)<=set(terms[:j]+terms[j+1:]),row)
    require([x["all_of"] for x in data["distinctions"]["examples"]]==
            [list(s) for s in ("浮涩短","大缓","浮大散","小滑")],"十三难分例")
    require([x["all_of"] for x in data["distinctions"]["disease_reading"]]==[["滑"],["散","涩"]],"浮沉取法")
