"""主体经核定后再选择实参域。分项号只定位既有证据，不生成谓词或病例编号。"""
from collections import Counter

from global_ledger import require
from global_books import sw_anaphora


def _seq(start,stop):
    return range(start,stop+1)


# 各组只收录核过上下文的分项。同段的问句、医嘱、病者表现可取其他域。
_GROUPS=(
    ("calendar","七难冬至后首甲子至第六甲子所王时令及日数，不是病者的病程。",
     {"NJ04.20":_seq(1,7)}),
    ("calendar","四季的名称和物候以年内时段为参量。调神及逆时伤脏另属人。",
     {f"SW02.{i}":(1,2,3) for i in range(2,6)}),
    ("calendar","天时失常所见的日月、云雾、草木、风雨。空窍所指另存，不借此指定病例。",
     {"SW02.6":(4,8,9,10,11,12,13,14)}),
    ("calendar","四时相胜含长夏。所列是时令间的有向关系。",
     {"SW03.18":_seq(3,7),"SW08.27":_seq(1,5)}),
    ("calendar","平旦至日中等四段是天的昼夜区分，下一项才以人相应。",
     {"SW03.23":_seq(3,10)}),
    ("calendar","应天应地的迁移、天象与气会的周期以天时为参量。至数的可见、可追不表示处置许可。",
     {"SW66.13":_seq(20,26),"SW66.17":(2,3),"SW66.37":(5,6,7,8,12),"SW68.45":_seq(1,11)}),
    ("calendar","五运之变、六气之复及天地之气的盛衰相随。所述发作指郁极乃发的运气。",
     {"SW69.3":_seq(1,9),"SW70A.2":(2,3,4),"SW70A.42":(5,),"SW71C.2":(1,2),
      "SW71C.57":(1,2),"SW74C.4":(1,2)}),
    ("calendar","五运与天气、地气的关系及推运气的据年方法，保留原有或然与语气。",
     {"SW71A.3":_seq(4,8),"SW71A.6":_seq(1,6),"SW71B.2":_seq(1,6)}),
    ("calendar","四时行向、地势与六气施化的位置。察、征所指是时位。",
     {"SW71C.31":_seq(1,16),"SW71C.49":_seq(1,7)}),
    ("calendar","日行宿度和漏刻共用历时范围。并列脉动、气行周身保留人的范围。",
     {"LS15.2":(2,3,5),"LS15.3":(1,8,9,12,13,14,16,17,18,20,21,22,24,25),"NJ01.4":(9,)}),
    ("calendar","春夏秋冬的物候用来比拟脉形。同段所论脉象另留诊察范围。",
     {"NJ14.15":(2,),"NJ14.16":(2,3),"NJ14.17":(2,3,4),"NJ14.18":(2,3)}),
    ("calendar","太一所居的时日、风雨所至及岁候。群体占验不作一人实见。",
     {"LS77.9":_seq(1,13),"LS77.10":_seq(1,14),
      "LS78.12":(4,5,6,28,*_seq(29,45),*_seq(47,53))}),
    ("calendar","日月、地纪和五谷的变异用作比拟，譬喻所指的血气另表。",
     {"LS81.2":_seq(34,37)}),
    ("calendar","按斗历候时、雨水得名及暴寒的节气范围。病热轻重另述。",
     {"SH03.4":_seq(1,8),"SH03.7":(1,),"SH03.9":_seq(1,6),"JG01B.8":_seq(5,11)}),
    ("calendar","在天的雨露霜雪、节气和各时风向、兼气。未断言见风者已病。",
     {"WB02F.3":(3,4),"WB04A.9":(*_seq(5,10),*_seq(21,42),*_seq(44,55),*_seq(59,63))}),
    ("text","请著玉版、藏金匮和题署是对篇章的要求。",
     {"SW66.22":(2,3,4)}),
    ("text","传授请求与转引留在各自说话者名下。下文取治不可倒填为所引之事。",
     {"LS37.5":(9,),"LS47.22":(25,28),"LS47.28":(1,),"LS55.3":(2,3)}),
    ("text","所指为师法、参考、翻印校对及全书读法，保留要求和许可的区别。",
     {"WB00A.6":(4,5,6),"WB00A.11":(3,4),"WB00A.14":(1,)}),
    ("entity","二十七气各在五腧所说范围，五色逐一对应。成员域见原式，不据此要求同时出现。",
     {"LS01.8":(14,),"NJ08.18":(2,3,4)}),
    ("entity","万物的取象、称名、生成或所受影响以相应对象为主，不改作患者的症状。",
     {"NJ36.23":(3,4),"WB01A.9":(3,4),"WB06A.9":(23,),"WB06D.8":(14,15,16,42)}),
    ("entity","教者、学者与医者所应具备的规范指相应主体，不指定患者的一次处置。",
     {"WB00A.18":(1,),"WB06A.3":_seq(50,62)}),
    ("material","生地指鲜地黄未晒干者。煮用、取汁是可选制法，不能移给干地黄或熟地。",
     {"WB03A.21":(5,6)}),
    ("material","牛羊猪肉的蒸炙禁法以所制之物为对象。下一项才是食用后的结果。",
     {"JG24.52":(1,)}),
    ("entity","两种合和式分别计角色数。第二式的佐使合计仍按原合项保存。",
     {"BC000.7":_seq(6,12)}),
    ("entity","配伍宜禁约束同一组配合。相畏、相杀须保留有毒宜制及不尔的条件。",
     {"BC000.8":_seq(24,33)}),
    ("entity","制法随药性。不可入汤酒的存在项所量化的是药物，未指定药名及患者。",
     {"BC000.10":(7,8,9)}),
    ("entity","大病之主列病候名目，非同一病人兼具诸候。男女条件随原项保留。",
     {"BC000.15":_seq(2,44)}),
)


def _keys(sources):
    return [f"{loc}@{j}" for loc,numbers in sources.items() for j in numbers]


def _by_frame(frame):
    result={}
    for k,kind in sw_anaphora.FRAMES.items():
        if kind==frame:
            loc,no=k.split("@")
            result.setdefault(loc,[]).append(int(no))
    return result


_GROUPS+=(
    ("calendar","五运主候、官窍和岁谷属于岁运对应，不能把主字一律作药物主治。",_by_frame("calendar")),
    ("entity","关于志所主的陈述，未指某一次诊察。",_by_frame("entity")),
    ("text","篇名与传授回指《气交变大论》《六元正纪大论》各自篇文。",_by_frame("text")))
OVERRIDES={k:frame for frame,_,sources in _GROUPS for k in _keys(sources)}


def time_scope(k,t):
    """改正时点的归属。保留明示的同年、年内及其他范围。"""
    if not t or t.get("scope") not in ("course","episode"):return t
    if OVERRIDES.get(k)=="calendar":return dict(t,scope="calendar")
    if OVERRIDES.get(k)=="text":return dict(t,scope="text")
    if OVERRIDES.get(k)=="entity" and t.get("event")=="合和":
        return dict(t,scope="combination")
    return t


def _pairing(read):
    """在同一配合决定内匹配实参。一个条件换到另一配合时，本次不再命中。"""
    from global_instantiation import environment
    from global_math import freeze
    from global_program import circumstances,content
    trials=[]
    for j in range(24,34):
        k=f"BC000.8@{j}"
        f=read(k)
        a=f["args"]
        require(a["decision_scope"]=="combination" and a["event_asserted"] is False
                and a["pairing"]==f["object"][1] and f["time"]==dict(op="at",event="合和",scope="combination")
                and content(k,f)==(f["strength"],"pair",a["pairing"]),("合和语境",k))
        x,y=[environment(f,dict(entity=["combination",i]))[0] for i in (0,1)]
        require(x!=y and set(dict(x))=={"entity"},("配合混入病例",k))
        branches=[set(map(freeze,b)) for b in circumstances(k,f)]
        def fires(observed):
            return any(all((x,b) in observed for b in branch) for branch in branches)
        moved=0
        for body in branches:
            given={(x,b) for b in body}
            require(body and fires(given),("配合前件",k))
            for atom in body:
                require(not fires(given-{(x,atom)}|{(y,atom)}),("拼入另一配合",k,atom))
                moved+=1
        trials.append(dict(source=k,mode=f["mode"],relation=a["pairing"],moved=moved))
    return trials


def _calendar(read):
    """原句给出开区间。只把同年的三个节气次序作为测试输入。"""
    from global_instantiation import environment
    k="SH03.7@1"
    f=read(k)
    t=f["time"]
    require(f["subject"][1]=="暴寒" and f["quantifier"]=="forall" and f["time_role"]=="guard" and
            t==dict(op="calendar",cycle="year",unit="solar_term",after="春分",before="秋分",
                    scope="same_year"),("暴寒时令",k))
    terms=["春分","夏至","秋分"]
    def eligible(year,phase):
        key=environment(f,dict(year=year,phase=phase))[0]
        values=dict(key)
        if values["year"]!=0:return False
        return terms.index(t["after"])<terms.index(values["phase"])<terms.index(t["before"])
    return dict(source=k,terms=terms,window_year=0,
                years=[[eligible(year,phase) for phase in terms] for year in (0,1)])


def _materials(read):
    from global_program import selector
    cases={}
    for k,material,mode in (("WB03A.21@5","生地","可"),("WB03A.21@6","生地","可"),
                            ("JG24.52@1","牛羊猪肉","禁")):
        f=read(k)
        require(selector(k,f)==("material",material) and f["mode"]==mode and
                f["relation"]=="制法",("制法作用对象",k))
        cases[k]=dict(material=material,procedure=f["object"][1],mode=mode)
    require(read("WB03A.21@4")["object"][1]=="鲜地黄未晒干" and
            read("JG24.52@2")["when"]==["and","食所述蒸炙肉"],"制法与食后分界")
    return cases


# 同题或邻近的病例、处置、设例和问句。更改上文失配不授权整篇迁移。
_RETAIN={"LS15.3@3":"course","SH03.7@2":"course","NJ08.18@5":"episode",
         "JG24.52@2":"episode","WB06D.8@43":"decision","SH05B.13@2":"decision",
         "SW71A.3@16":"text"}


def generate(research,read,overrides):
    from global_instantiation import signature,environment
    from global_quantifiers import _point
    from global_math import VARIABLES
    sources={it["id"]:it for loc in research["locations"] for it in loc["items"]
             if it["id"] in OVERRIDES and loc["text"][it["start"]:it["end"]]==it["quote"]}
    require(set(sources)==set(OVERRIDES),"实参域引文缺失")
    groups=[]
    slots={}
    variants=Counter()
    times=Counter()
    for frame,basis,scope in _GROUPS:
        keys=_keys(scope)
        for k in keys:
            item=sources[k]
            for branch,f in [("base",read(k)),*overrides.get(k,{}).items()]:
                spec=signature(f)
                require(f["frame"]==frame and f["mode"]==item["mode"] and
                        spec["slots"]==VARIABLES[frame] and "person" not in spec["slots"],
                        ("实参对象变化",k,branch))
                point=_point(f,spec,item)
                key,_=environment(f,point,spec)
                require(list(dict(key))==spec["slots"],("实参槽错位",k,branch))
                slots[frame]=spec["slots"]
                variants[branch]+=1
                if f["time"]:
                    t=f["time"].get("scope")
                    require(t not in ("episode","course","decision"),("时间错接病例",k,branch))
                    if branch=="base":times[t or "unspecified"]+=1
        groups.append(dict(frame=frame,basis=basis,sources=keys))
    controls={k:read(k)["frame"] for k in _RETAIN}
    require(controls==_RETAIN,("错改邻项",controls))
    return dict(groups=groups,slots=slots,counts=dict(Counter(OVERRIDES.values())),
                variants=dict(variants),time_scopes=dict(times),retained=controls,
                pairing=_pairing(read),calendar=_calendar(read),materials=_materials(read))


def verify(research,read,overrides,data):
    require(generate(research,read,overrides)==data,"实参域复核不符")
    rows=[(k,g["frame"]) for g in data["groups"] for k in g["sources"]]
    require(len(rows)==len(OVERRIDES) and dict(rows)==OVERRIDES and
            data["calendar"]["years"]==[[False,True,False],[False,False,False]],"作用域或时令测试")
    require(data["slots"]==dict(calendar=["year","phase"],entity=["entity"],
            material=["material","part","process"],text=["work","speaker","claim"]),"对象槽类型")
    require([p["mode"] for p in data["pairing"]]==["宜","宜","禁","禁","可","可","禁","禁","禁","禁"]
            and all(p["moved"]>0 for p in data["pairing"]),"配合条件与语气")
    for n in range(2,45):
        f=read(f"BC000.15@{n}")
        require(f["subject"][1]=="大病之主" and f["predicate"]=="listed_example" and
                f["args"]["exhaustive"] is False,("病名录非病例",n))
        if 35<=n<=42:
            require(f["when"]==["and","男子" if n<39 else "女子"],("名录性别条件",n))
    return True
