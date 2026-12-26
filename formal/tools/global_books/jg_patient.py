"""《金匮》病者的绑定范围及饮食禁忌。本文只判文字的适用域。
变量同名只容许同指，不自带人、病程、观察或食物的同一性。"""
from collections import Counter,defaultdict
from itertools import product
from global_ledger import require

_B=(False,True)
_FOODS=("胡荽","黄花菜")
_KEYS=("JG25.57@1","JG25.57@2")
_LITERATURE=[
    ("金匱要略廣註","金匮要略广注","果实菜谷禁忌并治第二十五",
     "胡荽辛溫耗氣，黃花菜苦寒傷胃，皆病人所忌者。","李彣分别说明两物，未把禁食限成同食。"),
    ("醫宗金鑑·訂正仲景全書金匱要略註","医宗金鉴·订正仲景全书金匮要略注","果实菜谷禁忌并治第二十五",
     "胡荽耗氣，黃花菜破氣耗血，皆病人忌食。","两物分举，前句久食不作本句共同条件。"),
    ("金匱玉函要略輯義","金匮玉函要略辑义","果实菜谷禁忌并治第二十五",
     "案本綱。黃瓜菜。一名黃花菜。始出於汪穎食物本草。本經所指。未知此物否。","辑义明确存疑，不能直接把金匮黄花菜定为黄瓜菜。"),
    ("金匱要略淺註","金匮要略浅注","果实菜谷禁忌并治第二十五",
     "病人不可食胡荽及黃花茱。","存档作茱，单凭此本不能改写本地菜字。"),
    ("外臺秘要","外台秘要","张文仲饮食禁忌",
     "病人（不可食胡荽芹菜及青花黃花菜）","亦列病人，所列范围不同，不将芹菜补入本地禁令。"),
    ("外臺秘要","外台秘要","天行病未复",
     "《深師》說天行病未復，（強食黃花菜，手足稍重，一方云青花。）","可另试限定未复阶段，不足以把金匮病人专指天行病患者。"),
    ("本草綱目","本草纲目","萱草·集解",
     "今東人採其花跗干而貨之，名為黃花菜。","萱草的花跗干制品有此名。不能由此确定金匮的部位和制法。"),
    ("本草綱目","本草纲目","黄瓜菜·释名",
     "【釋名】黃花菜。","同一书另有黄瓜菜也用这一名称。"),
    ("本草綱目","本草纲目","萱草·苗花",
     "煮食，治小便赤澀，身體煩熱，除酒疸（大明）。","苗花煮食与干花跗不直接同一。"),
    ("本草綱目","本草纲目","胡荽·根叶",
     "治腸風，用熱餅裹食，甚良（孟詵）。","孟诜论治肠风用胡荽，需另辨所取部位、治用与普通饮食及语气。"),
    ("本草綱目","本草纲目","胡荽·集解",
     "冬春採之，香美可食，亦可作菹。","一般食用记载未明说适用于当病者。"),
    ("金匱要略廣註","金匮要略广注","禽兽鱼虫禁忌并治第二十四",
     "蟹目相向，足斑，目赤者，不可食之。","另以形异解释禁食。"),
    ("金匱玉函要略輯義","金匮玉函要略辑义","禽兽鱼虫禁忌并治第二十四",
     "霜降節後。食稻將蟄。則熟而味美。乃可食也。","程注从时令释熟，未明说形异之蟹同受许可。"),
    ("金匱玉函要略輯義","金匮玉函要略辑义","禽兽鱼虫禁忌并治第二十四",
     "案熟字。外臺巢源為熟煮之義。","保留另一种熟的解释。"),
]


def entries():
    return [dict(scope="jg_patient",archive=a,title=t,section=s,quote=q,reading=b,
                 url="https://jicheng.tw/tcm/book/"+a.replace("·","/")+"/index.html")
            for a,t,s,q,b in _LITERATURE]


# 以病位、诊断语境或事件限制同一性。这些标题只标明解释边界，不追加成原文症状。
_FAMILIES=[
    ("面色、语声与呼吸等各依本次诊察。不同对象和观察不可互代。","01B.3 01B.4 01B.5 01B.6 01B.9"),
    ("色脉违时的将病与平素饮食反常的预期，不能由预期反填已病。","01B.7 01B.17"),
    ("痉和风湿各依明示病候判断，主语泛称不能替代体征。","02A.8 02B.11"),
    ("《脉经》引文中的或见两支，不直接采为本病人所见。","03.44"),
    ("目候诊脓限定同次病程的三四日、七八日及能食，不与另一处病灶等同。","03.45"),
    ("瘅疟按本条阴阳及所见，未以发热一项充作病名。","04.7"),
    ("中风痹病及历节各承原段病机或关节证候。本条病者只有在同次正气引邪的实例中才能接喎僻不遂。","05.2 05.3 05.4 05.8 05.18 05.22"),
    ("前述断泄为背景，发热另设，不能当病者均已发热。","05.26"),
    ("脱气之名须沉小迟这组脉候。","06.21"),
    ("肺痿、肺痈辨证各需本处脉症，咽燥不自动作渴。","07.3 07.4 07.5 07.36"),
    ("上气、咳嗽等特定方证，不等于所有病者共有。","07.28 07.59 07.62"),
    ("发汗以后另核烧针受寒或脐下悸。欲作奔豚与已发分开。","08.7 08.11"),
    ("胸痹与心痛循本例脉证及部位，不由心痛补齐胸痹。","09.2 09.30 09.34"),
    ("腹满、心下按痛与寒痛的判断各取本条按诊、部位和时间。","10.2 10.5 10.6 10.18 10.22 10.28 10.56"),
    ("宿食辨证本段各有脉位和按法，不能将所有数滑脉患者一概诊为宿食。","10.65 10.66 10.72 10.73"),
    ("劳倦及本条所列心伤诸候均须在同一人同一诊次。","11.14"),
    ("青龙汤下已的本例承首段完整脉症，气上冲后另见下流等。","12B.53"),
    ("按去桂加姜辛、复内半夏、加杏仁及加大黄分次，服药后的预期不作已经出现的事实。","12B.61 12B.65 12B.69"),
    ("积聚诊脉只限本段脉来细而附骨的条件。","11.30"),
    ("饮病的所见、病机和选方依同次病程。多饮不是已发暴喘满的证据。","12A.11 12A.13 12A.23 12A.27 12A.28 12B.1 12B.33 12B.37 12B.52"),
    ("先渴后呕与先呕后渴只比较同次发作中的指定事件对。","12B.73 17A.3"),
    ("经水断与病水两事件按同一人和先后次序区分血分水分。","14B.3"),
    ("食后汗出还须常暮盗汗，不能用任一汗出补全。","14B.30"),
    ("瘀血段的例证及脉症合取。腹不满与其人自言满分别记录。","16.11 16.12"),
    ("呕哕的本次方证，方名不代病者身份。","17A.57 17A.61"),
    ("同次下利腹胀满、身体疼痛。后步以已经温里为限。","17B.13"),
    ("手指臂肿动且身瞤瞤的特定例。","19.3"),
    ("病中饮食禁令，未另给病种、月份或久食条件。","25.57"),
]
_CONTEXT={"JG"+k:reason for reason,keys in _FAMILIES for k in keys.split()}
_CONTEXT["JG17B.6"]="第17.29条以有热解释本次设不差分支的预断，不由患者身份补入已见脓血或发热。"
_OTHER={
    "JG01A.2":"治未病者指治未病的解释语境，未明示一位病人。",
    "JG02B.6":"脉经病人喘是校语，不能当作本卷所有病人的表现。",
    "JG03.2":"百合病者由病名限定。",
    "JG10.3":"病者腹满，须保留按诊痛与不痛两支。",
    "JG14A.16":"水病人限水病，另分目候与腹大尿证。",
    "JG14B.4":"问句明限病者苦水及所举身体表现。",
    "JG14B.45":"外台引文的风水病例，不用作患者变量的普遍事实。",
    "JG16.6":"面无色、无寒热及各脉候分支另查。",
    "JG17A.5":"脉数反吐者还涉及发汗史。",
    "JG17A.9":"病人欲吐者只限当前欲吐。",
    "JG17B.11":"承下利清谷及同一组脉候，必微热为本段所断。",
    "JG19.18":"蛔厥者时烦有发作经过。",
    "JG23.35":"引文中还魂汤的特定用法。",
    "JG23.40":"病人栉中的病人限定物主，栉浮沉不是病人的脉。",
    "JG24.72":"皆病人指食后使人患病。人是受事，不能当作食前已病的主语。",
}


def _subjects(research,read):
    groups=[]
    for l in research["locations"]:
        if l["book"]!="金匮要略":continue
        slots=defaultdict(list)
        for i in l["items"]:
            k=i["id"]
            f=read(k)
            if f["subject"][1]!="$patient":
                continue
            observations=f["args"].get("observations",[])
            if i["layer"] in ("引文","校语") or i["mode"] in ("设问","异文","推测","设例"):
                category="nonasserted"
            elif k in _KEYS:
                category="patient_diet"
            elif i["layer"]=="方文":
                category="cited_recipe"
            elif observations:
                category="specified_case"
            elif f["time"]:
                category="time_limited"
            elif f["when"]!=["and"] or f["unless"]!=["or"]:
                category="guarded"
            else:
                category="inspect"
            slots[category].append(k)
        if slots:
            reason=_CONTEXT[l["key"]]
            groups.append(dict(key=l["key"],clause=l["clause"],items=dict(slots),scope=reason))
    return groups


def _literal(research,pts):
    # 独立从字面复核，避免由建模时补出的“病者”倒认底本原词。
    bound={row["key"] for row in pts}
    terms=[]
    for loc in research["locations"]:
        if loc["book"]!="金匮要略":continue
        for word in ("病人","病者"):
            if word not in loc["text"]:continue
            positions=[i["id"] for i in loc["items"] if word in i["quote"]]
            terms.append(dict(location=loc["key"],word=word,positions=positions,
                              mapped=loc["key"] in bound,
                              scope=(_CONTEXT if loc["key"] in bound else _OTHER)[loc["key"]]))
    return terms


def dietary(ill,food,*,same_person=True,same_time=True,context="diet",month=None,
            long_use=False,other=(),strong=False):
    """ill 为本人的当时患病证据，None 表示未知。未明指的药用不自动归入食禁。"""
    ban=[]
    if same_person and same_time and ill is True and food in _FOODS and (context=="diet" or strong):
        ban.append(_KEYS[_FOODS.index(food)])
    if food=="胡荽" and context=="diet" and month in (4,8):
        ban.append("JG25.31@1" if month==4 else "JG25.31@2")
    if food=="生胡荽" and "青鱼鲊" in other and context=="diet":
        ban.append("JG24.107@1")
    claims=[]
    if food=="胡荽" and long_use:
        claims.append("JG25.56@1")
    if food=="生胡荽" and "猪肉" in other:
        claims.append("JG24.67@1")
    return dict(prohibited=ban,consequences=claims)


def _trial():
    cases=[]
    for label,ill,food,extras in [
        ("本次病者",True,"胡荽",{}),("病中另一物",True,"黄花菜",{}),
        ("已病但异人",True,"胡荽",dict(same_person=False)),
        ("病中与病后分时",True,"胡荽",dict(same_time=False)),
        ("仅有患者变量",None,"胡荽",{}),("患者身份明否",False,"黄花菜",{}),
        ("无当病证据但四月",None,"胡荽",dict(month=4)),
        ("六月只给久食",None,"胡荽",dict(month=6,long_use=True)),
        ("八月兼病中",True,"胡荽",dict(month=8)),
        ("本草的萱草",True,"萱草",{}),("另名黄瓜菜",True,"黄瓜菜",{}),
        ("药用范围未对齐",True,"胡荽",dict(context="treatment")),
        ("试把治疗性食用也纳入",True,"胡荽",dict(context="treatment",strong=True)),
        ("青鱼鲊合食",None,"生胡荽",dict(other=["青鱼鲊"])),
        ("猪肉合食",None,"生胡荽",dict(other=["猪肉"])),
    ]:
        cases.append(dict(label=label,currentlyIll=ill,food=food,extra=extras,
                          **dietary(ill,food,**extras)))
    return cases


def _alignment(label,assumptions):
    """两个地方许可值。禁止分支取假，正向语句是否构成同次许可另定。"""
    rows=[]
    for switches in product(_B,repeat=len(assumptions)):
        links=switches[:-2]
        ban,positive=switches[-2:]
        models=[[a,b] for a,b in product(_B,repeat=2) if (not ban or not a)
                and (not positive or b) and (not all(links) or a==b)]
        require(bool(models)!=all(switches),label)
        rows.append(dict(active=[x for x,on in zip(assumptions,switches) if on],models=models))
    return dict(scope=label,assumptions=assumptions,modelOrder=["禁例所指可食","另一处所指可食"],
                rows=rows,minimal=assumptions,
                withdrawals={x:next(r["models"][0] for r in rows if set(r["active"])==set(assumptions)-{x})
                             for x in assumptions})


def _crab():
    # 明令的形态在本地取合取，缺项不能反推正常。另比较许可按必要条件、一般充分条件和特别禁例优先三种强度。
    tests=[]
    for frost,cooked,eyes,mark in product(_B,repeat=4):
        abnormal=eyes and mark
        eligible=dict(season=frost,cooking=cooked,legacy=not frost and cooked)
        tests.append(dict(postFrost=frost,cooked=cooked,facingEyes=eyes,markedRed=mark,
                          forbidden=abnormal,eligible=eligible,
                          clashes=[k for k,v in eligible.items() if v and abnormal]))
    return dict(sources=["JG24.126@1","JG24.132@1","JG24.132@2"],reading="JG.3177.reading",
                oldStudy="JG24.crab",cases=tests,
                meaning="时令读法取经霜为候选，烹煮读法取已烹熟；旧题近接未遇霜，另以烹熟解释熟字试算。多毒不能改作禁令。",
                scope="同一食者、同一只蟹、同一次进食。若熟只是必要条件，不产生充分许可。若特别形态禁例优先，仍须核其是否排除；不得从形态未记推出正常。只有充分许可覆盖异形才发生规范相斥。")


def _hits(research,read):
    # 各分书分别扫描完整原行及当前分项，不从物名片段推断同物。
    terms=("胡荽","芫荽","蒝荽","香荽","胡菜","黃花菜","黃花茱","黃瓜菜","萱草","金針菜")
    result=[]
    for l in research["locations"]:
        matched=[t for t in terms if t in l["text"]]
        if not matched:continue
        rows=[]
        for it in l["items"]:
            if any(t in it["quote"] for t in matched):
                f=read(it["id"])
                rows.append(dict(item=it["id"],mode=f["mode"],relation=f["relation"],
                                 subject=f["subject"][1],value=f["object"][1]))
        result.append(dict(location=l["key"],words=matched,mentions=rows))
    return result


def generate(research,read,overrides):
    pts=_subjects(research,read)
    totals=Counter()
    for g in pts:
        for t,keys in g["items"].items():
            totals[t]+=len(keys)
    return dict(items=list(_KEYS),scope="以本条病人作当时在病者。胡荽与黄花菜分别受禁，限作为食物，不补固定病种。变量同名不建立同人、同次发作或仍在病中的事实。",
                patients=pts,counts=dict(totals),literal=_literal(research,pts),
                citations=entries(),mentions=_hits(research,read),
                contrasts=_trial(),crab=_crab(),dimensions=["人","病程阶段","食物所指与部位","制用方式","语气"],
                alternatives=[
                    dict(scope="本地分列",appliesTo=list(_FOODS),requires=["当病","食用"],support=[0,1,4]),
                    dict(scope="窄试",appliesTo=["黄花菜"],requires=["天行病未复","强食"],support=[5],
                         limit="只在深师所举个案范围比较，原文述后果，不代替本地一般禁食。"),
                    dict(scope="同名未定",names=["萱草花跗干制品","黄瓜菜","未定物"],support=[2,3,6,7],
                         limit="本草第180条主药萱草无毒不等于准食其花，不能凭别名推得金匮所指。")],
                strong=[
                    _alignment("外部对读：胡荽根叶治疗肠风与病人食禁",
                               ["同人当病同次","同一食材及部位","食兼治用","病人禁食","甚良提升为许可"]),
                    _alignment("外部对读：萱草苗花煮食与黄花菜食禁",
                               ["同人当病同次","黄花菜即该苗花","烹制治用同属食","病人禁食","主治提升为许可"]),
                    _alignment("书内对读：蟹熟且兼形异的同一食用决定",
                               ["同一食者同刻","同一蟹及制法","形异禁食","熟即充分许可且包括形异"])],
                boundary="金匮两物的禁食未在所查七分书中检得相反明文。外部药用或一般可食皆另试，不并入本地许可。")


def verify(research,read,overrides,data):
    require(generate(research,read,overrides)==data,"病人与食物同指域")
    rows={l["key"]:l for l in research["locations"]}
    require(rows["JG25.57"]["text"]=="病人不可食胡荽及黃花菜。" and
            [read(k)["object"][1] for k in _KEYS]==list(_FOODS),"病人条定位")
    for k in _KEYS:
        f=read(k)
        require(f["mode"]=="禁" and f["relation"]=="食" and f["quantifier"]=="forall" and
                f["unless"]==["or"] and f["time"] is None,k)
    require(not data["counts"].get("inspect") and data["counts"]["patient_diet"]==2,"患者无前件范围")
    require({g["location"] for g in data["mentions"]}=={
            "BC000.23","BC161.39","BC161.40","JG24.67","JG24.107","JG25.31","JG25.56","JG25.57"},
            "异名与原称出现位置")
    require(not any(i["mode"] in ("宜","可") for g in data["mentions"] for i in g["mentions"]),
            "待查同一物反向用法")
    require(read("BC161.40@7")["mode"]=="否定" and read("BC161.40@7")["object"][1]=="有毒" and
            read("BC161.40@8")["predicate"]=="effect","无毒与功效分列")
    require(read("JG25.56@1")["when"]==["and","久食"] and
            [read(f"JG25.31@{j}")["mode"] for j in (1,2)]==["禁","禁"],"久食与月令分列")
    require(read("JG24.126@1")["when"]==["and","目相向","足斑目赤"] and
            read("JG24.132@2")["mode"]=="可","蟹形与时令")
    for group in data["strong"]:
        require(sum(not x["models"] for x in group["rows"])==1,"须合齐才有反证")
        for x,witness in group["withdrawals"].items():
            require(any(witness in row["models"] and set(row["active"])==set(group["minimal"])-{x}
                        for row in group["rows"]),x)
    cases=data["contrasts"]
    require([x["prohibited"] for x in cases[:6]]==[[_KEYS[0]],[_KEYS[1]],[],[],[],[]],"当前病者与同指")
    require(cases[6]["prohibited"]==["JG25.31@1"] and not cases[7]["prohibited"]
            and cases[7]["consequences"]==["JG25.56@1"] and
            not cases[11]["prohibited"] and cases[12]["prohibited"]==[_KEYS[0]],"食用与其他情形")


def _clinical_gain(scope,adjacent,inputs,reading,limit,book,section,quote):
    return dict(scope=scope,related=adjacent,inputs=inputs,reading=reading,limit=limit,
                evidence=dict(archive=book,section=section,quote=quote,
                              url="https://jicheng.tw/tcm/book/"+book.replace("·","/")+"/index.html"))


def gains(research,read,overrides):
    """当次受诊者背景新增可达的六个后件。保留原分项、当前条件及可区分的另一读法。"""
    locs={l["key"]:l for l in research["locations"]}
    a="JG02B.11@1"
    b="JG12A.13@1"
    c="JG12A.23@3"
    d="JG12A.28@1"
    gains_by_source={
        a:_clinical_gain("同条诊名",["JG02B.11@2"],["JG02B.11@3"],
            "一身尽疼、发热、日晡所剧同见，依本条可诊风湿。方证输入也具这三项，是同一前件的复用。",
            "不能从方名倒推三候，不能仅凭身痛判风湿，也不强定阳明或肺。",
            "金匱玉函要略輯義","痉湿暍篇引金鉴","濕家發熱早暮不分微甚。風濕之熱。日晡所必劇。"),
        b:_clinical_gain("病中多饮的预期",["JG12A.13@2","JG12A.13@3","JG12A.13@4"],
            ["SH06B.54@3","SH06D.52@1"],
            "病人饮水多则必暴喘满，保留必的语气，不认作已经出现。后句食少饮多另起，不能将食少补作首句前件。",
            "仅在同一次饮水多确有证据时比较。以水灌之不是饮水多，心下悸与喘满也不是同一结果。程注水泛胸膈为解释，不擅加为经文前提。",
            "金匱玉函要略輯義","痰饮咳嗽篇引程注","飲水多。則水氣泛溢於胸膈。必暴喘滿也。"),
        c:_clinical_gain("同一次自利的感受",["JG12A.23@1","JG12A.23@2","JG12A.23@4",
            "JG12A.23@5","JG12A.23@6"],["WB02F.18@1","WB02F.19@3",
            *[f"WB02K.43@{j}" for j in (1,2,3,4,6,7,8)],
            *[f"WB02J.1@{j}" for j in range(3,10)],"WB02K.48@6","SH11A.8@2"],
            "其人回指脉伏、欲自利的病者。利反快须此人本次实际自利，虽利接利后心下续坚满。反快不等于留饮已尽。",
            "温病寒湿、湿疟、太阴自利或伤寒少阴自利不能借一个自利补足本例前证。金鉴移句并分利快与不快，另作对照。",
            "金匱要略心典","痰饮咳嗽病脉证并治第十二","其人慾自利。利反快者。所留之飲。從利而減也。雖利、心下續堅滿者。未盡之飲。復注心下也。"),
        d:_clinical_gain("弦数与寒饮的诊测",["JG12A.28@2","JG12A.28@3"],
            ["JG12A.28@2","JG12A.28@3","JG04.2@2","JG04.2@10"],
            "依本地脉弦数，有寒饮分读，保留脉弦数到寒饮的判断，冬夏只限难治。与疟篇同次弦数的多热、风发可以并列，不使寒饮与疟互为定义。",
            "另读脉弦数而已有寒饮者才论冬夏难治，则单给脉不能独定寒饮。金鉴改迟与此读法不同，依校读不改脉字。",
            "金匱玉函要略輯義","痰饮咳嗽篇","案此條難解。金鑑改數作遲。肆矣。"),
    }
    for k,food in zip(_KEYS,_FOODS):
        gains_by_source[k]=_clinical_gain("当次已病者的食禁",["JG25.56@1","JG25.39@1"]+
            (["JG25.31@1","JG25.31@2"] if food=="胡荽" else ["BC161.40@1"]),
            ["SH03.13@3",*[f"NJ57.7@{j}" for j in (1,2,3,4,6,7,8,9)],*[f"NJ14.9@{j}" for j in range(3,7)]],
            "同一人同一时点明有病，食"+food+"受禁。病是身份门槛，不从单有患者变量或某一脉名补入。两感于寒而病须保留而病，难经须已定病或已得病。",
            ("久食后果与四月八月分别另查，不作为此句共同条件。" if food=="胡荽" else
             "名物尚未确定，不从萱草无毒推得可食。")+"过往发病、病后与当前发病不可互换。",
            "金匱要略廣註","果实菜谷禁忌并治第二十五","胡荽辛溫耗氣，黃花菜苦寒傷胃，皆病人所忌者。")
    expected={a:["一身尽疼","发热","日晡所剧"],b:["饮水多"],c:["脉伏","欲自利","自利"],d:["脉弦数"]}
    for k,row in gains_by_source.items():
        f=read(k)
        loc=locs[k.split("@")[0]]
        i=loc["items"][int(k.split("@")[1])-1]
        require(i["id"]==k and loc["text"][i["start"]:i["end"]]==i["quote"],k)
        row.update(quote=i["quote"],baseRequirements=i["conditions"],current=f["when"],
                   strength=f["strength"],result=f["object"][1],readings=loc["readings"])
        if k in expected:
            require(f["when"]==["and",*expected[k]],k)
        else:
            require(f["mode"]=="禁" and f["object"][1]==_FOODS[_KEYS.index(k)],k)
            row["patientCondition"]="当次有病"
        require(all(read(x) for x in row["inputs"]+row["related"]),k)
    require(read(b)["strength"]=="necessary" and read(c)["quantifier"]=="instance","必见与本例")
    fourth=read("JG12A.23@4")
    require(fourth["when"]==["and",*expected[c],"利反快"] and fourth["time"]["op"]=="after"
            and fourth["time"]["event"]=="利","利后续坚满")
    gains_by_source[c]["followup"]=dict(source="JG12A.23@4",requires=fourth["when"],time=fourth["time"])
    gains_by_source[c]["alternative"]=dict(
        archive="醫宗金鑑·訂正仲景全書金匱要略註",
        quote="若雖利，利反不快，心下續有堅滿，乃所留之飲盤結不欲去也，宜攻之以甘遂半夏湯。",
        url="https://jicheng.tw/tcm/book/醫宗金鑑/訂正仲景全書金匱要略註/index.html",
        reading="只在明示利反不快时试用这条异释。缺少快感记录不能充当明示不快。")
    trials=[]
    for pulse,want,actual in product(_B,repeat=3):
        given=[v for v,p in zip(expected[c],(pulse,want,actual)) if p]
        trials.append(dict(given=given,old=set(gains_by_source[c]["baseRequirements"])<=set(given),
                           current=set(read(c)["when"][1:])<=set(given)))
    require(sum(t["old"] for t in trials)==4 and sum(t["current"] for t in trials)==1,c)
    gains_by_source[c]["tests"]=trials
    gains_by_source[d]["seasonal"]=[read(k)["time"]["seasons"] for k in gains_by_source[d]["related"]]
    require(gains_by_source[d]["seasonal"]==[["冬"],["夏"]],d)
    return gains_by_source
