"""《素问》省称和承前条件。只在本句、同一问答或明列的篇章范围取所指。"""
from global_ledger import require
from outline import ROOT

_OPENINGS={f"SW70A.{b}@3":(organ,site) for b,organ,site in [
    (10,"肝","目"),(13,"心","舌"),(16,"脾","口"),(19,"肺","鼻"),(21,"肾","二阴")]}
_CLIMATE={f"SW70A.{b}@16":value for b,value in [
    (24,"雾露凄沧"),(28,"冰雪霜寒"),(32,"飘怒振发"),(36,"明曜炎烁"),(40,"埃郁昏翳")]}
_CROPS={"SW69.16@20":("木","阳明","苍早"),"SW69.20@28":("水","太阴","黅谷")}
FRAMES={**{k:"calendar" for k in (*_OPENINGS,*_CLIMATE,*_CROPS)},"SW79.37@8":"entity",
        **{k:"text" for k in ("SW69.46@3","SW71C.76@7","SW71C.76@8","SW71C.76@9")}}
DOMAINS={k:("文献" if frame=="text" else "器官部位" if k in _OPENINGS or frame=="entity" else "时间")
         for k,frame in FRAMES.items()}
DOMAINS["SW46.49@6"]="实例"

# 问中举例、上文总结或前段所述对象。未判为正文的新假设不能据此充当观察。
_CONTEXT={
 "SW03.22@4":("冬藏精与夏暑汗候","此平人脉法总括本段冬春、夏秋所论。"),
 "SW05.23@5":("圣人无为恬淡守虚无","承本段为无为、乐恬淡、从欲快志。"),
 "SW12.39@4":("精坏神去荣卫不复收","何者承前问其故，保留设问。"),
 "SW12.42@11":("五脏阳竭津液充郭","治之奈何承本段形证，保留设问。"),
 "SW12.61@9":("避五脏与胸腹针刺诸法","此刺之道承前述诸法，不取病名。"),
 "SW25.20@21":("因天时月相调血气","承天温寒、月生满空各支的总称。"),
 "SW25.30@8":("问病索经按之不得","承何谓形之答，区别于后文神。"),
 "SW25.32@10":("目明心开慧然独悟","承何谓神之答，区别于上文形。"),
 "SW25.34@5":("经言气盛衰左右倾移","此承黄帝所引上下左右调治之说。"),
 "SW25.34@6":("经言气盛衰左右倾移","非邪气从外入经仍为本段否定。"),
 "SW25.50@3":("肺虚气逆候","承肺虚、气逆足寒之论，非其时只在本候辨。"),
 "SW25.50@4":("肺虚气逆候","承肺虚、气逆足寒之论。当其时有正直之年、所克时等解释，不定具体季日。"),
 "SW39.24@9":("胸胁支满妨食等问例","承腥臊、清液唾血等，问名及因，未据问句确诊。"),
 "SW46.8@4":("肺气盛脉大不得偃卧","论在奇恒阴阳中指此段所述。"),
 "SW50.10@8":("刺不及或过其分","此之谓反承前各刺所及层次，非一般反治。"),
 "SW56.57@1":("任脉腹部取穴","承前任脉气所发段，别于下行冲脉。"),
 "SW56.58@4":("冲脉腹部取穴","承夹脐至横骨一段，别于前行任脉。"),
 "SW68.45@6":("天气起刻四周复始","日行五周复始于一刻，周期间隔四周。"),
 "SW69.46@3":("气交变大论","篇末命名承五运气交变之论。"),
 "SW70A.22@13":("五运生长化收藏各得其常","承生长化收藏五者而概称平气。"),
 "SW70B.21@1":("随天地气衰盛的五类","前述五类生育衰盛，非后文根于外者。"),
 "SW71B.2@4":("六气行次止位","承六气行有次、止有位。"),
 "SW72.26@43":("十二官刺法与修养和神","非治疾也承本段刺法之旨，保留目的的否定。"),
 "SW74C.33@17":("五气大来各使所胜受邪","承前五种受邪生病之说。"),
 "SW74D.31@7":("调气病势介于微盛","其次在微者调之、盛者夺之之间，指病势层次，不指给药第二次。"),
 "SW79.33@1":("哭泣而泪不出或出而少涕","在经有也承雷公所问。"),
 **{f"SW56.24@{j}":("背胸邪系阴阳所述脉","承本段背胸、脉满起等行向。未据位置补定经名。") for j in range(14,22)},
 **{f"SW56.16@{j}":("阳络随四时寒热显色","阳络青黑、黄赤的常色，不能以本处无病断全身无病。") for j in (7,8)},
 **{f"SW70B.8@{j}":("地势高下与阴阳先后","此指一州高下所致生化差异。") for j in (6,7)},
 **{f"SW71C.76@{j}":("六元正纪大论","承六元正纪篇末署名、收藏及传示所指的篇文。") for j in (7,8,9)},
 **{f"SW79.25@{j}":("少气之厥所举五脏梦候","承肺肾肝心脾五例的总说，未认定同一人兼具所有梦候。") for j in (3,4,5)},
 **{f"SW79.35@{j}":("泣水与涕所从出","承雷公复问水涕来源，不泛指地势高下。") for j in (2,3)},
}
_WAIST=["引少腹","控䏚","不可仰"]
_EXCESS=["日数十溲","身热如炭","颈膺如格","人迎躁盛","喘息","气逆","太阴脉微细"]
_CLINICAL={
 "SW31.26@8":("热病",["先胸胁痛","手足躁","甚"],"本例承本段先胸胁痛、手足躁，另给病甚。未把刺之不愈的注文补为经文。"),
 "SW39.66@4":("腰痛",[*_WAIST,"左侧腰痛"],"承腰痛引少腹、控䏚、不可以仰，左为本次病侧，右为所取侧。"),
 "SW39.66@5":("腰痛",[*_WAIST,"右侧腰痛"],"承同段腰痛问例，右为本次病侧，左为所取侧。"),
 "SW46.12@2":("病厥",["右沉紧","左浮迟","见肺脉"],"今得肺脉承冬诊病厥及两侧脉候。未将一切浮迟脉均作肺脉。"),
 "SW46.49@6":("癃问例",_EXCESS,"五有余、二不足是本问一日数十溲、太阴脉微细及五项有余的合断。"),
 "SW62.10@8":("邪客于形",["血气未并","五藏安定","毫毛洒淅","未入经络"],"神之微承血气未并、五藏安定及邪客于形未入经络。"),
 "SW63.22@11":("五络俱竭",["身脉皆动","形无知","状若尸"],"或曰尸厥是所述如尸一例的别称，未由别称反推各脉和病因。"),
 **{f"SW60.23@{j}":("肾汗逢风所传胕肿",[],"本之于肾、名曰风水专指本段肾汗出逢风传为胕肿。") for j in (11,12)},
}


def bind(loc,it,out):
    k=it["id"]
    if not k.startswith("SW"):return out
    args=out.setdefault("bind",{})
    if k in _CONTEXT or k in _CLINICAL:
        if k in _CLINICAL:
            subject,needs,basis=_CLINICAL[k]
            out.update(conditions=list(needs),guard=["and",*needs])
        else:
            subject,basis=_CONTEXT[k]
        old=it["subject"]
        out.update(subject=subject,basis=basis)
        for name,value in list(args.items()):
            if value==old:args[name]=subject
        if k=="SW46.12@2":
            out.update(time=dict(op="season",season="winter",allowed=["冬"]),time_role="guard")
            args.update(right=["沉","紧"],left=["浮","迟"],same_examination=True)
        if k in ("SW39.66@4","SW39.66@5"):
            out.update(predicate="treatment",relation="取治")
            args.update(context=subject,action="取治",target=it["object"],
                        affected_side=needs[-1][0],target_side=it["object"][-1],same_examination=True)
        if k=="SW46.49@6":
            out.update(relation="判断",predicate="assessment",quantifier="instance")
            args.update(deficient_signs=[needs[0],needs[-1]],excess_signs=needs[1:-1])
        if k=="SW72.26@43":args["desired"]=False
        if k in ("SW25.50@3","SW25.50@4"):
            args.update(temporal_reference="其时",readings=["正直之年","所克之时"],resolved=False)
        if k in ("SW71C.76@7","SW71C.76@9"):
            out.update(predicate="reference",relation="收藏" if k.endswith("@7") else "传示")
            args.update(agent="黄帝",work=subject,source=subject,topic=it["object"])
        return out
    if it["relation"]!="主治":return out
    value=it["object"]
    if k in _OPENINGS:
        organ,opening=_OPENINGS[k]
        require(opening==value,k)
        args.update(organ=organ,opening=opening,facet="orifice")
        out.update(relation="所主",predicate="correspondence",basis="五运平气各承前列其藏，所主为该脏之窍。")
    elif k in _CLIMATE:
        require(value==_CLIMATE[k],k)
        args.update(manifestation=value,facet="climate")
        out.update(relation="主候",predicate="correspondence",basis="运不及之纪所主为气候表现，未给处方或患者。")
    elif k in _CROPS:
        motion,sky,term=_CROPS[k]
        require(term==value and it["conditions"]==["上临"+sky],k)
        args.update(motion=motion,sky=sky,facet="phenology" if motion=="木" else "grain")
        if motion=="木":args.update(bearer="苍色之物",timing="早",event="凋落")
        else:args.update(grain=value)
        out.update(relation="所主",predicate="correspondence",basis="气交变大论上临之候，苍早依王注取苍色之物早凋，黅谷为应天之谷。")
    elif k=="SW79.37@8":
        require(it["subject"]=="志" and value=="骨",k)
        out.update(relation="主",predicate="correspondence",basis="志者骨之主也，志为主、骨为所主。")
        args.update(controller="志",governed="骨",facet="governance")
    return out


def verify(g):
    from global_math import freeze
    lines=(ROOT/"corpus"/"黄帝内经.txt").read_text(encoding="utf-8").splitlines()
    p=g["program"]
    cites=g["citations"]
    def form(k):
        return g["formulae"][cites[k]["formula"]]
    def direct(k):
        j,=[n for n in cites[k]["laws"] if p["laws"][n][2]=="direct"]
        b,h,_,refs=p["laws"][j]
        require(refs[k]==15 and all(a>0 for a in b),k)
        return {freeze(p["atoms"][a]) for a in b},freeze(p["atoms"][abs(h)])
    for n,phrase in [(685,"熱病先胸脇痛，手足躁，刺足少陽，補足太陰。病甚者，為五十九刺。"),
                     (874,"腰痛引少腹，控䏚，不可以仰。"),(874,"左取右，右取左。"),
                     (963,"有病厥者，診右脈沉而緊，左脈浮而遲"),(964,"冬診之"),(966,"今得肺脈，腎為之病"),
                     (1004,"太陰脈微細如髮者"),(1005,"此所謂得五有餘，二不足也。"),(1495,"其主蒼早。"),
                     (1499,"其主黅穀。"),(2084,"志者，骨之主也，")]:
        require(phrase in lines[n-1],(n,phrase))
    for k,(subject,_) in _CONTEXT.items():
        f=form(k)
        require(f["subject"][1]==subject,k)
        if f["mode"]=="设问":
            require(not cites[k].get("laws"),k)
    for k,(subject,conditions,_) in _CLINICAL.items():
        f=form(k)
        require(f["subject"][1]==subject and f["when"]==["and",*conditions] and f["unless"]==["or"],k)
        b,h=direct(k)
        expected={("observed",x) for x in conditions}
        if k=="SW46.12@2":
            expected.add(("time",("season",("冬",))))
            require(f["time_role"]=="guard" and f["args"]["same_examination"] and
                    h[0]=="actual" and "肾病腰痛" in h,k)
        if k.startswith("SW39.66@"):
            expected.add(("observed","腰痛"))
            side,other=("左","右") if k.endswith("@4") else ("右","左")
            require(f["args"]["affected_side"]==side and f["args"]["target_side"]==other and
                    h[0]=="advised" and "取"+other in h,k)
        else:
            expected.add(("scope","heat_disease" if subject=="热病" else subject))
        require(b==expected,(k,b))
    require(direct("SW31.26@8")[1]==("advised","act","五十九刺"),"承前热病")
    require(len(form("SW46.49@6")["args"]["excess_signs"])==5 and
            len(form("SW46.49@6")["args"]["deficient_signs"])==2,"癃问例")
    for k,area in DOMAINS.items():
        require(cites[k]["domain"]==area,k)
    for k,frame in FRAMES.items():
        f=form(k)
        require(f["frame"]==frame and f["predicate"]!="indication" and f["subject"][0]!="remedy",k)
        if frame=="text":continue
        a=f["args"]
        require(f["predicate"]=="correspondence" and f["subject"][0]=="entity" and
                f["object"][0]=="counterpart" and f["relation"]!="主治",k)
        body,head=direct(k)
        require(head[1]=="correspondence" and head[0]=="actual",k)
        if k in _CROPS:
            motion,sky,value=_CROPS[k]
            require(a["motion"]==motion and a["sky"]==sky and ("observed","上临"+sky) in body
                    and f["object"][1]==value,k)
        elif k in _CLIMATE:
            require(a["level"]=="不及" and a["manifestation"]==_CLIMATE[k],k)
        elif k in _OPENINGS:
            require(a["level"]=="平气" and (a["organ"],a["opening"])==_OPENINGS[k],k)
        else:
            require((a["controller"],a["governed"])==("志","骨"),k)
