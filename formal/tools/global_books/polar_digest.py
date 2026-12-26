"""同次同部位、同次给药后的肯否。只登记对应分项实际使用的词。"""
from global_ledger import require

SUBJECTS={}
BIND={}
NOTES={}
BASIS={
    ("未入脏","入脏"):"《灵枢》2197形先病、《素问》663三阳未入藏，与《金匮》1.11卒厥血气入脏、《素问》904邪入藏的主体和病程未对齐。保留分词，不由脏、府互推。",
    ("少腹满","腹满"):"《伤寒论》第126条少腹满系局部，少字表部位。与第219条腹满不作同义或明否。",
    ("大便不利","大便利"):"《灵枢》厥病2431、2433大便不利，对同次大便通利取反。SWA.431据全元起注“得便利自然調平”取身汗和大便利两项，不将不利限定为全不大便。",
    ("未泻","泻"):"《灵枢》胀论2504当写不写，所论为本次治胀之法；《素问》547月生而写有月时限制。两处没有指定同一施法事件，保留。",
    ("未入府","已入府"):"《伤寒例》128、129先后三阳、三阴，分别写未入于府、已入于府。同一病程在同一点判入府与否，病日可异，不以此前未入排除后来已入。",
    ("胃不和","胃和"):"《伤寒论》第265条“胃和則愈；胃不和，煩而悸。”同次胃气和否。第29、157条及《温病条辨》1102各保留误治、汗解、饮聚等背景。引语不改为生效断言。",
    ("不下利","下利"):"第33条“不下利，但嘔者”明确否定下利；《温病条辨》1053即不下利仍当温补，只在该条件支取反。不推已下过或未行下法。",
    ("利不止","利止"):"第205条“利遂不止者死，利止者愈”对本次所论下利是否已止分支。第159条初服与复下分次；桃花粥据同方前服反应分次。利不止不等于仅有下利。",
    ("不结胸","结胸"):"第124、134、228、347条均明言本诊不结胸，与第131、132条同义结胸反向。第340条病人自言不结胸只是自述，未纳入。",
    ("利未止","利止"):"第139条“若利止，必作結胸；未止者，四日復下之”分反下后同次利止与否。四日复下仍是另一件事。",
    ("初服不更衣","初服更衣"):"小承气汤方后829“初服當更衣，不爾者盡飲之，若更衣者，勿服之。”不尔和若更衣共指本方初服后；当更衣是预期，未补为实际已便。",
    ("便不硬","便硬"):"第209条“不鞕者，不可與之”对本次大便硬取反。成注1139分便微硬、便不硬，金鉴920以初头硬后必溏为尚未成硬。不把初硬或后来复硬搬到本次，微硬到硬的单向关系另核。",
    ("不便","便"):"第230条及吴氏不便各指一段时间不大便或服后未便。《金匮》16.15、16.16的便是与血比较先后的事件，不是同一观察窗的肯定值。",
    ("不便","得便"):"《温病条辨》521新加黄龙汤首杯即得便、候一二时仍不便，按同一首杯反应分支，保留各自时点。二杯后候二十四刻另计，非本方不便不与此处相接。",
    ("不泻","泻"):"《金匮》1734“賊邪不瀉”讲贼邪不泄；《素问》547月生而写讲泻法，非同一动作。",
    ("腹不满","腹满"):"《金匮》10.1法当腹满与实见不满分开；16.10“腹不滿，其人言我滿”同次检查明否与自言分开。《温病条辨》562、569以上条腹不满与本条腹满对举，限相同病者、观察时点与部位。",
    ("少腹满痛","腹满痛"):"《金匮》22.10少腹满痛有部位限定，第241、254条腹满痛未限定少腹，少不是否定。",
    ("少腹痛","腹痛"):"《温病条辨》产后与癥瘕久聚条少腹痛是局部所见，不等于全腹不痛。未按少字消去部位。",
    ("大便不溏","大便溏"):"《温病条辨》下焦第九条明确服一甲煎一二日后大便不溏，按该次便质与大便溏对举。下后初起便溏甚与后诊并非同一次，大便溏也不等于溏甚。",
}


def _pair(addresses,word,feature,positive=False,bearer=None,note=None):
    for address in addresses.split():
        loc,items=address.split("@")
        for n in items.split(","):
            key=(loc+"@"+n,word)
            require(key not in BIND,key)
            BIND[key]=(feature,positive,bearer) if bearer else (feature,positive)
            if note:NOTES[key]=note


_pair("LS26.2@12 LS26.4@2,5","大便不利","大便利")
_pair("SH03.14@18","未入府","已入府")
_pair("SH05B.48@6 SH07B.17@1 SH09.4@6,7 WB03D.22@7","胃不和","胃和")
_pair("SH06A.8@1 WB03C.17@6","不下利","下利")
_pair("JG10.5@1 SH06A.12@2,3 SH08B.20@2 SH11B.48@2 SH12A.10@4","利不止","利止")
_pair("SH07B.26@6,7,8","利不止","利止",False,("history","伤寒服药后"),
      "第159条此项为初服汤药后的利不止，后文另列复下后仍不止和服赤石脂禹余粮汤后复不止。")
_pair("WB03C.25@7","利不止","利止",False,("prescription","桃花粥"))
_pair("WB03C.25@8","利止","利止",True,("prescription","桃花粥"))
_pair("SH06D.43@1,3,4,5,6 SH07A.12@16 SH08D.11@1 SH12A.26@1,2,3","不结胸","结胸")
_pair("SH07A.23@4","利未止","利止")
_pair("SH08C.7@7","初服不更衣","初服更衣")
_pair("SH08C.8@2","便不硬","便硬")
_pair("WB02B.43@5","不便","得便",False,("prescription","新加黄龙汤"))
_pair("WB02B.43@7","得便","得便",True,("prescription","新加黄龙汤"))
_pair("JG10.2@2,3,4 JG16.11@1,2,3,4,5,6,7,8,9,10,11 WB02C.29@1,2 WB02C.36@2","腹不满","腹满")
_pair("WB03A.26@6","大便不溏","大便溏")

def bind(loc,it,out):
    if it["id"] in ("WB03C.25@7","WB03C.25@8","WB02B.43@7"):
        out.setdefault("bind",{})["dose_event_required"]=True
    if it["id"]=="WB03C.25@7":
        require("利不止，再服第二杯" in loc["text"] and it["conditions"]==["利不止"],it["id"])
        out.update(time=dict(op="after",event="本方前服",scope="recipe"),time_role="guard",
                   basis="桃花粥方后据前服利止与否分支，不把服前原有下利当作本方反应。")
    return out


def verify(g,research):
    """同一观察内核正负号和实参。缺证、另一部位及另一观察不充当明否。"""
    from global_math import freeze
    from global_program import norm,phase
    from global_closure import consequences
    p=g["program"]
    refs=g["citations"];rules=p["laws"]
    codes={freeze(a):i for i,a in enumerate(p["atoms"]) if i}
    locs={l["key"]:l for l in research["locations"]}
    def index(a):
        require(a in codes,("消化条件缺失",a))
        return codes[a]
    def obs(w):return index(("observed",norm(w)))
    def branch(k):
        js=[j for j in refs[k]["laws"] if rules[j][2] in ("direct","existence")
            and rules[j][3].get(k,0)&4]
        require(len(js)==1,k)
        return js[0]
    def body(k):return set(rules[branch(k)][0])
    def token(k,w):
        dest,yes,*extra=BIND[k,w]
        a=index(("observed_on",extra[0],norm(dest))) if extra else obs(dest)
        return a if yes else -a
    cases=[]
    def trial(k,x,substitute=None):
        j=branch(k);facts=body(k)
        require(x in facts and -x not in facts,(k,x))
        cases.extend(((j,facts,True),(j,facts-{x},False),(j,(facts-{x})|{-x},False)))
        if substitute is not None:
            require(substitute not in facts and substitute!=x,k)
            cases.append((j,(facts-{x})|{substitute},False))
    for k,w in BIND:
        base,n=k.split("@");l=locs[base];it=l["items"][int(n)-1]
        require(it["id"]==k and it["quote"]==l["text"][it["start"]:it["end"]],k)
        x=token(k,w)
        trial(k,x)
        require(all(x in rules[j][0] for j in refs[k]["laws"]
                    if rules[j][2] in ("direct","existence") and rules[j][3].get(k)),(k,w))
    for a,b,w in (("SH07A.23@4","SH07A.23@3","利止"),("SH08B.20@2","SH08B.20@3","利止"),
                  ("SH09.4@6","SH09.4@5","胃和"),("SH08C.7@7","SH08C.7@8","初服更衣"),
                  ("SH03.14@18","SH03.15@17","已入府"),("SH06A.8@1","SH12B.22@1","下利"),
                  ("SH12A.26@1","SH07A.10@1","结胸"),("LS26.2@12","SW19.55@2","大便利"),
                  ("WB03A.26@6","WB05C.15@10","大便溏")):
        require(-obs(w) in body(a) and obs(w) in body(b),(a,b))
    # 脉微弦时法当腹满是预期，同条实见不满不与该预期当作同时实见的正反两项。
    exam=obs("腹满");said=obs("自言满")
    require(-exam in body("JG10.2@2") and -exam in body("WB02C.36@2"),"腹诊之否")
    for i in (10,11):
        k=f"JG16.11@{i}"
        require({-exam,said}<=body(k) and exam not in body(k),k)
        trial(k,-exam,obs("少腹满"))
        trial(k,said)
    require(p["atoms"][rules[branch("JG16.11@10")][1]][0]=="reports","不以自言代腹诊")
    trial("SH08C.8@2",-obs("便硬"),obs("便微硬"))
    require(obs("便硬") in body("SH08B.2@4") and obs("便微硬") in body("SH08C.8@1"),
            "硬、微硬各存")
    for x,y in (("少腹满","腹满"),("少腹满痛","腹满痛"),("少腹痛","腹痛")):
        require(obs(x)!=obs(y),(x,y))
    for k,w,peer,yes in (("WB02B.43@5","不便","WB02B.43@7","得便"),
                         ("WB03C.25@7","利不止","WB03C.25@8","利止")):
        a=token(k,w)
        require(-a==token(peer,yes),(k,peer))
        trial(k,a,-obs("利止") if w=="利不止" else obs("不便"))
    for k in ("WB03C.25@7","WB03C.25@8"):
        t=index(("time",phase(dict(op="after",event="本方前服",scope="recipe"))))
        trial(k,t)
    # 初服与服后等待保留不同时间前件。不允许从药名或从延迟的另一杯补入。
    for k,op in (("WB02B.43@5","after_wait"),("WB02B.43@7","after")):
        f=g["formulae"][refs[k]["formula"]]
        require(f["time"]["op"]==op and f["time_role"]=="guard",k)
        trial(k,index(("time",phase(f["time"]))))
    active=sorted({j for j,_,_ in cases})
    _,hit,bad=consequences(rules,active,[list(xs) for _,xs,_ in cases])
    require(not bad and all((i in hit[j])==expected for i,(j,_,expected) in enumerate(cases)),
            "消化条件正反、撤证或换部位")
    from global_instantiation import signature,specialize
    for k,w in (("JG16.11@11","腹不满"),("SH08C.8@2","便不硬"),("SH08C.7@7","初服不更衣"),
                ("WB03C.25@7","利不止"),("WB03C.25@8","利止"),("WB02B.43@5","不便"),("WB02B.43@7","得便")):
        f=g["formulae"][refs[k]["formula"]]
        slots=signature(f)["slots"]
        point={s:f["args"].get(s,0) if s in ("prescription","preparation") else 0 for s in slots}
        axes=["person","course","episode"]
        if k.startswith(("WB03C.25","WB02B.43","SH08C.7@")):axes.append("dose_event")
        require(set(axes)<=set(slots),(k,slots))
        rule=rules[branch(k)]
        expected,_=specialize(f,rule,point,chosen=point)
        x=token(k,w)
        for axis in axes:
            changed=dict(point,**{axis:1})
            other,_=specialize(f,rule,changed,chosen=changed)
            mixed={v for v in expected if v[1]!=x}|{v for v in other if v[1]==x}
            require(not set(expected)<=mixed and len(mixed)==len(expected),("换人、换次",k,axis))
    return len(cases)

