"""同一病人的饮食、二便与方后反应。仅换已指明的观察槽，原词仍在命题和引文中。"""
from global_ledger import require

BIND={}
NOTES={}
SUBJECTS={"SW31.34@9":("能食",False)}


def _put(keys,word,feature,yes=False,who=None,why=None):
    for block in keys.split():
        base,indices=block.split("@")
        for n in indices.split(","):
            slot=(base+"@"+n,word)
            require(slot not in BIND,slot)
            BIND[slot]=(feature,yes) if who is None else (feature,yes,who)
            if why:NOTES[slot]=why


_put("""BC346.24@10 JG02B.1@10 JG02B.26@11 JG06.28@1 JG06.9@1 JG13.30@1 JG13.6@3,4,5
JG14A.10@8 JG14A.16@5,6 JG14A.17@2 JG14B.31@13 JG15.12@1 JG20.21@5 LS26.4@1
SH03.24@9 SH04.10@5,6,7 SH05B.44@1 SH06A.31@9,10 SH06B.44@3 SH06B.5@1,2,3 SH06C.30@12
SH06C.33@18,19 SH06D.14@1 SH06D.47@1 SH07A.12@16 SH07A.41@1,2 SH07B.16@2 SH07C.22@1,2
SH08B.14@1 SH08B.15@1 SH08B.6@5,6,7 SH08B.7@3,4,5 SH08D.3@1 SH08E.10@1,2 SH08E.1@3,4,5
SH08E.34@1 SH11B.22@1 SH11B.52@1 SH11B.60@6 SH11B.63@11 WB02A.20@1,2 WB02A.21@9,10,11
WB02C.29@1,2 WB02C.35@1,2,3,4 WB02D.1@1,2 WB02D.6@1,2,3 WB02F.10@1,2""","小便不利","小便利")
_put("""JG20.2@6,7 SH01.4@5 SH06C.35@1 SH08B.5@2 SH08B.6@5,6,7 SH08B.9@1,2
SH08C.14@1 SH08D.9@1 SH09.5@2 SH17.10@1,2 SW31.32@1 SW46.55@3""","不能食","能食")
_put("LS37.10@9,10","未新饮","新饮")
_put("LS60.3@1","饮食不节","饮食有节")
_put("JG10.28@1","不能饮食","能饮食")
_put("WB02F.42@1","不饥","饥")
_put("WB02K.8@33","不知饿","知饿")
_put("WB02G.1@3 WB03D.34@7 WB03F.26@53","不欲饮水","欲饮水")
_put("WB02G.2@13,14,15","不饮水","饮水")
_put("WB02D.1@1,2","不可下","可下",why="沿用所述可否条件，不推出已下，亦不把未获许可视作禁令。")
_put("SH08C.14@3","反不能食","能食",why="第215条同一谵语潮热支已明列能食和不能食，此处反字仍见原分项。")
_put("WB03A.4@5","未下","下",False,("history","同一病程"))
_put("WB03A.4@4 WB03A.11@3","已下","下",True,("history","同一病程"))

# 方名明确时标明是哪个处置的反应。此处不消去原来的时限、先服量或其他同取条件。
def _response(keys,word,feature,yes,name):
    _put(keys,word,feature,yes,("prescription",name),"只读"+name+"本次服用反应，不外推给别方。")


_response("SH05B.47@6 SH22.25@6","小便利","小便利",True,"桂枝去桂加茯苓白术汤")
_response("SH14.14@8","小便利","小便利",True,"牡蛎泽泻散")
_response("JG13.18@10,11","小便利","小便利",True,"栝蒌瞿麦丸")
_response("JG13.18@10,11","腹中温","腹中温",True,"栝蒌瞿麦丸")
_response("JG20.24@6","小便利","小便利",True,"葵子茯苓散")
_response("SH07C.25@8","能食","能食",True,"甘草附子汤")
_response("SH06D.1@2,3,4","呕不止","呕止",False,"小柴胡汤")
_response("WB01B.47@2","得吐","吐",True,"瓜蒂散")
_response("WB01B.47@3","不吐","吐",False,"瓜蒂散")
_response("WB01F.31@3","不吐","吐",False,"一物瓜蒂汤")
_response("WB01F.31@4","吐","吐",True,"一物瓜蒂汤")
_response("SH22.32@4","得吐","吐",True,"栀子甘草豉汤")
_response("SH22.34@4","得吐","吐",True,"栀子生姜豉汤")
_response("WB01B.42@5","得吐","吐",True,"栀子豉汤")
_response("WB02B.5@4","不下","下",False,"承气合小陷胸汤")
_response("WB02B.50@4","不下","下",False,"导赤承气汤")
_response("WB03C.12@4","得下","下",True,"桃仁承气汤")
_response("WB03C.15@4","得下","下",True,"抵当汤")
_response("WB02B.39@8","再不下","下",False,"增液汤")


BASIS={
 ("不能食","能食"):"《伤寒论》第190条“若能食，名中風；不能食，名中寒。”同诊论能否进食。第215条同理。未食不必不能食。",
 ("小便不利","小便利"):"《伤寒论》辨不可发汗“欬而小便利，若失小便者，不可發汗”与《金匮》第13.4条“脈浮，小便不利，微熱消渴者”在同次利否相斥。失小便另支。第59条后得利另有时序，方后反应限本方，利小便功效及主治不作现症。",
 ("未新饮","新饮"):"《灵枢》血络论“新飲而液滲於絡”与“其不新飲者”明对同次刺络前有无新饮，不能据此断从未饮水。",
 ("饮食不节","饮食有节"):"《灵枢》玉版论饮食不节，《素问》上古天真论言食饮有节。只比较同一人同段饮食是否有节，不将两书人物视为同人。",
 ("呕不止","呕止"):"《伤寒论》太阳篇先与小柴胡汤后仍呕不止；《金匮》第17.21条呕止停后服限生姜半夏汤给药次，第12.39条水去呕止属另一经过。",
 ("小便反不利","小便反利"):"《金匮》第14.7条反不利承本热小便数，《伤寒论》第126条今反利承少腹满当不利。“反”各有所反，不能把不符合一种预期等同另一种预期的否定。",
 ("反不能食","反能食"):"第215条同问能否食，前见反不能食而后明言若能食；第十二篇反能食另有厥利、试食或误治等语境，不一律消去反字。",
 ("不消谷","消谷"):"《伤寒论》第398条“不能消穀”因病新差强与谷，《灵枢》五癃津液别“消穀則蟲上下作”承中热，消谷能力与中热消谷不直接互补。",
 ("不能饮食","能饮食"):"《金匮》第10.14条“嘔不能飲食”与《伤寒论》湿家“自能飲食”就同次饮食能力对举，保留饮食合词，不从不能饮食直接拆出两项否定。",
 ("食少","食"):"《金匮》痰饮“食少”仍可有食，摄入量少不能否定摄食。",
 ("无水","得水"):"《金匮》水气病“無水虛脹者”说病水，《难经》肝木、肺金得水而沉浮说物体遇水。",
 ("不食","食"):"《温病条辨》病后不食是病中表现，《伤寒论》厥阴“食則吐蚘”是假定进食后果。未给同一餐次，不作互补。",
 ("不食","能食"):"《温病条辨》卷三第34条不食，注文另论能食。是否实际进食与有无进食能力分别判断。",
 ("不食","得食"):"《金匮》蛔厥“得食而嘔”限得食时，产后不食未指同一进食事件。",
 ("不吐","吐"):"《温病条辨》一物瓜蒂汤“不吐再服，吐停後服”就本方前服正反分支。一般呕吐证及《难经》当吐之论不并入。",
 ("不吐","得吐"):"《温病条辨》瓜蒂散“得吐止後服，不吐再服”同方同次互补。栀子各方各取本方反应。",
 ("不下","下"):"承气合小陷胸汤及导赤承气汤方后不下系服后反应；《素问》“下為胕腫”说所在，不能互换。",
 ("不下","已下"):"《温病条辨》中焦篇方后不下指未获所期之下，下焦篇“已下而陰傷”指已行下法，两者可共存。",
 ("不下","可下"):"方后反应不决定此前可否用下法；《温病条辨》痢疾“可下則下”论许可。",
 ("不下","得下"):"《温病条辨》桃仁承气汤、抵当汤“得下止後服”与他方不下同为服后所见，分方绑定。",
 ("再不下","再下"):"中焦篇第17条“間服增液，再不下者”是既用增液之后的反应，下焦篇“若再下其熱”指再次行下法。",
 ("不可下","可下"):"中焦篇第29条“不可下”与痢疾条“可下則下”仅在同一决策上正反对举，未见可下不作不可下，二者都不等于实际已下。",
 ("不饥","饥"):"《温病条辨》中焦第50条不饥与《灵枢》饥时之候仅限同时饥感，未给饥不作不饥。",
 ("不欲饮水","欲饮水"):"《温病条辨》中焦第51条“寒多，不欲飲水者”与“熱多，欲飲水者”直接对举，意愿不推出动作。",
 ("不饮水","饮水"):"《温病条辨》霍乱注“不飲水”及《伤寒论》第226条“飲水則噦”只就同一时段饮水行为正反分列，不改写欲饮。",
 ("渴不欲饮","渴欲饮"):"《温病条辨》中焦第77条与《伤寒论》第74条同有渴，差别在欲饮。整体否定渴欲饮还可指无渴，故保留复合前件。",
 ("不知饿","知饿"):"《温病条辨》滞下注文“病人知餓”与“若不餓則重矣”在该处按是否知饿对举，另保留思食及伤卫未及营等限定。",
 ("未下","下"):"下焦篇未下指此前未行下法，不能用《素问》中下部的下或方后未得下来代替。",
 ("未下","已下"):"《温病条辨》卷三“或已下而陰傷，或未下而陰竭”同病程既往史对举，阴伤阴竭仍为各自分支。",
 ("未下","可下"):"既往未行下法仍可在当前可下，不能从既往史推出当前禁令。",
 ("未下","得下"):"下焦篇此前未下与抵当汤服后得下分属既往处置和给药反应，须另定时点。",
}


def verify(g,research):
    """由各条实际程序读回输入符号。另给同一处理与换时点、换人、换方的对照。"""
    from global_math import freeze
    from global_program import norm
    p=g["program"]
    refs=g["citations"]
    src={it["id"]:it for loc in research["locations"] for it in loc["items"]}
    active=set(g["profiles"]["joint"]["active"])
    def rules(k):
        return [p["laws"][j] for j in refs[k].get("laws",()) if j in active and p["laws"][j][3].get(k,0)&4]
    def inputs(k):
        return {x for row in rules(k) for x in row[0]}
    def form(k):return g["formulae"][refs[k]["formula"]]
    def atom(x):return freeze(p["atoms"][abs(x)])
    def literal(k,label,positive=True):
        hits={x for x in inputs(k) if atom(x)==label and (x>0)==positive}
        require(len(hits)==1,(k,label,positive))
        return next(iter(hits))
    require(len(BASIS)==31 and all(BASIS.values()),"饮食二便对读")
    for (k,t),v in BIND.items():
        ff=form(k)
        require(t in str([ff["when"],ff["unless"],ff["args"].get("observations",[])]),(k,t))
        label=("observed_on",v[2],norm(v[0])) if len(v)==3 else ("observed",norm(v[0]))
        literal(k,label,v[1])
        require(not any(atom(x)==("observed",norm(t)) for x in inputs(k)),("旧条件残留",k,t))
    for k,(word,val) in SUBJECTS.items():
        literal(k,("observed",norm(word)),val)
    # 原极小输入 2065 同给“欬而小便利”和“小便不利，微熱消渴者”。
    ka,kb="SH15.14@1","JG13.6@4"
    require("欬而小便利"in src[ka]["quote"] and "小便不利" in src[kb]["quote"],"宜汗与禁汗两支")
    pos=literal(ka,("observed",norm("小便利")))
    neg=literal(kb,("observed",norm("小便利")),False)
    require(pos==-neg and literal(ka,("observed",norm("失小便")))!=pos,"尿证肯否与失小便")
    sa,=[set(row[0]) for row in rules(ka) if pos in row[0] and row[2]=="direct"]
    sb,=[set(row[0]) for row in rules(kb) if neg in row[0] and row[2]=="direct"]
    require(sa&{-x for x in sb}=={pos},"咳与微热消渴之外，利否不得同给")
    unknown=(sa|sb)-{pos,neg}
    require(not any(set(z[0])<=unknown for k in (ka,kb) for z in rules(k)),"未见利否不触发")
    def joint(person,time):
        facts={(0,0,x)for x in sa}|{(person,time,x)for x in sb}
        return any((who,t,-x)in facts for who,t,x in facts)
    require(joint(0,0) and not joint(1,0) and not joint(0,1),"同人同次")
    later=literal("SH06B.5@3",("observed",norm("后得小便利")))
    require({neg,later}<=inputs("SH06B.5@3") and pos not in inputs("SH06B.5@3"),"第59条转利")
    for k in ("BC046.32@9","BC046.16@13"):
        require(all(abs(h)!=pos for _,h,_,_ in rules(k)) and rules(k),"本草主治功效不等于现见")
    def response(k,name,word="吐",yes=True):
        return literal(k,("observed_on",("prescription",name),norm(word)),yes)
    for first,second,name in (("WB01B.47@2","WB01B.47@3","瓜蒂散"),("WB01F.31@4","WB01F.31@3","一物瓜蒂汤")):
        require(response(first,name)==-response(second,name,yes=False),"同方同次吐否")
    require(response("WB01B.47@2","瓜蒂散")!=response("WB01F.31@4","一物瓜蒂汤"),"不可跨方共用")
    require(response("SH05B.47@6","桂枝去桂加茯苓白术汤","小便利")==response("SH22.25@6","桂枝去桂加茯苓白术汤","小便利")!=pos,"同方对读")
    require(literal("WB03A.4@4",("observed_on",("history","同一病程"),"下"))==
            -literal("WB03A.4@5",("observed_on",("history","同一病程"),"下"),False)
            !=response("WB03C.15@4","抵当汤","下"),"已下、未下和服后得下")
