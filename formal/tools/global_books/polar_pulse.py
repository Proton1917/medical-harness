"""脉、形、色候。否定限于同人、同部、同次的实见，复诊不覆盖前史。"""
from global_ledger import require


BIND={}
NOTES={}
BASIS={}
SUBJECTS={}


def _pair(no,yes,keys,reason,feature=None,bearer=None):
    BASIS[no,yes]=reason
    for k in keys.split():
        BIND[k,no]=(feature or yes,False)+((bearer,) if bearer else ())
        NOTES[k,no]=reason


# 诊色、爪色与配属色。肝色指所见与肝脉相参，未给出具体面部区域。
_pair("色不青","色青","SW17.17@5",
      "《素问·脉要精微论篇》肝脉色不青，与《五藏生成篇》青而脉长左右弹同看诊色。《类经》释“青者，肝色見也”。《灵枢·本藏》论爪，藏气法时的肝色配味不作本次诊色。",
      bearer=("observation","肝色"))
BIND["SW08.57@1","色青"]=("色青",True,("observation","肝色"))
BIND["LS47.18@4","色青"]=("色青",True,("site","爪"))
NOTES["SW08.57@1","色青"]="《类经》脉色三十四以青为肝色见，与脉候同参。"
NOTES["LS47.18@4","色青"]="《本藏》“爪堅色青者，膽急。”本支论爪，爪坚另需。"
_pair("色不泽","色泽","SW17.18@4",
      "《素问·脉要精微论篇》色泽、色不泽均承脉与色相参。王注以面色浮泽、色不润泽分释。肝脉与脾脉各自的兼候不互换。")
_pair("色不夺","色夺","SW17.32@2 SW17.32@5",
      "《素问·脉要精微论篇》“色不奪者新病也”“其色奪者，此久病也。”限同次所察之色。仍分脉小与脉不夺。")
_pair("脉色俱不夺","脉色俱夺","",
      "同篇“脈與五色俱奪”“脈與五色俱不奪”各分两项。后者要两项分别明否，只有一项不夺不足，脉不夺而色夺另有原句。")
for k in ("SW17.32@3","SW17.32@5"):
    BIND[k,"脉不夺"]=("脉夺",False)
    NOTES[k,"脉不夺"]=BASIS["脉色俱不夺","脉色俱夺"]
_pair("尺不热","尺热","SW17.39@9",
      "《素问·平人气象论篇》“尺熱曰病溫，尺不熱，脈滑曰病風”。尺候冷热与脉滑各给，呼吸与躁承本项。吴氏原病篇另明指尺部肌肉。")
BIND["WB00C.25@7","尺不热"]=("尺部肌肉热",False)
NOTES["WB00C.25@7","尺不热"]="《温病条辨·原病篇》“若尺部肌肉熱”“其不熱而脈兼滑者”回指本段尺部肌肉，不能抹去兼滑。"
_pair("目不见人","目见人","SW19.43@4",
      "《素问·玉机真藏论篇》“目不見人，立死，其見人者”同承前九候。所不胜之时是后一支所断死期。")
_pair("真脏不见","真脏见","SW19.43@8",
      "《素问·玉机真藏论篇》见其真藏、真藏虽不见指同诊是否见真藏脉。“雖不見”是明否，仍须形肉未脱等。")
for k in ("SW19.43@4","SW19.43@5"):
    BIND[k,"真藏见"]=("真脏见",True)
    NOTES[k,"真藏见"]="同篇前文“見其真藏”和此处“真藏見”同指真藏脉，统一现有脉候名。"
_pair("脉不实坚","脉实坚","SW19.49@3",
      "《素问·玉机真藏论篇》“病在中，脈實堅，病在外，脈不實堅者”。明否整个实坚脉候，不分解为不实且不坚。五种难治条件仍各自成立。")
_pair("齿未槁","齿已槁","LS19.24@16",
      "《灵枢·寒热病》骨寒热同次看齿，“齒未槁”“齒已槁”对举。此前未槁不排除后来已槁。")
_pair("脉不满","脉满","LS19.32@10",
      "《灵枢·癫狂》“四肢之脈，皆脹而縱，脈滿，盡刺之出血，不滿”所辨为四肢之脉。不同于《素问》大热病气热脉满。",
      bearer=("pulse","四肢"))
BIND["LS19.32@9","脉满"]=("脉满",True,("pulse","四肢"))
NOTES["LS19.32@9","脉满"]=BASIS["脉不满","脉满"]
_pair("五官不辨","五官已辨","LS37.3@20 LS37.3@21",
      "《灵枢·五阅五使》五官已辨与五官不辨按本篇形候对读，非另指神志。平常与加病分开，不由缺记得不辨。")
_pair("阙庭不张","阙庭张","LS37.3@20 LS37.3@21",
      "同篇“闕庭必張”“闕庭不張”指同一阙庭。先有其他形候及本支要求，不能仅据阙庭起断。")
_pair("切验不动","切验有动","LS37.7@38",
      "《灵枢·逆顺肥瘦》“切而驗之，其非必動”。依《类经》当动不动为逆、动者为顺之读。只比较同一当动之脉切验后所见。")
_pair("肉不坚","肉坚","LS42.17@2 LS42.20@2 LS42.21@2",
      "《灵枢·五变》论肉不坚，《论勇》“黑色而皮厚肉堅”又与“其皮薄而肉不堅”对举。限同一人形肉所见，粗理、淖泽等各自保留。")
_pair("唇不坚","唇坚","LS47.11@6",
      "《灵枢·本藏》唇坚与“唇大而不堅者”对举，后者仍须唇大，不由此明否脾坚。")
_pair("耳不坚","耳坚","LS47.12@6",
      "《灵枢·本藏》“耳堅者”“耳薄不堅者”同辨耳形，耳薄另给，不与唇坚通用。")
_pair("脉不出","脉出","",
      "《伤寒论》〔317〕少阴病利止脉不出。《金匮要略》〔14.10〕水病脉出，尤在泾《金匮要略心典》释“出則上有而下絕無也”。两处不能据出字作同一脉候的肯否。")
_pair("脉不还","脉还","JG17B.12@4 SH12B.30@2",
      "《金匮要略》〔17.35〕与《伤寒论》〔368〕“晬時脈還，手足溫者生，脈不還者死。”初诊脉绝与晬时复查分开。〔17.26〕及〔362〕另论灸后不温，不与晬时并用。",
      feature="晬时脉还")
for k in ("JG17B.12@3","SH12B.30@1"):
    BIND[k,"脉还"]=("晬时脉还",True)
    NOTES[k,"脉还"]=BASIS["脉不还","脉还"]
_pair("脉不敛","脉敛","WB01D.25@2",
      "《温病条辨·上焦篇》生脉散方后“脈不斂，再作服，以脈斂為度。”限本方前服后同一次复查，复服与停止不互相倒推。")
_pair("去不粗","去粗","WB02A.4@7",
      "《温病条辨·中焦篇》第一条注“來粗去不粗，去粗來不粗，或竟不粗”按去、来分判，只否定去粗。")
_pair("来不粗","来粗","WB02A.4@7",
      "同注分别列来、去三种组合。来不粗只否定来粗，竟不粗分支须来去均明否。")
_pair("脉不实","脉实","WB02A.29@3 WB02A.29@4 WB02A.30@5",
      "《温病条辨·中焦篇》第九条及注“本論有脈實、脈滑疾、脈不實之辨”。同次脉实与脉不实对举，滑疾不因此等于实。保留阳明温病、下利、谵语。")
for k in ("WB02A.29@1","WB02A.30@2"):
    BIND[k,"阳明脉实"]=("脉实",True)
    NOTES[k,"阳明脉实"]="第九条阳明脉实在注文复称脉实，仍以阳明温病为主体，不适用于未给病类的处方判断。"
_pair("季胁少腹无动气疝瘕","季胁少腹有动气疝瘕","WB02K.7@31",
      "《温病条辨·中焦篇》滞下“季脅少腹無動氣疝瘕者易治，有者難治。”后句有者回指原整项。不拆部位，不用单见动气代整项。")
_pair("脉不数","脉数","WB03C.25@9",
      "《温病条辨·下焦篇》桃花粥方后“或先因過用寒涼，脈不數，身不熱者”。本次不数明否数脉，不推出脉迟，仍须原前因与身不热。")


_RECOVERY={"JG17B.12@3":"脉还","JG17B.12@4":"脉不还","SH12B.30@1":"脉还","SH12B.30@2":"脉不还"}
_PRIOR=["下利后脉绝","手足厥冷"]


def bind(loc,it,out):
    k=it["id"]
    if k in ("SW17.32@4","SW17.32@5"):
        require("脈與五色俱奪者" in loc["text"] and "脈與五色俱不奪者" in loc["text"],k)
        signs=["脉夺","色夺"] if k.endswith("@4") else ["脉不夺","色不夺"]
        out.update(guard=["and",*signs],basis=BASIS["脉色俱不夺","脉色俱夺"])
    if k in _RECOVERY:
        require("下利後脈絕，手足厥冷，晬時脈還，手足溫者生，脈不還者死。" in loc["text"],k)
        extra=["手足温"] if _RECOVERY[k]=="脉还" else []
        out.update(guard=["and",*_PRIOR,_RECOVERY[k],*extra],time=dict(op="at",event="晬",scope="episode"),
                   time_role="guard",basis=BASIS["脉不还","脉还"])
        out["bind"].update(prior_context=list(_PRIOR),same_course=True)
    return out


def verify(g,research):
    from global_math import freeze
    from global_program import norm,phase
    require(set(BIND)==set(NOTES) and len(BASIS)==24,"脉形色候裁读遗漏")
    p=g["program"]
    locs={l["key"]:l for l in research["locations"]}
    def form(k):return g["formulae"][g["citations"][k]["formula"]]
    def rows(k):
        for j in g["citations"][k]["laws"]:
            xs,_,role,src=p["laws"][j]
            if role=="direct" and src[k]&4:
                yield {(freeze(p["atoms"][abs(z)]),z>0) for z in xs}
    def obs(word,val=True):return (("observed",norm(word)),val)
    for (k,text),(name,polarity,*obj) in BIND.items():
        base,n=k.split("@")
        l=locs[base]
        i=l["items"][int(n)-1]
        require(k==i["id"] and l["text"][i["start"]:i["end"]]==i["quote"],k)
        expected=(("observed_on",obj[0],norm(name)),polarity) if obj else obs(name,polarity)
        bodies=list(rows(k))
        require(any(expected in b for b in bodies) and all(obs(text) not in b for b in bodies
                if expected!=obs(text)),(k,text))
        if k not in ("WB02A.4@7","SW19.49@3"):
            require(all((expected[0],not polarity) not in b for b in bodies),(k,"正反颠倒"))
    for k,word in _RECOVERY.items():
        f=form(k)
        b,=rows(k)
        require(f["time"]==dict(op="at",event="晬",scope="episode") and f["time_role"]=="guard"
                and (("time",phase(f["time"])),True) in b,k)
        require(all((("history","same_course",w),True) in b and obs(w) not in b for w in _PRIOR)
                and (obs("手足温") in b)==(word=="脉还") and obs("晬时脉还",word=="脉还") in b,k)
    for k in ("JG17B.3@2","SH12B.24@2"):
        require(all(obs("晬时脉还",False) not in b for b in rows(k)),k)
    for k,truth in (("SW17.32@4",True),("SW17.32@5",False)):
        b,=rows(k)
        require({obs("脉夺",truth),obs("色夺",truth)}<=b,k)
    def signs(k,a,b):
        return {(obs(a) in row,obs(b) in row) for row in rows(k)
                if any(obs(a,t) in row for t in (False,True)) and any(obs(b,t) in row for t in (False,True))}
    require(signs("WB02A.4@7","来粗","去粗")=={(True,False),(False,True),(False,False)},"来去缺一不作皆不粗")
    require(all(obs("色不青") not in b and obs("色青",False) not in b
                for b in rows("SW17.17@5")),"爪色误作肝脉诊色")
    for k in ("LS37.7@38","LS37.7@39","WB01D.25@2","WB01D.25@3"):
        f=form(k)
        require(f["time_role"] in ("history","guard") and f["time"]["op"]=="after" and
                all((("time",phase(f["time"])),True) in b for b in rows(k)),k)
    for k in ("WB02A.29@1","WB02A.29@3","WB02A.29@4","WB02A.30@2","WB02A.30@5"):
        require(form(k)["subject"][1]=="阳明温病" and all({obs("下利"),obs("谵语")}<=b for b in rows(k)),k)
