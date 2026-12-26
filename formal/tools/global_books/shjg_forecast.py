"""仲景两书。分清当前作出的预期、当时的判断、条件后果和实际病程。
沿用旧分项的肯否与说话层。预测不引入个体结局，明言的必然性不降为可能。
"""
from global_ledger import require

# 旧参数表按“转归”等关系配了统一的 expectation 模板。逐组回查实际所指。
# 前两列为本项的参数用途和语气。只有后件确属预断的，才调整外层强度。
_GROUPS=(
    ("account","actual","可治、难治、不治、可救及危殆是对当前病势的判断，不记作已经治愈、死亡或已实施治疗。",
     "SH01.36@3 SH01.40@5 SH02.13@2 SH02.18@13 SH02.19@12 SH02.22@3 SH02.33@2 SH02.37@3 "
     "SH03.17@7 SH06D.21@17 SH07B.7@7 SH08C.13@5 SH11A.9@1 SH11A.10@1 SH11A.15@4 "
     "SH11A.16@1 SH12B.13@1 SH13.5@5 SH20.23@16 SH20.23@17"),
    ("account","actual","易愈、难差指难易，虽困无苦、剧各为本支病势判断。不给实际愈日。",
     "SH02.23@6 SH07B.7@8 SH15.13@1 SH20.10@3 SH20.10@4"),
    ("account","actual","未欲解是本时所见的病势，保留本分项对欲解的否定或未欲解的原词。",
     "SH05B.27@12 SH06C.2@1"),
    ("observation","actual","此处明断已解、尚未解或此前处置后未愈。保留本时肯否，不改作将来预期。",
     "SH06A.21@1 SH06A.39@1 SH06D.1@2 SH07A.12@5 SH07A.41@1 SH08C.1@9 SH08D.24@1 "
     "SH09.5@1 SH12A.3@2"),
    ("expectation","forecast","绝脉后决死为明确的预断，余命之期仍待推算。决字的断定力只及此断，不是已记死亡。",
     "SH02.22@4"),
    ("clinical_time","actual","若计其余命时按月节相克推期，未指定某人的死期。",
     "SH02.22@5"),
    ("event_change","actual","有汗而解接烦之后。必当先烦的强度由前一分项另给，不能把必字跨项改作必愈。",
     "SH06D.29@14"),
    ("procedure","actual","理中汤法下多还用术，恢复的是方中药味，不是患者康复。",
     "SH13.13@23"),
    ("event_effect","actual","各有所得者愈是本条的条件判断，保留得其所宜的限制。",
     "JG01B.17@1"),
    ("observation","typical","喜盗汗论易见。《金匮玉函要略辑义》录赵本作善，未说本次已经盗汗。",
     "JG06.19@1"),
    ("event_change","actual","复还止、须臾复止各属所述发作经过，不作疾病已经痊愈。",
     "JG08.2@9 JG19.18@7"),
    ("account","actual","以小便利、腹中温为知是本方的合取判据。任见一项不能据此推出另一项已经出现。",
     "JG13.18@10 JG13.18@11"),
    ("event_change","actual","转成或久成的判断依各条的经过和时相。未另补必然词或改作自愈预期。",
     "JG14A.3@7 JG15.10@1 JG15.20@7 JG17A.6@4 JG22.16@2 JG22.16@3"),
    ("event_effect","actual","汗出、发汗、吐、下或利其不利处分别是本支后果的前提。保留原断言，不由发出建议推得已施治。",
     "JG14A.3@11 JG14A.5@6 JG14A.8@4 JG14B.1@3 JG14B.20@4 JG15.9@1 JG17A.10@3 "
     "JG17B.20@2 JG22.5@7 JG22.48@8"),
    ("expectation","expected","若小便自利及汗出者，自当愈。取答语对两候同见的预期，不把问中小便不利改为自利。",
     "JG14A.17@3"),
    ("expectation","expected","下吐史与后来的拟治分段。喘自差是论咳止后所期，不由前段曾有小差改写成本次已经喘止。",
     "JG14B.5@32"),
    ("expectation","expected","黄疸治之十日以上瘥是疗后所期。心典并列反剧分支，日数限结果而非一次已愈记录。",
     "JG15.14@2"),
    ("account","actual","是候也指服后所察二便颜色。保留各指标与合参要求，不由方名推出现已见到该颜色。",
     "JG15.23@7 JG15.23@8 JG15.23@9"),
    ("event_effect","actual","脓尽自愈限本例后时点脓尽。保留正文条件性断言，不由有痈脓推出已愈。",
     "JG17A.2@2"),
    ("account","actual","解是按所列观察作出的当时判断。保留有无与水后不复呕的两读和先后方向。",
     "JG17A.25@1"),
    ("expectation","expected","依 JG17B.branches 与《金匮要略心典》四条连读，脉证为判断依据，今自愈为预期。"
     "今限定作判断的时相，另设脉紧、不差须另有证据。",
     "JG17B.4@1 JG17B.5@1 JG17B.6@1"),
    ("expectation","expected","脉反弦须合发热身汗。心典将这一支与脉数微热汗出对读为欲愈之候。原句没有今字。",
     "JG17B.7@1"),
    ("event_effect","actual","明言必郁冒、必微热各有分项。汗出而解依本支汗出，不额外给必字。",
     "JG17B.11@6"),
    ("account","actual","遍身微似汗为桂枝汤服后的评价指标。实际一服汗出且病瘥才进入停后服分支。",
     "JG17B.17@14"),
    ("event_effect","actual","小便微利则愈与本段食后谵语至夜即愈各守原条件和所指，后者只及谵语。",
     "JG20.33@9 JG21.15@10"),
)
_REVIEW={k:(t,mode,basis) for t,mode,basis,keys in _GROUPS for k in keys.split()}
_SH=("SH12B.22@1","SH12B.23@1","SH12B.29@1")
_JG=("JG17B.4@1","JG17B.5@1","JG17B.6@1")
_NOW=_SH+_JG
_LATER=("SH12B.29@2","JG17B.6@3")
_CAUSE="JG17B.6@4"
_SIGNS=("小便利","腹中温")

def _params(t,s,v):
    fields={"account":("judge","judgment"),"observation":("bearer","finding"),
            "clinical_time":("condition","time"),"event_change":("origin","outcome"),
            "procedure":("target","step"),"event_effect":("antecedent","consequence"),
            "expectation":("bearer","predicted")}
    x,y=fields[t]
    return {"type":t,x:s,y:v}


def bind(loc,it,out):
    k=it["id"]
    if k not in _REVIEW and k not in _SH and k not in _LATER and k!=_CAUSE:return out
    a=out.setdefault("bind",{})
    old=out.get("strength",{"推测":"possible"}.get(it["mode"],"actual"))
    a["previous_strength"]=old
    if k in _REVIEW:
        t,strength,reason=_REVIEW[k]
        before=a.get("parameters")
        require(old=="actual" and before and before["type"]=="expectation",("旧判读待复核",k,old,before))
        if t!="expectation":
            a["previous_parameters"]=before
            a["parameters"]=_params(t,before["bearer"],before["predicted"])
    elif k in _SH:
        strength="expected"
        reason="依 SH12B.conditions，今自愈作本次预期。第361、367条旧分项仍作推测保存，后支复紧和不差各有条件。"
    elif k==_CAUSE:
        require(it["subject"]=="圊脓血" and it["object"]=="有热" and
                "設不差，必圊膿血，以有熱故也。" in loc["text"],k)
        strength=old
        reason="依 JG17B.branches，同一受诊者下利、脉数而渴，另设后来不差，才在本支解释圊脓血之因。"
        reason+=" “以有熱故也”不作实测发热，不由圊脓血一项推及任意病人。"
        out.update(subject="病人",conditions=["下利","脉数","渴","不差"])
        a.update(appraisal_target=it["subject"],previous_subject=it["subject"],
                 previous_conditions=list(it["conditions"]),subject_variable="patient",
                 assessment_stage="follow_up",direction="forward")
    else:
        strength=old
        reason="设不差是本病程的后来条件，未记自愈不能替代它。必字只落在该条件下的预断，清、圊依分书原词。"
        a.update(forecast_strength="necessary",assessment_stage="follow_up",requires_follow_up="不差")
    if k in _NOW:
        require("今自愈" in it["quote"] and it["object"]=="自愈",k)
        a.update(previous_time_role="guard" if k in _JG else None,assessment_stage="今")
        reason+=" 心典1088–1089另作令，金鉴金匮注1470论病当自愈而不愈。今保留为预期时相，不增加一个需先观察到的今。"
        out.update(time=dict(op="phase",phase="今",scope="course"),time_role="result")
        if k=="SH12B.23@1":
            require("下利脈數" in it["quote"] and "数" in it["conditions"],k)
            a["previous_conditions"]=list(it["conditions"])
            out["conditions"]=["脉数" if x=="数" else x for x in it["conditions"]]
            reason+=" 脉数与复紧支同取本条脉候。"
    if k=="SH02.22@4":a["forecast_strength"]="necessary"
    if k in ("JG13.18@10","JG13.18@11"):
        a.update(criterion=list(_SIGNS),previous_conditions=list(it["conditions"]))
        out.update(conditions=list(_SIGNS),predicate="assessment")
    if k in ("JG15.23@7","JG15.23@8","JG15.23@9","JG17B.17@14"):
        out["predicate"]="assessment"
        a["criterion"]=["遍身微似汗"] if k=="JG17B.17@14" else ["小便正黄","大便正黑"]
    if k=="SH13.13@23":a.update(material="术",operation="restore")
    out["strength"]=strength
    out["basis"]=" ".join(filter(None,(out.get("basis"),reason)))
    return out

# 仅据已有书页。今、令保留两读。成注和心典的释义不移入底本。
_WITNESSES=(
    ("註解傷寒論",198,"此皆不治，決死也。若計其餘命"),
    ("註解傷寒論",1581,"脈弱者，陽氣得復也，今必自愈。"),
    ("註解傷寒論",1583,"設復脈緊，陰氣猶勝，故云未解。"),
    ("傷寒論輯義",1366,"下利有微熱而渴。脈弱者。令自愈。（令。成本。作今。玉函無。）"),
    ("金匱玉函要略輯義",579,"喜盜汗也。（喜。趙本。作善。"),
    ("金匱要略心典",760,"以小便利。腹中溫為知。"),
    ("金匱要略心典",803,"若小便自利。及汗出者。自當愈。"),
    ("金匱要略心典",816,"當先攻擊沖氣令止。乃治咳。咳止其喘自瘥。"),
    ("金匱玉函要略輯義",1813,"故治之十日以上。即當瘥。"),
    ("金匱要略心典",1089,"微熱汗出者。氣方振而勢外達。亦為欲愈之候。"),
    ("金匱要略心典",1089,"若與發熱身汗並見。則弦亦陽也。與脈數有微熱汗出正同。故愈。"),
    ("金匱要略心典",1088,"下利脈數而渴者。令自愈。設不瘥。必圊膿血。以有熱故也。"),
    ("醫宗金鑑·訂正仲景全書金匱要略註",1470,"病當自愈而不愈之義也。"),
    ("醫宗金鑑·訂正仲景全書金匱要略註",1470,"仍然是裏熱未除也，故圊膿血。"),
)


def gains(research,read,overrides):
    from outline import FORMAL
    loc=next(l for l in research["locations"] if l["key"]=="JG17B.6")
    it=loc["items"][3]
    require(it["id"]==_CAUSE and loc["text"][it["start"]:it["end"]]==it["quote"] and
            read(_CAUSE)["args"]["appraisal_target"]=="圊脓血",_CAUSE)
    pages={}
    evidence=[]
    why="本次下利、脉数而渴，明设后来不差。补入同一受诊者后，保留必圊脓血的预断及原文的有热解释。"
    for title,n,quote in _WITNESSES:
        if title not in pages:
            pages[title]=(FORMAL/".lake"/"tmp"/"library"/(title+".txt")).read_text(encoding="utf-8").splitlines()
        text=pages[title][n-1]
        require(quote in text,(title,n,quote))
        if n in (1088,1470):
            evidence.append(dict(archive=title,line=n,quote=quote,start=text.index(quote),scope=why))
    return {_CAUSE:dict(line=loc["line"],chapter=loc["chapter"],clause=loc["clause"],
                       quote=it["quote"],scope=why,evidence=evidence)}


def verify(g,research):
    """对读旧题、原句和书证。在完整有据规则中分别给下利本证和后来的不差。"""
    from global_math import freeze
    from global_program import norm,phase,sign,content,TOPIC,ordered_codes
    from global_solver_trials import _solve,_audit
    c=g["citations"]
    p=g["program"]
    keys=set(_REVIEW)|set(_NOW)|set(_LATER)|{_CAUSE}
    sources={it["id"]:it for l in research["locations"] for it in l["items"]
             if it["id"] in keys and l["text"][it["start"]:it["end"]]==it["quote"]}
    require(set(sources)==keys and len(_REVIEW)==78,"仲景转归与预期核验清单")
    legacy={f["id"]:f["premises"] for s in research["studies"] for f in s["findings"]
            if f["id"] in ("SH12B.conditions","JG17B.branches")}
    require(any("预期自愈与后续不差按不同阶段分开" in t for t in legacy["SH12B.conditions"])
            and any("今自愈作预期，不差作后来条件" in t for t in legacy["JG17B.branches"]),
            "自愈与设不差的旧题依据")
    def read(k):
        return g["formulae"][c[k]["formula"]]
    gains(research,read,g["parameters"])
    def direct(k):
        return [j for j in c[k].get("laws",()) if p["laws"][j][2]=="direct" and p["laws"][j][3][k]&4]
    def rule(k):
        j,=direct(k)
        return p["laws"][j]
    for k,it in sources.items():
        f=read(k)
        a=f["args"]
        old="possible" if k in _SH[1:] else ("necessary" if k==_LATER[0] else "expected") if k in _LATER else "actual"
        require(a["previous_strength"]==old and f["mode"]==it["mode"],("旧语气与原分项",k))
        if k in _REVIEW:
            t,strength,reason=_REVIEW[k]
            before=a.get("previous_parameters",a["parameters"])
            require(before==_params("expectation",it["subject"],it["object"]) and
                    a["parameters"]==_params(t,it["subject"],it["object"]) and
                    f["strength"]==strength and reason in c[k]["basis"],("转归层次或旧实参",k))
        if k in _NOW:
            require("今自愈" in it["quote"] and f["strength"]=="expected" and
                    f["time"]==dict(op="phase",phase="今",scope="course") and f["time_role"]=="result" and
                    a["previous_time_role"]==("guard" if k in _JG else None),("今字作用域",k))
            if k in _SH[1:]:
                require(c[k]["use"]=="conjecture" and not direct(k),("推测误作已采纳",k))
                continue
        js=direct(k)
        require(js and c[k]["use"]=="rule",("失去已启用规则",k))
        for j in js:
            body,y=p["laws"][j][:2]
            term=freeze(p["atoms"][abs(y)])
            require((y<0)==(it["mode"]=="否定") and term==freeze(content(k,f)),("后件肯否或语气",k))
            if k in _NOW:
                require(term[0]=="expected" and term[-1]==phase(f["time"]) and
                        not any(p["atoms"][abs(z)][0]=="time" for z in body),("今用作病程输入",k))
            if k in _LATER:
                require(f["strength"]==old and a["requires_follow_up"]=="不差"
                        and term[:2]==("forecast","necessary") and
                        term[4]==("清脓血" if k==_LATER[0] else "必圊脓血"),("必字或清圊错并",k))
    # 原文明确的已然、未解、判断及必然不因参数中有“转归”二字而同改。
    for m,ks in (("actual","SH06A.21@1 SH07A.12@5 SH08D.24@1 SH12B.23@2 JG17B.5@3 JG17B.11@6"),
                 ("necessary","SH06B.4@1 SH06D.29@13 SH12B.29@2 JG22.3@8"),
                 ("hypothesis","JG17B.5@2 JG17B.6@2"),("typical","JG06.19@1")):
        for k in ks.split():require(read(k)["strength"]==m,("过度改弱或误作实见",k))
    require(read("JG17A.25@1")["when"]==["and","病在膈上","后思水","与水后不复呕"]
            and g["parameters"]["JG17A.25@1"]["original"]["when"]==["and","病在膈上","后思水"],
            "保留与水后是否复呕的异读")
    require(read("JG15.14@2")["time"]["start"]==10 and read("JG15.14@2")["time_role"]=="result",
            "治之十日以上")
    require(read("SH13.13@23")["args"]["material"]=="术" and
            read("SH13.13@23")["when"]==["and","下多"],"还用术非康复")
    for k in ("JG13.18@10","JG13.18@11"):
        require(read(k)["when"]==["and",*_SIGNS] and read(k)["predicate"]=="assessment"
                and read(k)["args"]["previous_conditions"]==sources[k]["conditions"],("本方为知",k))
    for k in ("JG15.23@7","JG15.23@8","JG15.23@9","JG17B.17@14"):
        require(read(k)["predicate"]=="assessment" and read(k)["args"]["criterion"],("方后所察",k))
    # 由词和极性重新取码，不由已编译的输入列反推必要条件。
    codes={freeze(t):i for i,t in enumerate(p["atoms"]) if i}
    def observed(w):
        atom,pos=sign(w)
        return codes[atom] if pos else -codes[atom]
    patient=codes[TOPIC]
    weak={observed(w) for w in ["下利","微热","渴","脉弱"]}
    sweat={observed(w) for w in ["下利","脉数","微热","汗出"]}
    thirst={observed(w) for w in ["下利","脉数","渴"]}
    later=thirst|{observed("不差")}
    require(observed("不差")==-observed("差") and
            all(set(rule(k)[0])==x for k,x in zip(_JG,(weak,sweat,thirst))) and
            set(rule(_SH[0])[0])==weak|{patient} and
            read(_SH[1])["when"]==["and","下利","脉数","微热","汗出"] and
            read(_SH[2])["when"]==["and","下利","数","渴"],"六处下利条件")
    require(set(rule(_LATER[0])[0])==later|{patient} and set(rule(_LATER[1])[0])==later and
            set(rule(_CAUSE)[0])==later|{patient} and
            freeze(p["atoms"][rule(_CAUSE)[1]])==("actual","病因","$patient","有热",("of","圊脓血"))
            and read(_CAUSE)["args"]["previous_subject"]=="圊脓血","病因说明误作任意所见")
    fixed=set(g["instantiation"]["profiles"]["joint"]["shared"]["forced_or_selected"])
    tests=[weak,sweat,thirst,later,thirst|{observed("差")},sweat|{observed("复紧")}]
    tests.extend(later-{x} for x in sorted(later))
    checks=[list(ordered_codes(xs|{patient}|fixed)) for xs in tests]
    active=g["profiles"]["joint"]["active"]
    result=_solve(p,active,checks)
    _audit(p,active,dict(result,inputs=checks))
    require(not result["bad"],"预断和后来不差不能借冲突通过")
    for facts,model in zip(tests,result["model"]):
        truth=set(model)
        for k in (*_LATER,_CAUSE):
            require((rule(k)[1] in truth)==(later<=facts),("不差或其他条件缺失",k,facts))
        if thirst<=facts:
            require(rule(_JG[-1])[1] in truth,"后支不能抹去本时所期")
        if not observed("不差") in facts:
            require(observed("不差") not in truth,"未记自愈误作明言不差")
        if facts==weak:require(rule(_SH[0])[1] in truth and rule(_JG[0])[1] in truth,"微热渴脉弱")
        if facts==sweat:require(rule(_JG[1])[1] in truth and rule("SH12B.23@2")[1] not in truth,"复紧另证")
        if observed("复紧") in facts:
            require(rule("SH12B.23@2")[1] in truth and rule(_JG[1])[1] in truth,"复紧与先前预期可并存")
        require(not any(p["atoms"][abs(a)][0]=="actual" and "自愈" in p["atoms"][abs(a)]
                        for a in model),"本次自愈预期误作已然")
    return True
