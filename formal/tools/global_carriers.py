"""从数学论元和分书校读补足诊次的绑定。只在有人的判断上落实人和病程。
无从落到具体病者的其余实体另作压力对照，不能把这个对照说成患者事实。
"""
from collections import defaultdict,Counter
from global_ledger import require
from outline import FORMAL
from global_books import ls_binding,lsnj_condition_scope

# 方本能确定药列，不能确定服用者。以下条件限制的是原料、方名、制备和供药，
# 不用它们自行产生一个人的观察或给药史。保留这些条件在本方的实际前件里。
_PREPARATION={
    "LS04.23":"已干 巾寒","LS71.2":"半夏汤方","LS81.3":"败疵方",
    "SH06B.26":"水面五六千珠相逐","SH11B.20":"桃花汤","SH11B.51":"无胆",
    "SH13.20":"无猪胆","SH22.67":"无猪胆","JG04.6":"酒尽一半",
    "JG10.48":"加生姜","JG18.16":"前三物 风寒","JG19.22":"饭熟",
    "JG21.35":"加地黄与阿胶 加阿胶 无当归 无生姜",
    "JG23.4":"三小贴分别服 药滓合煮另成一服","JG23.44":"卒无汤 道路穷 得热物",
    "JG24.129":"紫苏子汁","WB01A.19":"香气大出","WB01C.24":"汁欲凝",
    "WB01H.6":"药气味俱轻","WB02K.19":"加陈仓米",
    "WB05C.14":"代人参 力不能备鹿茸 力绵"
}


def bind_recipe(loc,it,f):
    """原式仍在同一制本上取值。问本次加减、服法或服后的反应才同时绑定人和病程。"""
    from global_math import normal_forms
    if f["frame"]!="recipe":return
    a=f["args"]
    terms={term for field in ("when","unless") for group in normal_forms(f[field]) for term,_ in group}
    terms.difference_update((f["subject"][1],a.get("prescription")))
    terms.difference_update(_PREPARATION.get(loc["key"],"").split())
    t=f["time"] or {}
    dosing=(f["time_role"] in ("guard","history","step") and
        (t.get("event") in ("服","服用","饮","饮粥","饮热稀粥","得快下","快下利") or
         it["time"] in ("初服","一服","二服","复服","数服后","三服尽","服后须臾","服后如食顷",
                        "服后食顷","服已","下咽即","快下利后","得快下后","初服二十日","服后","每服","服用时")))
    reaction=any(b[0]=="prescription" for b in a.get("observation_bearers",{}).values())
    if not (terms or dosing or a.get("shared_episode") or a.get("dose_event_required")):return
    a["patient_frame"]="decision"
    if dosing or reaction:a["dose_event_required"]=True
    a["clinical_terms"]=sorted(terms)

# 显式观察或按本段正反判断限定。储存实参类型，不调整原量词或行动语气。
_EVENTS={
    "SW05.10@21":"同一人喜怒、寒暑与生不固的因果判断。",
    "SW50.39@29":"同一风病病程及其汗出寒热条件。",
    "SW60.21@3":"上下溢于皮肤所成胕肿属当前病例。",
    "SW62.46@4":"阴阳匀平、九候若一是同一人的诊察。",
    "LS60.3@1":"病初是否营不足、卫有余须同一次考察。",
    "SH05B.48@1":"反与桂枝是对已作处置的评价。",
    "SH15.21@2":"设利的评价与本例病人的回答同次。",
    "SH08B.2@1":"手足自温与浮缓同见，转属日次另列。",
    "SH10.8@1":"手足自温与浮缓同见，不据此判为本次已经下利。",
    "SH09.4@1":"本次的伤寒、弦细与头痛发热。",
    "WB02B.25@11":"说明前条无汗而脉不浮而数的方例所用之法。",
    "WB02B.25@12":"区分同一证候取其法与用其方。",
    "WB03A.26@2":"下后便溏甚的次数是观察的一部分。",
    "WB03F.27@12":"所述自汗脉数的减味条件。",
    "WB03F.27@13":"所述自汗脉数的减味条件。",
    "WB06C.4@40":"兼风有汗的柔痉分支。",
}
_AUTHORS={"医者","叶氏","古人","近时医者","识伤寒者","吴瑭"}


def attach(k,f):
    from global_class_keys import OBSERVED_SUBJECT,DIAGNOSIS
    from global_people import AFFIRMS,DENIES
    if f["frame"]!="entity":return
    a=f["args"]
    if a.get("scope") in ("course","episode"):
        frame,reason=a["scope"],"原命题明确给出病程或发作范围。"
    elif k in _EVENTS:frame,reason="episode",_EVENTS[k]
    elif k in OBSERVED_SUBJECT:
        frame="decision" if f["predicate"]=="prescribed" else "episode"
        reason="同一受诊者的实见条件限定该方的使用。" if frame=="decision" else "主体已确认为本次诊察实际所见。"
    elif k in AFFIRMS or k in DENIES or k in DIAGNOSIS:
        frame,reason="episode","平人、现病或十六难假令诊察，保留得脉、脉象与诊断的方向。"
    elif (f["predicate"] in ("assessment","diagnosis","prescribed") and f["when"]!=["and"] and
          f["subject"][1] not in _AUTHORS|{"五气不当位"}):
        frame="decision" if f["predicate"]=="prescribed" else "episode"
        reason="带条件的方证或诊断所指为同一病者。本项若属转述，仍不自动采信。"
    else:return
    f["frame"]=frame
    a["binding_scope"]=reason


def gains(research,read,overrides):
    """只判读补入同一人后实际获得的规则。不同发作及取脉点另需证据。"""
    rows={s["key"]:s for s in research["locations"]}
    refs={}
    pages={}
    def add(loc,positions,reason,quotes):
        evidence=[]
        for title,line,part in quotes:
            if title not in pages:
                pages[title]=(FORMAL/".lake"/"tmp"/"library"/(title+".txt")).read_text(encoding="utf-8").splitlines()
            raw=pages[title][line-1]
            require(part in raw,(title,line,part))
            evidence.append(dict(archive=title,line=line,start=raw.index(part),quote=part,scope=reason))
        l=rows[loc]
        for n in positions:
            k=loc+"@"+str(n)
            it=l["items"][n-1]
            require(it["id"]==k and it["quote"]==l["text"][it["start"]:it["end"]],k)
            refs[k]=dict(line=l["line"],chapter=l["chapter"],clause=l["clause"],scope=reason,
                         quote=it["quote"],evidence=evidence)
    add("SW46.40",[2],"本答与前问合取尺脉数甚、筋急而见。是人腹必急为所断，未把腹急填回所问。",
        [("素問識",1967,"其尺脈數甚者。蓋尺裡以候腹中。")])
    add("SH06A.46",[1,2],"同诊另明给浮且数，第52条的可汗与宜方独立生效。不可只因兼名含浮便取得这两项。",
        [("註解傷寒論",612,"脈浮而數者，可發汗，宜麻黃湯。"),
         ("金匱要略心典",500,"病腹滿。發熱十日。脈浮而數。飲食如故。")])
    add("SH10.7",range(1,5),"同次自利并明言不渴可分别援引两书的判断。病机、宜温及四逆辈均据仲景本条，不由吴氏一个太阴名推出。",
        [("註解傷寒論",1307,"自利不渴者，屬太陰，以其臟有寒故也，當溫之。宜服四逆輩。"),
         ("溫病條辨_1",869,"自利不渴者屬太陰，甚則噦")])
    add("SH10.3",range(1,6),"第277条归太阴后能用本书提纲。提纲中的判断不能直接改成患者逐项报告，也未补入若下之的事件。",
        [("註解傷寒論",1299,"太陰之為病，腹滿而吐，食不下，自利益甚，時腹自痛。")])
    add("SH10.5",[1],"时间限定欲解之时，不能推出此人已经病愈。",
        [("註解傷寒論",1303,"太陰病欲解時，從亥至醜上。")])
    add("SH12B.32",[1],"下利清谷、里寒外热、汗出而厥合取。两书均举通脉四逆汤，不能只取方名互传其他规定。",
        [("註解傷寒論",1602,"下利清穀，裡寒外熱，汗出而厥者，通脈四逆湯主之。"),
         ("金匱要略心典",1130,"下利清穀。裡寒外熱。汗出而厥。通脈四逆湯主之。")])
    add("JG07.36",[1,2],"第7.12条与附方所引《外台》同列八候，所判肺痈可共用。桔梗汤的根据仍在本条，不能由桔梗白散之名推出。",
        [("金匱要略心典",375,"咳而胸滿振寒。脈數。咽乾不渴。時出濁唾腥臭。久久吐膿如米粥者。為肺癰。桔梗湯主之。")])
    add("JG07.59",[4],"《外台》引方的八候已齐，可与第7.12条共用诊断。引方本身的主治仍要指定制本。",
        [("金匱要略心典",401,"外臺桔梗白散　治咳而胸滿振寒。脈數。咽乾不渴。時出濁唾腥臭。久久吐膿如米粥者。為肺癰。")])
    add("JG07.62",[4],"《千金》以咳、微热、烦满、胸中甲错另判肺痈。未给齐第7.12条的八候，不能只由此同名取得桔梗汤。",
        [("金匱要略心典",404,"千金葦莖湯　治咳有微熱。煩滿。胸中甲錯。是為肺癰。")])
    add("JG12B.65",[1],"第12.39条的麻黄应纳支已具同一病程加半夏后、水去、呕止、形肿四项。补明受诊者即可接杏仁。该支试给的无遂痹不是杏仁的条件，原文另以遂痹说明不纳麻黄。",
        [("金匱要略心典",713,"嘔者復內半夏以去其水。"),
         ("金匱要略心典",718,"水去嘔止。其人形腫者。加杏仁主之。其證應內麻黃。以其人遂痹。故不內之。"),
         ("金匱玉函要略輯義",1502,"以其人遂痹。即前手足痹也。")])
    add("SH08E.5",[1],"第237条所说本有久瘀血，是对阳明证而喜忘的解释。同一受诊者具此两项，首句即判必有蓄血。无需先从后文取得久瘀血、便色或用方。",
        [("註解傷寒論",1207,"陽明證，其人喜忘者，必有蓄血。所以然者，本有久瘀血，故令喜忘，"),
         ("註解傷寒論",1208,"血並於下，亂而喜忘，此下本有久瘀血，所以喜忘也。")])
    add("SH12B.22",[1],"《金匮》第17.27条给齐本次下利、微热、渴、脉弱，四候齐备可接第360条。今是作此预期的时相，另本作令。这里未证实后来已经痊愈。",
        [("註解傷寒論",1580,"下利，有微熱而渴，脈弱者，今自愈。"),
         ("金匱要略心典",1089,"微熱而渴者。胃陽復也。脈弱者。邪氣衰也。正復邪衰。故令自愈。"),
         ("傷寒論輯義",1366,"下利有微熱而渴。脈弱者。令自愈。（令。成本。作今。玉函無。）")])
    add("SH12B.29",[2,3],"《金匮》第17.29条设不差支已给下利、脉数、渴和明确不差，故同人可接第367条的必清脓血及有热之释。未说自愈不等于明言不差。两书原字清、圊各存，不以病机解释反推全部前件。",
        [("註解傷寒論",1596,"下利，脈數而渴者，今自愈；設不瘥，必清膿血，以有熱故也。"),
         ("金匱要略心典",1088,"下利脈數而渴者。令自愈。設不瘥。必圊膿血。以有熱故也。"),
         ("傷寒論輯義",1388,"而不愈者必熱勢向盛。")])
    add("SH12B.33",[1],"《金匮》第17.43条和第371条同举热利下重。热利为本例病类，下重是另须给出的所见。两者齐备才接第371条的白头翁汤建议，不据方名反推证候或已经服用。",
        [("註解傷寒論",1604,"熱利下重者，白頭翁湯主之。"),
         ("金匱要略心典",1120,"熱利下重者。白頭翁湯主之。")])
    add("SH12B.30",[1,2],"第368条与《金匮》第17.35条同叙下利后脉绝、手足厥冷。晬时复诊，生支另需手足温，不把灸后不还或未知当作本支的明否。",
        [("註解傷寒論",1598,"下利後脈絕，手足厥冷，晬時脈還，手足溫者生，脈不還者死。"),
         ("金匱要略心典",1099,"下利後脈絕。手足厥冷。晬時脈還。手足溫者生。脈不還者死。")])
    add("SH17.11",[1],"《金匮》第10.24条的吐法支和瓜蒂散支都已给宿食及其位在上脘。辨可吐篇据同一人、同一部位接当吐之。仅有宿食不够，方名另据《金匮》，未将当吐当作已吐。",
        [("註解傷寒論",1761,"宿食在中下脘者，則宜下；宿食在上脘，則當吐。"),
         ("金匱要略心典",565,"宿食在上脘。當吐之。宜瓜蒂散。"),
         ("金匱要略心典",566,"食在上脘者。則不當下而當吐。經云。其高者因而越之也。")])
    return refs


def _other(g,cfg):
    """所有剩余实体分支，即使不认作临床判断，也查同列另给一名受诊者有无新阻断。"""
    from global_clinical import PRIMARY
    from global_math import CONFIGS
    n=CONFIGS.index(cfg)
    p=g["program"]
    index={tuple(xs):i for i,xs in enumerate(p["inputs"])}
    old=set(g["clinical"]["profiles"][cfg]["columns"])
    other=set()
    for k,c in g["citations"].items():
        if c["use"]=="parameter":continue
        f=g["parameters"].get(k,{}).get("original" if not n else "selected",g["formulae"][c["formula"]])
        if f["frame"]!="entity":continue
        for j in c.get("laws",()):
            b,_,role,sources=p["laws"][j]
            if role in PRIMARY and sources[k]&(1<<n):other.add(index[tuple(b)])
    return sorted(other-old)


def build(g):
    from global_clinical import _compress
    from global_program import ordered_codes
    from global_math import CONFIGS
    from global_solver_trials import _solve
    p=g["program"];summary={}
    for cfg in CONFIGS:
        test=g["clinical"]["profiles"][cfg]
        columns=_other(g,cfg)
        scope=dict(columns=columns,topic=test["topic"],common=test["common"],extra=[])
        cases=[list(ordered_codes([*p["inputs"][i],scope["topic"],*scope["common"]])) for i in columns]
        run=g["profiles"][cfg]
        full=_solve(p,run["active"],cases,cfg)
        prior={row["input"] for row in run["bad"]}
        blocked={columns[row["input"]] for row in full["bad"]}
        require(prior.intersection(columns)<=blocked,"添加受诊者后冲突消失")
        summary[cfg]=dict(scope,deltas=_compress(g,cfg,scope,full),bad=full["bad"],added=sorted(blocked-prior))
    slots={k:g["formulae"][c["formula"]]["frame"] for k,c in g["citations"].items()
           if "binding_scope" in g["formulae"][c["formula"]]["args"]}
    citations=ls_binding.evidence()
    for k,records in lsnj_condition_scope.evidence().items():
        citations.setdefault(k,[]).extend(records)
    care={k:("dose_event" if f["args"].get("dose_event_required") else "decision")
          for k,c in g["citations"].items()
          if (f:=g["formulae"][c["formula"]])["args"].get("patient_frame")}
    return dict(slots=slots,counts=dict(Counter(slots.values())),profiles=summary,
                evidence=citations,clinical_recipes=care,
                scope="每份实体原前件额外并入受诊者标记，不把药材、书名、历法或纯分类表直接解释为患者。"
                      "这是比正文所选范围更宽的试验，不把试设条件下新增的结论写回原文。")


def verify(g):
    from global_clinical import unpack
    from global_solver_trials import _audit
    from global_instantiation import signature,environment
    rec=g["carrier_tests"]
    require(rec==build(g),"受诊者试验未覆盖所有其余实体")
    require("WB01F.16@3" in rec["clinical_recipes"] and
            rec["clinical_recipes"]["WB02B.43@4"]=="dose_event" and
            not set(rec["clinical_recipes"]).intersection({"SH06B.26@13","LS04.23@36","WB01C.24@3"}),
            "制法、临床加减、首服的作用域错置")
    for k,kind in rec["clinical_recipes"].items():
        f=g["formulae"][g["citations"][k]["formula"]]
        spec=signature(f)
        axes=["person","course","episode","time","decision"]
        if kind=="dose_event":axes.append(kind)
        require(spec["slots"]==["prescription","preparation",*axes],("制本或诊次缺失",k))
        point={a:0 for a in axes}
        for field in ("prescription","preparation"):
            point[field]=f["args"].get(field) or f["subject"][1]
        base=environment(f,point)[0]
        require(all(environment(f,{**point,a:1})[0]!=base for a in axes),("跨人、跨次或换剂后仍同一",k))
    for k,frame in {"LS66.3@1":"course","LS66.3@28":"course","LS60.3@1":"episode",
                    "WB02H.4@2":"episode","WB02H.4@3":"episode","JG14B.7@1":"decision",
                    "SW46.40@1":"episode","JG10.10@1":"decision"}.items():
        f=g["formulae"][g["citations"][k]["formula"]]
        require(f["frame"]==frame,("同一受诊者的实参遗漏",k))
    for cfg,r in rec["profiles"].items():
        block=unpack(g,cfg,r)
        _audit(g["program"],block["active"],block,cfg)
        require(not r["added"],("剩余实体中另有同人受阻，须逐项裁读",cfg,r["added"]))
    return True


def replay(g):
    from global_clinical import unpack
    from global_replay import invoke,emit
    jobs=[]
    for cfg,r in g["carrier_tests"]["profiles"].items():
        block=unpack(g,cfg,r)
        jobs.append((dict(g["program"],inputs=block["inputs"]),block,None))
    print(invoke(["--run","Replay.lean"],emit(jobs),len(jobs)),flush=True)
