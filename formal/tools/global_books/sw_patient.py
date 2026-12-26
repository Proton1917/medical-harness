"""《素问》受诊者、诊者及平人。以下只判已给条件下的适用范围，未反向补出观察。"""
from itertools import product
from global_ledger import require

# 本例“人”是诊察对象，限定该人的同一时点，不向一切同名病者或全年转移。
ENDPOINTS={"SW62.46@4":("SW17.39@5",)}
_TEXTS=[
 ("重廣補注黃帝內經素問","重广补注黄帝内经素问","奇病论·王注","動，謂齊其毒藥而擊動之，使其大下也。此一問答之義與〈腹中論〉同，以為奇病，故重出於此。"),
 ("黃帝素問直解","黄帝素问直解","腹中论","此伏梁之在氣分，不同於裹大膿血之伏梁也。"),
 ("黃帝內經太素","黄帝内经太素","伏梁病","此伏梁病，以風為本也。動，變發也。若有變發，可為水病。"),
 ("類經","类经","平人气象论","毛為秋脈屬金，春時得之，是為賊邪。以胃氣尚存，故至秋而後病。"),
 ("類經","类经","平人气象论","春脈毛甚，則木被金傷，故不必至秋，今即病矣。"),
 ("黃帝素問直解","黄帝素问直解","平人气象论","但毛無胃，則曰死脈。毛而有弦者，木氣乘金，至春木氣內虛，故曰春病。"),
 ("素問吳註","素问吴注","平人气象论","醫不病，則呼吸調勻，故能為病人平息以調脈，若醫者病寒，則呼吸遲，病人之脈類於數；醫者病熱，則呼吸疾，病人之脈類於遲，皆不足以調病人脈也。"),
 ("類經","类经","平人气象论","不病者其息勻，病者其息亂。醫者不病，故能為病人平息以調者，以其息勻也。"),
 ("黃帝素問直解","黄帝素问直解","调经论","陰陽勻平，則血氣調和，以充其形，既充其形，則形身之三部九候，上下若一，命曰平人。"),
 ("類經","类经","调经论","九候若一，則陰陽和，血氣勻，身安無病，故曰平人。"),
 ("類經","类经","三部九候论","脾主肌肉，為五臟之本。未有脾氣脫而能生者，故九候雖調亦死。"),
 ("類經","类经","平人气象论","脈得四時之順，曰病無他；脈反四時及不間臟，曰難已。"),
 ("類經","类经","平人气象论","春得弦，夏得鉤，秋得毛，冬得石，謂之順四時，雖曰有病，無他虞也。"),
 ("素問吳註","素问吴注","离合真邪论","人以候人，言手之三部候中身之疾也。"),
 ("類經","类经","疏五过论","飲食有膏粱藜藿之殊，居處有寒溫燥濕之異，因常知變，必詳問而察之。"),
]


def entries():
    for src,title,section,quote in _TEXTS:
        yield dict(scope="sw_patient",archive=src,title=title,section=section,quote=quote,
                   url="https://jicheng.tw/tcm/book/"+src+"/index.html",evidence="注文")


def gains(research,read,overrides):
    """两处问答均已限定在当次肿痛并见。允许同症支持命名，不用后件反推病名。"""
    rows={l["key"]:l for l in research["locations"] if l["book"]=="素问"}
    result={}
    signs=["身体髀股胫皆肿","环脐痛"]
    for question,answer in [("SW39.34","SW39.35"),("SW46.37","SW46.38")]:
        k=answer+"@1"
        q,a=rows[question],rows[answer]
        f=read(k)
        require("身體髀股䯒皆腫，環齊而痛" in q["text"].replace("、","") and
                f["subject"]==["patient","$patient"] and f["object"][1]=="伏梁" and
                f["when"]==["and",*signs] and f["unless"]==["or"] and k not in overrides,k)
        uses=[]
        for j in range(2,7):
            target=f"{answer}@{j}"
            g=read(target)
            require(g["subject"][1]=="伏梁" and g["when"]==["and",*signs]+(["动之"] if j==6 else []),target)
            uses.append(dict(item=target,when=g["when"],mode=g["mode"],target=g["object"][1]))
        require(uses[3]["mode"]=="禁" and uses[4]["target"]=="水溺涩",answer)
        result[k]=dict(book="素问",chapter=q["chapter"],lines=[q["line"],a["line"]],
                       question=q["text"],answer=a["text"],when=f["when"],label=f["object"][1],
                       within_scope=True,uses=uses,
                       basis="同一受诊者当次身体、髀、股、胫皆肿及环脐痛，足以命名此例伏梁。"
                             "后续分项的前件已含这两组所见，故可同取；不是由风根、禁令或动后结果反推病名。"
                             "禁动不表示已动，水溺涩须另给动之。两处重出不另计两个病例，亦不移用少腹有根、切按的后果。")
    return result


def _prognoses(read):
    result=[]
    for j,season in enumerate(("春","夏","长夏","秋","冬")):
        group=[]
        for n in range(3,6):
            k=f"SW17.{40+j}@{n+(4 if j==0 else 0)}"
            f=read(k)
            group.append(dict(item=k,when=f["when"],target=f["object"][1],
                              source_relation=f["args"].get("source_relation",f["relation"]),
                              strength=f["strength"],time=f["time"],time_role=f["time_role"]))
        result.append(dict(exam=season,death=group[0],later=group[1],present=group[2]))
    return result


def _roles(research,read):
    # 词按所在分项回查；“治病者”是施诊者，“病者”也可只是所问病类。
    result={}
    for l in research["locations"]:
        if l["book"]!="素问":continue
        for i in l["items"]:
            k=i["id"]
            f=read(k)
            s=f["subject"][1]
            if s=="人":
                if k=="SW25.45@10":role="三部诊候"
                elif k=="SW62.46@4":role="受诊者"
                elif k=="SW05.10@24" or k.startswith(("SW02.","SW03.14@","SW03.21@","SW03.22@")):
                    role="跨季或时令条件"
                elif k.startswith("SW05.21@"):role="年龄所论"
                elif f["when"]!=["and"] or f["time"]:role="另有适用条件"
                else:role="泛论及类比"
            elif s=="$patient":role="本问病者"
            elif s=="平人":role="问辞" if f["mode"]=="设问" else "平人参照"
            elif s in ("医者","医生","治病者"):role="诊治者"
            else:continue
            result.setdefault(role,[]).append(k)
    return result


def _exam(read):
    # 同一枚脉在同一计息区间的动数单值。诊者何人、受诊者何人另设。
    person=read("SW62.46@4")
    trials=[]
    for balanced,nine in product((False,True),repeat=2):
        supplied=[w for w,b in zip(("阴阳匀平","九候若一"),(balanced,nine)) if b]
        fires=set(person["when"][1:])<=set(supplied)
        models=[[normal,ill] for normal,ill in product((False,True),repeat=2)
                if (not fires or normal) and not (normal and ill)]
        trials.append(dict(supplied=supplied,fires=fires,models=models))
    persons=[]
    for same_person,same_time in product((False,True),repeat=2):
        # 左为医者不病，右为另有证据正在有病的受诊者。就诊身份本身不作已病证据。
        values=[[x,y] for x,y in product((False,True),repeat=2)
                if not x and y and (not (same_person and same_time) or x==y)]
        persons.append(dict(same_person=same_person,same_time=same_time,illness=values))
    # 一呼三动、一吸三动而躁、尺热，与平人参照在同一诊察情境使用。
    case=read("SW17.39@8")
    inputs=case["when"][1:]
    counts={"二次":2,"一呼三动":3,"一吸三动":3}
    baseline=[counts[read(k)["object"][1]] for k in ("SW17.39@1","SW17.39@2")]
    measured=[counts[w] for w in inputs[:2]]
    pulse=[]
    for omit in [None,*inputs]:
        given=[x for x in inputs if x!=omit]
        pulse.append(dict(omit=omit,observed=given,diagnosed=set(inputs)<=set(given)))
    return dict(normal_definition=["SW62.46@4","SW17.39@5"],columns=["平人","当下有病"],trials=trials,
                reading="以充其形按直解承阴阳匀平后血气充形，沿用本项两前件。另把充形作独立观察时，缺此项不能接到平人。",
                physician_patient=persons,reference="SW17.39@6",pulse_cases=pulse,
                comparison=dict(clinician=dict(ill=False,role="平息以调"),patient=dict(ill=True,role="受诊"),
                    reference_beats=baseline,patient_beats=measured,additional=inputs[2:],finding=case["object"][1],
                    common_count=[x for x,y in zip(baseline,measured) if x==y]),
                scope="医者息为计时之准，动数属于所诊的脉。平人两段各二动是比较基准，未要求医生当时也测得二动。"
                      "若把平人和病温例当成同一脉同一呼吸段，二动与三动不能同给。尺热未记时不能自动进入尺不热一支。")


def _decisions(read):
    # 限定“其可治者”按上问取作本组范围，不改原分项的主语和条件。
    f=read("SW19.80@3")
    needs=["本次可治",f["subject"][1],*f["when"][1:]]
    rows=[]
    for remove in [None,*needs,"同一病者","同次"]:
        given=[term for term in needs if term!=remove]
        linked=remove not in ("同一病者","同次")
        local=set(needs)<=set(given) and linked
        rows.append(dict(omit=remove,reported=given,linked=linked,applies=local,
                         advice=[f["object"][1]] if local else []))
    return dict(consultation=["SW75.29@1","SW75.30@1","SW12.25@3"],
                assess=["SW08.65@3","SW08.65@4","SW08.65@5"],
                before=["SW19.78@6","SW19.78@7"],special=["SW19.79@1","SW19.80@3"],rows=rows,
                witness=dict(doctor="诊者甲",patient="受诊者乙",stage="欲诊病",asked=False,
                             received_answer=False,history=None,intervention_done=False),
                scope="同一病者可先受问诊，再切循其脉。必问是对医者的要求，未据此断言已问、已答、曾贵后贱或饮食失节。"
                      "进入治病语境才合察其下、适其脉、观志意与病。身痛若来自他人或另一时点，不能与本次血病合取。"
                      "治其经络是本支所宜，不能反推已治，也不能反证未满足本支就一概禁治。")


def _season():
    # 明给患者有病。顺时之脉可以出现，只有另加“这项平即平人”才与已病相斥。
    rows=[]
    for sign in ("春胃微弦","脉顺四时","九候虽调"):
        for identify in (False,True):
            models=[[normal,ill] for normal,ill in product((False,True),repeat=2)
                    if ill and (not identify or normal) and not (normal and ill)]
            rows.append(dict(observation=sign,force_whole_person=identify,models=models))
    # 单独试给一个群体中有人温病的见证。两个位置不是对民病人数的估计。
    population=[]
    for all_people,exposed,same_spring,same_meaning in product((False,True),repeat=4):
        worlds=[[x,y] for x,y in product((False,True),repeat=2)
                if (x or y) and (not all_people or x and y)
                and (not (exposed and same_spring and same_meaning) or not x)]
        population.append(dict(universal=all_people,winter_storage=exposed,same_spring=same_spring,
                               same_meaning=same_meaning,models=worlds))
    return dict(pulse=rows,columns=["平人","当下有病"],calendar=population,
                calendar_columns=["所问者在初气患温病","同一岁政下另一人患温病"],
                scope="春胃微弦曰平、脉顺四时、九候虽调各自试验，未规定三者等价。形肉已脱的预期仍是预期。"
                      "太阳司天初气民病只试群体中至少一人患温病；草早荣不能当作患者发病。若强化为全员均病，"
                      "另给该人冬藏精、同一次春和同一病温义才与春不病温相斥。初气和整个春季不先设相等。")


def generate(research,read,overrides):
    rows={l["key"]:l for l in research["locations"] if l["book"]=="素问"}
    evidence={}
    for block,parts in {
        "SW08.65":[3,4,5,8,9],"SW12.13":[1],"SW12.25":[3,4],
        "SW17.38":[1],"SW17.39":range(1,12),"SW17.40":[1,5,6,7,8,9],
        "SW17.47":[10,12],"SW19.60":[8,9,11],"SW19.69":[1,2,3,5],
        "SW19.78":[1,2,4,6,7,8,9],"SW19.79":[1],"SW19.80":[3],
        "SW25.45":[8,9,10],"SW62.46":[4],"SW75.29":[1,3],"SW75.30":[1],
        "SW03.22":[2,4],"SW66.43":[1],"SW71A.14":[4,5,6,7,8],
    }.items():
        l=rows[block]
        for j in parts:
            k=f"{block}@{j}"
            i=l["items"][j-1]
            require(i["id"]==k and l["text"][i["start"]:i["end"]]==i["quote"],k)
            f=read(k)
            evidence[k]=dict(book=l["book"],chapter=l["chapter"],line=l["line"],speaker=i["speaker"],
                             quote=i["quote"],subject=f["subject"][1],relation=f["relation"],target=f["object"][1],
                             when=f["when"],unless=f["unless"],time=f["time"],time_role=f["time_role"],
                             mode=f["mode"],strength=f["strength"],obligation=f["args"].get("obligation"))
    return dict(evidence=evidence,sources=list(entries()),roles=_roles(research,read),
                prognoses=_prognoses(read),
                examination=_exam(read),consultation=_decisions(read),seasons=_season(),
                scope=["平人者不病也，限本时点。病人作受诊者的称呼时，另查当下有病的依据。病者与医者均可落在人这一论域，不能由人推出病或不病。",
                       "调经论命曰平人只在同一次解释中接不病，不由不病反推阴阳匀平及九候若一，也不由平人反推必任医者。",
                       "人有三部可用于受诊者，地以候地、天以候天、人以候人中的人另指三部之一。平人脉法是所论方法之名。",
                       "问辞、医者要求、病者所见及预期未互换。脉候所断的秋病或死，均不能据此登记当下已经发生。"])


def verify(research,read,overrides,data):
    require(data==generate(research,read,overrides),"素问诊者与病者")
    for group,target in zip(data["prognoses"],["秋","冬","冬","春","夏"]):
        death,later,present=(group[x] for x in ("death","later","present"))
        require(death["target"]=="死" and death["time"] is None and
                later["target"]==target+"病" and later["time_role"]=="result" and
                later["time"]["allowed"]==[target] and
                present["target"]=="今病" and present["strength"]=="actual",group["exam"])
        for z in (death,later):
            f=read(z["item"])
            require(f["subject"][1]==group["exam"]+"脉" and f["predicate"]=="expectation" and
                    f["strength"]=="expected" and f["args"]["judgment"]=="prognosis" and
                    z["source_relation"]==("预期" if group["exam"]=="夏" else "诊断"),z["item"])
    e=data["evidence"]
    require(e["SW17.39@5"]["mode"]=="否定" and e["SW17.39@5"]["target"]=="病" and
            e["SW62.46@4"]["when"]==["and","阴阳匀平","九候若一"] and
            e["SW62.46@4"]["target"]==e["SW17.39@5"]["subject"]=="平人","平人前件")
    require(e["SW17.39@6"]["subject"]=="医生" and e["SW17.39@6"]["when"]==["and","自身不病"] and
            e["SW17.39@8"]["when"]==["and","一呼三动","一吸三动","躁","尺热"] and
            e["SW17.39@8"]["target"]=="病温","取息与察脉")
    x=data["examination"]
    require([len(t["models"]) for t in x["trials"]]==[3,3,3,1] and
            [False,False] in x["trials"][0]["models"] and x["trials"][-1]["models"]==[[True,False]],"命名方向")
    require([t["illness"] for t in x["physician_patient"]]==[[[False,True]]]*3+[[]] and
            not x["comparison"]["common_count"] and [t["diagnosed"] for t in x["pulse_cases"]]==
            [True,False,False,False,False],"不可混同")
    require(data["roles"]["三部诊候"]==["SW25.45@10"] and data["roles"]["受诊者"]==["SW62.46@4"],"人字")
    for k in ["SW08.65@3","SW19.69@1","SW19.78@6","SW75.29@1","SW75.30@1"]:
        require(e[k]["obligation"]=="required" and e[k]["mode"]=="宜",k)
    require(e["SW19.79@1"]["mode"]=="设问" and e["SW19.80@3"]["subject"]=="血病"
            and e["SW19.80@3"]["when"]==["and","身痛"] and
            [z["applies"] for z in data["consultation"]["rows"]]==[True]+[False]*5,"问治与处置")
    require(e["SW17.40@5"]["target"]=="平" and e["SW17.47@10"]["strength"]=="expected"
            and e["SW19.78@1"]["when"]==["and","九候虽调"] and e["SW19.78@1"]["strength"]=="expected"
            and e["SW19.78@1"]["subject"]=="形肉已脱","脉顺不等于平人")
    require(e["SW71A.14@6"]["relation"]=="民病" and e["SW71A.14@6"]["time"]["index"]==1
            and e["SW03.22@2"]["when"]==["and","冬藏精"] and e["SW03.22@2"]["mode"]=="否定"
            and e["SW03.22@2"]["time_role"]=="result" and e["SW66.43@1"]["mode"]=="否定","民病与脉诊")
    s=data["seasons"]
    require([z["models"] for z in s["pulse"]]==[[[False,True]],[]]*3 and
            [i for i,z in enumerate(s["calendar"]) if not z["models"]]==[15]
            and s["calendar"][7]["models"]==[[False,True]],"人群分配")
