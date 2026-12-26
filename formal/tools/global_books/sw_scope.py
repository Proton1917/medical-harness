"""《素问》答语的前件、转述、时间和计量。保留旧分项，按明示问答限定采用范围。"""
from collections import Counter
from itertools import product


def _check(ok,key):
    if not ok:
        raise ValueError(f"《素问》语境对照不符 {key}")


# 明文有转述标志的分项。只调整采信层，不把同段提问者后续陈述自动记为引言。
_REPORT = {
    "SW01.3":(6,7), "SW05.38":(1,2,3,4), "SW08.8":(5,), "SW08.34":(1,),
    "SW08.60":(1,2,3), "SW12.11":(1,), "SW25.34":(1,), "SW35.11":(1,),
    "SW39.3":(1,2,3,4), "SW39.36":(1,), "SW56.3":(1,2,3,4,5), "SW73.16":(1,2),
}
_SWELLING=["身体髀股胫皆肿","环脐痛"]
_ROOT=["少腹盛","上下左右有根"]
_UPPER=["膺肿","颈痛","胸满","腹胀"]
_COLD=["身寒","汤火不能热","厚衣不能温","不冻栗"]


def apply(loc,i,out,args):
    key=i["id"]
    block,part=key.split("@")
    j=int(part)
    def bind(reason, *, subject=None, needs=None, **kw):
        if subject is not None:
            out["subject"]=subject
            # 更正旧关系中同一主体的副本，不能在参数中残留已消歧的“此例”。
            for field in ("antecedent","context","effect","bearer","observation","applies_to","source","goal"):
                if args.get(field)==i["subject"]:
                    args[field]=subject
        if needs is not None:
            out["conditions"]=list(needs)
            out.pop("guard",None)
        out.update(kw,basis=reason)
    if j in _REPORT.get(block,()):
        who="方士诸说" if block=="SW08.60" else "夫子" if block in ("SW35.11","SW39.36","SW25.34") else "黄帝所闻"
        bind("据问辞中的余闻、夫子言或夫子数言记录所引说法，答语另列。",
             attribution="quoted",attributed_to=who)
        args.update(reporter=i["speaker"],reported_source=who)
    if key in ("SW05.38@3","SW08.12@9","SW08.14@6"):
        role,n={"SW05.38@3":("reported",360),"SW08.12@9":("heavenly_measure",365),
                "SW08.14@6":("day_standard",360)}[key]
        args.update(year_basis=role,quantity=dict(unit="日",value=n,dimension="duration",comparison="eq"))
    if block=="SW31.3" and j<=3:
        args.update(scope="热病问辞",distributor="皆",speaker="黄帝",role="question_premise")
        if j==1:
            args.update(member="热病",parent="伤寒之类",direction="member_to_class")
        else:
            args.update(outcome="死" if j==2 else "愈",day_bounds=[6,7] if j==2 else [10,None])
    if key=="SW03.10@1":
        bind("下分平旦、日中、日西，以一日为周期，不是初病首日。",
             time=dict(op="cycle",unit="day",count=1,parts=["平旦","日中","日西"]),time_role="result")
    if key=="SW46.36@1":
        bind("承病胁下满、气逆二三岁不已之问，年数形容持续，不是年龄或事件名。",
             time=dict(op="persists",event="胁下满气逆",scope="course",unit="year",
                       amount=[2,3],precision="approximate"),time_role="guard")
        args.update(duration_subjects=["胁下满","气逆"])
    if key=="SW31.4@5":
        bind("热虽甚为让步。与紧接的两感分读，普通支须明示不两感。无例外读另算。",
             needs=["病热","不两感"])
        args.update(concession="热甚",exception_branch="两感于寒",includes_severe=True)
    if key=="SW31.17@16":
        bind("依热论三日段所述水浆不入、不知人，六日是预期结果的时点。",
             needs=["水浆不入","不知人"],time_role="result")
        args.update(prior_day=3,outcome_day=6)
    if key=="SW31.18@3":
        bind("承三日不知人至六日死段，按前后相隔三日读，不在病初另定第三日死。",
             needs=["不知人"],time=dict(op="day_gap",scope="course",anchor="不知人",days=3),time_role="result")
    if key=="SW31.36@3":
        bind("二者分别承汗出身热与汗出烦满不解，共用本次汗出。",subject="病者",
             needs=["汗出","身热","烦满","烦满不为汗解"],quantifier="instance")
        args.update(same_event="汗出",required_after="烦满未解")
    if key=="SW31.46@2":
        bind("不当刺而刺是另给的事件，后五日从该次刺计，气至仍为预期。",
             time=dict(op="day_gap",anchor="违禁而刺",scope="course",days=5),time_role="result")
    if block=="SW31.48" and j<=14:
        bind("承肾风问例其至何如。此处要求本次病气已至，不凭五日预期断作实发。",
             subject="肾风",needs=["气至"]+(["正偃"] if j==13 else []),quantifier="instance")
        args.update(event="气至",event_role="observed",episode_context="肾风病气至")
    if block=="SW31.60" and j in (1,7):
        bind("是人承上问四肢热，兼有逢风如炙的表现。",subject="病者",
             needs=["四肢热","逢风如炙"],quantifier="instance")
    if block=="SW31.62" and j in (1,2,3,4,9,10,11):
        bind("是人和本例均承上问。汤火、厚衣和不冻栗三项不因身寒自行补齐。",
             subject="病者",needs=_COLD,quantifier="instance")
    if block=="SW39.21" and j in (2,3):
        bind("一剂、二剂承上文鸡矢醴。治之所宜与已经服用分列。",
             needs=["已服鸡矢醴"],time_role="guard")
        args.update(formula="鸡矢醴",dose_number=j-1)
    if block=="SW39.31":
        bind("伏梁承少腹盛、上下左右有根问。切按后果限前句裹大脓血居肠胃外之例。",
             needs=_ROOT if j<4 else ["裹大脓血","居肠胃外","切按"])
    if block=="SW39.33" and j<=6:
        bind("此承前一少腹有根的伏梁问，未转入后一问的环脐痛。",needs=_ROOT+i["conditions"])
    if block in ("SW39.35","SW46.38"):
        if j==1:
            bind("身体、髀、股、胫皆肿与环脐痛并见才用本句定名。",subject="病者",needs=_SWELLING)
        else:
            bind("腹中论与奇病论同列环脐痛及身体髀股胫皆肿，所因与禁令限本问。",
                 subject="伏梁",needs=_SWELLING+i["conditions"])
    if block in ("SW39.43","SW39.45"):
        bind("厥逆承膺肿颈痛胸满腹胀一问。奇病论头痛数岁例另列。",
             needs=_UPPER+i["conditions"])
    if block=="SW46.40" and j==2:
        bind("是人承尺脉数甚、筋急而见的问例。腹必急不改为无条件实发。",
             subject="病者",needs=["尺脉数甚","筋急而见"],quantifier="instance")
    if block=="SW70B.35" and 5<=j<=8:
        args.update(measure_of="病",unit="tenth",dose_fraction=False,limit_role="常制")
    if block=="SW71C.69":
        args.update(claimed_for="母" if j==1 else "子",scope="重身有故",explication="大积大聚")
    if key=="SW71C.71@2":
        args.update(stop_at="衰其太半",exact_fraction=None)


_WITNESSES=(
    ("黃帝素問直解","黄帝素问直解","腹中论","病名伏梁，申明非裹大膿血之伏梁，此風動水渙，中土內虛，因風而成，乃風根也。",
     "同名的环脐痛问另有描述，不承前一问切按的后果。"),
    ("素問吳註","素问吴注","奇病论","動之為水溺澀之病也。注見腹中論，此重出。",
     "仅对齐身体髀股胫肿而环脐痛这一问。"),
    ("重廣補注黃帝內經素問","重广补注黄帝内经素问","评热病论·王注","故刺後五日其氣必至也。",
     "后五日从刺后计。"),
    ("重廣補注黃帝內經素問","重广补注黄帝内经素问","热论·王注","謂非兩感者之形證。",
     "答愿闻其状时王注分非两感。前句不死的管辖范围仍须另列试读。"),
    ("素問吳註","素问吴注","热论","謂傷寒病熱及兩感之狀。",
     "吴注兼指两支，未将问旨锁定为只问普通支。"),
    ("類經","类经","六节藏象论·日法","十干六竟，則六十日也，是為花甲一周。甲復六周，則六六三百六十也，是為一歲日法之常數，而氣盈朔虛不與焉，故云日法也。",
     "此处三百六十是日法常数，不把余分计入。"),
    ("素問吳註","素问吴注","五常政大论","穀肉果菜，食養盡之，言以穀肉果菜食養以盡其病邪，勿以毒藥盡病邪也。",
     "十去其几以所去病邪为分子，不是药量分数。"),
    ("重廣補注黃帝內經素問","重广补注黄帝内经素问","病能论·王注","息，死肉也。",
     "息可作死肉读。与止息读并列，只论颈痈本句。"),
    ("類經","类经","病能论·颈痈","息，止也。癰有氣結而留止不散者，治宜用針以開除其氣，",
     "另一读以气结留止释息，病名相同不决定具体处置。"),
)


def entries():
    for source,title,part,q,basis in _WITNESSES:
        yield dict(scope="sw_scope",archive=source,title=title,section=part,quote=q,
                   url="https://jicheng.tw/tcm/book/"+source+"/index.html",reading=basis)


# 问辞和答辞可相隔多行。此处列出能明确限定答复的观察。
_GUARDS={
    "SW31.36@3":(["SW31.35@1","SW31.36@1","SW31.36@2"],["汗出","身热","烦满","烦满不为汗解"]),
    "SW31.46@2":(["SW31.45@1","SW31.46@1"],["虚","违禁而刺"]),
    "SW31.48@13":(["SW31.46@2","SW31.47@1","SW31.48@1"],["气至","正偃"]),
    "SW31.60@1":(["SW31.59@1"],["四肢热","逢风如炙"]),
    "SW31.62@10":(["SW31.61@1"],_COLD),
    "SW31.62@11":(["SW31.61@1"],_COLD),
    "SW39.21@2":(["SW39.18@1","SW39.19@1","SW39.20@1","SW39.21@1"],["已服鸡矢醴"]),
    "SW39.21@3":(["SW39.20@1","SW39.21@1"],["已服鸡矢醴"]),
    "SW39.31@4":(["SW39.28@1","SW39.29@1","SW39.31@1","SW39.31@2"],["裹大脓血","居肠胃外","切按"]),
    "SW39.33@4":(["SW39.28@1","SW39.29@1"],_ROOT+["脐上"]),
    "SW39.33@5":(["SW39.28@1","SW39.29@1"],_ROOT+["脐下"]),
    "SW39.43@1":(["SW39.40@1","SW39.41@1"],_UPPER+["灸"]),
    "SW39.43@2":(["SW39.40@1","SW39.41@1"],_UPPER+["石"]),
    "SW46.40@2":(["SW46.39@1","SW46.40@1"],["尺脉数甚","筋急而见"]),
    **{f"SW{answer}@{j}":([f"SW{question}@1"],_SWELLING+(["动之"] if j==6 else []))
       for answer,question in (("39.35","39.34"),("46.38","46.37")) for j in (1,2,5,6)},
}


def _heat(read):
    """只在比较死与不死的两个后件时同指同一病程。热甚未给不等于无热。"""
    _check(read("SW31.4@5")["when"]==["and","病热","不两感"] and
           read("SW31.4@5")["mode"]=="否定" and read("SW31.4@6")["args"]["forecast_strength"]=="necessary",
           "两感分支")
    trials=[]
    for policy,dual,severe in product(("separate","unrestricted","require_severe"),(None,True,False),(None,True,False)):
        no_death=dual is False if policy=="separate" else severe is True if policy=="require_severe" else True
        death=dual is True
        trials.append(dict(scope=policy,double=dual,severe=severe,positive=death,negative=no_death,
                           forecast=[x for x in (True,False) if (not death or x) and (not no_death or not x)]))
    return dict(sources=["SW31.3@1","SW31.4@4","SW31.4@5","SW31.4@6","SW31.7@14",
                         "SW31.7@15","SW31.17@14","SW31.17@15","SW31.17@16","SW31.18@3"],
                scope="固定伤寒已病热，比较两句对同一预后的要求。普通支取明示非两感。另试不设例外与旧分项热甚前件。"
                      "三阴三阳五脏六腑皆病且荣卫不行、五脏不通另有死断，不能以本对代全段。",
                tests=trials)


def _annual(read):
    keys=["SW05.38@3","SW08.12@9","SW08.14@6"]
    a,b,c=[read(k)["args"]["quantity"]["value"] for k in keys]
    _check((a,b,c)==(360,365,360) and c==10*6*6,"天度和日法")
    scenarios=[]
    for accept,align,collapse in product((False,True),repeat=3):
        cases=[b,c]
        feasible=not (accept and align and a!=b or collapse and b!=c)
        scenarios.append(dict(accept_report=accept,identify_month_totals=align,
                              equate_day_standard=collapse,values=cases,compatible=feasible))
    return dict(items=keys,measure="日",roles=["黄帝所闻","天度","气数日法"],days=[a,b,c],
                difference=b-c,tests=scenarios,scope="同一精确年值是额外要求。三百六十五日后另论积余，未另定现代岁长。")


def _audit(research,read):
    hits=Counter()
    groups={}
    for loc in research["locations"]:
        if loc["book"]!="素问":
            continue
        for i in loc["items"]:
            k=i["id"]
            f=read(k)
            q=i["quote"]
            _check(q==loc["text"][i["start"]:i["end"]] and f["mode"]==i["mode"],k)
            hits["items"]+=1
            if i["mode"] in ("语境","设问"):
                hits["context_or_question"]+=1
            else:
                hits["substantive"]+=1
                for name,terms in (("universal",("凡","皆","諸")),("necessary",("必",)),
                                   ("prior_or_later",("先","後","已而")),("reported",("余聞","夫子言","夫子數言"))):
                    if any(z in q for z in terms):
                        hits[name]+=1
            b,args={},{}
            apply(loc,i,b,args)
            if b or args:
                groups[k]=b
    _check(hits["items"]==14241,"分母")
    return dict(scan=dict(hits),adjusted=list(groups),
                quoted={k:b["attributed_to"] for k,b in groups.items() if "attribution" in b},
                limit="全表回查文字范围、语气与风险词。计数可重叠，词形命中不等于发现错误，只有列明的问答另验前件。")


def generate(research,read,overrides):
    audit=_audit(research,read)
    cases=[]
    for key,(refs,terms) in _GUARDS.items():
        f=read(key)
        _check(f["when"]==["and",*terms],key)
        tests=[]
        for omit in [None,*terms]:
            given=[t for t in terms if t!=omit]
            tests.append(dict(omit=omit,applies=all(t in given for t in f["when"][1:])))
        cases.append(dict(item=key,context=refs,requires=terms,tests=tests))
    return dict(audit=audit,cases=cases,heat=_heat(read),annual=_annual(read),
                attribution=dict(sources=["SW08.60@2","SW08.60@3","SW08.61@5"],
                    report="黄帝所闻方士诸说",answer="岐伯称脑、髓、骨、脉、胆、女子胞为奇恒之腑",
                    trials=[dict(adopt_both=take,exclusive=exclusive,
                         models=[dict(zang=z,fu=f) for z,f in product((False,True),repeat=2)
                                 if (not take or (z and f)) and not (exclusive and z and f)])
                            for take,exclusive in product((False,True),repeat=2)],
                    scope="试将方士所说肠胃为脏与为腑同时采纳，另试要求脏、腑单值。原问没有同时采纳两说。"),
                sources=list(entries()),shared_name=dict(
                fuliang=[["SW39.29@1","SW39.31@4"],["SW39.35@1","SW39.35@6"],["SW46.38@1","SW46.38@6"]],
                jue_inversion=[["SW39.41@1","SW39.43@1"],["SW46.42@1","SW46.42@5"]],
                scope="问项不能仅凭同名互相转用。环脐痛伏梁有两处问答，少腹盛有根伏梁另接切按后果。"
                      "膺肿颈痛例的厥逆与头痛数岁例不互推。未证两组病例必互斥。"),
                duration=["SW03.10@1","SW46.35@1","SW46.36@1","SW31.46@2"],
                ambiguity=dict(target="SW46.14@2",term="息",readings=["死肉","气结留止"],
                               other="SW46.14@3",required_for_other="气盛血聚",chosen=None),
                stopping=dict(tenths={read(k)["subject"][1]:read(k)["args"]["removed"]
                    for k in (f"SW70B.35@{j}" for j in range(5,9))},
                    repeat="SW70B.35@11",limit="SW71C.71@2",dose_fraction=False,
                    scope="十去其几按病邪去除程度读，太半未据此换算。古籍主张不证明疗效或安全。"))


def verify(research,read,overrides,data):
    _check(data==generate(research,read,overrides),"语境表读回")
    raw={i["id"]:i for loc in research["locations"] if loc["book"]=="素问" for i in loc["items"]}
    for case in data["cases"]:
        k=case["item"]
        _check(all(key in raw for key in case["context"]) and k not in overrides,k)
        _check([x["applies"] for x in case["tests"]]==[True]+[False]*len(case["requires"]),k)
    for n in range(2,7):
        a,b=(read("SW"+key+"@"+str(n)) for key in ("39.35","46.38"))
        _check(a["subject"][1]==b["subject"][1]=="伏梁" and a["when"]==b["when"] and
               a["when"][1:3]==_SWELLING,"两处环脐痛伏梁")
    _check("裹大脓血" not in read("SW46.38@6")["when"] and
           "灸" not in read("SW46.42@5")["when"],"同名越界")
    for trial in data["heat"]["tests"]:
        x,y=trial["positive"],trial["negative"]
        _check((not trial["forecast"])==(x and y),"热论后件")
        if trial["scope"]=="separate":
            _check(not(x and y) and len(trial["forecast"])==(2 if trial["double"] is None else 1),"两感分读")
    _check(sum(x["compatible"] for x in data["annual"]["tests"])==3,"日法范围")
    _check(read("SW03.10@1")["time"]["op"]=="cycle" and read("SW03.10@1")["time_role"]=="result","一日主外")
    span=read("SW46.36@1")["time"]
    _check(span["op"]=="persists" and span["event"]=="胁下满气逆" and span["amount"]==[2,3]
           and span["unit"]=="year" and read("SW46.36@1")["time_role"]=="guard","二三岁不已")
    _check(read("SW31.46@2")["time"]["days"]==5 and read("SW31.46@2")["time_role"]=="result" and
           read("SW31.46@2")["args"]["forecast_strength"]=="necessary","不当刺而刺")
    for n in range(1,15):
        f=read(f"SW31.48@{n}")
        _check(f["subject"][1]=="肾风" and "气至" in f["when"] and f["args"]["event_role"]=="observed",n)
    _check(data["stopping"]["tenths"]=={"大毒治病":6,"常毒治病":7,"小毒治病":8,"无毒治病":9}
           and read("SW70B.35@11")["when"]==["and","不尽"] and
           read("SW71C.71@2")["args"]["exact_fraction"] is None,"限度和重复")
    _check(read("SW08.60@2")["object"][1]=="肠胃为脏" and
           read("SW08.60@3")["object"][1]=="肠胃为腑" and
           all(data["audit"]["quoted"][f"SW08.60@{i}"]=="方士诸说" for i in (1,2,3)) and
           [len(t["models"]) for t in data["attribution"]["trials"]]==[4,3,1,0],"方士异说")
    _check(read("SW31.17@16")["when"]==["and","水浆不入","不知人"] and
           read("SW31.17@16")["time"]["day"]==6 and read("SW31.18@3")["time"]["days"]==3 and
           read("SW31.17@16")["time_role"]==read("SW31.18@3")["time_role"]=="result","两感第三日与第六日")
    _check([read(f"SW39.21@{i}")["time"]["index"] for i in (2,3)]==[1,2],"鼓胀两剂")
    _check(raw["SW31.34@11"]["speaker"]=="岐伯引热论" and raw["SW31.34@11"]["layer"]=="引文" and
           all(read(k)["args"]["reporter"]==raw[k]["speaker"] for k in data["audit"]["quoted"]),"发言归属")
