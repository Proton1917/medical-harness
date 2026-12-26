"""《灵枢》《难经》选项范围、问中举数和回指。调用时以本次编译的主词式为准。
选择支中负号表示明确的反面证据；未知不使任一带符号条件成立。
"""


def _require(ok, where):
    if not ok:
        raise ValueError(f"灵枢与难经分支不符 {where}")


_WITNESSES=(
    ("黃帝內經太素","骨度","其見浮而堅者，其見明而大者，多血；細而沉者，少氣也。"),
    ("黃帝內經太素","骨度平按","平按：少氣《靈樞》、《甲乙》作多氣。"),
    ("黃帝內經太素","耳聋杨注","耳痛者有二：有膿，有干擿抵。無所聞者，不可刺也；而有聞聲者，可刺。"),
    ("黃帝內經太素","量气刺杨注","知者，病愈也。"),
    ("類經","刺诸病诸痛第五十三","身有所傷，血出多而中風寒者，破傷風之屬也。或因墮墜，不必血出，而四肢懈惰不收者，皆名體惰也。"),
    ("類經","约方关格之刺第二十九","瀉實則虛，補虛則實，故虛實乃止。"),
    ("黃帝內經靈樞註證發微","热病","熱病已七八日，脈雖不躁，然亦不散，且帶數"),
    ("黃帝內經靈樞註證發微","厥病","有耳痛不可刺者，以耳中有膿故也"),
    ("黃帝內經靈樞註證發微","行针","此言人有數刺而始知者，以其陰氣多而沉也。"),
    ("黃帝內經靈樞集註","热病","熱病七八日。脈不躁者。外已解也。脈即躁而不散數。此邪熱雖未去。而正氣不傷。"),
    ("黃帝內經靈樞集註","贼风","志有所惡。則傷腎藏之精。心有所慕。則傷心藏之神。"),
    ("黃帝內經靈樞集註","玉版","乃多死少生之候也。"),
)

# 每个元组为一组分支；每个分支列出全部所需证据。引用按原判断的角色分别保留。
# 例外性争议另记竞争解释，不对所有“及”“若”作全书替换。
_GROUPS = (
    (("LS13.22@2",), (("浮","坚"),("明","大")), "成对外候","浮坚、明大两组分别读。不可只取浮与大。"),
    (("LS19.20@4",), (("阴有余","阳有余"),("阴不足","阳不足")), "同向盈亏",
     "两支均要求阴阳同向。只一方有余或两方方向相反不触发本支。"),
    (("LS19.25@2",), (("身有所伤","血出多","中风寒"),("堕坠",)), "病因分支",
     "四肢懈惰不收为共同主体。类经以伤后血出多而中风寒为一支，堕坠另支不必出血。"),
    (("LS19.37@18",), (("-脉躁",),("脉躁","-脉散数")), "脉候分读",
     "热病第七或八日。按集注分别取不躁或躁而不散数，不把不散数拆作不散而数。"),
    (("LS19.37@89","LS19.37@90"), (("老人","热","腹满"),("婴儿","热","腹满")), "人群",
     "两类人各须热与腹满，死候和禁令有各自的结论。"),
    (("LS19.37@95","LS19.37@96"), (("咳","衄","汗不出"),("咳","衄","汗出","汗不至足")), "汗候",
     "咳与衄并见，另取不出汗或已出汗而未至足。未记汗不等于无汗。"),
    (("LS19.40@12","LS19.40@13","LS19.40@14"), (("击坠","恶血在内"),("肉伤","痛未已")), "伤候",
     "两对各自同需，后两句承头痛伤候。不远取、就近与不可取于腧是不同判断。"),
    (("LS19.42@3",), (("耳中有脓","耳无闻"),("耳中有干耵聍","耳无闻")), "耳中异物",
     "按太素杨注，无闻统领两支。有脓而听闻未明时，本读法不能据此项触发。"),
    (("LS47.23@9",), (("泻实","实已转虚"),("补虚","虚已转实")), "达到所调状态",
     "依类经将虚实分属两法，只有施行记录不足以判定已到停止条件。"),
    (("LS56.15@3","LS56.15@4"), (("志有所恶",),("志有所慕",)), "情志",
     "邪留未发为共同前提。沿用分项择一，原文及字亦可联读，两说另验。"),
    (("LS56.18@3",), tuple(("唇色"+x,) for x in "青黄赤白黑"), "唇色",
     "只在唇部对照五色。目色不能替代唇色。"),
    (("LS56.18@5",), tuple(("目色"+x,) for x in "青黄赤白黑"), "目色",
     "只在目部对照五色。唇色不能替代目色。"),
)
_BY_KEY = {k:(branches,role,basis) for keys,branches,role,basis in _GROUPS for k in keys}
_AMBIGUOUS = {
    "LS13.22@2":"并列两组各自足用或两组同需，句读不同会改变单组输入。",
    "LS19.37@18":"马莳以不躁、不散且带数连读，集注另列即躁而不散数。",
    "LS19.42@3":"无闻是否兼辖耳中有脓，太素与马注所取范围不同。",
    "LS56.15@3":"及字分读或合读会改变只有一项情志证据的结果。",
    "LS56.15@4":"及字分读或合读会改变只有一项情志证据的结果。",
}
_COUNTS = {
    "LS04.23@1":("三变",3), "LS60.7@1":("五禁",5), "LS60.7@3":("五夺",5),
    "LS60.7@5":("五过",5), "LS60.7@7":("五逆",5), "LS60.7@9":("九宜",9),
    "LS74.8@1":("五节",5), "LS74.14@1":("五邪",5), "NJ42.14@1":("八会",8),
}
_CONTEXT=set(_COUNTS)|{"LS66.13@1","NJ14.19@1","NJ53.9@18","NJ57.3@22","NJ78.5@1","NJ78.5@2"}


def _clause(terms):
    xs=[["not",q[1:]] if q.startswith("-") else q for q in terms]
    return xs[0] if len(xs)==1 else ["and",*xs]


def _guard(branches):
    return ["or",*(_clause(terms) for terms in branches)]


_CONJECTURES={
    "LS04.3@3":"骤寒所举手足懈惰为可能之候。",
    "LS30.2@2":"黄帝原以为一气，保留发问前的意见。",
    "LS47.22@17":"雷公所忧的后世传散未作已发生。",
    "LS47.22@18":"雷公所忧的绝于子孙未作已发生。",
    "LS74.2@31":"尺炬然热兼人迎大才有失血之虑，未言已经失血。",
    "LS78.14@51":"黄帝疑其然，未定为实。",
}


def classify(i,result):
    k=i["id"]
    if k in _CONJECTURES:
        result.update(limit=_CONJECTURES[k])
    if k in _BY_KEY:
        result.update(scope=result["scope"].replace("原条件同需。","各支内部条件同需。")+_BY_KEY[k][2],limit=_AMBIGUOUS.get(k,""))
    if k in _COUNTS:
        result.update(domain="数量",scope="发问或引题报告数目，不把听闻作已见实例。")
    if k in ("NJ53.9@18","NJ57.3@22","NJ14.19@1"):
        result.update(domain="类属",scope="归纳所列辨据或类属，回指上文各项，不另产生患者事实。")
    if k=="LS66.13@1" or k in ("NJ78.5@1","NJ78.5@2"):
        result.update(domain="治则",scope="问中所举情况或所引反问。保留问题，不推定实际结果。")


def apply(loc,i,out,args):
    k=i["id"]
    if k in _BY_KEY:
        branches,role,basis=_BY_KEY[k]
        out.update(guard=_guard(branches),basis=basis)
        args.update(alternative_role=role,exclusive_required=False)
    if k in ("LS19.37@12","LS19.37@14","LS19.37@15","LS19.37@18"):
        args["outcome_time"]={
            "LS19.37@12":dict(op="anticipated",event="汗自出",duration=None),
            "LS19.37@14":dict(op="after",unit="day",numerator=3,denominator=2),
            "LS19.37@15":dict(op="after",unit="day",numerator=1,denominator=1),
            "LS19.37@18":dict(op="within",unit="day",count=3,event="汗出"),
        }[k]
        out["basis"]=out.get("basis","")+"七八日为热病诊察日，随后所指时限另记。"
    if k=="LS66.13@4":
        out.update(guard=["and","气沉","气往难"],basis="答辞承多阴少阳、其气沉而气往难，故数刺乃知。")
        args.update(frequency="repeated",threshold=None,explains="LS66.13@1")
    if k in _CONTEXT:
        args.update(substantive_context=True,attributed_to=i["speaker"])
        if k in _COUNTS:
            subject,count=_COUNTS[k]
            out.update(predicate="reported_count",role="reported_count",
                       basis="保留问辞引述的项目数，不要求应答列满或各项互斥。")
            args.update(collection=subject,reported_number=count,
                        source_role="quoted_question",enumeration_complete=None)
        elif k=="LS66.13@1":
            args.pop("member",None)
            args.pop("direction",None)
            out.update(predicate="reported_example",role="question_premise",
                       basis="行针问句举数刺乃知，数为多次，不是脉数或确定次数。知的确切所指依注另辨。")
            args.update(event="刺",frequency="repeated",threshold=None,outcome="知",
                        sequence=["数刺","乃知"],case_domain="question_example",
                        unresolved_slots={"知":{"type":"response","value":None}})
        elif k=="NJ14.19@1":
            out.update(predicate="seasonal_correspondence",role="definition_summary")
            args.update(seasons=["春","夏","秋","冬"],qualities=["弦","钩","毛","石"],
                        direction="season_to_expected_pulse")
        elif k in ("NJ78.5@1","NJ78.5@2"):
            out.update(predicate="reported_question",role="question_premise",
                       basis="七十九难安得无为引经反问，答辞及心病假令另列。")
            args.update(action=i["subject"],queried_absence="虚" if k.endswith("@1") else "实",
                        rhetorical=True,actual_outcome=None)
        else:
            out.update(predicate="diagnostic_basis",role="definition_summary",
                       basis="总结回指上文对应病类与所列病候，不由任一症状单独逆推病名。")
            if k=="NJ53.9@18":
                args.update(categories=["积","聚"],axes=["阴阳","始发位置","痛处","上下范围","左右范围"],
                            features={c:[x["object"] for x in loc["items"]
                            if x["subject"]==c and x["relation"]=="表现"] for c in ("积","聚")},
                            direction="class_to_features")
            else:
                labels=[x["object"] for x in loc["items"] if x["relation"]=="列举"]
                args.update(categories=labels,features={c:[x["object"] for x in loc["items"]
                    if x["subject"]==c and x["relation"]=="表现"] for c in labels},
                    direction="class_to_features",alias_role="名称不另计")
    if k.startswith("LS04.6@") and i["object"] in ("十全九","十全七","十全六"):
        args.update(part="〇一二三四五六七八九".index(i["object"][-1]),total=10,
                    basis="原举全数",sample_size=None)
    if k.startswith("NJ08.21@") and i["relation"]=="十全":
        args.update(basis="原引全数",sample_size=None)


def _alternatives(items,read):
    from global_math import normal_forms
    from global_program import circumstances
    rows=[]
    choices={k for k in items if read(k)["when"][0]=="or"}
    _require(choices==set(_BY_KEY)|{"LS42.3@54"},choices.symmetric_difference(_BY_KEY))
    for k,(branches,role,basis) in _BY_KEY.items():
        f=read(k)
        a=f["args"]
        form=normal_forms(f["when"])
        _require(a["alternative_role"]==role and a["exclusive_required"] is False and
                 f["unless"]==["or"] and f["subject"][1]==items[k]["subject"] and
                 f["object"][1]==items[k]["object"] and f["mode"]==items[k]["mode"],k)
        _require([[q if p else "-"+q for q,p in branch] for branch in form]==[list(b) for b in branches],k)
        inputs=[set(x) for x in circumstances(k,f)]
        _require(len(inputs)==len(branches),k)
        for terms,observed in zip(branches,inputs):
            _require(len(observed)==len(terms)+1+int(k=="LS19.37@18"),k)
            # 逐删主体、时点和所见，未知不能替代明否。
            for term in observed:
                _require(not any(c<=observed-{term} for c in inputs),(k,term))
        rows.append(dict(id=k,role=role,subject=f["subject"][1],mode=f["mode"],target=f["object"][1],
                         branches=[list(b) for b in branches],removed=sum(map(len,inputs)),basis=basis,
                         disputed=_AMBIGUOUS.get(k)))
    f=read("LS42.3@54")
    _require(f["when"]==["or","间一脏","间二脏","间三脏","间四脏"] and f["args"]["skipped"]==[1,2,3,4],
             "间传")
    return rows


def _contrasts(read):
    from global_math import normal_forms
    results=[]
    for k,sample,rival,expected in (
        ("LS13.22@2",("浮","坚"),(("浮","坚","明","大"),),True),
        ("LS19.37@18",("脉躁","-脉散数"),(("-脉躁","-脉散","脉数"),),True),
        ("LS19.42@3",("耳中有脓",),(("耳中有脓",),("耳中有干耵聍","耳无闻")),False),
        ("LS56.15@3",("志有所恶",),(("志有所恶","志有所慕"),),True),
        ("LS56.15@4",("志有所慕",),(("志有所恶","志有所慕"),),True),
    ):
        hits=[any(all((q if p else "-"+q) in sample for q,p in b) for b in normal_forms(tree))
              for tree in (read(k)["when"],_guard(rival))]
        _require(hits==[expected,not expected],k)
        results.append(dict(id=k,additional=list(sample),rival=_guard(rival),fires=hits))
    return results


def _contexts(items,read):
    from global_choices import ACTIVE, use
    from global_math import CONFIGS
    rows=[]
    for k in sorted(_CONTEXT):
        f=read(k)
        a=f["args"]
        i=items[k]
        _require(f["mode"]==i["mode"] and i["mode"] in ("语境","设问") and
                 a["substantive_context"] is True and a["attributed_to"]==i["speaker"] and
                 f["quantifier"]==("query" if i["mode"]=="设问" else "instance") and
                 all(use(k,i,{},conf) not in ACTIVE for conf in CONFIGS),k)
        if k in _COUNTS:
            label,n=_COUNTS[k]
            _require(f["predicate"]=="reported_count" and a["collection"]==label and
                     a["reported_number"]==n and a["enumeration_complete"] is None,k)
        elif k=="LS66.13@1":
            _require(f["predicate"]=="reported_example" and a["threshold"] is None and
                     a["frequency"]=="repeated" and a["sequence"]==["数刺","乃知"] and
                     a["unresolved_slots"]["知"]["value"] is None and
                     read("LS66.13@4")["when"]==["and","气沉","气往难"],k)
        elif k.startswith("NJ78.5"):
            _require(f["predicate"]=="reported_question" and a["rhetorical"] and
                     a["actual_outcome"] is None and a["queried_absence"]==i["object"][-1],k)
        elif k=="NJ14.19@1":
            _require(a["qualities"]==[read(f"NJ14.{j}@1")["object"][1] for j in (21,24,26,28)]
                     and a["seasons"]==list("春夏秋冬"),k)
        else:
            prefix=k.split("@")[0]
            grouped={c:[] for c in a["categories"]}
            for j in range(9,int(k.split("@")[1])):
                g=read(f"{prefix}@{j}")
                if g["relation"]=="表现":
                    grouped[g["subject"][1]].append(g["object"][1])
            _require(a["direction"]=="class_to_features" and a["features"]==grouped and
                     list(map(len,grouped.values()))==([4,3] if prefix=="NJ53.9" else [2,3,3,2,3]),k)
        rows.append(dict(id=k,predicate=f["predicate"],mode=f["mode"],payload=dict(a)))
    return rows


def _numbers(read):
    totals=[]
    for j,part in enumerate((9,7,6)):
        keys=[f"LS04.6@{14+2*j}",f"NJ08.21@{4+j}"]
        for k in keys:
            f=read(k)
            a=f["args"]
            _require(f["subject"][1]=="上中下"[j]+"工" and a["part"]==part and
                     a["total"]==10 and a["sample_size"] is None,k)
        totals.append(dict(keys=keys,part=part,total=10))
    a=read("LS60.3@19")["args"]
    _require((a["deaths"],a["survivals"],a["denominator"])==(10,1,"unspecified"),"玉版")
    for j,n in ((31,3),(35,6)):
        a=read(f"LS78.12@{j}")["args"]
        _require(a["count_expression"]==[10,n] and not a["denominator_known"],"岁露论")
    answers={}
    for k,prefix,lo,hi,field in (
        ("LS04.23@1","LS04.23",2,4,"object"),("LS60.7@1","LS60.8",2,9,"time"),
        ("LS60.7@3","LS60.9",2,6,"subject"),("LS60.7@7","LS60.10",2,6,"object"),
        ("LS74.8@1","LS74.8",2,6,"object"),("LS74.14@1","LS74.14",2,6,"object"),
        ("NJ42.14@1","NJ42.15",1,8,"subject"),
    ):
        witnesses={}
        for j in range(lo,hi+1):
            key=f"{prefix}@{j}"
            x=read(key)[field]
            witnesses.setdefault(x["phase"] if field=="time" else x[1],[]).append(key)
        _require(len(witnesses)==read(k)["args"]["reported_number"],k)
        answers[k]=witnesses
    for n,phrase in ((6,"过度"),(10,"明知九针之论")):
        k=f"LS60.7@{n}"
        _require(read(k)["object"][1]==phrase,k)
        answers[f"LS60.7@{n-1}"]=dict(gloss=k,listed_number=None)
    return dict(ten=totals,unspecified=["LS60.3@19","LS78.12@31","LS78.12@35"],answers=answers)


def generate(research,read,overrides):
    items={i["id"]:i for l in research["locations"] if l["book"] in ("灵枢","难经") for i in l["items"]}
    dates={}
    for j in (12,14,15,18):
        k=f"LS19.37@{j}"
        f=read(k)
        _require(f["time"]==dict(op="day_index",choices=[7,8]) and f["time_role"]=="guard",k)
        dates[k]=f["args"]["outcome_time"]
    _require(list(dates.values())==[dict(op="anticipated",event="汗自出",duration=None),
             dict(op="after",unit="day",numerator=3,denominator=2),
             dict(op="after",unit="day",numerator=1,denominator=1),
             dict(op="within",unit="day",count=3,event="汗出")],"后期")
    f=read("LS13.22@3")
    _require(f["when"]==["and","细而沉"] and f["object"][1]=="多气","骨度")
    return dict(witnesses=[dict(source=book,section=part,quote=quote,
                        url=f"https://jicheng.tw/tcm/book/{book}/index.html") for book,part,quote in _WITNESSES],
                proofs=["MedicalHarness.Global.Books.LS.Limits."+name for name in
                        ("cited_guards","fourth","expand_seventh","sweat_unknown","readings","ears","editions",
                         "joint_examples","mixed")],
                alternatives=_alternatives(items,read),other="LS42.3@54",contrasts=_contrasts(read),
                contexts=_contexts(items,read),numbers=_numbers(read),dates=dates,
                editions=dict(id="LS13.22@3",input="细而沉",local="多气",taisu="少气",
                              condition="合取两本并令同一经脉于同刻同尺度上多与少互斥才相冲。"))


def verify(research,read,overrides,data):
    _require(data==generate(research,read,overrides),"分支与回指重放")
