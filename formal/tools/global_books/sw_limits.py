"""《素问》同一项内的分支与数值范围。读法是参数，不把合并检索结果作为前件。"""
from fractions import Fraction
from itertools import product

_LEAN="MedicalHarness.Global.Books.SW.Limits."


def _check(ok,k):
    if not ok:
        raise ValueError(f"素问条件或计量对照不符 {k}")


# 每个分支在同一主体、同一次诊察或同一岁中解释。按底本与问答独立列出，
# 不以公式已经能够触发来选择需要保留的条件。
_GROUPS=(
    (("SW12.49@8",),"左右易位","exam",(("重阳",),("重阴",)),
     "左右与性别承上文。易是变易还是交易有异说，不把一概左或一概右当死候。"),
    (("SW19.49@1",),"季脉","exam",tuple((s,p+"脉","悬绝沉涩") for s,p in zip("春夏秋冬","肺肾心脾")),
     "悬绝沉涩依本句连读，直解另分悬绝无根与沉涩不起，未排除分读。"),
    (("SW19.49@2",),"季脉","exam",tuple((s,q,"未有脏形") for s,q in zip("春夏秋冬",("沉涩","沉涩","浮大","浮大"))),
     "未有脏形统领此处两组。平人气象论春夏脉瘦不得凭相近改写本句。"),
    (("SW19.49@3",),"病证","exam",(("病热","脉静"),("泄","脉大"),("脱血","脉实"),("病在中","脉实坚"),("病在外","脉不实坚")),
     "逐对同见才适用。脉不实坚保留一个原组，不推成脉不实且不坚。"),
    (("SW21.4@1",),"人脉","observation",(("惊恐",),("恚劳",),("动静",)),
     "承前问人脉是否为变。凡与皆分配给原列三组；各组内部是否还可拆分未裁。"),
    (("SW35.6@16","SW35.6@17"),"水气","course",(("夏伤暑","汗出","遇风"),("夏伤暑","浴")),
     "本段暑邪内伏为两支共同背景，汗出遇风同例合读，浴另支。及字也可试作累加。"),
    (tuple(f"SW42.61@{i}" for i in range(7,11)),"热厥例","case",(("数醉",),("饱入房",)),
     "限上文热厥例。若作或为本次投影，若作条件、两者并举另验。必修饰此人前情，不转为每项后果必发。"),
    (("SW50.22@1",),"气形","exam",(("气实","形实"),("气虚","形虚")),
     "气、形成对，以相同虚实取常；不由此倒推所有反常分类。"),
    (("SW50.22@3",),"谷气","exam",(("谷盛","气盛"),("谷虚","气虚")),
     "谷与气分量不可交错，谷虚不等于下文谷不入。"),
    (("SW50.22@5",),"脉血","exam",(("脉实","血实"),("脉虚","血虚")),
     "此处脉实与血实同见，不能替换气实或改成脉盛。"),
    (tuple(f"SW69.11@{i}" for i in (28,29,30,31,32,33,34,36)),"岁火太过","year",
     (("上临少阴",),("上临少阳",)),
     "承岁火太过。两种上临按不同岁组读，不把少阴和少阳强加同一年。太渊绝另有明文。"),
    (("SW71B.18@1",),"上临","year",(("太过",),("不及",)),
     "太过、不及各只在上临时称天符。下加的同天符、同岁会不能逆作上临。"),
    (("SW73.7@63",),"阳明欲升","year",(("戊申年","火运","先天而至"),("戊寅年","火运","先天而至")),
     "戊申戊寅同承火运先天而至；年度、运和迟早不得跨年拼合。"),
    (("SW73.9@22",),"少阴欲降","year",(("丙申年","水运太过","先天而至"),("丙寅年","水运太过","先天而至")),
     "丙申丙寅同承水运太过且先天而至。升和降不可互套。"),
)
LIMITS={k:note for keys,_,_,_,note in _GROUPS for k in keys}
_QUESTIONS={
    "SW01.6@3":dict(goal="病来",premise="精神内守",operator="source"),
    "SW02.10@8":dict(goal="已晚",operator="timeliness",
        pairs=[["病已成","药之"],["乱已成","治之"]],analogies=[["渴","穿井"],["斗","铸锥"]]),
    "SW66.4@7":dict(goal="通五运阴阳",operator="necessary"),
    "SW75.24@8":dict(goal="守经",operator="necessary"),
    "SW75.32@6":dict(goal="言术",premise="工不知",operator="possible"),
    "SW75.41@6":dict(goal="诊中",operator="possible",action="卒持寸口",
                      missing_inquiry=["病始","忧患","饮食失节","起居过度","或伤于毒"]),
    "SW79.39@4":dict(goal="泣独来",operator="possible",premise="阴阳相持"),
}


def apply(i,out,args):
    k=i["id"]
    if k in _QUESTIONS:
        _check(i["mode"]=="设问",k)
        args.update(substantive_context=True,rhetorical=True,asserted=False,query=_QUESTIONS[k])
    elif k in ("SW02.10@5","SW19.41@9"):
        args.update(referent="preceding_claims",members=list(range(1,5) if k=="SW02.10@5" else range(4,9)))
    if k in LIMITS:
        out["basis"]=LIMITS[k]
        if k.startswith("SW35."):
            out.update(conditions=["夏伤暑","汗出遇风或浴"],
                       guard=["and","夏伤暑",["or",["and","汗出","遇风"],"浴"]])
            args.update(prior_season="夏",prior_event="伤暑",current_season="秋",same_course=True)
        elif k.startswith("SW42."):
            out.update(quantifier="instance")
            args.update(instance="热厥例",paired_event=dict(state="饱",action="入房"))
        elif k.startswith("SW73."):
            a,b=_GROUPS[-2 if k=="SW73.7@63" else -1][3]
            out["guard"]=["and",["or",a[0],b[0]],a[1],a[2]]
            args.update(years=[a[0][:2],b[0][:2]],movement=a[1],arrival="early",same_year=True)
    if k in {"SW39.27@1","SW39.27@2"}:
        args["quantity"].update(unit="原文未列",dimension="unconverted")
        args["unit_stated"]=False
    if k=="SW46.26@1":
        args.update(ingredients=["泽泻","术"],distribution="each")
    if k in {"SW68.51@1","SW68.51@2","SW71C.21@1"}:
        args["quantity"]=dict(unit="度",dimension="calendar_arc",comparison="gt",value=30,remainder="unspecified")


def _evaluate(tree,facts):
    if isinstance(tree,str):
        return tree in facts
    op,*children=tree
    _check(op in ("and","or"),tree)
    return (all if op=="and" else any)(_evaluate(q,facts) for q in children)


def _truths(keys,subject,scope,branches,read):
    # 给定证据的幂集不等于所有实际病人或历年。只对照逻辑支，另验可实现的岁位。
    variables=list(dict.fromkeys(x for branch in branches for x in branch))
    formulae=[read(k) for k in keys]
    for k,f in zip(keys,formulae):
        _check(f["subject"][1]==subject and f["unless"]==["or"] and
               f["quantifier"] in {"instance","definition","forall"},k)
    positive=0
    for bits in product((False,True),repeat=len(variables)):
        facts={x for x,yes in zip(variables,bits) if yes}
        expected=any(set(p)<=facts for p in branches)
        _check(all(_evaluate(f["when"],facts)==expected for f in formulae),keys)
        positive+=int(expected)
    witnesses=[]
    for p in branches:
        missing=[x for x in p if not _evaluate(formulae[0]["when"],set(p)-{x})]
        _check(missing==list(p) and not set(variables)<=set(p),keys)
        witnesses.append(dict(full=list(p),withdrawals=missing,pooled_result=False))
    return dict(items=list(keys),subject=subject,scope=scope,parameters=variables,
                quantifiers=[f["quantifier"] for f in formulae],
                assignments=2**len(variables),triggered=positive,branches=witnesses,
                boundary=LIMITS[keys[0]])


def _counterexamples():
    # 全称量词分配、共享条件、以及“若”作或还是引出条件，各有不同读法。
    return [
      dict(item="SW12.49@8",given=["男子","色见左"],under_wu="重阳",
           swapped=["女子","色见左"],swapped_result="从",basis="同侧换人群即不能沿用。"),
      dict(item="SW19.49@1",given=["春","肺脉","沉涩不起"],combined=False,split=True,
           readings=[["悬绝沉涩"],["悬绝无根","沉涩不起"]],basis="据直解试分读，第二项可触发，未给悬绝沉涩。"),
      dict(item="SW19.49@2",given=["秋","沉涩","未有脏形"],expected=False,
           illegal="季节与脉形分开任选会误中。"),
      dict(item="SW19.49@3",given=["病热","脉大"],expected=False,
           illegal="脉大承泄，不可移给病热。"),
      dict(item="SW21.4@1",given=["惊"],expected=False,
           illegal="单字拆分会把惊单独当作惊恐。"),
      dict(item="SW35.6@16",given=["夏伤暑","浴"],season="秋",parallel=True,cumulative=False,
           missing_summer=False,basis="及作并举有浴这一独立途径，合取则还需汗出遇风。"),
      dict(item="SW42.61@7",given=["数醉"],alternative=True,joined=False,
           basis="以若作条件时，数醉仍为此人的前情，后项另待饱以入房。"),
      dict(item="SW50.22@1",given=["气实","形虚"],expected=False,illegal="交错配对不能触发常，也不以未中常自动推出病。"),
      dict(item="SW50.22@3",given=["谷盛","气虚"],expected=False,illegal="同一观察内谷气不可拆开择取。"),
      dict(item="SW50.22@5",given=["脉实","血虚"],expected=False,illegal="同一观察内脉血不可拆开择取。"),
      dict(item="SW69.11@28",given=["上临少阳"],year="戊寅",expected=True,
           other="只让少阴受上临管辖将遗漏戊寅、戊申。"),
      dict(item="SW71B.18@1",given=["太过"],subject="下加",expected=False,
           other="同一太过下改为下加，所称同天符，不是天符。"),
      dict(item="SW73.7@63",given=["戊申年","火运"],expected=False,illegal="不写先天而至会多收一支。"),
      dict(item="SW73.9@22",given=["丙寅年","先天而至"],expected=False,illegal="不写水运太过会多收一支。"),
    ]


def _alternatives(read):
    def applies(k,x):
        return _evaluate(read(k)["when"],set(x))
    check=[]
    for a,b,c in product((False,True),repeat=3):
        facts=[k for k,v in zip(("夏伤暑","汗出","遇风"),(a,b,c)) if v]
        for bath in (False,True):
            given=facts+(["浴"] if bath else [])
            main=applies("SW35.6@16",given)
            _check(main==(a and ((b and c) or bath)),"夏暑秋气")
            check.append(dict(given=given,parallel=main,cumulative=a and b and c and bath,
                              lose_summer=(b and c) or bath))
    drinks=[]
    for drunk,full in product((False,True),repeat=2):
        xs=(["数醉"] if drunk else [])+(["饱入房"] if full else [])
        drinks.append(dict(given=xs,alternative=applies("SW42.61@7",xs),
                           combined=drunk and full,conditional=dict(required_prior=drunk,
                              further_condition=full,applies_in_example=drunk and full)))
    pulse=[]
    for pair,combined,rootless,sunken in product((False,True),repeat=4):
        xs=(["春","肺脉"] if pair else [])+(["悬绝沉涩"] if combined else [])
        pulse.append(dict(correct_pair=pair,combined=combined,rootless=rootless,sunken=sunken,
                          joined=applies("SW19.49@1",xs),separate=pair and (rootless or sunken)))
    sides=[]
    for sex,side in product(("男子","女子"),("左","右")):
        term=("重阳" if sex=="男子" else "重阴") if (sex,side) in (
            ("男子","左"),("女子","右")) else None
        sides.append(dict(person=sex,colour_side=side,gloss=term,
                          fires_with_gloss=applies("SW12.49@8",[term] if term else [])))
    classifications=[]
    for example in (["气实","形实","脉实","血实"],["气实","形虚","脉实","血实"],
                    ["气虚","形虚","谷虚","脉虚","血虚"]):
        classifications.append(dict(given=example,reported_normal=[key for key in
            ("SW50.22@1","SW50.22@3","SW50.22@5") if applies(key,example)]))
    return dict(malaria=check,heat_reversal=drinks,paired_pulse=pulse,colour=sides,coexist=classifications,
                scope="同一热厥例，数醉、饱入房在附读中可同时成立，未立互斥。若作条件时前提与从句不互换。")


def _calendar(read):
    # 六元正纪明列二十四岁，按上临与下加分别查年份。不是由七个火候后件反推岁名。
    by_year={}
    for pos in range(1,28):
        k=f"SW71B.14@{pos}"
        f=read(k)
        if f["relation"] in ("上临","下加"):
            year=f["subject"][1][:2]
            a=f["args"]
            by_year[year]=dict(source=k,position=f["relation"],channel=a["channel"],
                               level="太过" if a["level"]=="太" else "不及")
    _check(len(by_year)==24,"二十四岁")
    for record in by_year.values():
        record["tianfu"]=(record["position"]=="上临" and
                           _evaluate(read("SW71B.18@1")["when"],{record["level"]}))
    fire={y:t["channel"] for y,t in by_year.items() if y[0]=="戊" and t["tianfu"]}
    _check(fire=={"戊子":"少阴","戊午":"少阴","戊寅":"少阳","戊申":"少阳"},"岁火上临")
    _check(sum(x["tianfu"] for x in by_year.values())==12,"上临十二岁")
    return dict(named_years=by_year,fire=fire,scope="上临按每一实际岁名检验，不让一个年位同时取少阴和少阳。")


def _ratio(n):
    return [n.numerator,n.denominator]


def _measurements(read,overrides,findings):
    def q(k):
        return read(k)["args"]["quantity"]
    ordered=["SW39.27@1","SW39.27@2","SW46.26@1","SW46.26@2"]
    first,second,each,last=[q(k) for k in ordered]
    _check([x["value"] for x in (first,second,each,last)]==[4,1,10,5] and
           all(x["dimension"]=="unconverted" for x in (first,second,each,last)) and
           each["distribution"]=="each" and read(ordered[2])["args"]["ingredients"]==["泽泻","术"],"原数与单位")
    base=["SW68.34@1","SW71C.21@1"]
    whole,half=[Fraction(*(read(k)["args"]["remainder"][x] for x in ("numerator","denominator"))) for k in base]
    _check(whole==half*2==Fraction(175,2) and half==43+Fraction(30,40) and
           all("remainder" not in overrides[k]["original"]["args"] for k in base),"一步与半步")
    d=read("SW08.12@8")["args"]
    _check(d["degrees"]==13 and d["remainder_positive"] and "remainder" not in d,"月行")
    _check(read("SW71C.71@2")["args"]["exact_fraction"] is None,"太半")
    counts=findings["SW56.preceding"]["data"]["adopted"]
    net=findings["SW56.duplicated"]["data"]["adopted"]
    _check(len(net)>=2 and counts["subtotal"]==360 and counts["unidentified"]==1,"气穴")
    return dict(
        quantities=dict(items=ordered,listed=[first["value"],second["value"]],
            relative_if_common_unit=[4,1],separate_ingredients=read(ordered[2])["args"]["ingredients"],
            weights_in_fen=[10,10,5],ratio=[2,2,1],joined_in_error=15,listed_total=25,
            scope="四与一未明单位。仅在同单位假设下求比。各十分分配给两物，五分另计，不给每一撮补入重量。"),
        motion=dict(items=["SW08.12@8"],whole=13,base_extra=None,commentary_extra=[7,19],
            mean=_ratio(Fraction(13)+Fraction(7,19)),constant_each_day=None,
            alternative_extras=[[1,4],[1,2]],scope="两种余量只作有奇不能定数的反例；王注明列朔望迟疾，不推逐日恒速。"),
        half_step=dict(items=[*base,"SW68.51@1","SW68.51@2"],unit="刻",whole=_ratio(whole),
            half=_ratio(half),unfilled_base=True,condition="初中同法且两余刻相合，按注家计算。",
            competing=_ratio(whole),wrong_sum=_ratio(2*whole),
            changed_unit="起刻六分与半刻不直接互换，不能用相邻起点替代时长。"),
        threshold=dict(items=["SW71C.71@2","SW70B.35@5"],literal="太半",
            exact=None,analogy=[6,10],models_under_more_than_half=[[6,10],[8,10]],
            scope="类经所举十去其六是比照。即使试作过半，仍不能据此定为三分之二。"),
        counts=dict(items=["SW56.33@8","SW56.58@8","SW60.37@11","SW73.19@43"],
            qi_xue=[counts["with_four"],counts["with_both_sides"]],unknown=counts["unidentified"],
            qi_fu=[[r["gross"],sum(r["repeated"]),r["net"]] for r in net if r["matches"]],
            wrong_swap=[net[0]["gross"]-sum(net[1]["repeated"]),net[1]["gross"]-sum(net[0]["repeated"])],
            re_shu=[findings["SW60.parallel"]["data"][t]["total"] for t in ("original","adopted")],
            lost_guard=dict(stated=5,listed=["心","脾","肾","肝"],lung_conditions=None),
            scope="计数之差不决定缺处身份。补热俞只据独立书证，不把差额作通用补文规则。"))


_WITNESSES=(
    ("素問吳註","素问吴注","玉版论要","女子色見於右，是為重陰；男子色見於左，是為重陽，皆謂之死也。","按性别限定左右。"),
    ("類經","类经","玉机真藏论","加之懸絕沉澀，則陰陽偏絕，無復充和之胃氣矣，是逆四時之脈也。","与所举季脉连读。"),
    ("黃帝素問直解","黄帝素问直解","玉机真藏论","其脈之至，皆懸絕無根，或沉澀不起者，是無胃氣，命曰逆四時也。","保留或字所指的另一分法。"),
    ("黃帝素問直解","黄帝素问直解","疟论","通承上文之意，而言此三陽瘧病，皆得之夏傷於暑，暑熱氣盛，藏於皮膚之內，腸胃之外。","秋段承前夏伤暑。"),
    ("重廣補注黃帝內經素問","重广补注黄帝内经素问","厥论","醉飽入房，內亡精氣，中虛熱入，由是腎衰，陽盛陰虛，故熱生於手足也。","醉饱入房并举，不能仅凭若字裁为唯一析取。"),
    ("素問吳註","素问吴注","气交变大论","上臨少陰，戊子戊午也。上臨少陽，戊寅戊申也。","按四岁分临两气。"),
    ("重廣補注黃帝內經素問","重广补注黄帝内经素问","六节藏象论","言有奇者，謂十三度外復行十九分度之七","补注所列分率，非底本明数。"),
    ("重廣補注黃帝內經素問","重广补注黄帝内经素问","六节藏象论","大率一月四分之而皆有遲疾遲速之度，固無常準矣。","王注所引太史说不主张每日等速。"),
    ("重廣補注黃帝內經素問","重广补注黄帝内经素问","六微旨大论","奇，謂三十日餘四十三刻又四十分刻之三十也。初中相合，則六十日餘八十七刻半也","读为同法两半步。"),
    ("素問識","素问识","腹中论","此蓋謂藘茹用烏鰂骨四之一。古法不必拘於秤量。","比值另验，不据以换算绝对量。"),
    ("類經","类经","病能论","十分者，倍之也。五分者，減半也。","各十分的两个对象分别计。"),
    ("類經","类经","六元正纪大论","然但宜衰其大半，便當止藥，如上篇云大毒治病、十去其六者是也。","比照十去其六，不足以强立恒定分数。"),
)


def entries():
    for archive,title,section,q,why in _WITNESSES:
        yield dict(scope="sw_limits",archive=archive,title=title,section=section,quote=q,
                   url="https://jicheng.tw/tcm/book/"+archive+"/index.html",reading=why)


def generate(research,read,overrides):
    studies={f["id"]:f for s in research["studies"] for f in s["findings"]}
    rows=[_truths(*row[:4],read) for row in _GROUPS]
    return dict(groups=rows,items=sum(len(x["items"]) for x in rows),
                branches=sum(len(x["items"])*len(x["branches"]) for x in rows),
                withdrawn=sum(len(x["items"])*sum(len(c["withdrawals"]) for c in x["branches"]) for x in rows),
                alternatives=_alternatives(read),contrasts=_counterexamples(),calendar=_calendar(read),
                questions=list(_QUESTIONS),anaphora=["SW02.10@5","SW19.41@9"],
                measurements=_measurements(read,overrides,studies),sources=list(entries()),
                proofs=[_LEAN+s for s in ("expansion","alternatives","common","branch_witness",
                    "indispensable","pooled_fails","not_singletons","half_ticks","relative_only",
                    "no_exact_half","omitted_count")],
                scope="同一人同一时点可以有多项分类。这里只检验原分支是否适用，未触发不产生反面判断。"
                      "候选解释与各分支的给定证据不代表临床发生率。")


def verify(research,read,overrides,data):
    from global_math import normal_forms
    items={i["id"]:(l,i) for l in research["locations"] if l["book"]=="素问" for i in l["items"]}
    selected={k for k,(l,i) in items.items() if l["line"]!=1327 and any("或" in c for c in i["conditions"])}
    _check(selected==set(LIMITS)=={k for row in data["groups"] for k in row["items"]},"或项分母")
    _check(data==generate(research,read,overrides),"分支表读回")
    for group in data["groups"]:
        for k in group["items"]:
            loc,i=items[k]
            f=read(k)
            _check(i["quote"]==loc["text"][i["start"]:i["end"]] and f["object"][1]==i["object"] and
                   f["subject"][1]==i["subject"] and k not in overrides,k)
            expected=[frozenset(x["full"]) for x in group["branches"]]
            cases=normal_forms(f["when"])
            _check(all(pos for c in cases for _,pos in c) and
                   [frozenset(t for t,_ in c) for c in cases]==expected,k)
            for a in expected:
                _check(not any(b<a for b in expected) and any(b-a for b in expected),k)
                for x in a:
                    _check(not any(b<=a-{x} for b in expected),k)
            if k.startswith("SW35."):
                _check(f["time"]["allowed"]==["秋"] and f["time_role"]=="guard",k)
            if k.startswith("SW73."):
                _check(set(f["time"]["branches"])=={"寅","申"},k)
    _check(data["alternatives"]["coexist"][0]["reported_normal"]==["SW50.22@1","SW50.22@5"]
           and data["alternatives"]["coexist"][1]["reported_normal"]==["SW50.22@5"],
           "同一观察允许多种分类")
    _check([t["fires_with_gloss"]for t in data["alternatives"]["colour"]]==[True,False,False,True],"男女与左右")
    _check(any(t["separate"] and not t["joined"] for t in data["alternatives"]["paired_pulse"]),
           "逆四时第二读法")
    _check(len(data["calendar"]["named_years"])==24 and
           read("SW69.11@35")["when"]==["and","太渊绝"],"相邻条不能套条件")
    for q in data["contrasts"]:
        if "expected" in q:
            k=q["item"]
            f=read(k)
            scope=q.get("subject",f["subject"][1])==f["subject"][1]
            _check((scope and _evaluate(f["when"],set(q["given"])))==q["expected"],k)
    for k in data["questions"]:
        f=read(k)
        _check(f["mode"]=="设问" and not f["args"]["asserted"] and f["args"]["substantive_context"]
               and f["args"]["query"]==_QUESTIONS[k],k)
    for k in data["anaphora"]:
        f=read(k)
        _check(f["mode"]=="语境" and f["args"]["referent"]=="preceding_claims"
               and not f["args"].get("substantive_context"),k)
    d=data["measurements"]
    _check(d["counts"]["wrong_swap"]==[369,361] and d["counts"]["re_shu"]==[49,59] and
           d["counts"]["qi_xue"]==[364,366],"计数与扣重")
    _check(d["half_step"]["half"]==[175,4] and d["motion"]["mean"]==[254,19],"有奇读法")
    _check(d["quantities"]["weights_in_fen"]==[10,10,5] and d["threshold"]["exact"] is None,"量纲与止限")
