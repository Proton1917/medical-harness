"""同次观察上的定向查询。分类、文字中的选方、作者治例和本草记载分层。
相同词项只开放指定检索方向，不自动合并药名、病名或任何处方。"""
from collections import Counter,defaultdict
from itertools import product
from global_books.bc import require
from global_math import normal_forms

_NS="MedicalHarness.Global.Books.BC.States."
# 列表限定可比位置。“黄疸”保留诊名角色，不能由发黄自动得到。
_LINKS={
    "小便不利":("sign",["SW35.41@3","SH06B.44@3","JG06.28@1","JG13.6@5","WB02F.10@2",
                          "SH08E.1@5","WB02C.35@2","WB02C.35@4"]),
    "下利":("sign",["SH07B.3@3","WB02A.29@1","WB03C.27@5"]),
    "咳逆上气":("sign",["JG07.65@1"]),
    "黄疸":("diagnosis",["SW17.50@3","SW17.50@7","LS74.4@8"]),
}
_TOPICS=(*_LINKS,"咳")
# 仅限各自原句。陈述某方主之，不是患者已经用了该方。
_KINDS={
    "diagnosis":["SW17.50@3","SW17.50@7","LS74.4@8","SW35.41@5"],
    "sign":["SW35.41@3","SW35.41@4","JG15.7@1"],
    "list":["LS10.6@32","LS10.10@37"],
    "outcome":["NJ53.14@5","SH08E.1@4","WB02C.35@1","WB02C.35@3"],
    "formula":["SH05B.44@1","SH06A.27@9","SH06B.44@3","SH07B.3@3","SH08E.1@5",
               "JG06.28@1","JG07.65@1","JG13.6@5","JG15.16@6","JG15.33@1",
               "WB01H.7@1","WB02A.29@1","WB02C.35@2","WB02C.35@4","WB02F.10@2","WB03C.27@5"],
    "report":["WB04C.8@19","WB04C.8@20"],
    "ban":["WB04C.8@10"],
}
_EFFECTS=("利小便","除黄疸","出汗","能令出汗")
_RX=("SH08E.3","JG15.18","WB02C.38")


def _rules(read):
    out=[]
    for kind,keys in _KINDS.items():
        for k in keys:
            f=read(k)
            require(not f["time"] and f["mode"] in ("陈述","否定","宜","可","禁"),k)
            s=f["subject"][1]
            if k=="JG13.6@5":
                require(s=="脉浮",k)
                prefix=[s]
                label=None
            elif k in ("SW17.50@3","SW17.50@7","LS74.4@8"):
                prefix=[s.removesuffix("者")]
                label=None
            else:
                prefix=[]
                label=None if s=="$patient" else s
            for path,excepts in product(normal_forms(f["when"]),normal_forms(f["unless"],True)):
                pos=list(dict.fromkeys(prefix+[x for x,truth in path+excepts if truth and x!=label]))
                neg=list(dict.fromkeys(x for x,truth in path+excepts if not truth))
                value=f["object"][1]
                if k=="JG15.7@1":
                    require(value=="小便必不利" and f["strength"]=="necessary",k)
                    value="小便不利"
                out.append(dict(source=k,kind=kind,label=label,positive=pos,negative=neg,
                                value=value,mode=f["mode"],strength=f["strength"]))
    return out


def _book(research,read):
    exact={word:[] for word in _TOPICS}
    partial=defaultdict(list)
    effects=[]
    counts=Counter()
    for l in research["locations"]:
        if l["book"]!="神农本草经" or not l["clause"]:
            continue
        for item in l["items"]:
            k=item["id"]
            f=read(k)
            op=f["predicate"]
            if op not in ("indication","effect"):
                continue
            counts[op]+=1
            value=f["object"][1]
            a=f["args"]
            if op=="indication":
                if value in exact:
                    require(f["when"]==["and"] and f["unless"]==["or"] and not f["time"],k)
                    exact[value].append(k)
                for word in _TOPICS:
                    if word!=value and word in value:
                        partial[word].append(k)
                if "欬" in value:
                    partial["咳"].append(k)
            elif value in _EFFECTS:
                require(f["when"][0]=="and" and f["unless"]==["or"] and not f["time"],k)
                effects.append(dict(source=k,material=a["material"],scope=a["scope"],
                                    bearer=a["bearer"],requires=f["when"][1:],value=value,
                                    strength=f["strength"]))
    return dict(counts=dict(counts),exact=exact,blocked=dict(partial),effects=effects)


def _recipes(locations,read):
    result=[]
    for loc in _RX:
        members=[]
        for item in locations[loc]["items"]:
            k=item["id"]
            if item["relation"] not in ("列药","组成","入方"):
                continue
            f=read(k)
            require(f["predicate"]=="ingredient" and f["args"]["position"]==len(members)+1,k)
            members.append(dict(item=k,wording=item["quote"],material=f["args"]["material"]))
        result.append(dict(book=loc[:2],name=read(members[0]["item"])["args"]["prescription"],members=members))
    return result


def consult(data,labels=(),present=(),absent=(),align=(),materials=()):
    """一次调用固定同一患者、同次发作、同一观察。不同调用互不拼接。
    align 指已经另证同指的表现或诊名。药材查询另需同一药材、承担对象与制法条件。"""
    seen,no,classes=set(present),set(absent),set(labels)
    if (seen|classes) & no or {"小便利","小便不利"}<=seen:
        return dict(status="incompatible",hits=[],lookup={},effects=[])
    hits=[]
    names=set()
    # 此处检查临床语句原有前件，不以检索结果补前件，也不以另一书诊名扩展本书分类。
    for rule in data["rules"]:
        if rule["label"] is not None and rule["label"] not in classes:
            continue
        if not set(rule["positive"])<=seen or not set(rule["negative"])<=no:
            continue
        if rule["source"] not in hits:
            hits.append(rule["source"])
        if rule["mode"]!="否定" and rule["kind"] in ("sign","diagnosis"):
            names.add((rule["kind"],rule["value"]))
    names.update(("sign",word) for word in seen)
    names.update(("diagnosis",word) for word in classes)
    lookup={l["term"]:l["targets"] for l in data["links"] if
            (l["kind"],l["term"]) in names and l["term"] in align}
    effects=[]
    for drug,bearer,conditions in materials:
        for e in data["book"]["effects"]:
            if drug==e["material"] and bearer==e["bearer"] and set(e["requires"])<=set(conditions):
                effects.append(e["source"])
    return dict(status="supported_query",hits=hits,lookup=lookup,effects=effects)


def _tests(data):
    rows=[]
    for label,classes,seen,no in [
        ("尿证单项",[],["小便不利"],[]),
        ("厥阴疟",["足厥阴疟"],[],[]),
        ("酒黄疸",["酒黄疸"],[],[]),
        ("目黄",[],["目黄"],[]),
        ("发黄字面",[],["发黄"],[]),
        ("溺黄赤而无安卧证据",[],["溺黄赤"],[]),
        ("两条诊黄疸均适用",[],["目黄","溺黄赤","安卧"],[]),
        ("二经病候并列",["脾足太阴之脉","肾足少阴之脉"],["脾足太阴之脉所生病","肾足少阴之脉所生病"],[]),
        ("复合咳证",[],["咳逆上气"],[]),
        ("咳单项",[],["咳"],[]),
        ("下利单项",[],["下利"],[]),
        ("兼有两个分类",["虚劳","太阳病"],["腰痛","少腹拘急","小便不利","发汗后","脉浮","微热","消渴"],[]),
        ("同一观察明否相撞",[],["小便不利"],["小便不利"]),
        ("十枣汤仅见下利",["太阳中风"],["下利"],[]),
        ("已服桂枝汤的本条病人",[],["服桂枝汤","仍头项强痛","翕翕发热","无汗","心下满微痛","小便不利"],[]),
        ("同条另一病史",[],["下之","仍头项强痛","翕翕发热","无汗","心下满微痛","小便不利"],[]),
        ("同一病人两书各有方证",["阳明","阳明温病"],
         ["但头汗","齐颈而还","小便不利","渴引水浆","但头汗出","身无汗","渴欲饮水","腹满","舌燥黄"],["身汗出"]),
        ("作者治例缺少例外证据",["气复浮肿"],["温热","愈后阳气暴复","阴仍亏"],[]),
        ("作者治例范围齐备",["气复浮肿"],["温热","愈后阳气暴复","阴仍亏"],["暑温","湿温"]),
        ("感燥有咳",["感燥"],["咳"],[]),
        ("痞气久不愈",["痞气"],["久不愈"],[]),
    ]:
        aligned=consult(data,classes,seen,no,_TOPICS)
        off=consult(data,classes,seen,no)
        require(off["hits"]==aligned["hits"] and not off["lookup"],label)
        rows.append(dict(label=label,classes=classes,observed=seen,absent=no,result=aligned))
    return rows


def _witnesses(data):
    witnesses=[]
    for rule in data["rules"]:
        groups=[[rule["label"]] if rule["label"] else [],rule["positive"],rule["negative"]]
        source=rule["source"]
        full=consult(data,*groups,align=_TOPICS)
        require(source in full["hits"],source)
        missing=[]
        for j,group in enumerate(groups):
            for value in group:
                trial=[list(xs) for xs in groups]
                trial[j].remove(value)
                require(source not in consult(data,*trial)["hits"],(source,j,value))
                missing.append([j,value])
        witnesses.append(dict(source=source,full=full["hits"],withdrawals=missing))
    return witnesses


def _material_queries(data):
    trials=[]
    for drug,part,guards in (("旋花","旋花的根",[]),("粟米","陈粟",[]),
          ("葱实","葱实的茎",["作汤"]),("桑根白皮","桑根白皮的叶",[]),
          ("大枣","大枣的叶",["覆麻黄"])):
        def effects(bearer,needs):
            return consult(data,materials=[(drug,bearer,needs)])["effects"]
        full=effects(part,guards)
        main=effects(drug,guards)
        require(full and not set(full)&set(main),part)
        trials.append(dict(drug=drug,bearer=part,conditions=guards,full=full,main=main,
                           unqualified=effects(part,[])))
    return trials


def generate(research,read,overrides):
    locs={l["key"]:l for l in research["locations"]}
    book=_book(research,read)
    rules=_rules(read)
    links=[]
    for word,(kind,keys) in _LINKS.items():
        for k in keys:
            require(any(row["source"]==k and
                    ((word==row["value"] and row["kind"]==kind) or
                     (kind=="sign" and word in row["positive"])) for row in rules),k)
        links.append(dict(term=word,kind=kind,endpoints=keys,targets=book["exact"][word],
                          direction="observation_to_indication_lookup"))
    data=dict(book=book,rules=rules,links=links,recipes=_recipes(locs,read))
    data["trials"]=_tests(data)
    data["witnesses"]=_witnesses(data)
    data["materials"]=_material_queries(data)
    base=_book(research,lambda k:overrides.get(k,{}).get("original",read(k)))
    require(base["exact"]==book["exact"] and base["effects"]==book["effects"],"本草五项查询异读")
    data["originalCounts"]=base["counts"]
    data["boundary"]=dict(
        expected=["SH08E.4@9","JG15.19@9"],stop="WB02C.39@6",
        previous="JG07.65@5",compound="WB02C.40@12",variant="JG15.33@2",
        report=["WB04C.8@19","WB04C.8@20"],exclusions=["暑温","湿温"])
    data["proofs"]=[_NS+n for n in ("aligned_iff","separate_iff","no_reverse","class_overlap",
                                     "formula_limit","shared_columns","reported_only")]
    data["scope"]="按同一患者、同次发作及同一观察查询。对齐只准回查本草主治，不增加病名、药位、疗效或处置许可。各分书分类可并存，书中主之和吴氏自述分开。"
    return data


def verify(research,read,overrides,data):
    require(data==generate(research,read,overrides),"观察与方药连接变动")
    book=data["book"]
    require(book["counts"]=={"indication":1515,"effect":1335}
            and data["originalCounts"]=={"indication":1510,"effect":1324},"本草主治功效实查范围")
    require({k:len(v) for k,v in book["exact"].items()}==
            {"小便不利":2,"下利":1,"黄疸":8,"咳":0,"咳逆上气":1},"本草完整主治")
    require("BC121.7@13" in book["blocked"]["下利"] and
            "BC161.4@9" in book["blocked"]["咳"] and "BC001.3@7" in book["blocked"]["咳"],"复合词遮蔽")
    for t in data["links"]:
        for k in t["targets"]:
            f=read(k)
            require(f["predicate"]=="indication" and f["object"][1]==t["term"],k)
    for x in data["trials"]:
        hits=x["result"]["hits"]
        require(not any(k.startswith("BC") for k in hits),x)
    examples={r["label"]:r["result"] for r in data["trials"]}
    require(examples["尿证单项"]["hits"]==[] and examples["下利单项"]["hits"]==[]
            and examples["咳单项"]["lookup"]=={} and examples["目黄"]["hits"]==["SW17.50@7"]
            and examples["发黄字面"]["lookup"]=={} and examples["痞气久不愈"]["lookup"]=={},"词形误接")
    require("SW35.41@5" in examples["厥阴疟"]["hits"] and read("SW35.41@5")["mode"]=="否定"
            and "黄疸" not in examples["酒黄疸"]["lookup"],"明否与类名")
    # 保留第71条与虚劳第6.15条的原对照。金匮第13.4条也能由本次四候单独定位。
    overlap=set(examples["兼有两个分类"]["hits"])
    require(overlap-{"JG13.6@5"}=={"SH06B.44@3","JG06.28@1"} and "JG13.6@5" in overlap
            and set(examples["同一病人两书各有方证"]["hits"])==
            {"SH08E.1@4","SH08E.1@5","WB02C.35@3","WB02C.35@4"},"同次不同分类")
    _wuling(research,read,data)
    require("WB04C.8@19" not in examples["作者治例缺少例外证据"]["hits"] and
            {"WB04C.8@19","WB04C.8@20"}<=set(examples["作者治例范围齐备"]["hits"]),"治例例外")
    require(all(not x["main"] and (not x["conditions"] or not x["unqualified"])
                for x in data["materials"]),"跨部位及制法")
    for x in data["boundary"]["expected"]:
        require(read(x)["strength"]=="expected" and read(x)["object"][1]=="小便利",x)
    require(read("WB02C.39@6")["relation"]=="止于" and read("JG15.33@2")["mode"]=="异文"
            and read("WB02C.40@12")["object"][1]=="热结黄疸" and
            read("JG07.65@5")["args"]["prior_amount"]==1,"方后与引文")
    require(all(r["name"]=="茵陈蒿汤" for r in data["recipes"]) and
            [[x["wording"] for x in r["members"]] for r in data["recipes"]]==[
                ["茵陳蒿（六兩）","梔子（十四枚，擘）","大黃（二兩，去皮）"],
                ["茵陳蒿（六兩）","梔子（十四枚）","大黃（二兩）"],
                ["茵陳蒿（六錢）","梔子（三錢）","生大黃（三錢）"]],"三方原列")


def _wuling(research,read,data):
    shared=["脉浮","小便不利","微热","消渴"]
    sh,jg="SH06B.44@3","JG13.6@5"
    source={it["id"]:it for loc in research["locations"] if loc["key"]=="JG13.6" for it in loc["items"]}
    require(source[jg]["subject"]=="脉浮者" and source[jg]["conditions"]==["小便不利","微热消渴"]
            and source["JG13.6@2"]["object"]=="微热消渴","金匮第13.4条原分项")
    for n in (3,4,5):
        f=read("JG13.6@"+str(n))
        require(f["subject"][1]=="脉浮" and f["when"]==["and",*shared[1:]] and
                f["unless"]==["or"],"第13.4条两法与方句同取四候")
    require(read(sh)["subject"][1]=="太阳病" and read(sh)["when"]==["and","发汗后",*shared]
            and read(sh)["object"][1]==read(jg)["object"][1]=="五苓散","第71条分类与发汗史")
    # 枚举四候、发汗后、太阳病的全部给证组合，缺项不等于明否。
    for mask in product((False,True),repeat=6):
        seen=[x for x,on in zip(shared+["发汗后"],mask) if on]
        labels=["太阳病"] if mask[5] else []
        hits=consult(data,labels,seen)["hits"]
        require((jg in hits)==all(mask[:4]) and (sh in hits)==all(mask),("五苓散同例",mask))
    require(consult(data,["太阳病"],shared+["发汗后","小便利"])["status"]=="incompatible",
            "同次小便利与不利")
