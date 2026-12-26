"""《温病条辨》通则、条件、治验与实际判断。按旧分项选择核读范围，不把命中当成错误。"""
from collections import Counter
from global_ledger import require
from global_math import normal_forms
from global_books.wb import REF, math_binding


# 以实际受影响的分项为索引，保留语境所需的同段证据。
GROUPS = {
    "summer":("WB01D.12",[1,2,3,5,6,7],"暑病不忌者","同段暑病与湿温不忌辛温。未把不忌读成必须使用。"),
    "sweat":("WB01D.17",[7,8,9,10,11,12,13,14,15],"若暑溫、濕溫則又不然",
             "若字另起两类，限于紧接前文的通常治法。汗解、主动发汗和自然得汗分列。"),
    "threeSeeds":("WB01F.2",range(1,9),"長夏深秋冬日同法",
                  "先列证后命名。三仁汤及汗、下、润的后果只在本条证群检验。列明同法季节不证明其余季节禁用。"),
    "yellow":("WB02C.29",[1,2],"必發黃，黃者梔子柏皮湯主之",
              "前半句的必发黄是预后。后半句以黄者为对象，必须另给本次已经发黄的证据。"),
    "wet":("WB02H.51",range(1,7),"汗出熱解，繼而復熱",
           "本证承全条内外湿合及复热先后。误认、徒清、徒祛各有附加条件，不是黄芩滑石汤的前提。"),
    "jaundice":("WB02I.22",range(18,30),"即以黃疸一證而言",
               "所列和法、泻热、补益等都在黄疸论域。单见酒客或表虚不能取用这里的后件。"),
    "depletion":("WB04A.3",[16,17,18,19,23],"其有陽氣有餘，陰精不足，又為溫熱升發之氣所鑠",
                 "辛凉止汗须汗自出。甘凉甘润养阴承三项共同前件，未硬加汗出。大较另作为通常论述。"),
    "edema":("WB04C.8",range(1,27),"暑溫、濕溫不在此例",
             "腰上下肿等为转引。吴氏治验以气复浮肿、风温或温热、阳复阴亏为限，另排暑温湿温。"),
    "postpartum":("WB05B.10",[1,2,3],"然惟血寒而滯者為宜，若血虛而熱者斷不可用",
                  "所论为产后用当归、川芎。血寒与滞并需，血虚与热并需。血虚而热不能作处方名。"),
    "pregnancy":("WB05C.12",[1,6,8,9,10,11,20,21,22,38,39],"重者兩料（滑過三、四次者）",
                 "本段论每三月殒胎，重者另限滑过三四次。速成速堕及速堕速成用不同次事件。"),
    "order":("WB02K.7",[21,22,23,24,25,26],"先滯（俗所謂痢疾）後利（俗謂之泄瀉）者易治",
             "滞与利、滞与疟各有两种先后。只接受同一病程内给定的一对事件，先后是条件，易治或难治才是结论。"),
    "timing":("WB03F.20",[1,2,3],"先便後血","先后描述所举病程，是援用条件。"),
    "days":("WB03D.43",[6,7,8,9],"輕者三、五日而解，重者七、八日而解",
            "按底本列出的日数作离散取值。未给四日不表示四日不能解。"),
}
HISTORIES = [
    ("WB01I.24",1,34,"車姓","车某"),
    ("WB05C.4",5,31,"余治一婦","所治妇人"),
    ("WB06B.26",1,21,"愚兒三歲","吴瑭之子"),
]
QUOTED = [("WB02G.29",1,5),("WB02G.30",1,5),("WB06C.9",2,12)]
DAMP=["脉缓身痛","舌淡黄滑",["or","渴少饮","不渴"],"汗出热解复热","水谷湿不运","外感湿"]
YELLOW=["不甚渴","腹不满","无汗","小便不利","心中懊憹"]
THERMAL=["阳气有余","阴精不足","温热所烁"]
EDEMA=[["or","风温","温热"],"愈后阳气暴复","阴仍亏"]
EXAMPLES = {
    "WB01D.12@1": ([],["暑病","湿温"]),
    "WB01D.17@8": ([],["暑温","湿温"]),
    "WB01D.17@9": ([],["暑温","湿温"]),
    "WB01D.17@10": ([],["暑温","湿温"]),
    "WB02C.29@1": (YELLOW,[]),
    "WB02C.29@2": ([*YELLOW,"已发黄"],[]),
    "WB04A.3@17": ([*THERMAL,"汗自出"],[]),
    "WB04A.3@18": (THERMAL,[]),
    "WB05B.10@2": (["血寒","滞"],[]),
    "WB05B.10@3": (["血虚","热"],[]),
    "WB05C.12@10": (["每三月殒胎","重者",["or","曾殒胎三次","曾殒胎四次"]],[]),
    "WB05C.12@11": (["每三月殒胎","重者","服两料",["or","曾殒胎三次","曾殒胎四次"]],[]),
}
for _j,_extra in enumerate(([],[],["误作伤寒"],["徒清热"],["徒祛湿"],[]),1):
    EXAMPLES["WB02H.51@"+str(_j)]=([*DAMP,*_extra],[])
for _j in range(19,24):
    EXAMPLES["WB04C.8@"+str(_j)]=(EDEMA,["暑温","湿温"])


def _index(research,read):
    locs={v["key"]:v for v in research["locations"] if v["batch"].startswith("WB")}
    high=[]
    count=Counter()
    for loc in locs.values():
        for x in loc["items"]:
            count["items"]+=1
            k=x["id"]
            f=read(k)
            require(x["quote"]==loc["text"][x["start"]:x["end"]] and x["mode"]==f["mode"],k)
            if x["mode"] in REF:
                count["reference"]+=1
            if x["mode"] in ("可","禁","宜") and x["layer"] in ("正文","注文") and not (
                x["conditions"] or x["exceptions"] or x["time"]):
                high.append(k)
                count["has_current_limits"]+=bool(f["time"] or len(f["when"])>1 or len(f["unless"])>1)
            if x["layer"]=="方文" and x["speaker"]!="吴瑭":
                count["cited_recipes"]+=1
    require(count["items"]==13187 and count["cited_recipes"]==21,"温病范围")
    return locs,dict(count,unqualified_actions=len(high),
        criterion="逐项回查原语气和切片。统计原正文、注文中未另列条件、例外或时点的宜禁可。主体内仍可能自有限制，命中不等于错录。")


def _attribution(locs,read):
    reports=[]
    for code,first,last,anchor,who in HISTORIES:
        loc=locs[code]
        require(anchor in loc["text"],code)
        keys=[]
        for x in loc["items"][first-1:last]:
            k=x["id"]
            delta=math_binding(loc,x)
            require(delta["attribution"]=="reported_observation" and
                    delta["attributed_to"]=="吴瑭" and read(k)["quantifier"]=="instance"
                    and read(k)["args"]["case_subject"]==who,k)
            keys.append(k)
        reports.append(dict(person=who,items=keys,anchor=anchor))
    recipes={}
    for code,first,last in QUOTED:
        for x in locs[code]["items"][first-1:last]:
            k=x["id"]
            delta=math_binding(locs[code],x)
            require(delta["attribution"]=="cited_recipe" and delta["attributed_to"]==x["speaker"],k)
            recipes[k]=x["speaker"]
    return dict(histories=reports,cited_recipes=recipes,
                trial=dict(observed=["车某"],action="下",source="WB01I.24@17",
                           models=[dict(index_patient=True,other_patient=b) for b in (False,True)]),
                limit="同一医案中所记的判断约束该例。两模型保留车某案内判断，只改变另一病例，不能用该治验推出另一例也应下。")


def _controls(read):
    # 固定规则主体与时点以后，逐项撤去显式前件。反例不把缺证补作相反状态。
    out={}
    for k,(need,exceptions) in EXAMPLES.items():
        f=read(k)
        require(f["when"]==["and",*need] and f["unless"]==["or",*exceptions],k)
        paths=normal_forms(f["when"])
        out[k]=dict(subject=f["subject"][1],result=f["object"][1],mode=f["mode"],
                    alternatives=[[term for term,positive in p if positive] for p in paths],
                    exclude=exceptions)
    return out


def _time(read):
    seq=[read("WB05C.12@"+str(j))["time"] for j in (20,21)]
    pairs=[[[t["first"],t["first_occurrence"]],[t["second"],t["second_occurrence"]]] for t in seq]
    require(pairs==[[["成胎",0],["堕胎",0]],[["堕胎",0],["成胎",1]]],"成堕复发")
    require(read("WB03F.20@1")["time"]==read("WB03F.20@3")["time"] and
            read("WB03F.20@1")["time_role"]==read("WB03F.20@3")["time_role"]=="guard","先便后血")
    flow=[]
    for j in (21,24,25,26):
        k=f"WB02K.7@{j}"
        f=read(k)
        require(f["time_role"]=="guard" and f["time"]["op"]=="before",k)
        flow.append(dict(source=k,first=f["time"]["first"],second=f["time"]["second"],
                         judgment=f["object"][1]))
    return dict(flow=flow,pairs=pairs,order=[pairs[0][0],pairs[0][1],pairs[1][1]],
                days=[read("WB03D.43@"+str(j))["time"] for j in (7,8)],
                control=dict(reuse_first_pregnancy=False,insert_day_four=False,reverse_order=False))


def generate(research,read,overrides):
    locs,coverage=_index(research,read)
    groups={}
    for tag,(line,numbers,phrase,basis) in GROUPS.items():
        loc=locs[line]
        require(phrase in loc["text"],line)
        groups[tag]=dict(items=[line+"@"+str(n) for n in numbers],book=loc["book"],chapter=loc["chapter"],
                         clause=loc["clause"],line=loc["line"],anchor=phrase,basis=basis)
    return dict(coverage=coverage,groups=groups,controls=_controls(read),time=_time(read),
                attribution=_attribution(locs,read),
                uncertainty=[
                    "暑温、湿温另论只排除特定通常支，不能推出每个暑温、湿温患者都可发汗。",
                    "卷四不在此例是否还指更前面的反问，另保留宽窄读法。两读都不把仲景转述并成吴氏通则。",
                    "血寒而滞和血虚而热同时作为同次输入时会有宜禁分歧，原文并未报告这样的同一病例。",
                    "保胎论所谓永不堕胎只记吴氏在所列条件下的判断，不能从获效多矣推出全称疗效。"])


def verify(research,read,overrides,data):
    """按正反例回代前件。撤证、倒序和换病程均不得借用原判断。"""
    require(data==generate(research,read,overrides),"温病适用域读回")
    for k,c in data["controls"].items():
        f=read(k)
        absent=set(c["exclude"])

        def meets(node,yes,no):
            if isinstance(node,str):return node in yes
            op,*rest=node
            if op=="not":return meets(rest[0],no,yes)
            return (all if op=="and" else any)(meets(v,yes,no) for v in rest)

        def applies(yes,no):
            return meets(f["when"],yes,no) and not yes&no and all(
                meets(t,no,yes) for t in f["unless"][1:])

        for terms in c["alternatives"]:
            facts=set(terms)
            require(applies(facts,absent),k)
            for t in facts:require(not applies(facts-{t},absent),(k,"撤前件",t))
            for t in absent:
                require(not applies(facts,absent-{t}) and not applies(facts|{t},absent-{t}),(k,"例外",t))
    directions=[("滞","利","易治"),("利","滞","难治"),("滞","疟","易治"),("疟","滞","难治")]
    for row,(a,b,result) in zip(data["time"]["flow"],directions):
        require((row["first"],row["second"],row["judgment"])==(a,b,result),row)
        f=read(row["source"])
        require(f["frame"]=="event_pair" and f["time"]["scope"]=="episode" and
                (f["args"]["first_event"],f["args"]["second_event"])==(a,b),row)
    order=data["time"]["order"]
    for left,right in data["time"]["pairs"]:
        require(order.index(left)<order.index(right),"不能共用同次成胎")
    require(order[0]!=order[-1] and len(order)==3,"反复成胎与堕胎")
    light,heavy=data["time"]["days"]
    require(light["op"]=="day_choice" and light["days"]==[3,5] and 4 not in light["days"]
            and heavy["days"]==[7,8],"轻重日数")
    require(read("WB05B.10@2")["object"]==read("WB05B.10@3")["object"]==["action","用当归、川芎"]
            and read("WB05B.10@2")["args"]["only_if"]==["血寒","滞"]
            and all(read(f"WB05B.10@{j}")["subject"][1]=="产后" for j in (2,3)),"产后宜禁论元")
    require(read("WB02C.29@1")["strength"]=="necessary" and
            read("WB02C.29@2")["args"]["requires_observation"]=="已发黄","预后不能替代已发黄")
    for j in range(1,7):
        f=read(f"WB02H.51@{j}")
        require(f["time_role"]=="guard" and f["time"]==dict(op="before",first="汗出热解",
                second="复热",scope="episode"),"湿温复热顺序")
    require(read("WB01F.2@8")["time"]["seasons"]==["长夏","深秋","冬日"],"三仁汤时令")
    require(all(read(f"WB01F.2@{j}")["when"][1:8]==read("WB01F.2@1")["when"][1:] for j in range(2,9)),
            "上焦第四十三条方证")
    require(all("疸病" in read(f"WB02I.22@{j}")["when"] for j in range(21,29)),"黄疸论域")
    m=data["attribution"]["trial"]["models"]
    require(all(x["index_patient"] for x in m) and {x["other_patient"] for x in m}=={False,True},
            "医案不自动推广")
