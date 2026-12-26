"""吴氏三焦。相同病程内按观察给定局部判断，病初、现见和传后分别绑定。"""
from global_ledger import require
from global_math import normal_forms

START=("WB01A.7@1","WB01A.7@2")
NAME="WB01A.10@1"
NEGATIVE=("WB01A.11@1","WB01A.11@2")
CENTER=("WB02A.3@1","WB02A.3@2")
HICCUP=("WB02A.27@2","WB02A.27@3")
MOVE=("WB02A.5@24","WB02A.5@25")
ORDER="WB02A.5@26"
PULSE="脉不缓不紧而动数"
LIMIT=["暑温","湿温","温疟"]
SIGNS=["面目俱赤","语声重浊","呼吸俱粗","大便闭","小便涩","苔老黄","但恶热","不恶寒","日晡加重"]
BODY=["尺肤热","头痛","微恶风寒","身热","自汗","咳","午后热甚"]
KEYS=(*START,NAME,"WB01A.10@2",*NEGATIVE,*CENTER,*HICCUP,*MOVE,ORDER,
      "WB02A.3@6","WB02A.3@7","WB02A.3@8","WB02A.28@6","WB02A.28@8")


def _rules(read):
    out=[]
    for k in (*START,NAME,*NEGATIVE,*CENTER,*HICCUP,*MOVE):
        f=read(k)
        subject=f["subject"][1]
        scope="onset" if k in START else "later" if k in MOVE else "current"
        relation=("site" if k in HICCUP or k in START else "destination" if k in MOVE or k==CENTER[0] else "classification")
        if k in NEGATIVE:
            require(f["mode"]=="否定" and subject in ("脉不缓者","脉不紧者"),k)
        for path in normal_forms(f["when"]):
            positive=[subject]+[v for v,yes in path if yes]
            negative=[v for v,yes in path if not yes]
            if k in NEGATIVE:
                # 只比较本段太阴温病与太阳中风、伤寒。不能从未见缓脉反推“不缓”。
                positive=["太阴病","脉不缓" if k==NEGATIVE[0] else "脉不紧"]
            if k in CENTER:
                require(f["unless"]==["or",*LIMIT],k)
                negative+=f["unless"][1:]
            out.append(dict(source=k,present=positive,absent=negative,scope=scope,
                            relation=relation,value=f["object"][1],positive=f["mode"]!="否定"))
    return out


def _forward(rules,present,absent):
    """先给齐同一观察上的前件。只传递本书的温病命名及明写的脉候分量。"""
    known=set(present)
    if PULSE in known:
        known.update(("脉不缓","脉不紧","动数"))
    require(not known.intersection(absent),"同一证据既肯定又否定")
    traces={}
    for _ in range(2):
        for row in rules:
            if set(row["present"])<=known and set(row["absent"])<=set(absent):
                key=row["source"]
                traces[key]=dict(scope=row["scope"],relation=row["relation"],
                                 value=row["value"],positive=row["positive"])
                if key==NAME:known.add(row["value"])
    return traces


def _tests(rules):
    cases=[
        ("太阴病首支",["太阴病",PULSE,*BODY],[]),
        ("两寸独大支",["太阴病","两寸独大",*BODY],[]),
        ("只见口渴",["太阴病","渴"],[]),
        ("只给温病",["温病"],[]),
        ("例外未知",["温病",*SIGNS],[]),
        ("明确湿温",["温病","湿温",*SIGNS],["暑温","温疟"]),
        ("同次多项定位",["温病",*SIGNS,"哕","声断续","时微时甚"],LIMIT),
        ("连声哕",["哕","连声"],[]),
        ("缺时微时甚",["哕","声断续"],[]),
        ("只给下焦",["下焦"],[]),
        ("上焦病未给不治",["上焦病"],[]),
        ("上焦病不治",["上焦病","不治"],[]),
        ("中焦病不治",["中焦病","不治"],[]),
    ]
    return [dict(test=t,present=p,absent=a,trace=_forward(rules,p,a)) for t,p,a in cases]


def generate(research,read,overrides):
    locs={x["key"]:x for x in research["locations"] if x["book"]=="温病条辨"}
    sources={}
    for k in KEYS:
        code,j=k.split("@")
        v=locs[code]
        x=v["items"][int(j)-1]
        require(x["id"]==k and x["quote"]==v["text"][x["start"]:x["end"]] and
                x["mode"]==read(k)["mode"],k)
        sources[k]=dict(line=v["line"],chapter=v["chapter"],clause=v["clause"],
                        quote=x["quote"],speaker=x["speaker"],layer=x["layer"])
    rules=_rules(read)
    order={m:f["time"] for m,f in (("original",overrides[ORDER]["original"]),("selected",read(ORDER)))}
    return dict(sources=sources,rules=rules,tests=_tests(rules),ordering=order,
        assumptions=["同人同病程同次观察可同时获得多个判断。病初所在、现时定位与不治传后分开。",
                     "第三条太阴病的两种脉候各可与其余共同前件成支，渴与不渴均保留。吴注两项否定各须相应的明示脉候。",
                     "中焦首条的三个明列例外须有排除依据。哕的两支依第八条分句及自注另论，保留上句阳明温病实热壅塞的另一种统读可能。",
                     "传至中焦及哕属下焦可同现于一份假设输入，前者说病程、后者说哕的病位。无三焦互斥、逆向确诊或跨书病名等同假设。"],
        reading="WBC.sequence",limit="首尾次序单列异读，不把起点改成当前所在，也不由当前所见补造整个既往传变。")


def verify(research,read,overrides,data):
    require(data==generate(research,read,overrides),"三焦模型重建")
    tests={x["test"]:x["trace"] for x in data["tests"]}
    require(set(tests["太阴病首支"])=={NAME,*START,*NEGATIVE} and
            set(tests["两寸独大支"])=={NAME,*START} and not tests["只见口渴"],"两种脉候")
    require(all(not tests["太阴病首支"][k]["positive"] for k in NEGATIVE),"注文否定")
    require(all(set(tests[t])==set(START) for t in ("只给温病","例外未知","明确湿温")),"中焦入口")
    mixed=tests["同次多项定位"]
    require(set(mixed)=={*START,*CENTER,HICCUP[1]} and mixed[HICCUP[1]]["value"]=="下焦" and
            mixed[CENTER[1]]["value"]=="阳明温病" and mixed[CENTER[0]]["value"]=="中焦","同次兼容")
    require(set(tests["连声哕"])=={HICCUP[0]} and not tests["缺时微时甚"] and
            not tests["只给下焦"],"不得反推病名")
    require(not tests["上焦病未给不治"] and set(tests["上焦病不治"])=={MOVE[0]} and
            set(tests["中焦病不治"])=={MOVE[1]},"传后先决条件")
    for mode,(a,b) in (("original",("始下焦","终上焦")),("selected",("始上焦","终下焦"))):
        edge=data["ordering"][mode]
        require(edge["op"]=="before" and (edge["first"],edge["second"])==(a,b),mode)
    for row in data["rules"]:
        key=row["source"]
        yes,no=row["present"],row["absent"]
        require(key in _forward(data["rules"],yes,no),key)
        for x in yes:
            require(key not in _forward(data["rules"],[v for v in yes if v!=x],no),key)
        for x in no:
            require(key not in _forward(data["rules"],yes,[v for v in no if v!=x]),key)
