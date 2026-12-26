"""《金匮》与本草的同名主语。对齐义项后仍须分开味入、味走、部位、制法和方义。"""
from collections import Counter,defaultdict
from itertools import product
from global_ledger import require

BIND={
    "JG01A.3@4":("taste","酸"),
    "JG01A.3@6":("taste","甘"),
    "JG01B.8@5":("calendar","少阳"),
    "JG05.20@1":("site","脉诊","少阴"),
    "JG05.20@2":("site","脉诊","少阴"),
    "JG14A.14@7":("site","脉诊","少阴"),
    "JG14A.14@8":("site","脉诊","少阴"),
    "JG14B.2@10":("site","脉诊","少阳"),
    "JG14B.2@11":("site","脉诊","少阴"),
    "JG20.33@5":("gestation","太阴"),
}
_LIMITS={
    "taste":"同一味名只对齐所论味类。入不等于走或先入。肝虚的用药限定与一般味入分开，焦苦不去焦字。",
    "calendar":"冬至之后以甲子候少阳，可与七难首个甲子对读。起于夜半与王时六十日各有所据，不套入司天、人体脉位或少阳病。",
    "site":"限原句少阴、少阳之脉。共名不补左右尺或手足经，不同诊次不得拼成同一复合脉。",
    "gestation":"怀身七月的当养不养。程注有手太阴肺经一说，保留为养胎释义，不能推出本例有太阴病或一般经脉常数。",
}
_LIT=[
    ("金匱要略心典","金匮要略心典","脏腑经络先后病","上之至謂時至。下之至謂氣至。","冬至后时至与气至须分开。"),
    ("醫宗金鑑·訂正仲景全書金匱要略註","医宗金鉴·订正仲景全书金匮要略注","水气病",
     "少陽右尺脈陷下，少陰左尺脈細小","限第14.19条的一种定位解释，不转写到第5.6及14.9条。"),
    ("金匱玉函要略輯義","金匮玉函要略辑义","妇人妊娠病引程注","七月手太陰肺經養胎。","限定养胎之论域。"),
    ("本草崇原","本草崇原","薤","入藥只用其根，故曰薤白、與韭白、蔥白同一義也。","支持在所说药用语境中把薤白对读为根，不并入全部食用薤。"),
    ("本草崇原","本草崇原","薤","赤者苦而不辛，白者辛而不苦","注家另依根色分味，原条未指定根色。"),
    ("金匱玉函要略輯義","金匮玉函要略辑义","胸痹心痛短气病","案薤白。本草。辛苦溫。","另有兼味读法。与根色分读不叠加。"),
]


def entries():
    return [dict(scope="jg_senses",archive=a,title=t,section=s,quote=q,reading=b,
                 url="https://jicheng.tw/tcm/book/"+a.replace("·","/")+"/index.html")
            for a,t,s,q,b in _LIT]


def _flavours(research,read):
    terms=defaultdict(list)
    nature=defaultdict(list)
    for loc in research["locations"]:
        if loc["book"]!="神农本草经" or not loc["clause"]:continue
        for item in loc["items"]:
            k=item["id"]
            f=read(k)
            if f["predicate"] not in ("flavour","nature"):
                continue
            a=f["args"]
            obj=(a["material"],a["scope"],a["bearer"])
            if f["predicate"]=="flavour":
                require(f["object"][1] in set("酸苦甘辛咸") and f["mode"]=="陈述",k)
                terms[obj].append(k)
            else:
                nature[obj].append(k)
    return [dict(material=x[0],scope=x[1],bearer=x[2],taste=ids,nature=nature[x])
            for x,ids in terms.items()]


def _paths(read):
    # 与公共五走原表共用相同引文，不把苦、咸两组差异压成多数结果。
    from global_shared import five_paths
    return five_paths(read)["relations"]


def query(data,read,material,bearer,*,same_sense=False,process=None,preserved=False,target=None,same_part=False):
    """回查同一承担主体的原味。若另问加工后的对应，须另给保味前提。"""
    matches=[x for x in data["flavours"] if x["material"]==material and x["bearer"]==bearer]
    aligned=target is None or target==bearer or same_part
    out=[]
    for row in matches:
        for k in row["taste"]:
            taste=read(k)["object"][1]
            walk=data["paths"][taste] if aligned and same_sense and (process is None or preserved) else {}
            out.append(dict(source=k,flavour=taste,nature=row["nature"],comparison=walk))
    return out


def _xie(read):
    # 固定食薤记苦、附薤记辛。额外试设同物态和味类排他；正面记载不推出另一味为假。
    trials=[]
    for same,exclusive,record_bitter,record_pungent in product((False,True),repeat=4):
        witnesses=[]
        for a,b,c,d in product((False,True),repeat=4):
            if (record_bitter and not a) or (record_pungent and not d):continue
            if same and (a,b)!=(c,d):continue
            if exclusive and ((a and b) or (c and d)):continue
            witnesses.append([a,b,c,d])
        require(bool(witnesses)!=all((same,exclusive,record_bitter,record_pungent)),"薤的同物态试验")
        trials.append(dict(same=same,exclusive=exclusive,bitter=record_bitter,pungent=record_pungent,
                           models=witnesses))
    return dict(food=["LS56.4@21","LS56.5@50"],associated=["BC201.18@14","BC201.18@15","BC201.18@16"],
                prescription=["JG09.6@4","JG09.6@5","JG09.7@2"],methods=["JG09.10@4","JG09.14@5"],
                order=["食薤苦","食薤辛","附薤苦","附薤辛"],trials=trials,
                witnesses=[3,4,5],
                interpretation="灵枢两处同称苦，只算一组明载。本草葱实条薤另列辛温。食用与药用是否同部同色同制法未定；兼味或分物态均可保留两条肯定判断。")


def generate(research,read,overrides):
    source={i["id"]:i for l in research["locations"] for i in l["items"]}
    evidence={}
    for k,b in BIND.items():
        f=read(k)
        require(f["subject"][1] in (b[-1],b[-1]+"脉"),k)
        evidence[k]=dict(quote=source[k]["quote"],relation=f["relation"],value=f["object"][1],
                         limit=_LIMITS[b[0]])
    data=dict(bindings={k:list(v) for k,v in BIND.items()},evidence=evidence,
              literature=entries(),flavours=_flavours(research,read),paths=_paths(read),xie=_xie(read),
              calendar=dict(items=["NJ04.20@1","NJ04.20@7","JG01B.8@5","JG01B.8@7"],
                            common="冬至后甲子少阳",local=["每段六十日","甲子夜半，天温和是所期"]),
              entry=dict(acid=["JG01A.3@4","SW21.37@2","LS78.7@13"],
                         sweet=["JG01A.3@6","SW21.37@6","LS78.7@16"],
                         blocked=["JG01A.3@5","SW21.37@4"],
                         selection=["JG01A.3@1","JG01A.3@2","JG01A.3@3","JG01A.3@15","JG01A.3@16"]),
              limits="味性分开，味入、味走及多食后果分开。同一味类仅定位原始对应，不生成某味药必走某处、成方继承或已经见效的事实。")
    data["examples"]=[]
    for material,bearer,process,recipe in (
            ("旋花","旋花",None,[]),("旋花","旋花的根",None,[]),
            ("干姜","干姜",None,["LS60.21@5"]),("干姜","干姜的生者",None,["LS60.21@5"]),
            ("葱实","薤","同煮",["JG09.6@4","JG09.7@2"]),
            ("升麻","升麻",None,[]),("麻蕡","麻子",None,[]),
            ("大黄","大黄","酒洗",["SH08C.3@1","SH08C.3@3"]),
            ("芫花","芫花","熬",["SH07B.5@1","SH07B.5@3","JG12B.4@1","JG12B.4@2"]),
            ("甘遂","甘遂",None,["SH07B.5@4","JG12B.4@4"])):
        target="薤白" if bearer=="薤" else bearer
        cases=[]
        for on,retain,part in product((False,True),repeat=3):
            if (not process and retain) or (target==bearer and part):continue
            cases.append(dict(sameSense=on,retainTaste=retain,assumeSamePart=part,
                              hits=query(data,read,material,bearer,same_sense=on,process=process,
                                         preserved=retain,target=target,same_part=part)))
        data["examples"].append(dict(material=material,bearer=bearer,target=target,process=process,
                                     reference=recipe,cases=cases))
    return data


def verify(research,read,overrides,data):
    require(generate(research,read,overrides)==data,"金匮义项和药味回指")
    for k,(domain,*_) in BIND.items():
        f=read(k)
        require(f["relation"]=={"site":"脉象","gestation":"失于","calendar":"起于","taste":"入"}[domain],k)
    require(read("JG20.33@5")["args"]["gestational_month"]==7,"养胎月份")
    require([read(k)["object"][1] for k in data["calendar"]["items"]]==
            ["第一甲子","六十日","冬至后甲子夜半","温和"],"两书候时")
    for name,taste,organ in (("acid","酸","肝"),("sweet","甘","脾")):
        for k in data["entry"][name]:
            f=read(k)
            require((f["subject"][1],f["relation"],f["object"][1])==(taste,"入",organ),k)
    require([read(k)["subject"][1] for k in data["entry"]["blocked"]]==["焦苦","苦"],"焦苦不省字")
    require(read("JG01A.3@16")["mode"]=="否定" and read("JG01A.3@16")["when"]==["and","肝实"],"肝实")
    rows=data["flavours"]
    require(len(rows)==373 and Counter(x["scope"] for x in rows for k in x["taste"])==
            dict(main=366,associated=5,part=3,state=2),"五味的承担主体")
    for x in rows:
        for k in x["taste"]+x["nature"]:
            f=read(k)
            require(f["subject"]==["material",x["bearer"]] and
                    f["relation"]==("味" if k in x["taste"] else "性"),k)
    require({x["bearer"]:"".join(read(k)["object"][1] for k in x["taste"])
             for x in rows if len(x["taste"])>1}=={"升麻":"甘苦","夏枯草":"苦辛","皂荚":"辛咸"},"兼味")
    require(not query(data,read,"旋花","根") and not query(data,read,"葱实","薤白"),"部位不可补齐")
    for ex in data["examples"]:
        for case in ex["cases"]:
            align=(ex["target"]==ex["bearer"] or case["assumeSamePart"])
            permit=align and case["sameSense"] and (not ex["process"] or case["retainTaste"])
            require(case["hits"] and all(bool(h["comparison"])==permit for h in case["hits"]),ex["bearer"])
    x=data["xie"]
    for k in x["food"]+["BC201.18@15"]:
        f=read(k)
        require(f["subject"][1]=="薤" and f["relation"]=="味" and
                f["object"][1]==("苦" if k in x["food"] else "辛"),k)
    require([read(k)["object"][1] for k in x["prescription"]+x["methods"]]==
            ["薤白","薤白","同煮","薤白","薤白"],"方中用薤白")
    for row in x["trials"]:
        flags=[row[k] for k in ("same","exclusive","bitter","pungent")]
        require(bool(row["models"])!=all(flags),"撤项后可容")
        for a,b,c,d in row["models"]:
            require((not flags[0] or (a==c and b==d)) and
                    (not flags[1] or (a+b<=1 and c+d<=1)) and
                    (not flags[2] or a) and (not flags[3] or d),"薤味见证")
