"""六经提纲、明确归属和合病举例。主语是同一患者的一次观察。
不以提纲的逆命题确诊；归属只在实际给齐本条输入后推出。"""
from itertools import product
from global_ledger import require

LEAN="MedicalHarness.Global.Books.SH.Limits."
HEADINGS={
    "太阳":("SH05A.2",["脉浮","头项强痛","恶寒"]),
    "阳明":("SH08A.4",["胃家实"]),
    "少阳":("SH09.2",["口苦","咽干","目眩"]),
    "太阴":("SH10.3",["腹满","呕吐","食不下","自利益甚","时腹自痛"]),
    "少阴":("SH11A.2",["微细","但欲寐"]),
    "厥阴":("SH12A.2",["消渴","气上撞心","心中疼热","饥不欲食"]),
}
# 日次照旧表。本太阳与今属太阴不是同一时点两类并见的证据。
ASSIGN={
    "SH06C.34@11":("阳明",True,"服柴胡湯已，渴者屬陽明","post_chaihu"),
    "SH07A.45@9":("少阴",False,"脈雖沈緊，不得為少陰病","day_5_6"),
    "SH08A.5@5":("阳明",True,"不更衣，內實，大便難者，此名陽明也","current"),
    "SH08A.8@6":("阳明",True,"始雖惡寒，二日自止，此為陽明病也","chills_stopped"),
    "SH08B.2@4":("阳明",True,"至七八日，大便鞕者，為陽明病也","day_7_8"),
    "SH08E.8@1":("阳明",True,"日晡所發熱者，屬陽明也","afternoon"),
    "SH08E.11@1":("阳明",True,"食穀欲嘔，屬陽明也","after_food"),
    "SH09.4@1":("少阳",True,"傷寒，脈弦細，頭痛發熱者，屬少陽","current"),
    "SH10.7@1":("太阴",True,"自利不渴者，屬太陰","current"),
    "SH10.9@1":("太阴",True,"本太陽病，醫反下之，因爾腹滿時痛者，屬太陰","after_purge"),
    "SH11A.4@2":("少阴",True,"病人脈陰陽俱緊，反汗出者，亡陽也，此屬少陰","current"),
    "SH13.5@6":("阳明",True,"欲似大便，而反失氣，仍不利者，此屬陽明也","before_review"),
    "SH13.5@13":("阳明",False,"不愈者，不屬陽明也","after_review"),
}
COMBINED={
    "SH06A.7@1":("太陽與陽明合病",["太阳","阳明"]),
    "SH07C.4@1":("太陽與少陽合病",["太阳","少阳"]),
    "SH08C.18@1":("三陽合病",["太阳","阳明","少阳"]),
}
# 这三项另有条件。完整报告不把吐蛔和利不止算成厥阴病不论食下均出现的症候。
CONDITIONAL={"SH10.3@6":"太阴","SH12A.2@5":"厥阴","SH12A.2@6":"厥阴"}


def possible(positive,negative):
    """只给定当前观察的归属肯否。未提及的类允许两种赋值，不闭合为否定。"""
    known=set(positive)
    no=set(negative)
    require((known|no)<=HEADINGS.keys(),"六经域")
    result=[]
    for flags in product((False,True),repeat=6):
        classes=[k for k,v in zip(HEADINGS,flags) if v]
        if known<=set(classes) and not no.intersection(classes):
            result.append(classes)
    return result


def _inputs(read,k):
    f=read(k)
    require(f["when"][0]=="and" and f["unless"]==["or"] and
            all(isinstance(x,str) for x in f["when"][1:]),k)
    return dict(subject=f["subject"],conditions=f["when"][1:],time=f["time"])


def generate(research,read,overrides):
    from .sh import QUESTION_CONTEXT
    loc={p["key"]:p for p in research["locations"] if p["batch"].startswith("SH")}
    contexts={"设问":[],"语境":[]}
    for k,expected in QUESTION_CONTEXT.items():
        f=read(k)
        require(f["mode"] in contexts and f["args"]["substantive_context"] and
                f["args"]["asserted"] is False and f["args"]["context"]==expected,k)
        contexts[f["mode"]].append(k)
    signs={}
    for name,(key,values) in HEADINGS.items():
        records=[]
        for j,expected in enumerate(values,1):
            k=f"{key}@{j}"
            f=read(k)
            require(f["subject"][1]==name+"病" and f["object"][1]==expected and
                    f["mode"]=="陈述" and f["when"]==["and"],k)
            records.append(dict(item=k,feature=expected,relation=f["relation"]))
        signs[name]=records
    rules=[]
    for k,(name,positive,phrase,phase) in ASSIGN.items():
        f=read(k)
        row=loc[k.split("@")[0]]
        require(phrase in row["text"] and f["object"][1] in (name,name+"病") and
                f["mode"]==("陈述" if positive else "否定"),(k,row["text"][:52]))
        require(k not in overrides,k)
        inputs=_inputs(read,k)
        require(inputs["conditions"],k)
        rules.append(dict(item=k,category=name,positive=positive,phase=phase,**inputs))
    conditional=[]
    for key,name in CONDITIONAL.items():
        f=read(key)
        conditional.append(dict(category=name,item=key,consequent=f["object"][1],**_inputs(read,key)))
    examples=[]
    for k,(q,required) in COMBINED.items():
        require(q in loc[k.split("@")[0]]["text"],k)
        examples.append(dict(item=k,term=q,positive=required,
                             interpretation="合病同例辨属，未以合病行的方治代替单经规则。",
                             models=possible(required,[])))
    # 归属单位取病类；“系在太阴”、受病、转属及在脏腑语境中的同名词不自动加入。
    ab=["SH07A.45@9","SH11A.4@2"]
    scoped=[]
    for share,coexist in product((False,True),repeat=2):
        # share 指第二条指向前条的患者、观察及少阴义项。coexist 是另给第二组完整证据。
        first=possible([],["少阴"])
        second=possible(["少阴"] if coexist else [],[])
        if share:
            same=[x for x in first if x in second]
            pair=[same[0],same[0]] if same else None
        else:
            pair=[first[0],second[0]]
        scoped.append(dict(shared=share,both_guards=coexist,witness=pair))
    return dict(context_181=dict(sources=["SH08A.5@2","SH08A.5@3","SH08A.5@4","SH08A.5@5"],
                reading="SH.769.1",prior=["亡津液","胃中干燥"],criterion=["不更衣","内实","大便难"]),
        contexts=contexts,signs=signs,rules=rules,conditional=conditional,joint_examples=examples,
        models=dict(domain=list(HEADINGS),count=len(possible([],[])),overlap=possible(["太阴","少阳"],[]),
                    direct_negation=ab,alignment=scoped,
                    stages=[dict(item=k,category="阳明",positive=ASSIGN[k][1],phase=ASSIGN[k][3])
                            for k in ("SH13.5@6","SH13.5@13")]),
        boundary=["提纲只从病类到本篇所举表现。本表不要求每例每时齐备，也不作反向确诊。",
                  "第282条以少阴病为原主语，不作为从外部症状首次定少阴的规则。",
                  "第148条取旧分项含虽见沉紧的具体反例。未把一切汗出当作排除少阴的规则。",
                  "同一观察可以多重归属。模型数只计六项归属的布尔补全，症候能否并见另核。"],
        proofs=[LEAN+x for x in ("classification_iff","overlap_allowed","direction_open","aligned_signs")])


def verify(research,read,overrides,data):
    require(generate(research,read,overrides)==data,"六经证据和归属范围")
    rules={r["item"]:r for r in data["rules"]}
    require(rules["SH10.7@1"]["conditions"]==["自利","不渴"] and
            rules["SH11A.4@2"]["conditions"]==["阴阳俱紧","反汗出"] and
            rules["SH07A.45@9"]["time"]["days"]==[5,6] and
            rules["SH07A.45@9"]["positive"] is False and
            rules["SH13.5@6"]["time"]!=rules["SH13.5@13"]["time"],"明否与时点")
    require([len(x["models"]) for x in data["joint_examples"]]==[16,16,8] and
            len(data["models"]["overlap"])==16,"合病不能按单选计算")
    for k in data["models"]["alignment"]:
        require((k["witness"] is None)==(k["shared"] and k["both_guards"]),k)
