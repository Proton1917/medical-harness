"""《温病条辨》伤寒发汗的适用域。只在同一人、同一时点、同一发汗决定上比较。"""
from itertools import product
from global_ledger import require

ONE, FOUR, SIX = "WB01D.17@2", "WB04A.3@22", "WB06C.6@48"
KEYS = (ONE,FOUR,SIX)
LEAN = "MedicalHarness.Global.Books.WB.Sweat."
PROOFS = [LEAN+n for n in ("exact_model","possible_iff","layered_all","literal_iff","live",
                             "literal_fails","selection_iff")]
BASE = ("伤寒","兼风","自汗","阴精有余","阳气不足","寒邪相搏","汗不能自出")
# 本地文本及其分项逐字投影。未把前后文归作同一诊疗判断。
CONTEXT = {
    "WB01D.17@1": "汗解所需，非已发汗",
    ONE: "与伤风对举的一般主张。主检依宜直接适用，另试只给一般指征。",
    "WB01D.17@4": "伤风另禁发汗，不以兼风直接推出伤风",
    "WB01D.17@5": "解肌另论",
    "WB04A.3@5": "阴精有余、阳气不足之下谈汗不能自出",
    "WB04A.3@12": "四项共同限定辛温之法，作为下文此字的所承依据",
    FOUR: "此字承前保留四项。不可不发汗还排斥许可省略，不等于已经发汗。",
    "WB04A.3@23": "温热分支与伤寒对举，底本此处作大较",
    "WB06C.4@61": "原位的五与志过极之间有错简，采用读法分归两段",
    "WB06C.6@1": "寒水门不可省汗的总述，不能倒推所有伤寒情形必须发汗",
    "WB06C.6@2": "伤寒脉紧无汗例，不能由无汗推出兼风自汗",
    SIX: "兼风与自汗并需。原读限寒门，移读且伤后限伤寒门。",
    "WB06C.6@49": "有汗不得用麻黄，药物禁例不直接等同发汗禁令",
}
# CM069 存档逐字引句。传本只用于判字、句界及适用域。
PARALLELS = (
    ("卷一·暑温第二十五条注","按：傷寒非汗不解，最喜發汗，傷風亦非汗不解，最忌發汗，只宜解肌，"),
    ("卷四·汗论","其有陰精有餘，陽氣不足，又為寒邪肅殺之氣所搏，不能自出者，必用辛溫味薄急走之藥，"),
    ("卷四·汗论","此傷寒所以不可不發汗，溫熱病斷不可發汗之大數也。"),
    ("卷六·痉病瘛病总论","有留邪在絡之客邪，有五志過極之臟氣"),
    ("卷六·六气当汗不当汗论","此溫暑之斷不可發汗，即不發汗之辛甘，亦在所當禁也。且傷寒門中，兼風而自汗者，即禁汗，所謂有汗不得用麻黃"),
)
SCOPE = [
    "固定同次发汗决定，宜与禁相斥。未给一项表示缺少证据，不能据此反推其医学否定。",
    "卷一与卷四各是独立支持。合并相同结论时，两条前件取或，撤一条仍核另一条。",
    "仅在同次观察、不能自出与自汗指向同一现象时，另排两项同给。字面输入试验保留它们同给的结果。",
    "分层试验只改变最喜发汗是否直接推出本次宜发汗。一般指征仍成立，卷四完整前件仍推出不可省略，卷六禁令原样保留。",
]


def _sources(research,read,overrides):
    locations={v["key"]:v for v in research["locations"] if v["batch"].startswith("WB")}
    sources={}
    for k,scope in CONTEXT.items():
        code,seq=k.split("@")
        loc=locations[code]
        item=loc["items"][int(seq)-1]
        quote=loc["text"][item["start"]:item["end"]]
        require(item["id"]==k and quote==item["quote"] and item["speaker"]=="吴瑭", k)
        sources[k]=dict(chapter=loc["chapter"],clause=loc["clause"],line=loc["line"],
                        layer=item["layer"],speaker=item["speaker"],quote=quote,scope=scope)
    for k,word in zip(KEYS,("傷寒非汗不解，最喜發汗","此傷寒所以不可不發汗","寒門中，兼風而自汗者，即禁汗")):
        require(word in sources[k]["quote"], k)
    require("大較" in sources["WB04A.3@23"]["quote"] and
            "其有陰精有餘，陽氣不足，又為寒邪肅殺之氣所摶，不能自出者" in sources["WB04A.3@12"]["quote"],
            "卷四所承")
    case=next(x for x in research["readings"] if x["id"]=="WBBEnd.displaced")
    require(case["decision"]=="采用" and case["keys"]==["WB06C.4","WB06C.6"] and
            all(any(q in a["quote"] for a in case["sources"])
                for q in ("有五志過極之臟氣","且傷寒門中，兼風而自汗者，即禁汗")),case["id"])
    url=next(a["url"] for a in case["sources"] if a["book"]=="温病条辨（CM069）")
    parallel=[dict(book="温病条辨（CM069）",section=c,quote=q,url=url) for c,q in PARALLELS]
    rules={}
    for k,mode,conditions in ((ONE,"宜",[]),(FOUR,"宜",list(BASE[3:])),(SIX,"禁",list(BASE[1:3]))):
        f=read(k)
        require(f["subject"][1]=="伤寒" and f["object"][1]=="发汗" and f["mode"]==mode
                and f["strength"]==("advised" if mode=="宜" else "forbidden")
                and f["time"] is None and f["when"]==["and",*conditions] and f["unless"]==["or"],k)
        original=overrides.get(k,{}).get("original",f)
        require(original["subject"][1]==("寒门" if k==SIX else "伤寒") and
                all(original[a]==f[a] for a in ("object","mode","when","unless","strength","time")),k)
        rules[k]=dict(selected=[f["subject"][1],*conditions],original=[original["subject"][1],*conditions],
                      mode=mode,action=f["object"][1])
    require(read(FOUR)["args"]["prior_conditions"]==list(BASE[3:]) and
            read(SIX)["args"]["choice"]==case["id"] and read(SIX)["args"]["moved"] is True and
            overrides[SIX]["original"]["args"]["moved"] is False, "校读与大较")
    return dict(sources=sources,parallel=parallel,rules=rules,
                decision=dict(case=case["id"],basis=case["rationale"],preferred=case["preferred"],
                              continuity="卷一两本同列伤寒与伤风。卷四大较、大数均承此字，不把概括语扩至所有伤寒。"))


def _subsets(labels):
    for flags in product((False,True),repeat=len(labels)):
        yield frozenset(k for k,b in zip(labels,flags) if b)


def _fire(when,active):
    return [k for k in KEYS if k in active and all(x in active for x in when[k])]


def _model(fired,direct,done=False):
    return dict(indicated=ONE in fired,advised=(direct and ONE in fired) or FOUR in fired,
                forbidden=SIX in fired,may_omit=FOUR not in fired,performed=done)


def _trial(when,active,direct):
    fired=_fire(when,active)
    model=_model(fired,direct)
    conflict=model["advised"] and model["forbidden"]
    return dict(active=sorted(active),fired=fired,conflict=conflict,model=None if conflict else model)


def _coverage(when,direct):
    # 选择开关包含三个规则与所有实际输入词，按包含关系而非基数找最小集。
    labels=list(KEYS)+list(dict.fromkeys(x for k in KEYS for x in when[k]))
    bad=[]
    likewise=invalid=0
    for active in _subsets(labels):
        clash=_trial(when,active,direct)["conflict"]
        if clash:
            bad.append(active)
        if {"汗不能自出","自汗"}<=active:
            invalid+=1
        elif clash:
            likewise+=1
    conflicts=set(bad)
    minima=[a for a in bad if all(a-{k} not in conflicts for k in a)]
    cores=[]
    for a in minima:
        cores.append(dict(active=sorted(a),fired=_fire(when,a),
            same_observation=not {"汗不能自出","自汗"}<=a,
            released={k:_trial(when,a-{k},direct) for k in sorted(a)}))
    return dict(labels=labels,word_cases=2**len(labels),word_conflicts=len(bad),
                excluded_inputs=invalid,coherent_conflicts=likewise,cores=cores)


def _reading(when):
    same_class=when[SIX][0]=="伤寒"
    example={*KEYS,"伤寒","兼风","自汗"}
    common=example|{when[SIX][0]}
    cases={"ordinary":{*KEYS,"伤寒"}, "fourth":{*KEYS,*when[FOUR]},
           "exception":common, "cold_only_subject":example,
           "wind_only":common-{"自汗"}, "self_only":common-{"兼风"},
           "both_advice_sources":common|set(when[FOUR])}
    return dict(same_class=same_class,
        direct=_coverage(when,True), layered=_coverage(when,False),
        tests={name:dict(direct=_trial(when,a,True),layered=_trial(when,a,False),
                        same_observation=not {"汗不能自出","自汗"}<=a) for name,a in cases.items()})


def generate(research,read,overrides):
    data=_sources(research,read,overrides)
    data["profiles"]={"original":"original","adopted":"selected","joint":"selected","strict":"selected"}
    data["readings"]={p:_reading({k:r[p] for k,r in data["rules"].items()}) for p in ("original","selected")}
    data.update(assumptions=list(SCOPE),proofs=list(PROOFS),
                conclusion="采用读法下同例伤寒兼风自汗足以使卷一的直接建议与卷六禁例相冲。原读还需同属寒门。分层只作备选。卷四的另一条支持还须四项齐备。",
                limits="只检验所列同次决定。不能自出与自汗同见的字面试算不能充作同次观察见证。兼风是否等于伤风、是否实际发汗及疗效均未据此判定。")
    return data


def _allowed(model,g,r,b,direct):
    # 直接逐条检查四项约束与规范相容性，不按生成器的默认补值裁定。
    i,a,f,o=(model[k] for k in ("indicated","advised","forbidden","may_omit"))
    return ((not g or i) and (not (direct and i) or a) and
            (not r or (a and not o)) and (not b or f) and not (f and a))


def verify(research,read,overrides,data):
    """从分项独立恢复每支的必要证据，并枚举解释核对冲突覆盖与撤项见证。"""
    from pathlib import Path
    require(data==generate(research,read,overrides),"温病发汗读法、来源或证书不符")
    # 对照项目内已有另本，检验相邻上下文，避免只对上“禁汗”二字。
    book=Path(__file__).resolve().parents[2]/".lake"/"tmp"/"library"/"溫病條辨_1.txt"
    body=book.read_text(encoding="utf-8")
    for entry in data["parallel"]:
        require(entry["quote"] in body,entry["section"])
    fields=["indicated","advised","forbidden","may_omit","performed"]
    population=[dict(zip(fields,bits)) for bits in product((False,True),repeat=5)]
    possible={}
    for g,r,b,literal in product((False,True),repeat=4):
        answers=[p for p in population if _allowed(p,g,r,b,literal)]
        require(not answers or {x["performed"] for x in answers}=={False,True},"规范不可决定实际是否发汗")
        possible[g,r,b,literal]=bool(answers)
    for stage,record in data["readings"].items():
        door="寒门" if stage=="original" else "伤寒"
        needs={ONE:{ONE,"伤寒"},FOUR:{FOUR,"伤寒",*BASE[3:]},SIX:{SIX,door,"兼风","自汗"}}
        universe=set.union(*needs.values())
        def values(a):
            return tuple(needs[k]<=a for k in KEYS)
        def audit(row,direct):
            active=set(row["active"])
            x=values(active)
            require([k for k,on in zip(KEYS,x) if on]==row["fired"], "发汗触发集合")
            ok=possible[(*x,direct)]
            require(row["conflict"] is not ok, "发汗可满足性")
            if ok:
                m=row["model"]
                require(m in population and _allowed(m,*x,direct),"发汗模型逐条复验")
            else:
                require(row["model"] is None,"冲突支不得给出模型")
        for mode in ("direct","layered"):
            direct=mode=="direct"
            cert=record[mode]
            require(set(cert["labels"])==universe and cert["word_cases"]==2**len(universe),mode)
            cores=[set(c["active"]) for c in cert["cores"]]
            expected=[needs[FOUR]|needs[SIX]]
            if direct:
                expected.append(needs[ONE]|needs[SIX])
            require(len(cores)==len(expected) and all(c in cores for c in expected),"最小冲突集合")
            for core in cert["cores"]:
                a=set(core["active"])
                require(set(core["released"])==a and not possible[(*values(a),direct)],"冲突证据")
                for dropped,row in core["released"].items():
                    require(set(row["active"])==a-{dropped} and not row["conflict"],"逐项撤除")
                    audit(row,direct)
            invalid=bad=valid_bad=0
            for a in _subsets(sorted(universe)):
                inconsistent={"自汗","汗不能自出"}<=a
                contradiction=not possible[(*values(a),direct)]
                require(contradiction==any(c<=a for c in cores),"漏检或错判发汗冲突")
                invalid+=inconsistent
                bad+=contradiction
                valid_bad+=contradiction and not inconsistent
            require([invalid,bad,valid_bad]==[cert["excluded_inputs"],cert["word_conflicts"],
                     cert["coherent_conflicts"]],"相容输入与文字试算分母")
            for trial in record["tests"].values():
                audit(trial[mode],direct)
        require(record["tests"]["exception"]["direct"]["conflict"] and
                not record["tests"]["exception"]["layered"]["conflict"] and
                record["tests"]["cold_only_subject"]["direct"]["conflict"]==(stage=="selected"),
                "移读前后触发条件")
    return True
