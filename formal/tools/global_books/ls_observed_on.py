"""《灵枢》脉候和经络的观察对象。保留原有程度、正反、取脉位置和时间。"""
from global_ledger import require


# 手心主之别与两篇论脉的内关分读。两篇各据原部位，不另设脉口等于寸口。
SUBJECTS={**{f"LS10.28@{n}":("collateral","内关") for n in range(2,9)},
          "LS08.9@17":("pulse_pattern","脉口内关"),
          **{f"LS47.27@{n}":("pulse_pattern","寸口内关") for n in range(30,34)}}
SITES={"LS47.26@19":("人迎",("脉大","脉数")),
       "LS47.27@32":("寸口",("脉大","脉数")),
       "LS47.27@33":("寸口",("脉大","脉数"))}

_DEGREES={w for q in "急缓大小滑涩" for w in ("微"+q,q+"甚")}
_CHANNELS={f"LS10.{n}" for n in range(3,15)}
_BRANCHES={f"LS10.{n}":name for n,name in enumerate(
    "列缺 通里 内关 支正 偏历 外关 飞扬 光明 丰隆 公孙 大钟 蠡沟 尾翳 长强 大包".split(),26)}
_CHANNEL_TERMS={"盛","虚","热","寒","陷下","不盛不虚","气盛有余","气有余","气盛","气虚","气不足",
                "甚","是动诸候"}


def resolve(k,f):
    line=k.partition("@")[0]
    if line not in _CHANNELS and line not in _BRANCHES and line not in (
            "LS04.7","LS08.9","LS47.26","LS47.27"):
        return {}
    s=f["subject"][1]
    terms={w for w in (*f["when"][1:],*f["unless"][1:]) if isinstance(w,str)}
    if line=="LS04.7":
        return {w:("pulse",s) for w in terms&_DEGREES}
    if line in _CHANNELS:
        # “为此诸病”与随后所举脉候同系本经。食、闻木声、丈夫、妇人等不随经分割。
        return {w:("channel",s.removesuffix("诸病")) for w in terms&_CHANNEL_TERMS}
    if line in _BRANCHES:
        return {w:("collateral",_BRANCHES[line]) for w in terms&{"实","虚","气逆"}}
    if "躁" in terms:
        site=f["args"]["pulse_source"] if line=="LS08.9" else ("人迎" if line=="LS47.26" else "寸口")
        return {"躁":("pulse",site)}
    return {}


def verify(g):
    from global_math import freeze
    p=g["program"]
    degrees=set()
    sites=set()
    channels=set()
    branches=set()
    subjects=set()
    for k,c in g["citations"].items():
        if not k.startswith("LS"):continue
        f=g["formulae"][c["formula"]]
        mapped=resolve(k,f)
        if f["subject"][1]=="内关":
            require(k in SUBJECTS,k)
            subjects.add(k)
        if not mapped and k not in SUBJECTS and k not in SITES:continue
        if f["mode"]=="异文":
            require(k=="LS04.7@43" and not c.get("laws"),k)
            continue
        require(c.get("laws"),k)
        for j in c["laws"]:
            body=p["laws"][j][0]
            facts={(freeze(p["atoms"][abs(i)]),i>0) for i in body}
            if k in SUBJECTS:
                require((SUBJECTS[k],True) in facts and (("scope","内关"),True) not in facts,k)
            if k in SITES:
                site=SITES[k][0]
                require(all((("pulse_feature",site,w),True) in facts for w in ("large","rapid")),k)
                if site=="人迎":require((("observed","人迎较寸口四倍"),True) in facts,k)
            for w,who in mapped.items():
                positive=w not in f["unless"]
                require((("observed_on",who,w),positive) in facts
                        and (("observed",w),positive) not in facts,(k,w,who))
                if w=="躁":sites.add((who[1],positive))
                elif who[0]=="pulse":degrees.add((who[1],w))
                elif who[0]=="channel":channels.add((who[1],w))
                elif who[0]=="collateral":branches.add((who[1],w))
    require(subjects==set(SUBJECTS),"内关所指")
    require(degrees=={(s+"脉",w) for s in "心肺肝脾肾" for w in _DEGREES},"五脏六变微甚")
    require(sites=={(s,b) for s in ("人迎","寸口","脉口") for b in (True,False)},"躁与明否位置")
    require(all(sum(v==w for _,v in channels)==12 for w in ("盛","虚","热","寒","陷下","不盛不虚")),
            "十二经各自盛虚寒热")
    require(all((s,"虚") in branches and (s=="内关" or (s,"实") in branches) for s in _BRANCHES.values()),
            "十五络各自虚实")
