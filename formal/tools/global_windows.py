"""同一次所见、先前观察及局部出汗。层次限定在原有词项上，不按每个词造新谓词。"""
from collections import defaultdict
from global_ledger import require
from global_math import freeze
from global_sweat_terms import PROJECT,LOCAL,EXCEPTIONS

# 兼有其他读法的“大汗”先区分服后、施法与未决；其余三例明载本次所见。
SOURCES={"大汗":("SH12B.9@1","SH13.16@1","WB01B.9@1"),**{w:tuple(ks) for w,ks in LOCAL.items()}}
WINDOWS={
    "SH08B.18":("history","same_course","本自汗"),
    "SH06A.48":("periodic","发热时","自汗"),
    "SH08C.10":("history","same_course","发汗多"),
    "JG12B.9":("reaction","服后","汗多"),
    "WB06B.29":("history","每日","汗多"),
    "WB06C.8":("frequency","反复","汗多"),
    "SH05B.32":("reaction","服桂枝汤后","大汗"),
    "SH06B.44":("reaction","发汗后","大汗"),
    "SH12B.10":("ambiguous","施法或症候","大汗"),
    "WB03F.27":("criterion","方论减干姜","大汗")}
PROJECTIONS={**PROJECT,"自汗":"本次自汗。排除本自汗和另一次发作，不推已施发汗。",
    "汗多":"同一诊次的汗量。服后、病史和施法次数均另列。",
    "大汗":"只在本诊原句明载汗出或与其他症候并列时使用。"}
LABELS={"sweat."+w for w in PROJECTIONS}


def particular(k,word,positive):
    if word in EXCEPTIONS and k in EXCEPTIONS[word] and k not in SOURCES[word]:
        return WINDOWS[k.split("@")[0]],positive
    if word in ("身汗出","身无汗") or k=="SH06A.41@1" and word=="无汗":
        return ("observed","perspiration","身"),positive==(word=="身汗出")
    return None


def bind(t,links):
    target=t.names["observed","perspiration"]
    by=defaultdict(set)
    for j,(body,head,kind) in enumerate(t.rules):
        if kind not in ("direct","record","existence","subclaim"):continue
        for x in body:
            if x>0:
                name=t.atoms[x]
                if len(name)==2 and name[0]=="observed" and name[1] in PROJECTIONS:
                    by[name[1]].update(t.sources[j])
    for w,note in PROJECTIONS.items():
        active=sorted(by[w])
        require(active and (w not in SOURCES or set(active)<=set(SOURCES[w])),("汗候范围错误",w,active))
        a=t.names["observed",w]
        label="sweat."+w
        j=t.add([a],target,"link/"+label,15,"bridge")
        links.append(dict(id=label,law=j,configs=15,sources=active,scope=note,
                          books=sorted({k[:2] for k in active})))


def verify(g):
    p=g["program"]
    z=g["sweat_terms"]
    ids={freeze(a):i for i,a in enumerate(p["atoms"]) if i}
    by={q["id"][6:]:q for q in g["correspondences"] if q["id"].startswith("sweat.")}
    used=defaultdict(set)
    for j,(body,head,kind,src) in enumerate(p["laws"]):
        if kind in ("direct","record","existence","subclaim"):
            for x in body:
                if x>0:used[x].update(k for k in src if g["citations"][k]["use"]!="parameter")
    require(set(by)==set(PROJECTIONS),"同诊汗出投射清单")
    heads={h for _,h,_,_ in p["laws"]}
    for w,r in by.items():
        body,head,role,source=p["laws"][r["law"]]
        n=ids["observed",w]
        allowed=set(z["links"][w]["sources"] if w in z["links"] else SOURCES[w])
        require(n not in heads and used[n]==set(r["sources"]) and used[n]<=allowed and
                body==[n] and head==ids["observed","perspiration"] and role=="bridge"
                and r["scope"]==PROJECTIONS[w] and source=={"link/sweat."+w:15},
                ("投射漏项、逆推或错次",w,used[n]-allowed))
    for word,group in EXCEPTIONS.items():
        for k in group:
            if k in SOURCES[word]:continue
            for j in g["citations"][k].get("laws",()):
                body=p["laws"][j][0]
                require(ids["observed",word] not in body,("时点未分",k))
    return True
