"""《灵枢》所治对象、建议取治方向、篇内回指。沿用原有谓词和时序。"""
from global_ledger import require


# “治其……”由情境指向所治或先后。次序属于建议，未用作已实施的先决条件。
_ADVICE={
    "LS19.6@1":("转筋","阳","在阳"), "LS19.6@2":("转筋","阴","在阴"),
    "LS25.2@14":("大小便不利","标",None), "LS25.2@15":("大小便利","本",None),
    "LS25.2@16":("病发有余","先本后标",None), "LS25.2@17":("病发不足","先标后本",None),
    "LS26.30@8":("春夏","先标后本",None), "LS26.30@9":("秋冬","先本后标",None),
}
# indication 的 remedy 指取治手段。按文中所述区分取处、方法与针具。
_ROLES={f"{line}@{n}":(source,target)
        for line,positions,source,target in (
            ("LS01.9",(4,),"site","site"),("LS01.9",(29,),"site","condition"),
            ("LS04.9",(5,6),"site","site"),("LS19.27",range(14,18),"site","site"),
            ("LS04.28",(6,9,16,20,22,27,30,34,36,42,45,49,53),"method","condition"),
            ("LS04.30",(15,22,27),"method","condition"),("LS13.15",(22,),"method","condition"),
            ("LS50.10",range(15,18),"method","condition"),
            ("LS78.4",(12,),"instrument","entity"),("LS78.4",(23,),"instrument","condition"),
        ) for n in positions}

# 《官针》分列三表，输刺各有所指。三刺一名仍需原来的异说条件。
_METHODS={"LS04.27@3":"九变中的输刺","LS04.28@22":"齐刺又名三刺",
          **{f"LS04.28@{n}":"十二节中的输刺" for n in (32,33,34)},
          **{f"LS04.30@{n}":"应五脏的输刺" for n in (25,26,27,28)}}
_REFERENTS={"LS60.5@10":"《玉版》针能杀生人而不能起死者之说",
            "LS78.11@55":"《岁露论》一人受邪之论","LS78.11@56":"《岁露论》一人受邪之论"}
_LOCATIONS={"LS19.6@1":("转筋","在阳"),"LS19.6@2":("转筋","在阴"),
            "LS81.3@97":("痈疽","在阳"),"LS81.3@98":("痈疽","在阴")}


def bind(loc,it,out):
    k=it["id"]
    if not k.startswith("LS"):return out
    s,v=it["subject"],it["object"]
    if k in _LOCATIONS:
        name,where=_LOCATIONS[k]
        require(s==name and where in it["conditions"],k)
        out["bind"].setdefault("observation_bearers",{})[where]=["condition",s]
    if k in _ADVICE:
        name,target,guard=_ADVICE[k]
        require((s,v)==(name,target) and it["relation"]=="主治" and it["mode"]=="宜"
                and it["conditions"]==([guard] if guard else []),k)
        relation="次序" if v.startswith("先") else "治"
        out.update(predicate="treatment",relation=relation,
                   basis="依治其、先治与后治，按所述情境给出治法。建议次序不作既往事实。")
        out["bind"].update(action=relation,direction="forward",context_role="season" if s in ("春夏","秋冬")
                           else "condition")
    if k in _METHODS or k in _REFERENTS:
        name=_METHODS.get(k) or _REFERENTS[k]
        args=out["bind"]
        for slot in ("entity","context","source","bearer"):
            if args.get(slot)==s:args[slot]=name
        if k in _METHODS:
            require(s in ("输刺","三刺") and loc["chapter"]=="官针第七",k)
            out.update(subject=name,basis="按《官针》所列九变、十二节、应五脏各表辨名，保留或曰的条件。")
        elif k=="LS60.5@10":
            require(s=="此说" and "歧伯曰：能殺生人，不能起死者也。黃帝曰：余聞之，則為不仁。" in loc["text"],k)
            out.update(subject=name,basis="余闻之承歧伯上一答，评价归黄帝。")
            args.update(speaker="黄帝",antecedents=["LS60.5@8","LS60.5@9"])
        else:
            require(s=="本论" and "請藏之金匱，然此一夫之論也。" in loc["text"] and
                    loc["chapter"]=="岁露论第七十九",k)
            out.update(subject=name,basis="一夫之论承本篇前段所论一人受邪，与下文所问众人同病分开。")
            args.update(speaker="黄帝")
            if k=="LS78.11@55":
                args.pop("agent",None)
                args.update(object_of_action=name,destination=v)
    if k in _ROLES:
        require(it["relation"]=="主治" and it["mode"]=="陈述",k)
        a,b=_ROLES[k]
        out.update(predicate="indication")
        out["bind"].update(source_role=a,target_role=b,direction="forward")
    return out


def verify(g):
    from global_math import freeze
    p=g["program"]
    def read(k):return g["formulae"][g["citations"][k]["formula"]]
    require({k for k in g["citations"] if k.startswith("LS") and read(k)["predicate"]=="indication"}
            ==set(_ROLES),"灵枢主治方向")
    for k in _ADVICE.keys()|_ROLES.keys()|_REFERENTS.keys()|_METHODS.keys()|_LOCATIONS.keys():
        f=read(k)
        s,v=f["subject"][1],f["object"][1]
        a=f["args"]
        j,=g["citations"][k]["laws"]
        body,y,role,sources=p["laws"][j]
        need={freeze(p["atoms"][i]) for i in body if i>0}
        result=freeze(p["atoms"][abs(y)])
        require(role=="direct" and sources[k]==15 and y>0 and len(need)==len(body),k)
        if k in _LOCATIONS:
            name,where=_LOCATIONS[k]
            position=("observed_on",("condition",name),where)
            require(position in need and ("observed",where) not in need,k)
            if name=="痈疽":
                require(need=={("scope",name),("observed","发于节"),("observed","相应"),position}
                        and f["time_role"]=="result" and f["time"]["count"]==(100 if where=="在阳" else 30)
                        and result==("actual","结果",name,"死",freeze(f["time"])),k)
        if k in _ADVICE:
            name,target,guard=_ADVICE[k]
            expected={("observed",name),("observed_on",("condition",name),guard)} if guard else {("scope",name)}
            require(f["predicate"]=="treatment" and f["subject"]==["condition",name]
                    and f["object"]==["action",target] and f["time"] is None and need==expected
                    and result==("advised","次序" if target.startswith("先") else "治",name,target,None),k)
            if target.startswith("先"):
                require(a["order"]==dict(op="before",first=target[1],second=target[3],scope="episode"),k)
        if k in _ROLES:
            expected={("scope",s)}
            if k=="LS04.28@22":expected.add(("observed","依齐刺又名三刺一说"))
            require((a["source_role"],a["target_role"])==_ROLES[k] and a["context"]==s and a["target"]==v
                    and need==expected and result==("actual","indication","主治",s,v,None),k)
        if k in _REFERENTS or k in _METHODS:
            require(s==(_REFERENTS.get(k) or _METHODS[k]) and ("scope",s) in need and s in result,k)
    require(read("LS78.11@56")["args"]["number"]==1 and read("LS78.11@55")["args"]["destination"]=="金匮"
            and read("LS60.5@10")["args"]["antecedents"]==["LS60.5@8","LS60.5@9"],"灵枢篇内回指")
