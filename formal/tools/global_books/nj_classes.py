"""同一次诊察的十六难脉证归属。五十八难的病名和脉候另按原方向解释。"""

from itertools import combinations

from global_ledger import require


def _case(loc,read,organ,n):
    pulse=organ+"脉"
    key=loc["key"]
    yes,no=[f"{key}@{j}" for j in (n,n+1)]
    signs=[]
    site=None
    for i in loc["items"]:
        if i["relation"] not in ("外证","内证","病候"):
            continue
        k=i["id"]
        f=read(k)
        v=f["object"][1]
        require(f["mode"]=="设例" and f["subject"][1]==pulse and i["object"]==v and
                i["relation"]==f["relation"] and f["args"]["case_domain"]=="hypothetical",k)
        if v.endswith("有动气"):
            site=v.removesuffix("有动气")
        # 「按之」回指本处动气。同一诊察中，别处的按诊不能满足这一条件。
        signs.append(dict(id=k,role=f["relation"],term=v,site=site if v=="按之牢若痛" else None))
    terms=[s["term"] for s in signs]
    require(site==dict(肝="脐左",心="脐上",脾="当脐",肺="脐右",肾="脐下")[organ] and
            sum(s["site"]==site for s in signs)==1 and len(terms)==len(set(terms)),key)
    for k,positive in ((yes,True),(no,False)):
        f=read(k)
        a=f["args"]
        require(f["predicate"]=="diagnosis" and f["relation"]=="归属" and
                f["subject"][1]=="所得"+pulse and f["object"][1]==organ and
                f["mode"]==("设例" if positive else "否定") and f["quantifier"]=="instance" and
                f["unless"]==["or"] and f["time"] is None and f["when"]==["and","得"+pulse,
                *(terms if positive else [["not",v] for v in terms])],k)
        require(a["case_domain"]=="hypothetical" and a["match"]=="all" and
                a["required_signs"]==terms and a["direction"]=="forward" and
                a["present"] is positive and a["evidence_scope"]=="same_examination",k)
    return dict(label=organ,pulse="得"+pulse,positive=yes,negative=no,signs=signs,
                target="所得脉的归属",scope="hypothetical",direction="evidence_to_class")


def criteria(row,present):
    return [(row["pulse"],None,True)]+[(s["term"],s["site"],present) for s in row["signs"]]


def classify(classes,observations,exam):
    """键为患者、病程与诊察。正反分别触发，输入同一证据有无并给时另报，不能用先后次序抹平。"""
    facts=set(observations.get(exam,()))
    hits=[r["positive" if p else "negative"] for r in classes for p in (True,False)
          if set(criteria(r,p))<=facts]
    contradictory=sorted([[v,site] for v,site,p in facts if p and (v,site,False) in facts],
                         key=lambda x:(x[0],x[1] or ""))
    return dict(hits=hits,inconsistent_inputs=contradictory)


def _replay(classes):
    exam=("甲","本次病程",1)
    withdrawn=mixed=0
    for r in classes:
        for p in (True,False):
            required=set(criteria(r,p))
            hit=r["positive" if p else "negative"]
            require(classify(classes,{exam:required},exam)["hits"]==[hit],hit)
            for q in required:
                rest=required-{q}
                require(not classify(classes,{exam:rest},exam)["hits"],(hit,q))
                for other in (("乙","本次病程",1),("甲","另次病程",1),("甲","本次病程",2)):
                    require(not classify(classes,{exam:rest,other:{q}},exam)["hits"],(hit,q,other))
                withdrawn+=1
                if q[1]:
                    wrong=rest|{(q[0],"他处",p)}
                    require(not classify(classes,{exam:wrong},exam)["hits"],(hit,q))
                if q[0]!=r["pulse"]:
                    changed=rest|{(q[0],q[1],not p)}
                    require(not classify(classes,{exam:changed},exam)["hits"],(hit,q))
                    mixed+=1
        both=set(criteria(r,True)+criteria(r,False))
        result=classify(classes,{exam:both},exam)
        require(result["hits"]==[r["positive"],r["negative"]] and
                len(result["inconsistent_inputs"])==len(r["signs"]),r["label"])
    pairs=[]
    for left,right in combinations(classes,2):
        facts=set(criteria(left,True)+criteria(right,True))
        result=classify(classes,{exam:facts},exam)
        require(result==dict(hits=[left["positive"],right["positive"]],inconsistent_inputs=[]),result)
        pairs.append(result["hits"])
    return dict(removed=withdrawn,changed=mixed,misassigned=3*withdrawn,paired=pairs,
                limit="各例条件并给只试判断能否并存，未证明这种组合实际可见。")


def _profiles(read,overrides):
    rows={}
    for j,label in enumerate(("中风","伤寒分称","湿温","热病","温病"),2):
        k=f"NJ57.6@{j}"
        f=read(k)
        a=f["args"]
        require(f["predicate"]=="listed_subclass" and a["parent"]=="伤寒总称" and
                a["direction"]=="member_to_collection" and a["child"]==label and
                a["disjointness"]=="unspecified" and a["cardinality"]==5,k)
        rows[label]=dict(id=k,parent=a["parent"],adopted=[],original=[])
    for j,label,division,qualities in (
        (1,"中风","阳脉","浮滑"),(2,"中风","阴脉","濡弱"),
        (3,"湿温","阳脉","濡弱"),(4,"湿温","阴脉","小急"),
        (6,"伤寒分称","阴阳脉","盛紧涩"),(7,"热病","阴阳脉","浮"),
        (8,"热病","浮取","滑"),(9,"热病","沉取","散涩"),
    ):
        k=f"NJ57.7@{j}"
        for config in ("adopted","original"):
            owner="温病" if j in (8,9) and config=="original" else label
            f=overrides[k]["original"] if owner!=label else read(k)
            a=f["args"]
            require(f["predicate"]=="sign_feature" and f["mode"]=="陈述" and
                    f["subject"][1]==owner==a["disease"] and f["relation"]==division==a["division"]
                    and a["findings"]==list(qualities) and f["when"]==["and"] and f["unless"]==["or"],k)
            row=dict(id=k,division=division,qualities=list(qualities))
            if j==3:
                require(a["variants"]==[list("濡弱"),list("浮弱")] and a["selected"]==0,k)
                row["alternative"]=a["variants"][1]
            rows[owner][config].append(row)
    require(read("NJ57.7@11")["mode"]=="推测" and read("NJ57.7@13")["subject"][1]=="温病"
            and read("NJ57.7@13")["object"][1]=="诸经","错简与温病所行")
    return rows


def generate(research,read,overrides):
    locs={l["key"]:l for l in research["locations"] if l["batch"]=="NJ16"}
    classes=[_case(locs[f"NJ16.{j}"],read,c,n) for j,(c,n) in enumerate(zip("肝心脾肺肾",(12,9,14,9,12)),5)]
    return dict(classes=classes,profiles=_profiles(read,overrides),replay=_replay(classes),
                membership="分称向总称，不规定互斥。",profile_direction="class_to_features",
                negative="已得相应脉且各项明否。仅一项未见，或未记，不触发无是。",
                assumption="有是按全具，无是按全无。限同一患者、病程、诊察和各自按诊处。")


def verify(research,read,overrides,data):
    require(data==generate(research,read,overrides),"难经脉证分类重放")
