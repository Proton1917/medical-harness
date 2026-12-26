"""在本草实际分项上比较外延，以假设开关检验可否推广到全部扩充模型。"""
from collections import Counter,defaultdict
from itertools import product
from global_books.bc import require

_NS="MedicalHarness.Global.Books.BC.Regions."
_BITS=(False,True)
_SCOPES=("material","scope","bearer","part","dependent","process","route","administration")


def _freeze(t):
    if isinstance(t,dict):
        return tuple((k,_freeze(v)) for k,v in sorted(t.items()))
    if isinstance(t,list):
        return tuple(_freeze(v) for v in t)
    return t


def _key(form):
    a=form["args"]
    return (tuple(a.get(k) for k in _SCOPES), _freeze(form["when"]),_freeze(form["unless"]),
            _freeze(form["time"]),form["mode"],form["strength"])


def _combine(left,right):
    return {p:list(dict.fromkeys(left[p]+right[p])) for p in left if p in right}


def _compare(left,right):
    """两个方向各查最小反例。空集包含保留真值，单列非空，不能充当正面证据。"""
    shared=_combine(left,right)
    def direction(a,b):
        miss=[x for x in a if x not in b]
        return dict(count=len(a),nonempty=bool(a),subset=not miss,missing=len(miss),
                    witness=a[miss[0]] if miss else [])
    return dict(left=direction(left,right),right=direction(right,left),overlap=len(shared),
                together=next(iter(shared.values()),[]))


def _index(research,read,overrides,original):
    ext=defaultdict(dict)
    compounds={}
    guards=[]
    for loc in research["locations"]:
        if not loc["batch"].startswith("BC") or loc["batch"]=="BC000":
            continue
        for it in loc["items"]:
            k=it["id"]
            f=overrides.get(k,{}).get("original",read(k)) if original else read(k)
            if f["predicate"] not in ("effect","indication") or f["mode"]!="陈述":
                continue
            a=f["args"]
            token=f["object"][1]
            # 整词层按实际释读的完整对象，不将“能益气”并作“益气”。
            label=f["predicate"],token
            ext[label].setdefault(_key(f),[]).append(k)
            if f["predicate"]!="effect":
                continue
            if "components" in a:
                pair=["".join((x["action"],x["target"])) for x in a["components"]]
                require(len(pair)==2 and "".join(pair)==token and a["independent"] is False,k)
                require(compounds.setdefault(token,pair)==pair,k)
            if len(f["when"])==3 and f["when"][0]=="and":
                g,h=f["when"][1:]
                require(f["unless"]==["or"] and g!=h,k)
                guards.append(dict(item=k,subject=a["bearer"],effect=token,left=g,right=h,
                                   time=f["time"],scope=a["scope"]))
    return ext,compounds,guards


def _comparison(ext,compounds):
    result=[]
    for word,(x,y) in compounds.items():
        left,right,whole=(ext["effect",w] for w in (x,y,word))
        both=_combine(left,right)
        # 每次只加该整词的一条投影假设，不从投影反写整词。
        projected=_combine({**left,**whole},{**right,**whole})
        require(set(projected)==set(both)|set(whole),word)
        result.append(dict(word=word,parts=[x,y],whole=[k for ks in whole.values() for k in ks],
                           separate=list(both.values()),atomic=_compare(left,right),
                           wholeLeft=_compare(whole,left),wholeRight=_compare(whole,right),
                           wholeBoth=_compare(whole,both),afterProjection=_compare(whole,projected)))
    comparisons=[]
    for x,y in (("耐老","轻身"),("不老","轻身"),("耐老","不老"),("杀鱼","杀虫"),
                ("通利九窍","通利血脉"),("补中益气","益气补中"),("利水道","利小便"),
                ("小便不利","利小便")):
        left=("indication" if x=="小便不利" else "effect",x)
        right=("effect",y)
        comparisons.append(dict(terms=[list(left),list(right)],**_compare(ext[left],ext[right])))
    selected={("effect",token) for w,pair in compounds.items() for token in [w,*pair]}
    selected.update(tuple(t) for row in comparisons for t in row["terms"])
    sources=[dict(predicate=op,term=word,items=[k for ids in ext[op,word].values() for k in ids])
             for op,word in sorted(selected)]
    return dict(compounds=result,comparisons=comparisons,sources=sources)


def _meaning_models():
    """行依次为整词、甲、乙。只枚举指定蕴含，未明载处在扩充模型中可以为真。"""
    trials=[]
    for left,right,join in product(_BITS,repeat=3):
        models=[[c,a,b] for c,a,b in product(_BITS,repeat=3)
                if (not left or not c or a) and (not right or not c or b)
                and (not join or not (a and b) or c)]
        def region(index):
            return {i:[i] for i,m in enumerate(models) if m[index]}
        c,a,b=map(region,range(3))
        both=_combine(a,b)
        trials.append(dict(projectLeft=left,projectRight=right,assemble=join,models=models,
                           wholeLeft=_compare(c,a),wholeRight=_compare(c,b),wholeBoth=_compare(c,both)))
    return trials


def _pairing(read):
    keys=[f"BC000.8@{j}" for j in range(28,34)]
    rules={k:read(k) for k in keys}
    cases=[]
    for toxic,process in product((None,False,True),repeat=2):
        known={"有毒":toxic,"宜制":process}
        triggered=[k for k,f in rules.items()
                   if all(known[c] is True for c in f["when"][1:])
                   and all(known[c] is False for c in f["unless"][1:])]
        results={word:sorted({rules[k]["mode"] for k in triggered if rules[k]["object"][1]==word})
                 for word in ("相畏","相杀")}
        require(results["相畏"]==results["相杀"],"相畏与相杀的相同许可条件")
        cases.append(dict(known=known,sources=triggered,decision=results["相畏"]))
    positive={j:[j] for j,x in enumerate(cases) if x["known"]["有毒"] is True}
    suitable={j:[j] for j,x in enumerate(cases) if x["known"]["宜制"] is True}
    permit={j:[j] for j,x in enumerate(cases) if x["decision"]==["可"]}
    return dict(cases=cases,permitToxic=_compare(permit,positive),permitSuitable=_compare(permit,suitable),
                permitBoth=_compare(permit,_combine(positive,suitable)))


def _guards(guards):
    rows=[]
    for first,second in product((None,False,True),repeat=2):
        rows.append(dict(first=first,second=second,applies=first is True and second is True))
    return dict(records=guards,rows=rows,
                scope="固定同一主体和同一过程。久服由持续服用证据满足，不另设久服起点或临床阈值。")


def _matches(ext,read):
    """只改指定的一个条件或部位，核查同一复合谓词能否援用。"""
    out=[]
    for label,terms,keys in (
        ("补虚益气",("补虚","益气"),["BC181.4@11","BC181.4@20","BC181.10@11","BC181.10@26"]),
        ("补中益气",("补中","益气"),["BC011.30@9","BC011.32@9","BC201.30@18","BC201.30@6"]),
    ):
        left,right=terms
        for ref in keys:
            f=read(ref)
            context=_key(f)
            hits=[ext["effect",term].get(context,[]) for term in (label,left,right)]
            out.append(dict(whole=label,parts=list(terms),scopeFrom=ref,recorded=hits))
    return out


def completions(trial,observed):
    """只要求明载者在扩充模型里成立。不把表内的空位解释为假。"""
    return [m for m in trial["models"] if all(not ids or m[i] for i,ids in enumerate(observed))]


def _joint(ext,words,trial):
    """每一组试设在全书共用。不同词若有相同的分项，闭包共用该分项。
    推出整词只表示在本次解释下满足它，不改变实际明文。"""
    rules=[]
    for word,(x,y) in words.items():
        if trial["projectLeft"]:
            rules.append(([word],x))
        if trial["projectRight"]:
            rules.append(([word],y))
        if trial["assemble"]:
            rules.append(([x,y],word))
    region={w:dict(ext["effect",w]) for w in dict.fromkeys(
            w for c,parts in words.items() for w in [c,*parts])}
    steps=[]
    while True:
        start=len(steps)
        for keys,head in rules:
            known=region[keys[0]]
            if len(keys)==2:
                known=_combine(known,region[keys[1]])
            for scope,ids in known.items():
                if scope not in region[head]:
                    region[head][scope]=ids
                    steps.append(dict(sources=ids,needs=keys,result=head))
        if len(steps)==start:
            break
    return dict(derived=steps,counts={w:len(region[w]) for w in words},
                reversedOrder=_compare(region["补中益气"],region["益气补中"]))


def generate(research,read,overrides):
    ext,compounds,guards=_index(research,read,overrides,False)
    earlier,words,prior_guards=_index(research,read,overrides,True)
    current=_comparison(ext,compounds)
    old=_comparison(earlier,words)
    changes=[]
    for group in ("comparisons","compounds","sources"):
        for j,row in enumerate(old[group]):
            if current[group][j]!=row:
                changes.append(dict(group=group,index=j,original=row))
    trials=_meaning_models()
    for trial in trials:
        trial["joint"]=_joint(ext,compounds,trial)
    cases=_matches(ext,read)
    for case in cases:
        case["wholeValues"]=[sorted({row[0] for row in completions(trial,case["recorded"])})
                             for trial in trials]
    return dict(adopted=current,originalDifferences=changes,instances=cases,
                projections=trials,pairing=_pairing(read),guards=_guards(guards),
                adoptedOnlyGuards=[row["item"] for row in guards if row not in prior_guards],
                scope="明载外延限同一药材、主体、部位、状态、制法、时间、前件及例外。整词分词序，不按同义扩展。缺记可作表内差集，不能据此判定现实否定。投影及合成是另加的释义条件。",
                evidence="明载关系的见证是分项号，配合及试设中的整数见证是对应表从零起的行序。空集包含单列非空检查。单词对照只开该项投影，联合推演在全部复合项共用开关。",
                modelOrder=["整词","甲","乙"],
                proofs=[_NS+n for n in ("projection_iff","assembly_iff","singles_insufficient",
                      "overlap_open","together_not_whole","conditional_iff","pairing_intersection",
                      "paired_contrasts","order_iff","same_recording")])


def verify(research,read,overrides,data):
    require(data==generate(research,read,overrides),"本草外延数据与原表不符")
    items={i["id"]:i for l in research["locations"] if l["batch"].startswith("BC")
           for i in l["items"]}
    adopted=data["adopted"]
    words=adopted["compounds"]
    require(len(words)==10 and sum(len(p["whole"]) for p in words)==20,"复合项范围")
    for word in words:
        require(not word["wholeBoth"]["overlap"] and word["afterProjection"]["left"]["subset"],word)
        for left,right in word["separate"]:
            x,y=items[left],items[right]
            require([x["object"],y["object"]]==word["parts"] and x["subject"]==y["subject"]
                    and x["conditions"]==y["conditions"] and x["time"]==y["time"]
                    and x["exceptions"]==y["exceptions"] and left.split("@")[0]==right.split("@")[0],word)
    require([(x["left"]["count"],x["right"]["count"],x["overlap"]) for x in adopted["comparisons"]]
            ==[(27,137,26),(42,137,35),(27,42,0),(3,4,3),(2,2,2),(8,2,0),(11,14,0),(2,14,0)],
            "同主体同条件外延")
    require(adopted["comparisons"][0]["left"]["witness"]==["BC111.18@11"]
            and adopted["comparisons"][3]["right"]["witness"]==["BC161.14@7"],"蜜蜡及云实反例")
    for x,y in (("BC121.19@8","BC121.19@9"),("BC346.32@9","BC346.32@10")):
        require(items[x]["quote"]==items[y]["quote"] and
                {items[x]["object"],items[y]["object"]}=={"通利九窍","通利血脉"},"同句分列")
    guards=data["guards"]["records"]
    require(len(guards)==10 and data["adoptedOnlyGuards"]==["BC201.22@11"],"双条件范围")
    for record in guards:
        k=record["item"]
        expected=items[k]["conditions"]+(["食诸果不消"] if k=="BC201.22@11" else [])
        require(expected==[record["left"],record["right"]],k)
    require(len(data["pairing"]["cases"])==9 and Counter(tuple(x["decision"]) for x in
            data["pairing"]["cases"])=={("可",):1,("禁",):5,():3},"配合九域")
    for case in data["pairing"]["cases"]:
        values=case["known"].values()
        require(case["decision"]==(["禁"] if False in values else [] if None in values else ["可"]),"明否")
    # 独立按每一上下文的真值集合回代各条规则。已推证据必须先有来源，不能自我引入。
    ext,compounds,_=_index(research,read,overrides,False)
    for test in data["projections"]:
        l,r,j=test["projectLeft"],test["projectRight"],test["assemble"]
        require(test["wholeLeft"]["left"]["subset"]==l and test["wholeRight"]["left"]["subset"]==r
                and test["wholeBoth"]["right"]["subset"]==j,"投影与合成")
        models=test["models"]
        require([False,True,False] in models and [False,False,True] in models,"单项不推出复合")
        grouped=defaultdict(set)
        for (kind,word),rows in ext.items():
            if kind=="effect":
                for key in rows:
                    grouped[key].add(word)
        for step in test["joint"]["derived"]:
            keys={_key(read(x)) for x in step["sources"]}
            require(len(keys)==1,"跨部位或条件拼接")
            values=grouped[next(iter(keys))]
            given=step["needs"]
            head=step["result"]
            if len(given)==2:
                require(j and compounds[head]==given,step)
            else:
                a,b=compounds[given[0]]
                require((l and a==head) or (r and b==head),step)
            require(set(given)<=values and head not in values,step)
            values.add(head)
        for values in grouped.values():
            for whole,(a,b) in compounds.items():
                require([whole in values,a in values,b in values] in models,whole)
        equal=all(("补中益气" in row)==("益气补中" in row) for row in grouped.values())
        require(equal==(l and r and j),"两种词序的可换范围")
    for case in data["instances"]:
        require(all(case["wholeValues"]),"无相容扩充")
        if case["scopeFrom"] in ("BC011.30@9","BC181.4@11"):
            require(case["wholeValues"]==[[False,True],[True]]*4,"两项同见不强迫合成")
