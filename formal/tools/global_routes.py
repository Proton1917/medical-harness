"""把合成命题中的来源参数定位到各支的实际有号实参。突出作用域，没有从词形推出全局同义。"""
from collections import Counter,defaultdict
from itertools import product

from global_ledger import require
from global_math import CONFIGS,freeze,normal_forms,condition_tree,BOOKS
from global_program import sign,norm,content,ordered_codes,TOPIC,subclaims,observation_on
from global_bridges import schema
from global_accounting import status
from global_choices import ACTIVE
from global_pulse_terms import pulse_atom,A,B,C,F,N,T,P,BAN,CHI,PAST,THIN
from global_witness import outcome
from global_class_keys import observation
import global_polarity

# 这些展开只在相应原句、给定主体下成立。复合观察有时由两项共给同一实参。
PARAPHRASE={
 "SH05B.27@2":["and","发热","恶寒"],"SH05B.27@6":"不呕","SH08C.18@3":"难以转侧",
 "SH08D.14@12":"时哕","SH11B.56@5":"反不恶寒","SH12A.18@3":"指寒",
 "SH12A.18@4":"不欲食","SH15.15@4":"似中风",
 "JG02B.1@3":"脉沉","JG02B.1@4":"脉细","JG02B.6@10":"腹中和无病",
 "JG02B.26@1":"骨节疼烦掣痛","JG02B.26@2":"骨节疼烦掣痛",
 "JG05.21@1":"脉涩小","JG05.21@5":"不可屈伸",
 "JG06.3@2":"寸口关上微","JG06.3@3":"寸口关上微","JG06.3@5":"身体不仁如风痹状",
 "JG06.3@6":"身体不仁如风痹状","JG10.41@2":"发则白汗出","JG17B.11@1":"脉沉迟",
 "JG13.6@2":["and","微热","消渴"],
 "JG18.4@5":"腹无积聚","JG18.4@6":"身无热","JG18.8@2":"按痛如淋",
 "JG20.2@5":"无寒热","JG21.15@2":"无太阳证","JG21.15@3":"不大便",
 "JG22.2@1":"七八日续来寒热","JG22.3@4":"暮则谵语如见鬼状",
 "JG22.28@3":"不渴","JG22.36@1":"经闭不利"}
PRIMARY={"direct","record","existence"}

def piece(k,f):
    a=f["args"]
    if k in PARAPHRASE:return PARAPHRASE[k]
    if k.startswith("WB03A.3@") and f["object"][1] in a.get("classes",[]):
        return f["object"][1]
    if k=="JG17B.17@17":
        require(a.get("requires")==["一服汗出","病瘥"],k)
        return ["and",*a["requires"]]
    return condition_tree(a.get("premise",f["object"][1]))

def projections(k,f,receiver,codes,arguments):
    values=[]
    for part in normal_forms(piece(k,f)):
        ids=[]
        for word,value in part:
            point=pulse_atom(receiver,word) or observation(receiver,word)
            who=arguments.get("observation_bearers",{}).get(word,arguments.get("observation_bearer"))
            if signed:=global_polarity.resolve(receiver,word,value):term,value=signed
            elif who:term,value=observation_on(arguments,who,word,value)
            elif point:term=point
            else:term,value=sign(word,value)
            require(term in codes,("无条件位置",k,word,term))
            ids.append(codes[term]*(1 if value else -1))
        values.append(ids)
    return values

def components(g):
    p,refs=g["program"],g["citations"]
    codes={freeze(x):i for i,x in enumerate(p["atoms"])if i}
    routes={}
    for k,c in refs.items():
        if c["use"]!="parameter":continue
        receivers=[z for z in c["joint"] if refs[z]["role"]!="premise"]
        resolved={}
        for n,name in enumerate(CONFIGS):
            f=g["parameters"].get(k,{}).get("original" if n==0 else "selected",g["formulae"][c["formula"]])
            links=[]
            for z in receivers:
                received=g["parameters"].get(z,{}).get("original" if n==0 else "selected",g["formulae"][refs[z]["formula"]])
                candidates=projections(k,f,z,codes,received["args"])
                for j in refs[z].get("laws",[]):
                    body,head,role,sources=p["laws"][j]
                    if role not in PRIMARY or not sources[z]&(1<<n):continue
                    found=[row for row in candidates if set(row)<=set(body)]
                    attached=bool(sources.get(k,0)&(1<<n))
                    require(bool(found)==attached,("条件与实发分支错位",k,z,j,name,candidates,body))
                    if attached:links.append([z,j,found])
            linked={row[1]for row in links}
            require(links and linked=={j for j in c["laws"] if p["laws"][j][3][k]&(1<<n)},
                    ("合成分支缺失",k,name))
            proof=freeze(links)
            if proof not in resolved:resolved[proof]=dict(mask=0,argument=piece(k,f),bindings=links)
            resolved[proof]["mask"]|=1<<n
        routes[k]=list(resolved.values())
    return routes


def check_norms(p,ids):
    expected=defaultdict(set)
    for atom,i in ids.items():
        if atom[0]=="forbidden":
            for kind in ("advised","permitted"):
                j=ids.get((kind,*atom[1:]))
                if j:expected["norms"].add(ordered_codes([i,j]))
        if atom[0]=="before":
            j=ids.get(("before",atom[2],atom[1]))
            if j:expected["strict_order"].add(ordered_codes([i,j]))
    for key,family in expected.items():
        actual=[]
        for args,head,kind,names in p["laws"]:
            if key in names:
                require(head==0 and kind=="integrity" and names[key]==15,("完整性条件",key))
                actual.append(tuple(args))
        require(set(actual)==family and len(family)==len(actual),("完整性条件增删",key))
    return {k:len(v) for k,v in expected.items()}


def check_derived(g):
    p=g["program"]
    ids={freeze(x):i for i,x in enumerate(p["atoms"]) if i}
    seen=set()
    emitted=Counter()
    for k,c in g["citations"].items():
        full=g["formulae"][c["formula"]]
        for n,name in enumerate(CONFIGS):
            how=status(c,n)
            if how not in ACTIVE or how=="parameter":continue
            js=tuple(j for j in c.get("laws",()) if p["laws"][j][3][k]&(1<<n))
            branch="selected" if n else "original"
            alt=g["parameters"].get(k,{})
            if (k,js,branch if branch in alt else "main",how) in seen:continue
            seen.add((k,js,branch if branch in alt else "main",how))
            f=alt.get(branch,full)
            main=[p["laws"][j] for j in js if p["laws"][j][2] in PRIMARY]
            expected_kind="existence" if f["quantifier"]=="exists" or f["args"].get("observations") else (
                "record" if how=="record" else "direct")
            require(main and all(x[2]==expected_kind for x in main),("激活类型",name,k))
            extras={(tuple(p["laws"][j][0]),p["laws"][j][1],p["laws"][j][2])
                    for j in js if p["laws"][j][2] not in PRIMARY}
            a=f["args"]
            expected=set()
            literal=main[0][1]
            signum=-1 if f["mode"]=="否定" else 1
            target=freeze(p["atoms"][abs(literal)])
            def term(t):
                token=freeze(t)
                require(token in ids,("缺少蕴含的实参",k,t))
                return ids[token]
            def each(y):
                expected.update((tuple(x[0]),y,"detail")for x in main)
            if a.get("obligation")=="required":each(term(("required",*target[1:])))
            if f["time_role"]=="result":
                if f["time"]["op"]=="priority":each(term(("priority",target)))
                elif f["strength"] in ("advised","forbidden","permitted"):
                    each(term(("timing",target,freeze(f["time"])))*signum)
            if f["predicate"]=="toxicity" and a.get("degree"):
                expected.add(((literal,),term(("degree",a["material"],a["bearer"],a["degree"])),"detail"))
            if imp:=a.get("embedded_implication"):
                prop,positive=sign(imp["fact"])
                expected.add(((term(prop)*(1 if positive else -1),),term(("necessary","implication",imp["requires"])),"embedded"))
            if f["mode"]!="否定":
                for v in a.get("conjunction",[]):
                    each(term(content(k,dict(f,object=[f["object"][0],v]))))
            if a.get("choice_op") in ("not_any","forbid_each"):
                for v in a["alternatives"]:
                    expected.add(((literal,),signum*term(content(k,dict(f,object=[f["object"][0],v]))),"detail"))
            if a.get("clauses"):
                from verify_global import needed
                for statement in subclaims(f):
                    value=content(k,statement)
                    if how=="report":value=("reports",value)
                    y=term(value)*(-1 if statement["mode"]=="否定" else 1)
                    expected.update((x,y,"subclaim") for x in needed(k,statement,ids))
            require(expected==extras,("必要性、真析取、复合或时序掉项",k,name,expected,extras))
            emitted[expected_kind]+=1
    return check_norms(p,ids)


def anchor_checks(g):
    p=g["program"]
    at=schema(g["formulae"],g["citations"])
    for k in ("JG17A.60@11","JG17B.17@18"):
        f=at(k)
        expected={("formulation",f["recipe"])}
        expected.update([("observed","sweat_after_first_dose"),("observed","illness_resolved")]
                    if k.startswith("JG17B") else [("observed","vomiting_ceased")])
        j,=g["citations"][k]["laws"]
        body,head,kind,source=p["laws"][j]
        require({freeze(p["atoms"][i])for i in body}==expected and all(i>0 for i in body) and
            source[k]==15 and head>0 and p["atoms"][head][0]=="forbidden",("实际停服规则错接",k))
    for key,count,start,position in (("WB01C.24",2,4,13),("WB02G.4",4,1,1),("WB02K.18",9,1,1)):
        for i in range(count):
            one=at(f"{key}@{start+i*2}")
            amount=at(f"{key}@{start+i*2+1}")
            require(one["recipe"]==amount["recipe"] and
                one["args"]["position"]==amount["args"]["position"]==position+i and
                one["args"]["material"]==amount["args"]["material"],("各若干被归给同一味",key,i))
    for k,member,unit in (("WB02K.32@14","白蔻仁","钱"),("WB02L.5@8","生甘草","钱"),("WB02L.10@2","牛乳","杯")):
        f=at(k)
        require(k in g["recipes"][f["recipe"]]["clauses"] and f["args"]["material"]==member and
                [(x["unit"],x["numerator"],x["denominator"])for x in f["args"]["quantity"]["terms"]]==[(unit,1,1)]
                and g["citations"][k]["use"]==["variant","reading","reading","reading"],k)
    for k,dose,material in (("WB05C.14@28",2,"人参"),("WB05C.14@30",4,"九制洋参")):
        require(at(k)["args"]["material"]==material and
                at(k)["args"]["quantity"]["terms"][0]["numerator"]==dose,k)
    require(at("WB05C.14@30")["when"]==["and","代人参"] and
        at("WB01I.29@73")["args"]["material"]=="高米醋","辅料或替代药误作主药")
    for n in range(1,13):
        col=outcome(g,"joint",f"肝病例外/{n}")
        require((("forbidden","act","补脾") in col)==(n%3==0) and
                (("advised","act","实脾") in col)==(n%3!=0) and
                (("priority",("advised","act","实脾")) in col)==(n%3!=0),"季月或优先误作前提")
    require(("forbidden","act","补脾") in outcome(g,"original","肝病脾旺例外原读"),"原读四季失联")
    for cfg in CONFIGS:
        scoped=cfg in ("joint","strict")
        wind=("necessary","necessary_condition","必要条件","spasm","兼风",None)
        raw=outcome(g,cfg,"初起痉项强")
        damp=outcome(g,cfg,"初起痉项强另有湿因")
        require((wind in raw)==(cfg=="strict") and (wind in damp)==scoped,("归湿与湿因",cfg))
        raw=outcome(g,cfg,"先热后中满")
        require((("before","病","中满") in raw)==scoped,("先热代先病",cfg))
        require((outcome(g,cfg,"同冬冬伤且藏精") is None)==(cfg=="strict"),("结果同名",cfg))
        require((("seasonal_prediction","病温","next_spring") in outcome(g,cfg,"同冬冬伤且未藏精"))==scoped,
                ("后书冬藏限定误入经文",cfg))
    require(at("WB03A.26@4")["time"]["phase"]=="present","目前误切为目之前")
    return True
