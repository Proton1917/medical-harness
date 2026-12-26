"""跨书对应的依据、可开关的研究假设和逐条联合回放。"""
from itertools import product
from collections import defaultdict,Counter
from global_math import CONFIGS, PAIRED, normal_forms
from global_ledger import require,TRANSFERS
from global_solver import cover, solve, query, implies, verify_cover, lean_cover, lean_certificate


def group(key, sources, clauses, basis, optional=False, origin="text"):
    require(bool(sources) and all(sources) and basis, key)
    return dict(id=key, sources=list(sources), clauses=clauses, basis=basis,
                optional=optional, origin=origin)


def test(key, sources, clauses, basis):
    return group(key,sources,clauses,basis,True,"hypothesis")


def switch(key, sources, literal, basis):
    return test(key,sources,[[literal]],basis)


def schema(formulae,citations):
    def read(key):
        return formulae[citations[key]["formula"]]
    return read


def taxonomy(read):
    """每个列名给一个非空见证。归类只沿给定箭头；不要求各类别互斥。"""
    keys=["NJ57.6@"+str(j) for j in range(2,7)]+["WB01A.3@"+str(j) for j in range(1,10)]
    rows=[read(k) for k in keys]
    require(all(x["predicate"]=="listed_subclass" and x["args"]["direction"]=="member_to_collection"
                and x["args"]["child"]==x["object"][1] for x in rows),"X04 名录")
    children=[n[:2]+"/"+x["args"]["child"] for n,x in zip(keys,rows)]
    require(len(set(children))==14 and "NJ/湿温" in children and "WB/湿温" in children and "NJ/温病" in children,
            "X04 两书类别")
    # 见证只要求该类有成员，允许一例兼属他类。把所需归类同时施于十四个见证。
    def member(j,name):return f"class/{j}/{name}"
    cases=range(len(rows))
    out = [group("class.exists."+str(j),[k],[[member(j,children[j])]],
                 "按列名各给非空实例，未要求彼此排他。",origin="instance") for j,k in enumerate(keys)]
    pairs = [k for k,ch in zip(keys,children) if ch.endswith("/湿温")]
    out.append(test("class.damp",pairs, [implies([member(j,"NJ/湿温")],member(j,"WB/湿温")) for j in cases],
                    "试设《难经》湿温可归入《温病条辨》湿温。"))
    out.append(test("class.level",keys[5:]+[keys[children.index("NJ/温病")]],
        [implies([member(j,n)],member(j,"NJ/温病")) for j in cases for n in children[5:]],
        "试设后书九类全部属于《难经》温病。"))
    out.append(test("class.exclusion",[keys[children.index(n)] for n in ("NJ/湿温","NJ/温病")],
        [["-"+member(j,"NJ/湿温"),"-"+member(j,"NJ/温病")] for j in cases],
        "另设《难经》的两个并列类没有交集。"))
    return out


def moisture(read, original):
    """2.20 的病者与吴氏所转述的主体先分两个变量。合并受不同假设约束。"""
    j="JG02B.7@2"
    forbid="JG02B.7@3"
    w="WB06C.6@8"
    require(read(j)["when"]==["and","身烦疼"] and read(j)["mode"]=="宜" and
            read(forbid)["mode"]=="禁" and read(forbid)["object"][1]=="火攻","2.20 方向")
    require(read(PAIRED[0])==read(PAIRED[1]) and read(PAIRED[0])["mode"]=="禁" and
            all(read(n)["subject"][1]=="湿家" and read(n)["object"][1]=="发汗" for n in (*PAIRED,j)),
            "湿家禁汗两处转述")
    require(read(w)["args"]["direction"]=="only_if" and read(w)["object"][1]=="兼寒","兼寒例")
    groups=[
        group("wet.advice",[j],[implies(["wet.patient","wet.pain"],"wet.advised")],
              "《金匮》2.20 湿家身烦疼宜发汗。"),
        group("wet.fire",[forbid],[implies(["wet.patient","wet.pain"],"wet.fireBan")],
              "禁火攻的对象不同，保留另一条禁令。"),
        group("wet.attribution",PAIRED,[["wet.reported"]],"吴氏两次转述仲景湿家禁汗，共用一条转述。"),
        group("wet.coldExample",[w],[["wet.otherIndicated"],["-wet.otherIndicated","wet.otherCold"]],
              "吴氏明列兼寒发汗之条，保留非空例。此处不以兼寒反推许可。"),
        group("wet.applies",[*PAIRED,w],
              [implies(["wet.reported","wet.accept","wet.subject","wet.action","wet.time"]+
                       ([] if original else ["-wet.cold"]),"wet.appliedBan")],
              "绝对禁汗读法。" if original else "依 WBBEnd.wetSweat 的兼寒例，非兼寒才可试传禁令。",
              origin="reading"),
        switch("wet.instance",[j],"wet.patient","给定湿家病者。"),
        switch("wet.painful",[j],"wet.pain","同一病者身烦疼。"),
        switch("wet.endorse",PAIRED,"wet.accept","把吴氏转述另采为本次有效禁令。"),
        switch("wet.samePatient",[j,*PAIRED],"wet.subject","两处湿家同指此人。"),
        switch("wet.sameAction",[j,*PAIRED],"wet.action","麻黄加术汤发汗在禁汗所指的动作内。"),
        switch("wet.sameDecision",[j,*PAIRED],"wet.time","两说限于同一病程的同次处置。"),
        test("wet.exclusive",[j,*PAIRED],[["-wet.advised","-wet.appliedBan"]],
             "同一决定宜与禁互斥。")]
    if not original:
        groups.append(switch("wet.notCold",[w],"-wet.cold","另给非兼寒证据，不能由未提推出。"))
    return groups


def after_dose(read):
    """选方是输入，不把禁令改成已经发生的停服动作。"""
    entries=[]
    for key in ("JG17B.17@18","JG17A.60@11"):
        x=read(key)
        rx=x["args"]["prescription"]
        need=x["when"]
        require(x["mode"]=="禁" and x["predicate"]=="repeat_dose" and need[0]=="and"
                and need[1:]==x["args"]["requires"],key)
        entries.append(group("stop."+rx,[key],
             [implies(["dose/"+rx,*["dose/"+a for a in need[1:]]],"stop/"+rx)],
             "同一方、同一服药过程的后服禁令。"))
    return entries


def verify_stop(groups, before=None):
    results=[]
    for rx in ("桂枝汤","生姜半夏汤"):
        key="JG17B.17@18" if rx=="桂枝汤" else "JG17A.60@11"
        for v,h,d in product((False,True),repeat=3):
            words=[name for name,val in zip(("呕止","一服汗出","病瘥"),(v,h,d)) if val]
            facts=["dose/"+rx,*["dose/"+s for s in words]]
            q=query(groups,"stop/"+rx,assumptions=facts)
            target=(h and d) if rx=="桂枝汤" else v
            expected="已证明" if target else "前提不足"
            require(q["status"]==expected,(key,words,q["status"]))
            require(q["positive"]["status"]=="sat", (key,words))
            results.append(dict(item=key,prescription=rx,input=words,necessary=target,
                admissible=[True] if target else [False,True],status=q["status"]))
    if before is not None:
        require(results==before,"两处停后服同输入回放不一致")
    return results


def modal_trials(read):
    """底本、采用、强试分支独立，不以冲突组中的任意命题作结论。"""
    return {("unrestricted" if orig else "withColdException"):moisture(read,orig)
            for orig in (True,False)}


def treatment_links(read):
    """以两书的主体和动作双向核对。仅禁汗对读，不把预后、症状或方剂并上。"""
    links=[]
    for label,keys in (("疮家",["SH06C.18@1","JG02A.7@1"]),
                       ("淋家",["SH06C.17@1","JG13.14@1"]),
                       ("衄家",["SH06C.19@1","JG16.5@1"])):
        for k in keys:
            f=read(k)
            require(f["mode"]=="禁" and f["subject"][1]==label and f["object"][1]=="发汗" and
                    f["when"]==["and"] and f["unless"]==["or"],(k,f))
        links.append(dict(id="prohibition."+label,sources=keys,patient_class=label,
           action="发汗",mode="forbidden",scope="same_decision",
           authority="仅在同一病者、同次决定且汗指使之发汗时，两书禁令对齐。汗出与发汗分开。"))
    return links


def case_trials(read, books):
    terms = taxonomy(read)
    experiments={"taxonomy":terms, **modal_trials(read)}
    out={}
    for name,groups in experiments.items():
        result=cover(groups)
        switches=[g["id"] for g in groups if g["optional"]]
        require(result["unsat"]==1 and len(result["conflicts"])==1 and
            result["conflicts"][0]["enabled"]==switches, name)
        out[name]=dict(groups=groups,coverage=result)
    require(out["taxonomy"]["coverage"]["sat"]==7 and books["NJ"]["classes"]["membership_trials"],"联合分类")
    stop=after_dose(read)
    out["stop"]=dict(groups=stop,trials=verify_stop(stop))
    return out


def certificates(experiments):
    for name,e in experiments.items():
        if "coverage" in e:
            yield lean_cover(e["groups"],e["coverage"],name+"Coverage")
            for j,c in enumerate(e["coverage"]["conflicts"]):
                yield lean_certificate(e["groups"], c["certificate"], name+"Conflict"+str(j))
