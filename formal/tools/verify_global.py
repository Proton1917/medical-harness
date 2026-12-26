"""从版本 3 原记录、释义表和声明的配置重建应生效清单。独立于搜索和导出过程。"""
from collections import defaultdict,Counter
from copy import deepcopy
from itertools import product
import json
import os
import re
import sys
from pathlib import Path
from global_math import CONFIGS,BOOKS,ASSERT,VARIABLES,freeze,PAIRED,proposition,original,overlay
from global_book_terms import preface,warm,resolve,supplement
from global_context import recipes,qualify
from global_choices import ORIGINAL,BASE_VALUES,EXTRA,WARRANTED,OPEN
from global_ledger import require,incidence,question_ledger,source_index
from global_accounting import syntactic
from global_program import content,selector,sign,phase,TOPIC,STOPS,norm,ORIENTED,ordered_codes
from global_pulse_terms import pulse_atom
import global_class_keys as clinical
import global_subjects
import global_polarity
from global_closure import corpus_inputs
from global_solver import verify_cover,solve,query
from global_solver_checks import check as logic_checks
from global_replay import replay,invoke
from global_bridges import certificates,verify_stop,schema
from global_instantiation import verify_instantiation
from global_material_links import verify_materials
from global_books import sw_calendar,volumes,courses,wb_sweat
from global_books import sw_scope,ls_scope,sh_scope,wb_scope,bc_scope
from global_books import sw_condition_scope,lsnj_condition_scope,shjg_condition_scope,wb_condition_scope
from global_books import material_components,wb_components
from global_books import wb_gains_extra,wb_forecast
from global_books import neijing_outcomes,shjg_forecast
from global_books import jg_reports,bc_food,ls_food,sw_food,ls_observed_on,jg_anaphora
from global_books import wb_anaphora,ls_context,sw_anaphora,sh_named,ls_binding
from global_books import sw_pulse,ls_pulse,sh_pulse,wb_pulse,bc_regions
import global_temporal_domains
import global_solver_modalities
import global_regions
import global_robustness
import global_region_relations
import global_classification_laws
import global_solver_cases
import global_solver_projection
import global_action_domains
import global_observations
from global_books import sw_episodes,nj_episodes,sh_stages,jg_focus,wb_episodes,bc_episodes
import global_state_space
import global_stage_trials
import global_solver_derivations
import global_exclusions
import global_sweat_terms
import global_windows
import global_arguments
import global_quantifiers
import global_frames
import global_people
import global_solver_patient
import global_solver_comparison
import global_named
import global_solver_labels
import global_family_check
import global_clinical
import global_senses
import global_patient_methods
import global_sense_trials
import global_disputes
import global_registry
import global_referents
from global_books import sw_causes,ls_causes,sh_causes,jg_causes,wb_causes
from global_books import sw_limits,ls_limits,wb_limits,sh_limits,bc_limits
from global_books import sw_classes,ls_classes,wb_classes,sh_classes,nj_classes,jg_classes,wb_stages,bc_states
import global_routes
import global_open_models
import global_dependencies
import global_solver_trials
import global_objects
import global_readings
import global_witness
import global_solver_provenance as provenance
import global_solver_options as options
from global_evidence import sources,LITERATURE
from global_chains import connections
from global_conflicts import review as review_minima
from controls import reject
from global_review import verify_shared,verify_pending,verify_opposite,verify_counts,verify_options,validate_frontier


def equal(a,b):
    """忽略 Python 元组和 JSON 数组的表示差异，不把 0、1 当成布尔值。"""
    return json.dumps(a,ensure_ascii=False,separators=(",",":"),sort_keys=True,allow_nan=False)==json.dumps(
        b,ensure_ascii=False,separators=(",",":"),sort_keys=True,allow_nan=False)


def terms(expr,neg=False):
    if isinstance(expr,str):
        return [frozenset(((expr,not neg),))]
    op=expr[0]
    if op=="not":return terms(expr[1],not neg)
    require(op in ("and","or"),op)
    conjunct=(op=="and")!=neg
    groups=[frozenset()] if conjunct else []
    for x in expr[1:]:
        child=terms(x,neg)
        groups=[p|q for p in groups for q in child] if conjunct else groups+child
    return groups


def obligations(proof,k,x,role):
    """以原语气、分项类型、文字层与传本依据判定。这里不读求解器列出的生效值。"""
    n=proof
    if n==0 and role.get("original_text_only"):
        return "undecoded_original"
    if k=="WB03F.25@6":return "parameter"
    if k in BASE_VALUES or k in EXTRA and n>0:return "reading"
    if (k=="JG12B.8@7" and not n) or (k=="JG12B.8@5" and n) or (k=="JG24.121@1" and not n):
        return "variant"
    if k in ORIGINAL.values():
        return "variant" if n else "original_parameter"
    if k in ("SH01.36@4","SH01.36@5","SH01.38@1","SH06A.7@1","SH08B.18@5",
             "SH11B.70@1","SH12A.10@1","SH12A.10@3","SH12A.11@2"):
        return "necessary_forecast"
    if x["mode"] not in ASSERT:
        return {"设例":"example","语境":"context","异文":"variant","推测":"conjecture",
                "设问":"question","待考":"pending"}[x["mode"]]
    if k in WARRANTED:return "confirmed"
    if k in PAIRED and n==3:return "assumed"
    if role.get("attribution")=="quoted":return "quotation"
    if role.get("attribution")=="reported_observation":return "report"
    if role.get("attribution")=="cited_recipe":
        return "parameter" if role["role"]=="premise" else "cited_recipe"
    if x["layer"] in ("引文","校语") or (x["layer"]=="注文" and x["speaker"]!="吴瑭"):
        return "quotation"
    if x["layer"] in ("目录","序跋") or role["kind"]=="记载":return "record"
    if role["role"]=="premise":return "parameter"
    return "rule"


def needed(k,f,to_id):
    def signed(row,value):
        feature,polarity,*who=row
        atom=("observed",norm(feature))
        if who:atom=("observed_on",freeze(who[0]),norm(feature))
        return atom,value if polarity else not value
    scope=selector(k,f)
    signs=f["args"].get("signed_terms",{})
    if "signed_subject" in f["args"]:
        origin,yes=signed(f["args"]["signed_subject"],True)
        require(origin==scope,("签名主体取错",k))
        prefixes=[{to_id[origin] if yes else -to_id[origin]}]
    else:prefixes=[{to_id[scope]}]
    if k in global_people.CURRENT:
        prefixes[0].add(to_id["observed","病"])
    if k in ORIENTED or (f["predicate"]=="ordered_treatment" and f["time"] and "second" in f["time"]):
        t=f["time"]
        prefixes[0].add(to_id["before",norm(t["first"]),norm(t["second"])])
    elif f["time"] and f["time_role"]!="result":
        t=f["time"]
        if k=="SH07B.40@2":
            require(t==dict(op="phase",phase="表未解",scope="course",state="表解",positive=False) and
                    f["unless"]==["or","表解"],"第164条阶段被冲掉")
            prefixes[0].add(-to_id["observed","表解"])
        elif t["op"]=="before" and "first" in t and "second" in t:
            prefixes[0].add(to_id["before",norm(t["first"]),norm(t["second"])])
        else:
            prefixes[0].add(to_id["time",phase(t)])
    if k=="SH11B.29@2":prefixes[0].add(to_id["treatment_window","甘草汤",(2,3)])
    if "prior_day" in f["args"]:
        require(k in ("SW31.17@16","SH03.16@17") and f["args"]["prior_day"]==3,k)
        third=dict(op="course_day",day=3) if k.startswith("SW") else dict(op="day_number",value=3)
        prefixes[0].add(to_id["time",freeze(third)])
    if k=="JG12B.53@13":
        later=dict(op="after",event="上冲",scope="course")
        require(f["args"].get("required_times")==[later],"青龙汤后诸候未定位上冲以后的时序")
    for mark in f["args"].get("required_times",()):
        require(mark.get("op") and (mark.get("scope") or mark["op"]=="course_day"),
                ("额外时序无所属",k,mark))
        prefixes[0].add(to_id["time",phase(mark)])
    for name in f["args"].get("observations",[]):
        symbol,val=sign(name)
        if pulsatile:=pulse_atom(k,name):symbol,val=pulsatile,True
        if name in signs:symbol,val=signed(signs[name],True)
        prefixes[0].add(to_id[symbol] if val else -to_id[symbol])
    if k in ("WB01A.12@1","WB01A.12@2"):
        prefixes=[prefixes[0]|{to_id["class","WB",n]} for n in ("风温","温热","温疫","冬温")]
    if k=="SH06C.30@12":prefixes=[{to_id["scope","伤寒五六日"]},{to_id["class","SH","中风"]}]
    results=set()
    for alt,required,not_excluded in product(prefixes,terms(f["when"]),terms(f["unless"],True)):
        ids=set(alt)
        for condition,positive in required|not_excluded:
            targets=f["args"].get("observation_bearers",{})
            if condition in signs:t,positive=signed(signs[condition],positive)
            elif k in ("SH07B.6@12","JG12B.5@13") and condition in ("下后","不下","病不除"):
                t=("response","shizao","illness_persists" if condition=="病不除" else "purged")
                if condition=="不下":positive=not positive
            elif condition in global_windows.EXCEPTIONS and k in global_windows.EXCEPTIONS[condition] and k not in global_windows.SOURCES[condition]:
                t=global_windows.WINDOWS[k.split("@")[0]]
            elif condition in ("身汗出","身无汗") or k=="SH06A.41@1" and condition=="无汗":
                t=("observed","perspiration","身")
                if condition!="身汗出":positive=not positive
            elif condition in f["args"].get("prior_context",()):
                require(f["args"].get("same_course"),("缺少前情约束",k))
                t=("history","same_course",condition)
            elif k in ("SH12A.3@2","WB02H.52@1","WB02H.52@2","WB02B.24@1") and condition in ("脉不浮","不浮"):
                t=("pulse_feature","examined","floating")
                positive=not positive
            elif condition=="有汗" and k.split("@")[0]=="WB06B.3" and k.split("@")[1] in ("5","6","7"):
                t=("observed",norm("汗出"))
            elif condition in targets or "observation_bearer" in f["args"]:
                bearer=freeze(targets.get(condition,f["args"].get("observation_bearer")))
                denials=f["args"].get("observation_negatives",{})
                aliases=f["args"].get("observation_features",{})
                if condition in denials:
                    require(condition not in aliases,("同词两种极性",k,condition))
                    positive=not positive
                    word=denials[condition]
                else:word=aliases.get(condition,condition)
                if bearer[0]=="site" and bearer[1]+word in (
                         "头痛","身痛","心下痛","腹痛","咽痛","耳痛","身重","心下硬","腹满","腹胀"):
                    t=("observed",bearer[1]+word)
                elif bearer==("intervention","本次处置") and word=="下":
                    t=("observed","下之")
                elif bearer==("pulse","本次所诊") and word=="躁":
                    t=("observed","脉躁")
                else:t=("observed_on",bearer,norm(word))
            elif k.startswith(("JG03.45@","JG18.8@")) and condition in ("脓未成","脓已成"):
                t=("observed","脓已成","肠痈" if k.startswith("JG18.") else "目候所诊病灶")
                if condition=="脓未成":positive=not positive
            elif k in sw_episodes.HEAT and condition=="热争":
                require(f["subject"][1].endswith("热病"),k)
                t=("observed","热争",f["subject"][1][0])
            elif site:=clinical.observation(k,condition):t=site
            elif candidate:=pulse_atom(k,condition):
                t=candidate
            elif k.startswith("SH06C.24@") and condition in ("本当先汗","本当先下","先汗","反下","先下","反汗"):
                t=("order","prescribed_first" if condition.startswith("本当") else "performed_first","sweat_before_purge")
                positive=condition.endswith("汗")==positive
            elif k in ("SW65.13@2","SW65.13@3","LS42.3@53","LS42.3@54"):
                ids.add(to_id["route","successive"] * (-1 if condition.startswith("间") else 1))
                if not condition.startswith("间"):continue
                t=("route","skipped",condition)
            elif k in ("WB01A.12@1","WB01A.12@2") and condition in ("暑温","湿温","温疟","温毒"):
                t=("class","WB",condition)
            elif k in ("SH06C.17@2","JG13.14@2","NJ57.9@1","NJ57.9@3") and condition in ("发汗","已发汗"):
                t=("happened","induced_sweating")
            elif k.startswith("WB03C.") and condition=="温病少阴":
                t=scope
            elif k=="WB03C.32@3" and condition in ("不瘥","已与甘草汤"):
                t=("observed","服后不差" if condition=="不瘥" else "已服甘草汤")
            elif k=="WB00B.8@11" and condition=="藏精者":
                t=("observed","冬藏精")
            elif k in ("JG01A.2@3","JG01A.2@4") and condition=="四季":
                t=("season_applicable","spleen_exception",freeze(f["args"]["season_months"]))
            else:t,positive=sign(condition,positive,f["subject"][1])
            ids.add(to_id[t] if positive else -to_id[t])
        require(not any(-x in ids for x in ids),("前提正反误置",k))
        results.add(ordered_codes(ids))
    return results


def check_readings(g,research,items):
    active={r["id"]:r for r in research["readings"]}
    require(len(active)==927 and set(active)==set(g["readings"]),"读法标识")
    for cid,p in g["readings"].items():
        x=active[cid]
        expected=sorted({k for h in x["anchor_hits"] for k in h["items"]})
        require(x["keys"]==p["occurrences"] and p["intersections"]==expected and
                (p["choice"]=="variable")== (x["decision"]=="未决"),cid)
    require(set(g["open_readings"])==set(OPEN),"未决校读")
    for cid,op in g["open_readings"].items():
        require(op["proof"] in g["signatures"] and op["locations"]==active[cid]["keys"],cid)
        require(all(g["citations"][k]["variable"]==cid and items[k]["mode"]=="待考"
                    for k in op["items"]),cid)
    result=g["open_combinations"]
    require((result["total"],result["compatible"],result["excluded"])==(276480,120960,155520),
            "未决候选范围")
    for k,x in g["parameters"].items():
        if k in ORIGINAL:
            alt=x["original"]
            raw=items[ORIGINAL[k]]
            require(raw["mode"]=="异文" and raw["object"]==alt["object"][1] and
                    items[k]["mode"]==alt["mode"],("原读被覆盖",k))
        if "selected" in x:
            require(k in BASE_VALUES or k in EXTRA or k in PAIRED,k)
    require(set(ORIGINAL)<=set(g["parameters"]),"原读分支被遗漏")


def source_check(g,research,items):
    """原始短引和参数用源表逐项再绑定。不把已有结果的 limit 当作通过标志。"""
    additional=supplement(research)
    forms,scope=recipes(research)
    require(equal(forms,g["recipes"]),"方剂版本或方后失联")
    seen=set()
    for loc in research["locations"]:
        code=loc["batch"][:2]
        book=BOOKS[code]
        for j,x in enumerate(loc["items"],1):
            k=x["id"]
            require(k==loc["key"]+"@"+str(j) and loc["text"][x["start"]:x["end"]]==x["quote"],k)
            c=g["citations"][k]
            label=book.classify(loc,x)
            require(c["kind"]==label["kind"] and c["domain"]==label["domain"],k)
            if k in additional:b=additional[k]
            elif code=="WB":b=resolve(loc,x,warm(loc,x))
            elif code=="BC":b=preface(loc,x)
            else:b=book.math_binding(loc,x)
            if code in ("WB","BC"):
                b=overlay(b,book.math_binding(loc,x),True)
            b=qualify(loc,x,b)
            if code=="SW":b=sw_condition_scope.bind(loc,x,b)
            elif code in ("LS","NJ"):b=lsnj_condition_scope.bind(loc,x,b)
            elif code in ("SH","JG"):b=shjg_condition_scope.bind(loc,x,b)
            elif code=="WB":b=wb_condition_scope.bind(loc,x,b)
            b=global_subjects.bind(loc,x,b)
            if code=="WB":
                b=wb_gains_extra.bind(loc,x,b)
                b=wb_forecast.bind(loc,x,b)
            elif code in ("SW","LS"):b=neijing_outcomes.bind(loc,x,b)
            elif code in ("SH","JG"):b=shjg_forecast.bind(loc,x,b)
            b=global_polarity.bind(loc,x,b)
            expected=proposition(loc,x,label,b)
            alternate=original(loc,x,label,b)
            if alternate:
                if k in scope:alternate["form"]["recipe"]=scope[k]
                require(equal(g["parameters"][k]["original"],alternate["form"]) and
                        c["original_basis"]==alternate["basis"],("非采用分支残留",k))
            require(bool(c.get("original_text_only"))==
                    (g["parameters"].get(k,{}).get("original",{}).get("predicate")=="textual_reading"),k)
            if k in scope:expected["recipe"]=scope[k]
            n=c["formula"]
            y=g["formulae"][n]
            require(equal(expected,y) and y["mode"]==x["mode"] and y["relation"]==b.get("relation",x["relation"]),k)
            require(c.get("joint",[])==b.get("joint",[]) and (not b.get("role") or b["role"]==c["role"]),k)
            require(c.get("basis")==b.get("basis") and c.get("limit","")==label["limit"],k)
            require(all(c.get(q)==b.get(q) for q in ("attribution","attributed_to")),("署名",k))
            if x["time"]:require(y["time"],("缺时点",k))
            syntactic(y)
            seen.add(n)
    require(len(seen)==len(g["formulae"]) and len(g["citations"])==len(items)==58051 and
            set(g["citations"])==set(items),"数学表达丢失或额外插入")
    require(len({freeze(f) for f in g["formulae"]})==len(seen),"同一表达重复分配标识")
    check_readings(g,research,items)


def check_anchors(g):
    """从不同的原文证据检验容易复发的语义错误。"""
    at=lambda k:g["formulae"][g["citations"][k]["formula"]]
    for k,v in (("JG17B.17@18",["一服汗出","病瘥"]),("JG17A.60@11",["呕止"])):
        f=at(k)
        require(f["when"]==["and",*v] and f["unless"]==["or"] and f["args"]["requires"]==v and
                f["subject"][1]==STOPS[k] and f["mode"]=="禁",("停后服",k))
    for i in range(7,13):
        require(at("SW03.19@"+str(i))["subject"][1]==("西风" if i<10 else "北风"),"西北风错接")
    for n,name in ((16,"太阴"),(18,"少阴"),(22,"太阳"),(24,"阳明")):
        require(at("SW68.5@"+str(n))["object"][1]==name,"六气中见错配")
    for n in (8,9):
        old=g["parameters"][f"NJ57.7@{n}"]["original"]
        require(old["subject"][1]==old["args"]["disease"]=="温病" and old["args"]["selected"]==0,
                "难经温病脉候原读错接")
    for j in (5,6):
        f=at(f"SW73.19@{j}")
        require(f["unless"]==["or"] and "惊而夺精" in f["when"] and "汗出于心" in f["when"],"又遇")
    require(at("NJ36.17@4")["args"]["excluded_members"]==["三焦"] and
            at("NJ36.17@4")["unless"]==["or"],"集合差读作病例否定")
    require(at("JG01A.2@3")["unless"]==at("JG01A.2@4")["when"]==["and","四季","脾旺","不受邪"]
            and at("JG01A.2@4")["unless"]==["or"],"实脾与勿补")
    require(at("BC046.16@13")["args"]["part"]=="根" and
            at("BC046.16@13")["args"]["target"]=="小便","旋花根")
    require(at("WB00B.21@12")["when"]==["and","汗不出","呕","下血"] and
            g["parameters"]["WB00B.21@12"]["original"]["when"]==["and","汗大出","呕","下血"],
            "第五禁刺")
    require(at("SH11B.29@2")["args"]["first_days"]==[2,3] and
            at("SH11B.29@2")["time"]["op"]=="after","后项期限擅加")
    for n in (1,2):
        key=f"JG13.6@{n}"
        require(g["citations"][key]["role"]=="premise" and g["citations"][key]["use"]=="parameter",
                "脉浮被误作小便不利或微热消渴的充分条件")
    for n in (3,4,5):
        z=at(f"JG13.6@{n}")
        require(z["subject"][1]=="脉浮" and z["when"]==["and","小便不利","微热","消渴"] and
                z["args"]["signed_terms"]["小便不利"]==["小便利",False],"五苓散四候不齐")
    require(at("JG13.30@1")["subject"][1]=="脉浮" and
            at("JG13.30@1")["when"]==["and","发热","渴欲饮水","小便不利"],"猪苓汤误用五苓散条件")
    for key,word,opposite in (("SH08C.1@10","热不潮","潮热"),("SH08C.8@2","便不硬","便硬"),
                               ("JG16.11@11","腹不满","腹满")):
        for z in [at(key),*g["parameters"].get(key,{}).values()]:
            require(z["args"].get("signed_terms",{}).get(word)==[opposite,False],("肯否错接",key))


def check_receipts(g,items):
    profile_masks={name:1<<j for j,name in enumerate(CONFIGS)}
    formulas=g["formulae"]
    program=g["program"]
    ids={freeze(x):n for n,x in enumerate(program["atoms"]) if n}
    laws=program["laws"]
    require(len(ids)==len(program["atoms"])-1 and program["atoms"][0] is None,"原子标识重复")
    by_source=defaultdict(set)
    scopes=[set()for _ in CONFIGS]
    for number,(args,head,kind,refs) in enumerate(laws):
        require(refs and args and len(set(args))==len(args) and 0 not in args and
                (kind=="integrity")== (head==0) and all(abs(a)<len(program["atoms"]) for a in [*args,head]),
                ("空约束或索引",number))
        for key,mask in refs.items():
            require(type(mask)is int and 0<mask<=15 and
                    (key in items or key.startswith(("link/","chain/","shared/","options/")) or key in ("strict_order","norms")),key)
            by_source[key].add(number)
            for j in range(4):
                if mask&(1<<j):scopes[j].add(number)
    for n,config in enumerate(CONFIGS):
        actual=g["profiles"][config]["active"]
        require(sorted(scopes[n])==actual and len(actual)==g["profiles"][config]["checked"],
                ("应验和实验集合不等",config))
    counts=Counter()
    for k,x in items.items():
        c=g["citations"][k]
        require(set(c.get("laws",[]))==by_source[k],("分项回指不符",k))
        granted=[obligations(n,k,x,c) for n in range(4)]
        require(granted==([c["use"]]*4 if type(c["use"]) is str else c["use"]),("采纳依据",k))
        full=formulas[c["formula"]]
        modified=g["parameters"].get(k,{})
        for n,config in enumerate(CONFIGS):
            policy=granted[n]
            mask=profile_masks[config]
            sent=[j for j in by_source[k] if laws[j][3][k]&mask]
            if policy not in ("reading","confirmed","record","assumed","rule","parameter","necessary_forecast",
                              "report","cited_recipe"):
                require(not sent,("未采纳的分项误入事实",k))
                continue
            require(sent,("缺少所需约束",k,config))
            counts[config]+=1
            if policy=="parameter":
                expected={j for key in c["joint"] if g["citations"][key]["role"]!="premise"
                          for j in by_source[key] if laws[j][3][key]&mask and
                          laws[j][2] in ("direct","record","existence")}
                if k in {f"WB03A.3@{i}" for i in range(1,6)}:
                    expected={j for j in expected if ids["class","WB",x["object"]] in laws[j][0]}
                require(set(sent)==expected,("前件未随同一读法的结论送验",k,config))
                continue
            if n>0 and not modified and granted[n]==granted[0]:
                require(all(laws[j][3][k]==15 for j in sent),k)
                continue
            f=modified.get("original" if n==0 else "selected",full)
            actual={(tuple(laws[j][0]),laws[j][1]) for j in sent if laws[j][2] not in ("detail","embedded","subclaim")}
            target=content(k,f)
            if policy=="report":target=("reports",target)
            h=ids[freeze(target)]*(-1 if f["mode"]=="否定" else 1)
            require(actual=={(body,h) for body in needed(k,f,ids)},("投影差异",k,config))
    check_links(g,by_source)
    pairs=list(connections(items))
    require([(e["first"],e["second"]) for e in program["sequences"]]==pairs,"承接次序")
    for e in program["sequences"]:
        a,b=e["first"],e["second"]
        key="chain/"+a+"~"+b
        require(set(e["laws"])==by_source.get(key,set()),key)
        if e["mode"]=="attributed":
            require(not by_source[a] or not by_source[b],key)
            continue
        require(e["laws"] and by_source[a] and by_source[b],key)
        for j in e["laws"]:
            need,result,role,src=laws[j]
            require(role=="bridge" and any(laws[i][1] in need for i in by_source[a])
                    and any(laws[i][1]==result and set(laws[i][0])-{ids[selector(b,formulas[g["citations"][b]["formula"]])]}<=set(need)
                            for i in by_source[b]),key)
    return counts


def check_links(g,by_source):
    """跨书开关由人工审定的关系表再核。漏掉映射后即使相容也须失败。"""
    fixed={"forecast.jin","forecast.nan","eye.pus","yin.blood","yin.stasis","pulse.named",
           "intestinal.formed","intestinal.unformed","tongue.pericardium","retained.3","retained.4",
           "severity.history","yangming.208","yangming.hardness","profuse.implies.sweat","shizao.SH","shizao.JG",
           *(f"yangming.sign.{n}" for n in range(1,5))}
    adopted={"liver.见肝病","liver.见肝之病","order.fullness","winter.cold","spasm.scope",
             "act.疮家","act.衄家","act.淋家"}
    stress={"winter.link","spasm.cause","class.heat","class.damp","class.level","class.exclude"}
    common={"prohibition."+s for s in ("疮家","淋家","衄家")}
    herb={"material."+x["source"]:x for x in g["materials"]["links"]}
    adopted.update(herb)
    fixed.update("state."+k for k in clinical.PROJECTIONS)
    fixed.update(global_observations.LABELS)
    fixed.update(global_windows.LABELS)
    fixed.update(global_people.LABELS)
    global_people.verify(g)
    global_observations.review(g)
    fixed.update(["state.exterior","state.coexisting.上焦","state.coexisting.中焦"])
    fixed.update("state.pulse."+suffix+label for suffix in ("","excluded.")
                 for _,label,_,_ in clinical.ORGAN_CASES)
    adopted.add("state.face")
    stress.update("state.align."+s[1]+"."+s[2] for left,right,_ in clinical.SAME_NAME for s in (left,right))
    refs={x["id"]:x for x in g["correspondences"]}
    require(set(refs)==fixed|adopted|stress|common and len(refs)==len(g["correspondences"]),"跨篇对应缺失或重号")
    law=g["program"]["laws"]
    atoms=g["program"]["atoms"]
    ids={freeze(v):j for j,v in enumerate(atoms) if j}
    form=schema(g["formulae"],g["citations"])
    expected=defaultdict(list)
    for key,row in refs.items():
        require(row["sources"] and all(k in g["citations"] for k in row["sources"]),key)
        for k in row["sources"]:expected[k].append(key)
        j=row["law"]
        if key in herb:
            link=herb[key]
            f=form(link["source"])
            body={ids["formulation",f["recipe"]]}
            for u in link["requires"]:
                body.add(ids[freeze(content(u,form(u)))])
            args=f["args"]
            expected_head=["material_reference",f["recipe"],args["position"],link["member"],
                           link["material"],link["selection"],link["attributes"]]
            require(row["sources"]==link["sources"] and set(law[j][0])==body and law[j][1]>0
                    and atoms[law[j][1]]==expected_head,("方中材料对应",key))
        if key.startswith("state.pulse.excluded."):
            word=key.split(".")[-1]
            require(len(row["sources"])==1 and j in by_source[row["sources"][0]] and
                row["configs"]==15 and law[j][1]==-ids["class","NJ16",word] and
                ids[clinical.NJ_CONTEXT] in law[j][0],key)
        elif key=="yangming.208":
            a,b=row["sources"]
            require(row["configs"]==15 and j in by_source[b] and
                    all(ids["class","SH","阳明"] in law[z][0] for k in (a,b) for z in by_source[k]),key)
        elif key=="yangming.hardness":
            require(row["sources"]==["SH08C.8@1","SH08C.8@2"] and row["configs"]==15 and
                    law[j]==[[ids["observed","便微硬"]],ids["observed","便硬"],"bridge",{"link/"+key:15}],
                    "大便微硬的投射反向或越界")
        elif key in common:
            require(all(j in by_source[x] for x in row["sources"]) and row["configs"]==12,key)
        else:
            mask=15 if key in fixed else 12 if key in adopted else 8
            require(mask==row["configs"] and law[j][3].get("link/"+key)==mask,
                    ("跨书关系启用范围",key))
    require(expected==g["correspondence_index"],"跨书关系反向断链")
    technical={"strict_order","norms"}|{"link/"+x for x in fixed|adopted|stress
        if x!="yangming.208" and not x.startswith("state.pulse.excluded.")}
    technical.update("chain/"+e["first"]+"~"+e["second"] for e in g["program"]["sequences"])
    technical.update("shared/"+x for x in g["program"]["shared"])
    technical.update("options/"+x["source"] for x in g["program"]["options"])
    require(set(by_source)<=technical|set(g["citations"]),"伪造出处")
    # 从表的真实五项、九项产生边，不从“7组相容”反推三条假设。
    statements=g["experiments"]["taxonomy"]["groups"]
    children=[g["formulae"][g["citations"][f"{key}@{j}"]["formula"]]["object"][1]
              for key,ran in (("NJ57.6",range(2,7)),("WB01A.3",range(1,10))) for j in ran]
    require(children==["中风","伤寒分称","湿温","热病","温病","风温","温热","温疫","温毒",
                     "暑温","湿温","秋燥","冬温","温疟"],"X04 名录缺类")
    optional={x["id"]:x["clauses"] for x in statements if x["optional"]}
    require(set(optional)=={"class.damp","class.level","class.exclusion"} and
            optional["class.damp"]==[[f"-class/{j}/NJ/湿温",f"class/{j}/WB/湿温"] for j in range(14)] and
            optional["class.level"]==[[f"-class/{j}/WB/{s}",f"class/{j}/NJ/温病"] for j in range(14) for s in children[5:]]
            and optional["class.exclusion"]==[[f"-class/{j}/NJ/湿温",f"-class/{j}/NJ/温病"] for j in range(14)],
            "X04 对应或互斥子句断裂")
    for key,plan in g["profiles"].items():
        index=CONFIGS.index(key)
        for name in ("class.damp","class.level","class.exclude"):
            require((refs[name]["law"] in plan["active"])==(index==3),name+" 未实际送入目标配置")


def verify_model(g,cfg):
    """按证据集逐病例演算，与生成端的列交集算法分开。"""
    p=g["program"]
    f=g["profiles"][cfg]
    rules=p["laws"]
    known_by_first=defaultdict(list)
    for n in f["active"]:
        for h in rules[n][0]:known_by_first[h].append(n)
    bad={x["input"]:x for x in f["bad"]}
    require(len(bad)==len(f["bad"]) and len(f["model"])==len(p["inputs"]),"证书数量")
    for row,(original,assignment) in enumerate(zip(p["inputs"],f["model"])):
        present=set(original)
        agenda=list(present)
        conflict=any(-x in present for x in present)
        while agenda:
            a=agenda.pop()
            for j in known_by_first[a]:
                need,gives,_,_=rules[j]
                if gives in present or not present.issuperset(need):continue
                if not gives:
                    conflict=True
                else:
                    if -gives in present:conflict=True
                    present.add(gives)
                    agenda.append(gives)
        require((row in bad)==conflict and (not assignment if conflict else
            len(present)==len(assignment) and set(assignment)==present),("闭包与模型不同",cfg,row))
    indices={tuple(row):n for n,row in enumerate(p["inputs"])}
    paths=[j for j in f["active"] if rules[j][2] in ("direct","record","existence","embedded","subclaim")]
    require(f["unreachable"]==[j for j in paths if indices[tuple(rules[j][0])] in bad] and
            len(paths)==f["branches"]==len(f["unreachable"])+f["reachable"],cfg+" 可达分母")
    require({k for k,n in f["mandatory"].items() if n in bad}==set(f["impossible"]) and
            all(p["named"].get(k)==n for k,n in f["mandatory"].items() if not k.startswith(("instance/","domain/"))),cfg+" 非空")
    require(all(f["mandatory"].get("instance/"+str(n))==indices[tuple(rules[n][0])]
                for n in paths if rules[n][2]=="existence"),"必需实例遗漏")
    require({int(k[7:]) for k in f["mandatory"] if k.startswith("domain/")}==
            {indices[tuple(rules[n][0])] for n in paths if rules[n][2]!="existence" and len(rules[n][0])==1
             and (p["atoms"][abs(rules[n][0][0])][0] in ("formulation","material","class","scope","channel","selected_formula","patient_class")
                  or any((k in clinical.OBSERVED_SUBJECT or k in global_senses.BIND) and mask&(1<<CONFIGS.index(cfg))
                         for k,mask in rules[n][3].items()))},
            "非空域或必需方例不齐")
    return len(paths)


def check_stop(g,profiles=CONFIGS):
    rows=g["books"]["JG"]["post"]["trials"]
    prescribed=g["experiments"]["stop"]
    independent=verify_stop(prescribed["groups"],prescribed["trials"])
    require(len(rows)==len(independent)==16,"两方停后服表")
    p=g["program"]
    index={freeze(x):n for n,x in enumerate(p["atoms"])}
    for k,rx in STOPS.items():
        for mask in range(8):
            inputs={name for i,name in enumerate(("呕止","一服汗出","病瘥")) if mask & (1<<i)}
            reference=not {"一服汗出","病瘥"}-inputs if rx=="桂枝汤" else "呕止" in inputs
            early,=[x for x in rows if x["item"]==k and set(x["evidence"])==inputs]
            late,=[x for x in independent if x["item"]==k and set(x["input"])==inputs]
            expect=[True] if reference else [False,True]
            require(early["ban_models"]==late["admissible"]==expect and
                    early["supported"]==reference==late["necessary"],("分书复验",rx,inputs))
            trial=p["named"][f"{k}/{mask}"]
            expected_id=index["forbidden","repeat",norm(rx),"after_first" if rx=="桂枝汤" else "after_dose"]
            require(expected_id not in p["inputs"][trial],"把禁止当输入")
            for profile in profiles:
                valid=g["profiles"][profile]
                state=valid["model"][trial]
                require(state and (expected_id in state)==reference and -expected_id not in state,
                        ("联合停服",rx,profile,mask))
                if not reference:
                    # 固定所有观察及其他赋值，翻转停服禁令。只重查可能因此改变的子句。
                    alt=set(state)|{expected_id}
                    for j in valid["active"]:
                        body,head,*_=p["laws"][j]
                        if expected_id in body:
                            require(not alt.issuperset(body) or head in alt,"缺证时反模型失效")
    return len(independent)


def check_special(g):
    tests={**g["experiments"],**{k:v for k,v in g["comparisons"].items() if "coverage" in v}}
    expected={"taxonomy":(8,7),"unrestricted":(128,127),"withColdException":(256,255),
              "amounts":(64,16),"variant":(64,8),"combined":(2**33,16*31**3*7**4)}
    for key,(count,passed) in expected.items():
        batch=tests[key]
        result=batch["coverage"]
        require(verify_cover(batch["groups"],result) and result["total"]==count and result["sat"]==passed,key)
        require(all(k in g["citations"] for x in batch["groups"] for k in x["sources"]),key+" 试验未接入分项")
    for key in ("withColdException","unrestricted"):
        reported,=[r for r in tests[key]["groups"] if r["id"]=="wet.attribution"]
        require(reported["sources"]==list(PAIRED),"湿家禁汗缺一处转述")
    require(sum(t["profiles"] for t in g["comparisons"]["historical"])==128 and
            sum(t["compatible"] for t in g["comparisons"]["historical"])==121,"旧专题分母")
    paths=g["comparisons"]["features"]["routes"]
    require(len(paths)==7 and paths["胃"]["sums"]==[19,15] and
            paths["肾"]["sums"]==[12,12] and paths["肾"]["summer"]==["晏晡","早晡","晏晡"],"病传时日")
    return tests


def countertests(g,items):
    """在实际可通过的约束上做单一变动。删除对应后的较弱理论仍有模型。"""
    def changed(base,fields):
        return {**base,**fields}
    def substitute(k,**kwargs):
        row=g["citations"][k]["formula"]
        fs=g["formulae"].copy()
        fs[row]=changed(fs[row],kwargs)
        return changed(g,dict(formulae=fs))
    reject(lambda:check_anchors(substitute("JG17B.17@18",when=["and","呕止"])),"复用另一方的停服条件")
    reject(lambda:check_anchors(substitute("JG17A.60@11",when=["and","一服汗出","病瘥"])),"反向错接")
    reject(lambda:check_anchors(substitute("JG01A.2@4",unless=["and","四季","脾旺","不受邪"])),"例外既要求又排除")
    reject(lambda:check_anchors(substitute("SW73.19@5",unless=["or","惊夺精汗出心"])),"兼需误作例外")
    reject(lambda:check_anchors(substitute("WB00B.21@12",when=["and","汗大出","呕","下血"])),"第五禁刺混用原引")
    reject(lambda:check_anchors(substitute("BC046.16@13",args=dict(part="全株",target="小便"))),"把根的作用给全株")
    reject(lambda:check_anchors(substitute("JG13.6@4",when=["and","小便不利","消渴"])),"省去微热")
    reject(lambda:check_anchors(substitute("JG13.30@1",subject=["condition","脉浮发热者"])),"脉浮按者字另立主体")
    key="SH08C.1@10"
    before=g["formulae"][g["citations"][key]["formula"]]["args"]
    reversed_term=dict(before,signed_terms={**before["signed_terms"],"热不潮":["潮热",True]})
    reject(lambda:check_anchors(substitute(key,args=reversed_term)),"把不潮当成潮热")
    altered=dict(g["citations"])
    altered["JG13.6@1"]=dict(altered["JG13.6@1"],use="rule",role="assertion")
    reject(lambda:check_anchors(dict(g,citations=altered)),"把病例前件改作结论")
    signed=deepcopy(g["naming"]["polarities"])
    probe=dict(polarities=signed,program=g["program"])
    adopted=signed["items"]["LS01.8@38"]["values"]["不中"]["positions"]
    adopted[0][2]=15
    reject(lambda:global_polarity.check_positions(probe),"将采用读法的不中回填底本")
    adopted[0][2]=14
    signed["items"]["WB02A.4@7"]["values"]["来不粗"]["positions"].pop()
    reject(lambda:global_polarity.check_positions(probe),"只列来不粗的一个分支")
    tg=g["experiments"]["taxonomy"]["groups"]
    smaller=[x for x in tg if x["id"]!="class.damp"]
    require(solve(smaller)["status"]=="sat","漏边后的 X04 应呈假相容")
    broken=deepcopy(g["experiments"])
    broken["taxonomy"]["groups"]=smaller
    reject(lambda:check_special(changed(g,dict(experiments=broken))),"去掉已启用的湿温对应")
    p=g["program"]
    links=defaultdict(set)
    for j,row in enumerate(p["laws"]):
        for key in row[3]:links[key].add(j)
    number=next(x["law"] for x in g["correspondences"] if x["id"]=="class.damp")
    plan=g["profiles"]["strict"]
    corrupted=changed(plan,dict(active=[x for x in plan["active"] if x!=number]))
    reject(lambda:check_links(changed(g,dict(profiles=changed(g["profiles"],dict(strict=corrupted)))),links),
           "严格配置实际提交时漏掉一条对应")
    model=g["profiles"]["joint"]["model"].copy()
    model[p["named"]["JG17B.17@18/6"]]=[]
    forged=changed(g["profiles"]["joint"],dict(model=model))
    reject(lambda:verify_model(changed(g,dict(profiles=changed(g["profiles"],dict(joint=forged)))),"joint"),
           "伪造模型")
    return 15


def validate(doc,checked,*,kernel=True):
    from global_solver_storage import unpack_all,pack_all
    import global_solver_archive as archive
    archive.controls()
    opened=archive.open_global(doc["global"],validation=True)
    stored=opened["conflicts"]
    g=dict(opened,conflicts=unpack_all(stored,lazy=True))
    require(pack_all(g["conflicts"])==stored,"逐删模型表非无损或分量编号不一致")
    r=doc["research"]
    items={i["id"]:i for p in r["locations"]for i in p["items"]}
    require(g["version"]==1 and set(g["profiles"])==set(CONFIGS),"配置错误")
    require(g["signatures"]==source_index() and set(g["signatures"])==set(checked),"定理定位或公理审计缺失")
    edges=global_dependencies.review(g["signatures"],g["dependencies"],checked)
    print(f"Lean 可见定理引用 {edges} 条，已核对每条声明的公理集。",flush=True)
    require(g["questions"]==question_ledger(r,g["signatures"]) and
            g["source_overlap"]==incidence(r),"回归题、证明或引文错位")
    for k,book in BOOKS.items():
        require(equal(book.check(r),g["books"][k]),"分书回执错误 "+k)
    source_check(g,r,items)
    global_arguments.review(g,r)
    global_frames.verify(r,schema(g["formulae"],g["citations"]),g["parameters"],g["frame_review"])
    global_readings.verify(g,r)
    check_anchors(g)
    counts=check_receipts(g,items)
    require(g["premises"]==global_routes.components(g),"条件参数未能逐支回指")
    global_routes.check_derived(g)
    global_routes.anchor_checks(g)
    verify_shared(g,items)
    verify_pending(g,items,g["readings"])
    global_open_models.verify(g,r)
    require(set(g["ledger"]["unresolved"])==set(g["open_models"]["items"])==
            {k for k,c in g["citations"].items() if c["math"]=="variable"},"未定量与原分项脱离")
    for k,x in g["open_models"]["items"].items():
        c=g["citations"][k]
        require(c["open_proof"]==x["proof"] and c["unresolved"] and c["variable"]==x["case"]
                and c["use"]=="pending",("未决参数被采纳或丢失",k))
    verify_opposite(g,r)
    verify_counts(g,r)
    verify_options(g)
    verify_materials(r,g["materials"])
    sw_calendar.verify(r,schema(g["formulae"],g["citations"]),g["parameters"],g["calendar"])
    volumes.verify(r,schema(g["formulae"],g["citations"]),g["parameters"],g["volumes"])
    courses.verify(r,schema(g["formulae"],g["citations"]),g["parameters"],g["courses"])
    wb_sweat.verify(r,schema(g["formulae"],g["citations"]),g["parameters"],g["wind"])
    for name,modules in (("scopes",(sw_scope,ls_scope,sh_scope,wb_scope,bc_scope)),
                         ("roles",clinical.ROLE_MODULES),
                         ("applications",global_arguments.MODULES),
                         ("patient_sources",global_people.BOOKS),
                         ("senses",global_senses.MODULES),
                         ("observations",global_observations.MODULES),
                         ("episodes",(sw_episodes,nj_episodes,sh_stages,jg_focus,wb_episodes,bc_episodes)),
                         ("causes",(sw_causes,ls_causes,sh_causes,jg_causes,wb_causes)),
                         ("limits",(sw_limits,ls_limits,sh_limits,wb_limits,bc_limits)),
                         ("region_sources",(sw_pulse,ls_pulse,sh_pulse,wb_pulse,bc_regions))):
        require(set(g[name])=={mod.__name__.split(".")[-1] for mod in modules},name)
        for mod in modules:
            mod.verify(r,schema(g["formulae"],g["citations"]),g["parameters"],g[name][mod.__name__.split(".")[-1]])
    groups={"sw":sw_classes,"ls":ls_classes,"wb":wb_classes,"sh":sh_classes,"nj":nj_classes,"jg":jg_classes,
            "wb_stages":wb_stages,"bc":bc_states}
    require(set(groups)==set(g["classifications"]),"分书分类关系缺失")
    for key,mod in groups.items():
        mod.verify(r,schema(g["formulae"],g["citations"]),g["parameters"],g["classifications"][key])
    verify_instantiation(g,r)
    global_quantifiers.verify(g,r)
    global_registry.verify(g,r)
    global_referents.verify(g)
    global_objects.verify(g,r)
    global_temporal_domains.verify(g)
    global_clinical.verify(g,r)
    global_senses.verify(g)
    global_disputes.verify(g)
    global_sense_trials.verify(g)
    global_patient_methods.verify(g)
    global_witness.verify(g)
    jg_reports.verify(g,r)
    for mod in (bc_food,ls_food,sw_food,ls_observed_on,jg_anaphora,wb_anaphora,ls_context,sw_anaphora,sh_named,ls_binding):mod.verify(g)
    sw_condition_scope.verify(g)
    lsnj_condition_scope.verify(g,r)
    shjg_condition_scope.verify(g)
    wb_condition_scope.verify(g)
    material_components.verify(g,r)
    wb_components.verify(g)
    global_subjects.verify(global_named.joined(g),r)
    wb_gains_extra.verify(g,r)
    wb_forecast.verify(g,r)
    neijing_outcomes.verify(g)
    shjg_forecast.verify(g,r)
    global_solver_modalities.verify(g)
    global_regions.verify(g)
    global_region_relations.verify(g)
    global_robustness.verify(g)
    global_classification_laws.verify(g,r)
    global_solver_cases.verify(g)
    global_solver_cases.controls(g)
    global_solver_projection.verify(g)
    global_solver_patient.verify(g)
    global_solver_comparison.verify(g)
    global_action_domains.verify(g,r)
    global_sweat_terms.verify(r,schema(g["formulae"],g["citations"]),g["parameters"],g["sweat_terms"])
    global_windows.verify(g)
    global_state_space.verify(g)
    global_stage_trials.verify(g)
    global_solver_derivations.verify(g)
    global_exclusions.verify(g,r)
    global_named.verify(g,r)
    full=global_named.program(g)
    global_solver_labels.verify(g,full,g["label_boundaries"])
    global_family_check.verify(g,full)
    global_solver_trials.verify(g,r)
    global_solver_trials.controls(g,r)
    validate_frontier(g)
    require(g["additional_sources"]==sources() and g["abstracts"]==LITERATURE,"文献范围")
    p=g["program"]
    require(corpus_inputs(p)==(p["inputs"],p["named"]),"输入域偏移")
    for name,assignment in g["profiles"].items():
        verify_model(g,name)
        require(counts[name]==g["ledger"]["total"]["profiles"][name]["submitted"],name+" 送验范围")
        nums=review_minima(p,assignment["active"],g["conflicts"][name])
        groups,deleted=provenance.review(p,name,g["citations"],g["conflicts"][name],g["provenance"][name])
        options.review(p,name,assignment,g["option_models"][name])
        print(f"{name} 核验 {len(assignment['active'])} 条约束，逐支极小集 {nums[0]} 组，按整组计 {groups} 组，逐删模型 {deleted} 个，固定规则极小输入 {nums[1]} 组。",flush=True)
    experiments=check_special(g)
    check_stop(g)
    controls=countertests(g,items)
    logic_checks()
    provenance.controls()
    options.controls()
    if kernel:
        replay(g)
        provenance.replay(g,reviewed=True)
        options.replay(g)
        global_solver_trials.replay(g)
        global_witness.replay(g)
        global_clinical.replay(g)
        global_patient_methods.replay(g)
        global_referents.replay(g)
        global_sense_trials.replay(g)
        global_solver_modalities.replay(g)
        global_regions.replay(g)
        global_region_relations.replay(g)
        global_solver_cases.replay(g)
        global_solver_projection.replay(g,reviewed=True)
        global_solver_patient.replay(g)
        global_action_domains.replay(g)
        global_state_space.replay(g)
        global_stage_trials.replay(g)
        global_solver_derivations.replay(g)
        global_exclusions.replay(g)
        global_named.replay(g)
        global_solver_labels.replay(g,full,g["label_boundaries"])
        global_family_check.replay(g,full)
        code="import MedicalHarness.Global.Solver\nnamespace MedicalHarness.Global.Checked\nopen MedicalHarness.Global.Solver\n"
        code+="set_option maxHeartbeats 8000000\nset_option maxRecDepth 8192\n"
        code+="\n".join(certificates(experiments))+"\nend MedicalHarness.Global.Checked\n"
        invoke(["--stdin"],code,0)
    for cfg in CONFIGS:
        x=g["label_boundaries"]["profiles"][cfg]["summary"]
        require(x["active"]==g["naming"]["profiles"][cfg]["checked"],"完整理论实送清单错位")
        print(f"{cfg} 全部 {x['active']} 律，极小输入 {x['minimal']}，撤项 {x['deletions']} 次，固定受诊者 {x['patient']} 组。",flush=True)
    print(f"全局读回覆盖 {len(items)} 个分项。两方停服 16 组、基础错误对照 {controls} 项、命名错误对照 2 项及覆盖证书通过。",flush=True)
