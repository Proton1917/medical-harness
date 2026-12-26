"""从模型回推采用表的共同参数和题内边界；再按实际来源核对全表覆盖。"""
from collections import Counter,defaultdict
from itertools import product
from global_ledger import require,TRANSFERS
from global_math import CONFIGS,BOOKS,freeze
from global_program import norm
from global_modal import registry
from global_choices import OPEN
from global_evidence import sources
from global_conflicts import legal


def verify_counts(g,research):
    inputs=g["program"]["inputs"]
    names=g["program"]["named"]
    by_batch=defaultdict(list)
    for row in research["locations"]:
        by_batch[row["batch"]].extend(x["id"] for x in row["items"])
    require(set(by_batch)==set(g["ledger"]["batches"])==set(g["progress"]),"批次覆盖")
    raw=g["citations"]
    all_keys=set(raw)
    for section,selection in [("books",{b:[k for k in raw if k.startswith(b)] for b in BOOKS}),
                              ("batches",by_batch),("total",{"all":list(raw)})]:
        reports={"all":g["ledger"]["total"]} if section=="total" else g["ledger"][section]
        for code,ks in selection.items():
            result=reports[code]
            records=[raw[k] for k in ks]
            counts=Counter(r["math"] for r in records)
            require(result["source"]==len(ks)==result["reference"]+result["substantive"] and
                result["substantive"]==result["mathematical"]+result["partial"] and
                result["mathematical"]==counts["bound"]+counts["variable"] and
                result["reference"]==counts["reference"] and result["partial"]==counts["partial"] and
                result["formulae"]==len({r["formula"] for r in records}),("计数",code))
            for j,profile in enumerate(CONFIGS):
                cells=result["profiles"][profile]
                bits=1<<j
                sent={k for k in ks if any(g["program"]["laws"][i][3].get(k,0)&bits for i in raw[k].get("laws",()))}
                laws={i for k in sent for i in raw[k]["laws"] if g["program"]["laws"][i][3][k]&bits}
                dead=set(g["profiles"][profile]["unreachable"])
                require(cells["required"]==cells["submitted"]==len(sent)==len(ks)-sum(cells["inactive"].values())
                        and len(laws)==cells["laws"] and len(dead&laws)==cells["unreachable"],("送验计数",code,profile))
    require(set(g["ledger"]["missing"])=={k for k in raw if raw[k]["math"]=="partial"},"未完成清单")
    require(len(inputs)==len({tuple(x) for x in inputs}) and names,"输入实例重复")
    require(list(g["progress"].values())[-1]["total"]==len(g["profiles"]["joint"]["active"]) and
            sum(b["new_inconsistent_inputs"] for b in g["progress"].values())==len(g["profiles"]["joint"]["bad"]),
            "分批增量回代")
    for k,v in g["cross_topics"].items():
        fs={x for x in g["questions"] if x.startswith(k+".")}
        require(set(v["questions"])==fs and v["source_items"] and set(v["source_items"])<=all_keys and
            set(v["proofs"])=={p for name in fs for p in g["questions"][name]["theorem_signatures"]},k)
    require(set(g["cross_topics"])==set(TRANSFERS),"联合专题覆盖")


def verify_shared(g,items):
    p=g["program"]
    sections=p["shared"]
    laws=p["laws"]
    at=lambda k:g["formulae"][g["citations"][k]["formula"]]
    trial=g["profiles"]["joint"]
    by_word={freeze(x):n for n,x in enumerate(p["atoms"]) if n}
    references=defaultdict(set)
    for k,v in sections.items():
        need,result,role,refs=laws[v["law"]]
        require(refs=={"shared/"+k:v["configs"]},k)
        require(all(i in items for i in v["sites"]),k)
        if k.startswith("amount."):
            _,ch,section,field=k.split(".")
            key,=v["sites"]
            args=at(key)["args"]
            require((args["channel"],args["context"])==(ch,section) and
                v["configs"]==(12 if ch in ("太阳","少阳","阳明") else 8),k)
            require(p["atoms"][abs(result)]==["common_amount",ch,field] and (result>0)==args[field],k)
            require(len(need)==1 and need[0] in {laws[j][1]for j in g["citations"][key]["laws"]},k)
            references[ch,field].add(section)
    require(len(references)==12 and all(len(s)==3 for s in references.values()),"三表六经两分量")
    for ch in ("太阳","少阳","阳明","太阴","少阴","厥阴"):
        for field in ("blood_high","qi_high"):
            common={at(x["sites"][0])["args"][field] for name,x in sections.items()
                    if name.startswith("amount."+ch+".") and name.endswith(field)}
            require(len(common)==(2 if ch in ("太阴","厥阴") else 1),("同经分歧",ch))
    categories=g["taste"]["relations"]
    require({k for k,v in categories.items() if len(v)==2}=={"咸","苦"} and
            sum(x["feasible"]for x in g["taste"]["trial"])==8,"五走分歧")
    for taste,values in categories.items():
        for site,keys in values.items():
            require(all((items[k]["subject"],items[k]["object"],items[k]["relation"])==
                (taste,site,"走") for k in keys),taste)
    for cfg in ("original","adopted","joint"):
        plan=g["profiles"][cfg]
        require(not plan["impossible"] and plan["mandatory"],"共同见证缺失")
        mandatory={x for k,x in plan["mandatory"].items()}
        require(all(plan["model"][i] for i in mandatory),"必需实例混用空模型")
        for source in ("SH07B.6@12","JG12B.5@13"):
            head,={r[1] for r in laws if r[2]=="direct" and source in r[3]}
            for label in ("本剂","他次下后"):
                col=p["named"]["方后对照/"+source+"/"+label]
                require(plan["model"][col] and ((head in plan["model"][col])==(label=="本剂")),
                        ("十枣方后误用别次下法",source,label))
        for topic,expected in [("十枣已下未除",(1,-1)),("十枣未下",(-1,1)),("十枣已下已除",(-1,-1)),
                ("十枣下否未知",(0,0)),("十枣已下病除未定",(0,-1)),("方后对照/一般下后",(0,0))]:
            known=set(plan["model"][p["named"][topic]])
            for book,truth in zip(("song","jin"),expected):
                val=by_word["eligible","十枣汤",book]
                require((int(val in known)-int(-val in known))==truth,(cfg,topic,book))
    require("NJ/湿温" in g["profiles"]["strict"]["impossible"] and
            all(name in g["profiles"]["strict"]["impossible"] for name in ("十枣未下","十枣已下未除")),
            "强统一与有据联合混用")
    # 验证发生、处置及预见的实际判别。闭包未给出某结论不构成其明否。
    def conclusion(name):
        return {freeze(p["atoms"][n]) for n in trial["model"][p["named"][name]] if n>0}
    require(("assessment","water_below_heart") in conclusion("先渴后呕") and
            all(("assessment","water_below_heart") not in conclusion(n) for n in ("先呕后渴","渴呕未定先后")),
            "渴呕先后")
    require(("necessary","bleeding_urine","after_induction") in conclusion("已发汗/淋家"),
            "淋家已发汗")
    require(("forbidden","act","补脾") in conclusion("肝病脾旺例外") and
            ("advised","act","实脾") in conclusion("肝病常例") and
            ("forbidden","act","补脾") not in conclusion("见肝病"),"实脾三项例外")
    require(("actual","结果","血不流","髦色不泽",None) in conclusion("手少阴气绝")
            and ("actual","结果","色泽去","面黑如梨",None) in conclusion("手少阴气绝"),
            "两书传变共同中间项")
    for k in ("JG17B.17@18","JG17A.60@11"):
        require(at(k)["recipe"] is not None and k in g["recipes"][at(k)["recipe"]]["clauses"],"停服失去方剂归属")
    require(at("JG17B.17@18")["recipe"]!=at("JG17A.60@11")["recipe"],"两方合并")
    require(g["modal_scope"]==registry(items,at),"必字范围遗漏")
    for k,v in g["modal_scope"].items():
        if v=="forecast_strength":
            require("必" in items[k]["quote"] and at(k)["args"]["forecast_strength"]=="necessary",k)
    for k in ("SW03.14@6","SW05.10@24","WB06A.15@7","SW19.67@17"):
        require(at(k)["strength"]=="necessary",k)
    predicted=at("SW19.67@18")
    require(predicted["strength"]=="expected" and predicted["args"]["forecast_strength"]=="necessary"
            and predicted["object"][1]=="死","色夭必死须保持必然预期的强度")


def verify_pending(g,items,readings):
    unknowns=g["unknowns"]
    require(set(unknowns)=={k for k,t in items.items() if t["mode"]=="待考"},"未决分项")
    for k,x in unknowns.items():
        cid=x["variable"]
        require(cid in OPEN and cid in readings and x["proof"] in g["signatures"] and
            x["formula"]==g["citations"][k]["formula"] and x["unknown"] and x["arguments"] and
            g["open_readings"][cid]["items"][x["position"]]==k,k)
    for k,n in [("SH17.4@3",31),("SH17.6@3",4),("SH22.3@3",48)]:
        slot=g["history"]["headers"][k]
        require(slot["total"]==n and slot["slots"]==list(range(1,n+1)) and
                slot["assignments"] is None,"未给回指不能补作实际出处")
    require(len(g["history"]["headers"]["SH17.6@3"]["projections"])==2,"四证分组丢失")
    fragment=g["fragments"]
    require(len(fragment["projections"])==16 and
        [x["id"] for x in fragment["projections"] if x["number"] is not None and x["number"]>9]==["SW50.34@26"]
        and sum(not x["compatible"] for x in fragment["trials"])==1 and
        all(x["compatible"]==(not (x["limit_nine"] and x["ten_is_slot"])) for x in fragment["trials"]),
        "十分试读")
    recorded={w["quote"] for w in g["additional_sources"]}
    require(all(p["source"] in recorded and p["commentary"] in recorded for p in fragment["projections"]),
            "残段逐句未给书证")
    choices=g["open_combinations"]
    total=valid=1
    for k,row in g["open_readings"].items():
        if "results" not in row:
            require(k in choices["partial"],k)
            continue
        total*=len(row["results"])
        admissible=[j for j,x in enumerate(row["results"]) if x.get("compatible",True)]
        require(admissible==choices["feasible"][k],k)
        valid*=len(admissible)
    require((total,valid)==(choices["total"],choices["compatible"]),"未决分支计数")


def verify_opposite(g,research):
    states=g["opposite"]
    require(len(states["cases"])==29 and Counter(c["result"] for c in states["cases"])==states["counts"],"旧反向语气")
    p=g["program"]
    for case,old in zip(states["cases"],research["contrasts"]["pairs"]):
        a,b=case["left"],case["right"]
        require(a==old["negative"] and b==old["other"] and case["original"]==old["joint_literals"],a)
        for j,name in enumerate(CONFIGS):
            c=case["profiles"][name]
            for field,key in (("first",a),("second",b)):
                ids=g["citations"][key].get("laws",[])
                require(c[field]==[i for i in ids if p["laws"][i][3][key]&(1<<j) and
                    p["laws"][i][2] not in ("detail","embedded")],key)
            for u,v in product(c["first"],c["second"]):
                need=set(p["laws"][u][0]+p["laws"][v][0])
                require(legal(p["atoms"],need)==([u,v] in c["can_supply"]),(a,b,name))


def verify_options(g):
    p=g["program"]
    linked=defaultdict(list)
    for i,opt in enumerate(p["options"]):
        k=opt["source"]
        linked[k].append(i)
        refs=g["citations"][k]["laws"]
        require(any(p["laws"][n][1]==opt["trigger"] for n in refs),("或支来源",k))
        require(all(x!=opt["trigger"] for x,_ in opt["members"]),("或支循环",k))
        if opt["operator"]=="any":
            body,head,role,src=p["laws"][opt["denial"]]
            require(set(body)=={opt["trigger"],*(a for _,a in opt["members"])} and role=="integrity"
                    and not head and src=={"options/"+k:opt["mask"]},k)
        else:
            for x,_ in opt["members"]:
                require(any(p["laws"][n][0]==[opt["trigger"]] and p["laws"][n][1]==x for n in refs),
                        "否定选择未逐项约束")
    for k,c in g["citations"].items():
        if c.get("laws") and g["formulae"][c["formula"]]["args"].get("choice_op"):
            require(k in linked,("缺少后件选择",k))
    for i,profile in enumerate(CONFIGS):
        column=defaultdict(set)
        plan=g["profiles"][profile]
        for case,model in enumerate(plan["model"]):
            for a in model:column[a].add(case)
        checks=dict(plan["options"])
        expected={j for j,x in enumerate(p["options"]) if x["operator"]=="any" and x["mask"]&(1<<i)}
        require(set(checks)==expected and len(checks)==len(plan["options"]),"或支证书清单")
        for z in checks:
            row=p["options"][z]
            seen=dict(checks[z])
            require(set(seen)==column[row["trigger"]],"选择证书漏病例")
            for case,candidates in seen.items():
                require(candidates and candidates==[a for a,b in row["members"] if case not in column[b]],
                    "或支没有可选见证")


def validate_frontier(g):
    p=g["program"]
    for name,data in g["decisions"]["profiles"].items():
        conflicts=g["conflicts"][name]
        require(sorted(i for _,names in data["by_target"] for i in names)==list(range(len(conflicts["cores"]))),
                "冲突目标分组未覆盖")
        require(sum(data["scope_counts"].values())==len(conflicts["cores"]),"冲突来源")
        require(set(data["touched_items"])<=set(g["citations"]) and
                {k.split("@")[0] for k in data["touched_items"]}==set(data["touched_locations"]),
                "冲突回指")
        bad={z["input"] for z in g["profiles"][name]["bad"]}
        require({int(x)for x in data["by_tested_input"]}==bad,("最小反例未覆盖实测输入",name))
        for row,indices in data["by_tested_input"].items():
            require(indices and all(set(conflicts["cores"][n][0])<=set(p["inputs"][int(row)])
                                    for n in indices),"输入未包含所引冲突")
