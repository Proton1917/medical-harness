"""按统一数据文件内的数字和结构检索。查询不重跑求解，也不把新事实加入理论。"""
import json
import re
from global_math import CONFIGS
from global_accounting import status
from global_solver_archive import open_table, proof
from global_lookup import literal,pretty,show_law

LABELS={"ordinary":"一般观察","after":"误下后","chi":"同诊尺中迟","dry":"咽喉干燥"}
TITLES={"open":"兼称开放","projection":"兼称可分解一向","retained":"复诊仍称浮数",
    "reexamined":"复诊合名与两特征齐","same_label":"第52条取合名","qualified":"伤寒无汗表实",
    "without_alignment":"未强合尺诊位置","dry_float":"另给咽干脉浮","rapid_only":"复诊见浮且数"}
CASES={"SH":"伤寒论六经","WB":"温病条辨","NJ":"难经","NJ16":"十六难假令受病归脏"}
PAIR_NAMES={"BC":"浮数与浮紧","AB":"脉浮与浮数","AC":"脉浮与浮紧"}


def source(doc,k,show_line=False):
    from lookup import label
    key,no=k.split("@")
    row=next(x for x in doc["research"]["locations"] if x["key"]==key)
    item=row["items"][int(no)-1]
    c=doc["global"]["citations"][k]
    sec=c.get("source_span")
    def present(mode,loc):
        print("  "+mode+f' [{loc["start"]},{loc["end"]})　'+loc["quote"])
    print(f'  {k}　{label(row)} 第 {row["line"]} 行　{item["layer"]} · {item["speaker"]}')
    present("原分项",item)
    if sec:
        present("更正定位" if sec["role"]=="corrected" else "补引",sec)
        print("  定位依据　"+sec["basis"])
    if show_line:print("  同行　"+row["text"])
    return item


def _trial_result(case,bad):
    if case["input"] in bad:return "输入冲突"
    yes,no=(i in bad for i in case["sides"])
    if yes and no:raise ValueError("相容输入的两侧都受到阻断")
    return "排除" if yes else "必然" if no else "未定"


def _scope_detail(g,k):
    """由读回的正反试验取答案。正反列号只在同一份试验内有效。"""
    if "scope_trials" not in g:return
    table=g["scope_trials"]
    bad={x["input"] for x in table["bad"]}
    for j,row in enumerate(table["cases"]):
        if k not in row["sources"]:continue
        drop=literal(g["program"],row["removed"]) if row["removed"] is not None else ""
        result=_trial_result(row,bad)
        chain=" → ".join(row["support"] or ())
        if row["input"] in bad and "input_legal" in row:
            if not row["input_legal"]:
                result="输入肯否同给"
                chain="、".join(literal(g["program"],x)+" 与 "+literal(g["program"],-x) for x in row["opposites"])
            else:
                result="联合推导冲突"
                path=next(b["derivation"] for b in table["bad"] if b["input"]==row["input"])
                chain=" → ".join("律 "+str(j) for j in path)
        print(f'  同诊对照 {j}　{row["name"]} {drop}　律 {row["law"]} 后件{result}　'
              f'输入 {row["input"]}　肯定、明否 {pretty(row["sides"])}'+("　依据 "+chain if chain else ""))
    if k in ("WB02A.4@29","SH20.16@4","SH08E.31@1","SH20.35@2"):
        plans=table["alternatives"]
        failed=[{x["input"] for x in row["bad"]} for row in plans]
        print("  检验同次禁下。各列依次取两句直读、吴氏限首条、脉数限久数有热、两限并用。")
        for j,x in enumerate(plans[0]["cases"]):
            answers=[_trial_result(t["cases"][j],block) for t,block in zip(plans,failed)]
            print(f'  对照 {j}　{x["name"]}　'+" / ".join(answers))
        print("  这里排除的是这次禁令，不能仅由此推出任何用药许可。另三种条件仅在所列输入上试算。")


def binding(doc,k,cfg,detail):
    from global_lookup import show_binding
    g=doc["global"]
    if k not in g["citations"]:return 0
    item=source(doc,k,detail)
    print("  版本 3 前件",pretty(item["conditions"]),"　例外",pretty(item["exceptions"]))
    show_binding(g,k,cfg)
    link=g["citations"][k]
    if k in g["premises"]:
        mask=1<<CONFIGS.index(cfg)
        hits=[b for b in g["premises"][k] if b["mask"]&mask]
        for row in hits:print("  所供实参及逐支接收位置　"+pretty(row["bindings"]))
    if link.get("attribution"):
        print("  归属　"+link["attribution"]+"　"+link["attributed_to"])
    if k in g["registry"]["inactive"]["items"]:
        entries=g["registry"]["inactive"]["items"][k]
        for row in entries:
            if row["mask"]&(1<<CONFIGS.index(cfg)):
                print("  非生效命题表　"+pretty(row))
    if link.get("anchors"):
        print("  校读　"+"、".join(link["anchors"]))
    if detail:
        from global_quantifiers import assignment
        pol=g.get("polarities",{})
        signed=pol.get("items",{}).get(k,{}).get("values",{}).copy()
        if k in pol.get("subject_positions",{}):signed["主体"]=pol["subject_positions"][k]
        for word,row in signed.items():
            uses=[str(j)+" 取 "+literal(g["program"],x) for j,x,mask in row["positions"]
                  if mask&(1<<CONFIGS.index(cfg))]
            if uses:print("  肯否依据　"+word+"　"+row["reason"]+"　"+"、".join(uses))
        data=assignment(g,k,cfg)
        print("  量词解释　"+str(data["binding"])+"　"+pretty(data["values"]))
        extra=g["reading_map"]["additional"].get(k)
        if extra:print("  另列的解释选择　"+extra+"　不计入文字校读案。")
        evidence=g.get("carrier_tests",{}).get("evidence",{})
        for r in evidence.get(k,()):
            print(f'  对读　《{r["book"]}》{r["section"]}　存档第 {r["line"]} 行　{r["quote"]}')
            print("  "+r["basis"]+"　"+r["url"])
        review=g["clinical"]["reviewed"].get(k,{})
        if review.get("scope") and review.get("evidence"):
            print("  同诊依据　"+review["scope"])
            for ref in review["evidence"]:
                if isinstance(ref,dict) and "archive" in ref:
                    print(f'  《{ref["archive"]}》存档第 {ref["line"]} 行　{ref["quote"]}')
        if cfg=="joint":_scope_detail(g,k)
        for key in link.get("joint",[]):
            if key!=k:source(doc,key)
        if "offset" in g and cfg=="joint":
            for row in g["tests"]["rows"]:
                if row["item"]!=k:continue
                print(f"  同书命名试验 {row['full']}　原律 {row['source']} → 续接律 {row['rule']} → "
                      +literal(g["program"],row["target"]))
                print("  该类标直接激活的规则　"+pretty(row["hits"]))
                print("  各撤一项的试验号　"+pretty(row["omit"])+"　仍能经其他证据取得该标签的位置　"+pretty(row["alternative"]))
    return 1


def _decode(p,xs):
    return "、".join(literal(p,x) for x in xs) or "无"


def state(doc,key,detail):
    g=doc["global"]
    p=g["program"]
    d=g["state_space"]
    if key=="列表":
        print("　".join(x["name"] for x in d["cases"]))
        return 1
    matched=next((r for r in d["cases"] if r["name"]==key),None)
    if not matched:return 0
    i=matched["input"]
    given=sorted(set(d["inputs"][i])-set(d["fixed"]),key=abs)
    print("有据联合 · 同一受诊者试验　"+key)
    print("  同一输入　"+_decode(p,given))
    if matched["outside"]:print("  另给的设例证据　"+_decode(p,matched["outside"]))
    result=d["summary"][key]
    if not result["model"]:
        print("  输入冲突，本行不作必然判断。")
        conflict=next(z for z in d["bad"] if z["input"]==i)
        for j in conflict["derivation"]:show_law(g,j)
        for mode,j in conflict["reason"]:
            if mode=="denial":show_law(g,j)
            else:print("  肯否同给　"+literal(p,j))
        return 1
    print("  与共同参数相容。正反试验的编号可在 state_space.inputs 与 model 中查到。")
    for t,verdict,sides in zip(d["targets"],result["status"],matched["sides"]):
        print(f"  {verdict}　{literal(p,t)}　肯定试验 {sides[0]}，明否试验 {sides[1]}")
    actual=set(d["model"][i])
    if detail:
        print("  完整赋值　"+_decode(p,d["model"][i]))
        for tag,n in d["links"].items():
            xs,y=p["laws"][n][:2]
            if y in actual and actual.issuperset(xs):
                show_law(g,n)
                for ref in next(x["sources"] for x in g["correspondences"] if x["id"]=="state."+tag):
                    source(doc,ref)
    return 1


def mask_number(s):
    s=s.strip().upper()
    if s.isdecimal() and 0<=int(s)<=255:return int(s)
    if not re.fullmatch(r"H[1-8]([+、,， ]+H[1-8])*",s):
        raise ValueError("请选择 H1 至 H8 的组合，如 H2,H8，或给出 0 到 255 的整数。")
    return sum(1<<(int(n)-1) for n in set(re.findall(r"H([1-8])",s)))


def labels(mask):
    return "、".join(f"H{i+1}" for i in range(8) if mask>>i&1) or "无附加假设"


def model_points(experiment,i):
    m=experiment["proof"]["models"][i]
    for point in m["points"]:
        raw=experiment["points"][point]
        yield [raw,["ordinary","after","chi","dry"][(raw//256)%4],
               int(experiment["rule52"]!="qualified" or raw<1024),raw%256]


def pulse(g,arg,background,detail):
    mask=mask_number(arg)
    reg=g["regions"]
    if background=="all":
        for k in TITLES:pulse(g,str(mask),k,False)
        return len(TITLES)
    family=reg["experiments"][background]
    proof=family["proof"]
    row=proof["rows"][mask]
    print(TITLES[background]+"　"+family["description"])
    print(f"  组合 {mask} · {labels(mask)}　该背景共 {proof['sat']}/256 组相容。")
    if row["status"]=="unsat":
        print("  前提矛盾。以下是这组假设所含的全部极小冲突及逐项撤去后的模型号。")
        for x in proof["conflicts"]:
            if mask&x["mask"]==x["mask"]:
                print("  "+labels(x["mask"])+"　"+pretty(x["deletions"]))
        print("  不能由这个组合推出任意医学结论。")
        return 1
    print(f"  有模型 {row['model']}。A、B、C 是脉浮、浮数、浮紧原称，F、N、T 是特征，I 为指征，P 为最终许可。")
    for h,r in row["hypotheses"].items():
        tag="给定" if mask>>(int(h[1:])-1)&1 else r["status"]
        print(f"  {h}　{reg['hypotheses'][h]}　{tag}　正例 {r['yes']}　反例 {r['no']}")
    relations=g["relation_shapes"]
    shapes=relations["families"][background]["rows"][mask]
    for pair in relations["pairs"]:
        print("  "+PAIR_NAMES[pair]+"　"+"、".join(relations["shapes"][i]for i in shapes["pairs"][pair]))
    print(f"  三对关系能同时实现的组合共 {len(shapes['joint'])} 种。")
    for name in ("B_and_C","F_N_T","I_not_P","dry_P"):
        x=row["targets"][name]
        title={"B_and_C":"同点既称浮数又称浮紧","F_N_T":"同点兼有浮数紧三特征",
               "I_not_P":"有指征而无最终许可","dry_P":"存在咽干而获许可的点"}[name]
        print(f"  {title}　{x['status']}　是 {x['yes']}　否 {x['no']}")
    if detail:
        print("  当前见证的各点。未选特征在这一个完整模型中为假，不等于原文已排除。")
        for raw,phase,covered,flags in model_points(family,row["model"]):
            current="、".join(s for bit,s in enumerate(reg["fields"]) if flags>>bit&1) or "空"
            print(f"  {raw}　{LABELS[phase]}　{current}　另限表实域 {bool(covered) if family['rule52']=='qualified' else '未限定'}")
        print("  联合关系与模型编号　"+pretty(shapes["joint"]))
    return 1


def group(doc,cfg,i,kind,detail,position):
    g=doc["global"];p=g["program"]
    row=g["provenance" if kind=="group" else "conflicts"][cfg]
    table=open_table(row)
    if not 0<=i<len(table["inputs" if kind=="input" else "cores"]):return 0
    if position is not None and (kind=="branch" or position<0):raise ValueError("撤项号适用于语义组或固定极小输入，从零起。")
    try:record=proof(doc,cfg,kind,i,position=position)
    except IndexError as err:raise ValueError(str(err)) from err
    print(g["configurations"][cfg],"　",{"group":"语义组最小反证","branch":"逐支最小反证","input":"固定理论极小输入"}[kind],i)
    ids=[n for n in record["keys"] if n<len(p["atoms"])]
    print("  输入　"+_decode(p,ids))
    if kind=="group":
        data=g["disputes"];spec=data["profiles"][cfg]
        n,category,bits=spec["kinds"][spec["index"][i]]
        rationale,target,num=spec["goals"][n]
        print(f"  目标 {pretty(target)}　同目标 {num} 组")
        print("  "+data["consequence"][category]+"　"+data["reasoning"][rationale])
        for j,(_,text) in enumerate(data["axes"]):
            if bits>>j&1:print("  "+text)
        print("  完整分组与规则号　"+pretty(record["selected"]))
    links={r["id"]:r for r in g["correspondences"]}
    by={r["law"]:r for r in record["rules"]}
    for j in record["steps"]:
        show_law(g,j,cfg)
        for s in by[j]["sources"]:
            if s.startswith("link/"):print("  转用范围　"+links[s[5:]]["scope"])
            if s.startswith("shared/"):print("  共同参数　"+p["shared"][s[7:]]["basis"])
    for k in sorted({k for r in by.values()for k in r["items"]}):
        source(doc,k)
        if detail:
            ref=g["disputes"]["evidence"].get(k,{})
            if "text" in ref:
                page,bucket,item=ref["text"]
                print("  裁读　"+pretty(g["causes"][page][bucket][item]))
    if position is not None:
        dropped=record["deletion"]
        print("  撤去",dropped["removed"],"。保留开关",pretty(dropped["retained"]))
        print("  剩余选择的相容赋值　"+_decode(p,dropped["model"]))
    elif kind=="group":
        from global_solver_archive import deletion
        print("  逐撤对照。撤去整组才停用它支持的全部分支。")
        for pos,value in enumerate(record["keys"]):
            m=deletion(table,i,pos,base=len(p["atoms"]))
            print(f"  {pos}　撤 {value}　见证 {m['reference']}　含 {len(m['model'])} 项")
    elif kind=="input":
        for pos,value in enumerate(record["keys"]):
            from global_solver_archive import deletion
            m=deletion(table,i,pos)
            print(f"  {pos}　撤 {literal(p,value)}　见证 {m['reference']}　含 {len(m['model'])} 项")
    else:
        slot=next((q for q,(chosen,_) in enumerate(table["inputs"]) if chosen==i),None)
        if slot is not None:print("  固定基础表极小输入号",slot,"。可用 --basis --boundary 查询逐撤见证。")
        else:print("  逐支已极小，固定全部规则后可能另有更小输入。")
    return 1


def full_boundary(doc,cfg,i,detail,position,patient):
    """原外给域上的全表反证。固定受诊者仍沿原始编号取证。"""
    from global_solver_labels import rows,witness
    from global_decisions import key_refs
    g=doc["global"];p=g["program"]
    rec=g["label_boundaries"]["profiles"][cfg]
    table=rows(rec)
    if not 0<=i<len(table):return 0
    if patient and i not in rec["patient"]:
        raise ValueError("这条原边界在固定受诊者后已含更小反证。可用编号如 "+pretty(rec["patient"][:5]))
    facts,trace,refs=table[i]
    print(g["configurations"][cfg],"固定全部规则的极小输入",i)
    if g["joint_witness"]["profiles"][cfg]["overall"]!="model":
        print("  该配置整体已不相容。此处仅问一份局部输入是否相容。")
    if patient:print("  固定受诊者，保留原边界的位置号。")
    terms=[a for a in facts if not patient or a!=rec["topic"]]
    print("  输入　"+_decode(p,terms))
    sources={x["id"]:x["sources"] for x in g["correspondences"]}
    used=set()
    for j in trace:
        show_law(g,j,cfg)
        used.update(key_refs(p,sources,j,1<<CONFIGS.index(cfg)))
    for k in sorted(used):
        source(doc,k)
        if detail:
            entry=g["families"]["evidence"].get(k,{}).get("text")
            if entry:
                a,b,c=entry
                print("  分书裁读　"+pretty(g["causes"][a][b][c]))
            elif k in g["clinical"]["reviewed"]:
                print("  同诊裁读　"+g["clinical"]["reviewed"][k]["scope"])
            for link in g["links"]:
                if k in link["sources"] and link["law"] in trace:print("  命名范围　"+link["scope"])
    if position is not None:
        if not 0<=position<len(facts) or patient and facts[position]==rec["topic"]:
            raise ValueError("撤项位置越界或试图撤去固定的受诊者身份。")
        w=witness(rec,i,position,patient=patient)
        print("  撤掉",literal(p,w["omitted"]),"　保留",_decode(p,w["input"]))
        print(f"  相容模型 {w['reference']}　共 {len(w['model'])} 项。补入项只见证可能性。")
        if detail:print("  完整取值　"+_decode(p,w["model"]))
        else:print("  补入的公共参数　"+_decode(p,w["fixed"])+"。用 --detail 可读完整模型。")
    else:
        for pos,(x,n) in enumerate(zip(facts,refs)):
            if patient and x==rec["topic"]:continue
            print(f"  {pos}　撤 {literal(p,x)}　相容见证 {n}")
    return 1


def full_group(doc,cfg,i,detail,position):
    """完整规则的语义组极小族。按本次选择恢复推导和逐项撤去后的赋值。"""
    from global_solver_families import Index
    from global_family_check import identified
    from global_disputes import _goal
    from global_decisions import key_refs
    g=doc["global"];p=g["program"]
    d=g["families"];r=d["profiles"][cfg]
    if not 0<=i<r["summary"]["minimal"]:return 0
    proof=identified(g,p,cfg,Index(r),i)
    if position is not None and not 0<=position<len(proof["keys"]):raise ValueError("撤项位置越界")
    ledger=d["ledger"][cfg]
    kind=ledger["sample"].get(str(i),{}).get("kind","conditional")
    target,args=_goal(p,proof["steps"],proof["facts"])
    print(g["configurations"][cfg],"完整表语义组极小反证",i)
    print("  目标　"+pretty(args)+"　"+g["disputes"]["reasoning"][target])
    print("  "+g["disputes"]["consequence"][kind])
    print("  实际输入　"+_decode(p,proof["facts"]))
    print("  完整组及所含规则　"+pretty(proof["selected"]))
    links={x["id"]:x for x in g["correspondences"]}
    sources={k:v["sources"] for k,v in links.items()}
    items=set()
    for j in proof["steps"]:
        show_law(g,j,cfg)
        items.update(key_refs(p,sources,j,1<<CONFIGS.index(cfg)))
        for k in p["laws"][j][3]:
            if k.startswith("link/"):print("  转用条件　"+links[k[5:]]["scope"])
            elif k.startswith("shared/"):print("  公共量根据　"+p["shared"][k[7:]]["basis"])
    for k in sorted(items):
        source(doc,k)
        if detail:
            entry=d["evidence"][k].get("text")
            if entry:
                module,key,item=entry
                print("  裁读　"+pretty(g["causes"][module][key][item]))
    chosen=dict(proof["selected"])
    for row in proof["releases"]:
        if position is not None and row["position"]!=position:continue
        x=row["removed"]
        title="整组 "+str(x)+"（律 "+pretty(chosen[x])+"）" if x in chosen else literal(p,x)
        print("  "+str(row["position"])+"　撤 "+title+"　剩余选择有模型，取值 "+str(len(row["model"]))+" 项。")
        if position is not None or detail:
            print("    仍启用的律　"+pretty(row["active"]))
            print("    撤后完整赋值　"+_decode(p,row["model"]))
    return 1


def sufficient(g,key,patient,detail):
    plan=g["patient_projection"]["derivations"] if patient else g["derivations"]
    qs=plan["queries"]
    if key=="列表":
        for k,v in qs.items():print("  "+k+"　"+pretty(v["counts"]))
        return len(qs)
    if key not in qs:return 0
    q=qs[key];p=g["program"]
    print("有据联合　"+key+"　"+pretty(q["counts"]))
    print("  目标　"+_decode(p,q["goals"]))
    print("  固定条件　"+_decode(p,q["required"]))
    if q["extra"]:print("  增补的允许输入词　"+_decode(p,q["extra"]))
    if q.get("outside"):print("  待另核　"+pretty(q["outside"]))
    viable=[v for v in q["candidates"] if v["status"]=="极小充分"]
    if not viable:print("  在本次声明的输入域中没有相容的充分组合。")
    for i,v in enumerate(q["candidates"]):
        if v["status"]!="极小充分" and not detail:continue
        print(f"  {i}　{v['status']}　"+("含直接给定　" if v["from_input"] else "")+_decode(p,v["facts"]))
        if detail:
            for j in v["trace"]:show_law(g,j)
            if "deletions" in v:print("  逐撤反模型号　"+pretty(v["deletions"]))
    return 1
