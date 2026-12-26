"""独立复算位置、条件表及药条。仅读取标准 JSON，不调用 Lean 的判定函数。"""
from collections import Counter
import re
from outline import BOOKS, TITLES

HEADINGS={"篇题","章题","附方题"}
LINE_FIELDS={"行","line","titleLine","气次原行","heading_line","volume_line","clause_line","formula_line","base_line",
             "earlier_line","later_line","contextLine","listLine","postLine"}

def require(test, label):
    if not test:
        raise ValueError(label)

def objects(tree):
    if isinstance(tree,dict):
        yield tree
        for child in tree.values():
            yield from objects(child)
    elif isinstance(tree,list):
        for child in tree:
            yield from objects(child)

def rows_in(tree):
    if isinstance(tree,list):
        if tree and isinstance(tree[0],dict):
            yield tree
        for child in tree:
            yield from rows_in(child)
    elif isinstance(tree,dict):
        for child in tree.values():
            yield from rows_in(child)

def refs_of(f,locs,by_line):
    """分开证明直接用的短句与整张数据表额外引用的行。"""
    refs={e["key"] for e in f["evidence"]}
    prefix=f["id"].split(".")[0][:2]
    used=set()
    for row in objects(f["data"]):
        for key,n in row.items():
            if key in ("selectedLines","lines") and isinstance(n,list):
                numbers=[v for group in n for v in (group if isinstance(group,list) else [group])]
                used.update(by_line[prefix,m]["key"] for m in numbers if type(m) is int)
            if key not in LINE_FIELDS or type(n) is not int:
                continue
            if prefix.startswith("X"):
                candidates={k for k in refs if locs[k]["line"]==n}
                require(len(candidates)==1, f"{f['id']} 跨书行号不唯一 {n}")
                used.update(candidates)
            else:
                used.add(by_line[prefix,n]["key"])
    extra=used-refs
    require(extra==set(f["table_sources"]) and len(extra)==len(f["table_sources"]),
            f"{f['id']} 表内出处不完整")
    return refs|extra

def four_tables(f,stats):
    """不同分书的表不串联。只在当前问题内复算原有的对照。"""
    name=f["id"]
    for v in objects(f["data"]):
        if "条件表" in v and "对照" in v and name.startswith("SW"):
            for x in v["对照"]:
                result=[row["判断"] for row in v["条件表"] if all(a in x["输入"] for a in row["前提"])]
                require(result==x["本表触发"],name+" 素问输入与结果不符")
                stats["素问输入"]+=1
        if "条件表" in v and "逐例" in v and name.startswith("NJ"):
            for x in v["逐例"]:
                result=[z for row in v["条件表"] if all(a in x["输入"] for a in row["条件"]) for z in row["判断"]]
                require(result==x["本表可得"],name+" 难经输入与结果不符")
                stats["难经输入"]+=1
        if "required_groups" in v and name.startswith("SH"):
            groups=v["required_groups"]
            require(groups and all(groups),name+" 空条件组")
            require(v["first_of_each"] is True and v["omit_each_group"]==[False]*len(groups),
                    name+" 选支对照不符")
            stats["伤寒组间条件"]+=1
        if "withdraw" in v and "required" in v and name.startswith("JG"):
            require(v["required"] and v["self"] is True and
                    v["withdraw"]==[{"omitted":k,"triggered":False} for k in v["required"]],
                    name+" 撤去条件结果不符")
            stats["金匮撤去条件"]+=len(v["withdraw"])
        if "branches" in v and "comparisons" in v and name.startswith("JG"):
            for x in v["comparisons"]:
                matches=[y["conclusion"] for y in v["branches"] if set(y["required"])<=set(x["facts"])]
                require(x["matches"]==matches, name+" 金匮支持范围不符")
                stats["金匮输入"]+=1
        if "omit_one" in v and "requires" in v and name.startswith(("WB","X16.")):
            req=v["requires"]
            require(req and len(set(req))==len(req) and v["options"] and v["options"]==v["full"],name+" 温病条件错误")
            require(v["omit_one"]==[{"omitted":k,"remaining_answers":[]} for k in req],name+" 温病缺项未检出")
            stats["温病撤去条件"]+=len(req)

def lingshu(f,stats):
    if not f["id"].startswith("LS"):return
    for cases in rows_in(f["data"]):
        if "afterChange" not in cases[0]:continue
        for row in cases:
            for key,out in (("condition","supported"),("contrast","afterChange")):
                inputs=set(row["fixed"]+[row[key]])
                derived=[c["conclusion"] for c in cases if set(c["fixed"]+[c["condition"]])<=inputs]
                require(row[out]==derived, f["id"]+" 灵枢换条件结果不符")
            require(row["conclusion"] in row["supported"] and row["conclusion"] not in row["afterChange"],
                    f["id"]+" 对照未区分")
            stats["灵枢单项对照"]+=1

def forms(f,lines,stats):
    code=f["id"][:2]
    if code not in {"SH","JG","WB"}:return
    for row in objects(f["data"]):
        if "listed_count" in row and "entries" in row:
            items=row["entries"]
            require(len(items)==row["listed_count"] and
                    sum(i["amount"] is None for i in items)==row["unknown_count"], f["id"]+" 未定量计数错误")
            require(row["retained"]==[i["raw"] for i in items if not i["removed"]],f["id"]+" 去除项错误")
            for item in items:
                require(item["wording"] in lines[item["line"]] and
                    (item["amount"] is None)==(not item["parts"]) and
                    all(p["numerator"]>0 and p["denominator"]>0 for p in item["parts"]),f["id"]+" 量词错误")
            for x in row["directions"]:
                require(x["wording"] in lines[x["line"]],f["id"]+" 方后文字错误")
            stats["温病方文"]+=1
            stats["温病列药"]+=len(items)
        if "observed" in row and ("ingredients" in row or "items" in row):
            items=row.get("ingredients",row.get("items"))
            require(len(items)==row["observed"], f["id"]+" 方味数错误")
            require(row["matches"] is (None if row["stated"] is None else row["stated"]==len(items)),
                    f["id"]+" 原载总数比对错误")
            source=lines[row.get("listLine",row["line"]+1)]
            for i in items:
                require(i["wording"] in source,f"{f['id']} 方内原词错引 {row['line']} {i['wording']}")
            if "directions" in row:
                require(row["directions"] in lines[row["line"]+2], f"{f['id']} 方后原句错误 {row['line']}")
            stats[TITLES[code]+"方文"]+=1
            stats[TITLES[code]+"列药"]+=len(items)

def check_drug(r,lines):
    n=r["number"]
    pos=r["line"]
    require(lines[pos]==r["ordinal"]+"　"+r["title"],f"本草题名错误 {n}")
    main=r["main"]
    require(main["scope"]=="主药" and all(s["scope"] not in {"主药","条内未细分归属"} for s in r["others"])
            and all(s["scope"]=="条内未细分归属" for s in r["unassigned"]),f"本草主体错误 {n}")
    pieces=[]
    keys=set()
    for s in [main]+r["others"]+r["unassigned"]:
        require(s["name"] in lines[pos+1],f"本草对象无依据 {n}")
        marks=[]
        for c in s["claims"]:
            pieces.append(c["source"])
            key=(s["scope"],s["name"],c["role"],c["condition"],c["action"],c["term"])
            require(key not in keys,f"本草完整判断重复 {n} {key}")
            keys.add(key)
            require(c["term"] in c["source"] and (c["action"] or "") in c["source"] and
                    (c["condition"] or "") in lines[pos+1], f"本草词义定位错误 {n}")
            if c["role"]=="毒性":marks.append(c["term"])
        allowed={None:None,"無毒":False,"有毒":True,"有小毒":True,"有大毒":True}
        require(len(marks)<=1 and s["toxicity"] is allowed[marks[0] if marks else None],f"毒性错误 {n}")
    require("".join(pieces)==lines[pos+1],f"本草分项未还原第 {n} 条")
    return keys

def terminology(data,meds):
    """独立由正文分项重算检索与主药精确命中，未列举的近义关系不参加替换。"""
    fragments=("利小便","利水道","通水道","逐水","小便不利")
    sample=[]
    for n,r in sorted(meds.items()):
        for s in [r["main"]]+r["others"]+r["unassigned"]:
            for c in s["claims"]:
                if any(part in c["source"] for part in fragments):
                    sample.append((n,s["scope"],s["name"],c["role"],c["condition"] or "",
                                   c["action"] or "",c["term"]))
    rows=data["matches"]
    actual=[(r["number"],r["scope"],r["raw_subject"],r["role"],r["condition"],
             r["action"],r["object"]) for r in rows]
    require(len(actual)==38 and actual==sample,"检索与实际分项的主体、条件或含义不同")
    require([(i["action"],i["object"]) for i in data["exact_main"]]==
            [("利","小便"),("利","水道"),("通","水道"),("通利","水道")],"严格筛选目标错误")
    for query in data["exact_main"]:
        exact=[n for n,scope,_,role,cond,action,obj in sample if scope=="主药" and
               role=="功效" and not cond and (action,obj)==(query["action"],query["object"])]
        require(exact==query["numbers"],"近义词、药用部位或主治误入主药功效")
    require(meds[193]["display"]=="猪苓" and meds[193]["title"]=="豬苓","原词和显示名错置")
    require(all("待考" in meds[n]["display"] for n in (154,363)),"未定字形被强行改写")

def check_all(doc,files,locs,findings):
    by_line={(v["batch"][:2],v["line"]):v for v in locs.values()}
    direct={key:[] for key in locs}
    shared={key:[] for key in locs}
    snippets={key:set() for key in locs}
    used=set()
    stats=Counter()
    meds={}
    for f in findings.values():
        code=f["id"][:2]
        keys=refs_of(f,locs,by_line)
        for key in {q["key"] for q in f["evidence"]}:
            direct[key].append(f["id"])
        for q in f["evidence"]:
            snippets[q["key"]].add(q["quote"])
        for key in f["table_sources"]:
            shared[key].append(f["id"])
        if code in BOOKS:
            used.update(k for k in keys if k.startswith(code))
            forms(f,files[BOOKS[code]],stats)
        four_tables(f,stats)
        lingshu(f,stats)
        if code=="BC" and f["id"].endswith(".table"):
            for r in f["data"]:
                n=r["number"]
                require(n not in meds,f"本草重号 {n}")
                meds[n]=r
                stats["本草逐项"]+=len(check_drug(r,files[BOOKS[code]]))
    require(sorted(meds)==list(range(1,366)), "本草未收全")
    terminology(doc["research"]["terminology"],meds)
    for legacy in doc["topics"]["materia_medica"]["entries"]:
        r=meds[legacy["number"]]
        require(r["title"]==legacy["title"] and r["main"]["toxicity"] is legacy["toxicity"]["asserted"]
                and r["main"]["degree"]==legacy["toxicity"]["degree"],"下品投影改变")
    missed=[k for k,l in locs.items() if l["role"] not in HEADINGS and k not in used]
    require(not missed,f"未关联的非标题行 {missed[:10]}")
    for key,l in locs.items():
        require(l["findings"]==direct[key] and l["table_uses"]==shared[key],
                "双向引用不一致 "+key)
        require((l["scope"]=="结构定位")== (l["role"] in HEADINGS),"题头与正文混淆 "+key)
        # 逐段引文的第一次出现取并集，不能把一条短引视为整行核读。
        if l["role"] not in HEADINGS:
            text=l["text"]
            covered=bytearray(len(text))
            for excerpt in snippets[key]:
                start=text.index(excerpt)
                covered[start:start+len(excerpt)]=b"\1"*len(excerpt)
            uncovered="".join(c for c,hit in zip(text,covered) if not hit and c.isalnum())
            require(not uncovered,f"引文未覆盖 {key} {uncovered[:24]}")
        if l["role"] in ("药名","药文"):
            r=meds[int(l["clause"])]
            names=[r["directory"].split("（附：")[0],r["title"],r["main"]["name"]]
            review=len(set(names))>1
            if l["role"]=="药文":
                review=review or bool(r["unassigned"]) or any(c["role"]=="待辨析"
                    for s in [r["main"]]+r["others"] for c in s["claims"])
            require(l["initial_scope"]==("待辨析" if review else "分项已核"), "本草首轮核读范围不一致 "+key)
    stats["非标题行"]=sum(r["role"] not in HEADINGS for r in locs.values())
    return stats
