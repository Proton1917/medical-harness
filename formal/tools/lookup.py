"""按问题标识、原文、证明或简体名回查本地已导出的研究记录。"""
import argparse
import json
from pathlib import Path

from outline import ROOT, BOOKS, TITLES

OUTPUT=ROOT/"data"/"medical-harness.json"
BOOK_CODES={title:code for code,title in TITLES.items()}

def read_document():
    from global_document import load
    doc=load(OUTPUT)
    if doc["schema_version"] not in (2,3):
        raise ValueError("当前工具支持格式版本 2 和 3。")
    return doc

def label(row):
    book=row["book"]
    ch=row["chapter"]
    if ch.startswith("《"): ch=ch.strip("《》")
    if ch.startswith("重广补注黄帝内经素问卷"):
        ch=ch.replace("重广补注黄帝内经素问","")
    text=f"《{book}》"
    if ch!=book:text+=ch
    clause=row["clause"]
    if clause and book!="难经":
        text+=f" 第 {clause} 条"
    return text

def claims(doc):
    return {f["id"]:f for g in doc["research"]["studies"] for f in g["findings"]}

def sources(doc):
    return {r["key"]:r for r in doc["research"]["locations"]}

def reference_keys(f):
    return set(f["table_sources"])|{q["key"] for q in f["evidence"]}

def drugs(doc):
    return {r["number"]:r for name,f in claims(doc).items() if name.startswith("BC") and
        name.endswith(".table") for r in f["data"]}

def herb_hits(doc,word):
    for n,r in sorted(drugs(doc).items()):
        for part in [r["main"]]+r["others"]+r["unassigned"]:
            for c in part["claims"]:
                if any(word in text for text in [r["display"],r["title"],part["name"],part["display"],
                         c["display"],c["source"]]):
                    yield n,r,part,c

def show_finding(f,locs,detail):
    print(f"\n{f['id']}　{f['status']}　{f['question']}")
    print(f["result"])
    if f.get("reading_cases"):print("  相关校读　"+"、".join(f["reading_cases"]))
    if not detail:return
    for premise in f["premises"]:print("  读法　"+premise)
    for q in f["evidence"]:
        p=locs[q["key"]]
        print(f"  {label(p)} 第 {p['line']} 行　{q['quote']}")
    if f["table_sources"]:print("  表内另引　"+"、".join(f["table_sources"]))
    for name in f["proofs"]:print("  "+name)
    print("  数据　"+json.dumps(f["data"],ensure_ascii=False))

def show_item(p,x,detail=False):
    pos=f"{x['id']}　{label(p)} 第 {p['line']} 行 [{x['start']},{x['end']})"
    print(f"\n{pos}　{x['layer']}·{x['speaker']}　{x['mode']}　{x['subject']}／{x['relation']}／{x['object']}")
    print("  原句　"+x["quote"])
    for name,key in (("同需","conditions"),("须明确排除","exceptions")):
        if x[key]:print("  "+name+"　"+"、".join(x[key]))
    if x["time"]:print("  时序　"+x["time"])
    if x["note"]:print("  说明　"+x["note"])
    if detail:
        check=x["test"]
        print(f"  {check['full']}　撤前提 {check['omissions']} 次，反转 {check['reversals']} 次，"
              f"换语境 {check['context_changes']} 次。")

def show_case(c,locs,fs,detail=False):
    print(f"\n{c['id']}　{c['decision']}　{c['issue']}")
    for key in c["keys"]:
        p=locs[key]
        print(f"  {key}　{label(p)} 第 {p['line']} 行　"+(p["text"] if detail else p["text"][:36]))
    print("  底本短引　"+c["anchor"])
    for h in c["anchor_hits"]:
        print(f"  [{h['start']},{h['end']}) 相交分项　"+"、".join(h["items"]))
    if c["preferred"]:print("  采用读法　"+c["preferred"])
    print(("  对照读法　" if c["preferred"] else "  候选读法　")+c["other"])
    print("  取舍依据　"+c["rationale"])
    direct=[f["id"] for f in fs.values() if c["id"] in f.get("reading_cases",())]
    linked=sorted({n for k in c["keys"] for n in locs[k]["findings"]+locs[k]["table_uses"]}-set(direct))
    if direct:print("  专题比较　"+"、".join(direct))
    if linked:print("  同处引用　"+"、".join(linked))
    if detail:
        for s in c["sources"]:
            print(f"  {s['evidence']}　《{s['book'].strip('《》')}》{s['section']}　{s['quote']}\n  {s['url']}")
        for n in direct:print("  "+n+"　"+"、".join(fs[n]["proofs"]))

def same_line(p,cases,fs,detail):
    print(f"{p['key']}　{label(p)}　{p['role']}　{p['scope']}\n{p['text']}")
    direct=[fs[k] for k in p["findings"]]
    related=[fs[k] for k in p["table_uses"]]
    print(f"本行 {len(p.get('items',[]))} 个分项，直接引用 {len(direct)} 题，另有 {len(related)} 题共用表内出处。")
    for x in p.get("items",[]):show_item(p,x,detail)
    for cid in p.get("readings",[]):
        case=cases[cid]
        print(f"  {cid}　{case['decision']}　{case['issue']}　{case['preferred'] or case['other']}")
    return direct+related

def lookup(doc,args):
    if getattr(args,"id",None) and args.id.startswith("新题/"):
        from unified_registry import Registry, display
        reg=Registry(doc)
        if args.id not in reg.data:
            return 0
        display(reg,args.id,args.detail)
        return 1
    if (getattr(args,"global_overview",False) or getattr(args,"binding",None)
        or getattr(args,"law",None) is not None or getattr(args,"core",None) is not None
        or getattr(args,"global_case",None) or any(getattr(args,n,None) is not None
          for n in ("group","boundary","pulse","state","sufficient","coverage","visit"))):
        if "global" not in doc:raise ValueError("此份数据还没有全局验证层。")
        from global_lookup import inspect_global
        return inspect_global(args,doc)
    locs=sources(doc)
    fs=claims(doc)
    reviews=doc["research"]["arithmetic"]
    research=doc["research"]
    cases={c["id"]:c for c in research.get("readings",[])}
    if args.unresolved or args.reading:
        for_case=[c for c in cases.values() if
             (c["decision"]=="未决" if args.unresolved else args.reading in json.dumps(c,ensure_ascii=False))]
        for c in for_case:show_case(c,locs,fs,args.detail)
        return len(for_case)
    if args.item:
        count=0
        for p in locs.values():
            for x in p.get("items",[]):
                if any(args.item in s for s in [x["id"],x["subject"],x["relation"],x["object"],x["speaker"],
                    x["note"],x["time"],x["quote"],*x["conditions"],*x["exceptions"]]):
                    show_item(p,x,args.detail)
                    if p["readings"]:print("  同行校读　"+"、".join(p["readings"]))
                    count+=1
        return count
    if args.arithmetic:
        for item in reviews:
            choice=fs[item["reading"]]
            print(f"\n{item['topic']}　{item['decision']}　{item['reading']}")
            print(choice["result"])
            print("原读　"+"、".join(item["originals"]))
            if args.detail:
                print(json.dumps(choice["data"],ensure_ascii=False,indent=2))
        return len(reviews)
    if args.herb:
        hits=0
        for n,r,part,c in herb_hits(doc,args.herb):
            info="　".join(t for t in (part["scope"],part["display"],c["role"],c["display_condition"],c["display"]) if t)
            print(f"第 {n} 条 {r['display']}　{info}　原文「{c['source']}」 第 {r['line']+1} 行")
            hits+=1
        return hits
    if args.line:
        book,sep,n=args.line.rpartition(":")
        if not sep or not n.isdigit() or book not in BOOK_CODES:
            raise ValueError("行号格式如 温病条辨:97，合编本请使用分书名。")
        found=[r for r in locs.values() if r["book"]==book and r["line"]==int(n)]
        if not found:return 0
        for f in same_line(found[0],cases,fs,args.detail):show_finding(f,locs,args.detail)
        return 1
    if args.id:
        if args.id in cases:
            show_case(cases[args.id],locs,fs,True)
            return 1
        if args.id in locs:
            for f in same_line(locs[args.id],cases,fs,args.detail):show_finding(f,locs,args.detail)
            return 1
        if "@" in args.id:
            pos=locs.get(args.id.split("@",1)[0])
            if not pos:return 0
            x=next((x for x in pos.get("items",[]) if x["id"]==args.id),None)
            if x is None:return 0
            citation=doc["global"]["citations"][args.id] if "global" in doc else None
            explain=citation and (args.detail or citation.get("basis") or citation.get("original_basis"))
            if explain:print("版本 3 分项原记录。所选配置的适用条件见下方释义。")
            show_item(pos,x,True)
            if explain:
                from global_lookup import show_binding
                from global_named import joined
                g=doc["global"]
                if "naming" in g and not getattr(args,"basis",False):g=joined(g)
                show_binding(g,args.id,args.profile)
            for cid in pos["readings"]:
                case=cases[cid]
                intersects=any(x["id"] in h["items"] for h in case["anchor_hits"])
                print("  "+("与短引相交" if intersects else "同行校读")+"　"+cid+"　"+case["issue"])
                if args.detail:show_case(case,locs,fs,True)
            print("  同处问题　"+"、".join(pos["findings"]+pos["table_uses"]))
            print("  分项通用证明　"+"、".join(research["semantics"]["proofs"]))
            return 1
        if args.id not in fs:return 0
        for item in reviews:
            if args.id in item["originals"]:
                print("对应校读　"+item["decision"]+"　"+item["reading"])
                print(fs[item["reading"]]["result"])
        show_finding(fs[args.id],locs,True)
        return 1
    if args.proof and args.proof in research.get("semantics",{}).get("proofs",[]):
        n=sum(len(p["items"]) for p in locs.values())
        print(f"分项通用定理 {args.proof}。逐项检查共 {n} 项，各定理另有适用前提。")
        return 1
    if args.proof and args.proof in research.get("contrasts",{}).get("proofs",[]):
        for pair in research["contrasts"]["pairs"]:
            print(pair["negative"],pair["other"],"限定字面相容" if pair["joint_literals"] else "显式条件相斥")
        return len(research["contrasts"]["pairs"])
    if args.proof and "global" in doc and (args.proof.startswith(("MedicalHarness.Global.","MedicalHarness.Unified.")) or
            args.proof.startswith("MedicalHarness.SemanticAudit.") or args.detail):
        sig=doc["global"]["signatures"].get(args.proof)
        if sig:
            print(args.proof,sig["file"]+"#L"+str(sig["line"]))
            print(sig["signature"])
            entry=doc["global"].get("dependencies",{}).get(args.proof)
            if entry:
                print("  公理　"+("、".join(entry["axioms"]) or "无依赖"))
                print("  证明项中可见的项目声明　"+("、".join(entry["uses"]) or "无"))
                if args.detail:
                    print("  Lean 类型　"+entry["type"])
                    for dep in entry["uses"]:
                        at=doc["global"]["signatures"][dep]
                        print("  "+dep+"　"+at["file"]+"#L"+str(at["line"]))
            if not any(args.proof in f["proofs"] for f in fs.values()):return 1
    if args.proof: hits=[f for f in fs.values() if args.proof in f["proofs"]]
    elif args.batch: hits=[f for f in fs.values() if f["id"].split(".")[0]==args.batch]
    else:
        text=args.term
        relevant={k for c in cases.values() if text in json.dumps(c,ensure_ascii=False) for k in c["keys"]}
        keys=relevant|{key for key,r in locs.items() if text in r["text"] or text in r["chapter"] or
                       any(text in x[field] for x in r.get("items",[]) for field in ("subject","object","note"))}
        hits=[f for f in fs.values() if text in f["question"] or text in f["result"] or
              any(text in p for p in f["premises"]) or reference_keys(f)&keys or
              text in json.dumps(f["data"],ensure_ascii=False)]
    for f in hits:show_finding(f,locs,args.detail)
    return len(hits)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    arg=parser.add_mutually_exclusive_group(required=True)
    arg.add_argument("--arithmetic",action="store_true",help="查看校勘后采用的计算值、异读及余疑")
    arg.add_argument("--unresolved",action="store_true",help="列出未能裁定的文献问题")
    arg.add_argument("--global-overview",action="store_true",help="分开查看三项覆盖及配置的可达结果")
    arg.add_argument("--binding",help="查看分项绑定、条件、例外、出处与实际约束")
    arg.add_argument("--global-case",help="查看具名输入的共同模型或反证")
    arg.add_argument("--law",type=int,help="查看本次导出中给定序号的约束")
    arg.add_argument("--core",type=int,help="按本次导出中的序号回查归约基础表的逐支极小反证")
    arg.add_argument("--group",type=int,help="按完整语义组查极小反证、引文及逐撤见证")
    arg.add_argument("--boundary",type=int,help="固定全部生效约束时的极小输入及逐撤见证")
    parser.add_argument("--omit",type=int,help="核对 --boundary 或 --group 的一个撤项位置，从零起")
    arg.add_argument("--state",help="有据联合的同一状态查询，给出‘列表’可查全部试例")
    arg.add_argument("--visit",help="补同一受诊者背景后的前件试验，如 WB02B.19@1 或 仅受诊")
    arg.add_argument("--pulse",help="八项脉候假设的子集，如 H2,H8 或 0 到 255")
    parser.add_argument("--background",default="open",choices=("open","projection","retained","reexamined",
        "same_label","qualified","without_alignment","dry_float","rapid_only","all"),help="脉候比较背景")
    arg.add_argument("--sufficient",help="查询极小充分输入，给出‘列表’可查已核验的目标")
    parser.add_argument("--patient",action="store_true",help="固定受诊者身份，边界号沿用全表投影前下标")
    parser.add_argument("--basis",action="store_true",help="回查同书命名归约所用的基础表 R。逐支 --core 本来就在该表内")
    arg.add_argument("--coverage",help="分书或批号的三类覆盖，例如 JG 或 JG17B")
    parser.add_argument("--profile",choices=("original","adopted","joint","strict"),default="joint",
                        help="底本原读、采用读法、有据联合或强统一试验")
    for key,hint in [("id","问题、行、分项或校读标识"),("batch","批号，如 SW02"),
                     ("item","按原句或分项语义检索"),("reading","检索校读、采用读法或文献短引"),
                     ("line","分书名和底本行号，如 素问:56"),("proof","完整定理名"),
                     ("herb","药名或分项原词、简体显示名"),("term","在问题、结论、前提和原文中检索")]:
        arg.add_argument("--"+key,help=hint)
    parser.add_argument("--detail",action="store_true",help="同时输出每题的依据、定理与计算结果")
    args=parser.parse_args()
    if args.patient and args.sufficient is None and (args.boundary is None or args.basis):
        parser.error("--patient 配合 --sufficient 或完整表的 --boundary 使用")
    if args.omit is not None and args.group is None and args.boundary is None:
        parser.error("--omit 配合 --group 或 --boundary 使用")
    if args.profile!="joint" and (args.sufficient or args.state or args.pulse):
        parser.error("这项试验以有据联合为基础，其他读法可用 --global-case、--visit、--group 对照")
    try:
        count=lookup(read_document(),args)
    except ValueError as e:
        parser.error(str(e))
    if not count:
        parser.exit(1,"没有匹配的记录。检索未命中不能用作否定证据。\n")

if __name__=="__main__":
    main()
