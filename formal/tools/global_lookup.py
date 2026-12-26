"""只读回正式导出的模型、命题和证书。记录号是本次文件内的地址。"""
import json

from global_math import CONFIGS
from global_accounting import status


def pretty(t):
    return json.dumps(t,ensure_ascii=False,separators=(",",":"))


def literal(p,n):
    return ("明否 " if n<0 else "")+pretty(p["atoms"][abs(n)]) if n else "不相容"


def line_key(g,j):
    _,_,op,refs=g["program"]["laws"][j]
    return f"{j}　{op}　"+"、".join(refs)


def show_law(g,j,profile="joint"):
    p=g["program"]
    needs,result,_,origin=p["laws"][j]
    mask=1<<CONFIGS.index(profile)
    on=[k for k,m in origin.items() if m&mask]
    print("  约束",line_key(g,j))
    print("  "+" 且 ".join(literal(p,x)for x in needs)+" ⇒ "+literal(p,result))
    print("  本配置依据　"+("、".join(on) if on else "停用"))
    if on and j in g["profiles"][profile]["unreachable"]:
        print("  本分支前件在此配置的局部闭包中已相冲。")
    elif on and "clinical" in g and j in g["clinical"]["profiles"][profile]["summary"]["added"]:
        print("  单看本条输入可行，补上同一受诊者背景后相冲。")
    return 1


def show_binding(g,key,profile):
    n=CONFIGS.index(profile)
    link=g["citations"][key]
    form=g["formulae"][link["formula"]]
    branch=g["parameters"].get(key,{})
    choice="original" if n==0 else "selected"
    effective=branch.get(choice,form)
    ref=f'parameters[{key}].{choice}' if choice in branch else f'formulae[{link["formula"]}]'
    print(f'  数学表达 {ref}　{link["kind"]} · {link["domain"]} · {link["role"]}')
    print(f'  {g["configurations"][profile]}　{status(link,n)}　{pretty(effective)}')
    if n==0 and "original" in branch:
        if link.get("original_basis"):print("  原读依据　"+link["original_basis"])
        if link.get("basis"):print("  采用读法对照　"+link["basis"])
    elif link.get("basis"):print("  释义依据　"+link["basis"])
    if link.get("joint"):print("  同组分项　"+"、".join(link["joint"]))
    gap=link.get("original_gap" if n==0 and "original" in branch else "gap")
    if gap:print("  仍缺　"+gap)
    elif link.get("limit"):print("  适用限度　"+link["limit"])
    if link.get("variable"):
        print("  未决变量　"+link["variable"]+"　"+pretty(g["open_readings"][link["variable"]]))
    for j in link.get("laws",[]):show_law(g,j,profile)
    for rel in g["correspondence_index"].get(key,()):
        row=next(r for r in g["correspondences"] if r["id"]==rel)
        print("  对应　",rel,"　",row.get("authority",row["scope"]))
        if row["law"] not in link.get("laws",[]):show_law(g,row["law"],profile)
    return 1


def overview(g,profile):
    result=g["profiles"][profile]
    stats=g["ledger"]["total"]
    meta=g["joint_witness"]["profiles"][profile]
    clinical=g["clinical"]["profiles"][profile]["summary"]
    print(g["configurations"][profile])
    print(f"原文回指 {stats['source']}，实质分项 {stats['substantive']}，数学表达 {stats['mathematical']}，"
          f"含未决变量 {stats['variable']}，仍缺表达 {stats['partial']}。")
    print("送验统计　"+pretty(stats["profiles"][profile]))
    print(f"逐条回代 {result['checked']} 条，预定非空与共存输入 {meta['cases']} 个。")
    if meta["overall"]=="model":
        print(f"有共同模型。按临床同诊范围，前件可达 {meta['reachable']}/{result['branches']}。")
    else:
        print(f"整体不相容。仅逐列看前件可达 {meta['local_reachable']}/{result['branches']}，不能作全局推论。")
    print(f"只以原前件计算可达 {result['reachable']} 支，另有 {len(clinical['added'])} 支在同诊时受阻。")
    if "label_boundaries" in g and "offset" in g:
        full=g["label_boundaries"]["profiles"][profile]["summary"]
        print(f"固定全部规则有 {full['minimal']} 个极小输入，逐项撤除 {full['deletions']} 次。"
              f"固定同一受诊者后有 {full['patient']} 个极小额外输入。")
    if "families" in g and "offset" in g:
        x=g["families"]["profiles"][profile]["summary"]
        y=g["families"]["ledger"][profile]
        print(f"整组可撤时有 {x['minimal']} 个极小组合，逐删位置 {x['deletions']} 个。"
              f"所涉及组共回指 {len(y['items'])} 个分项、{len(y['locations'])} 处原文。")
    else:
        summary=g["disputes"]["profiles"][profile]
        print(f"命名归约的基础表保留 {len(summary['goals'])} 类目标、{len(summary['index'])} 个极小语义组，"
              f"涉及 {len(summary['items'])} 个分项，不等于古籍差错数。")
    print("并非全部允许输入都能补全。保留反例　"+pretty(meta["uniform_counterexample"]))
    print("  input 是原始输入号，core 是基础表 R 的逐支反证号，可用 --core 回查。")
    return 1


def visit(g,case,profile,detail):
    from global_queries import _decode
    p=g["program"]
    data=g["clinical"]["profiles"][profile]
    plan=g["profiles"][profile]
    index={r:i for i,r in enumerate(data["columns"])}
    if case=="列表":
        print("　".join(data["named"]))
        return 1
    if case in data["named"]:slots=[data["named"][case]]
    elif case in g["citations"]:
        addresses={tuple(xs):i for i,xs in enumerate(p["inputs"])}
        slots=[]
        for j in g["citations"][case].get("laws",[]):
            body,_,role,src=p["laws"][j]
            if not src[case]&(1<<CONFIGS.index(profile)) or role not in ("direct","record","existence","embedded","subclaim"):continue
            col=addresses[tuple(body)]
            if col in index and index[col] not in slots:slots.append(index[col])
    elif case.isdecimal() and int(case) in index:slots=[index[int(case)]]
    else:return 0
    bad={r["input"]:r for r in data["bad"]}
    print(g["configurations"][profile]+"　同一受诊者　"+case)
    if g["joint_witness"]["profiles"][profile]["overall"]!="model":
        print("整套配置无模型，只回查本行。")
    for i in slots:
        if i<len(data["columns"]):
            col=data["columns"][i]
            given=set(p["inputs"][col])|{data["topic"]}
            prior=set(plan["model"][col])
        else:
            given=set(data["extra"][i-len(data["columns"])])-set(data["common"])
            prior=set()
        print(f"  试验 {i}　"+_decode(p,sorted(given,key=abs)))
        if i in bad:
            print("  此输入不相容。")
            for j in bad[i]["derivation"]:show_law(g,j,profile)
            for mode,j in bad[i]["reason"]:
                if mode=="denial":show_law(g,j,profile)
                else:print("  肯否同给　"+literal(p,j))
        else:
            model=prior|set(data["deltas"][i])|set(data["common"])
            print("  存在相容补全　"+_decode(p,sorted(model if detail else model-given-set(data["common"]),key=abs)))
            print("  析取的示例取值不表示该支必然。")
    return len(slots)


def inspect_global(args,doc):
    from global_queries import binding,group,pulse,state,sufficient,full_boundary,full_group
    from global_named import joined
    g=doc["global"]
    profile=args.profile
    if "naming" in g:
        if args.core is not None or getattr(args,"basis",False):
            print("命名归约的基础表 R。完整表固定规则下的反证见 --boundary。")
        else:
            g=joined(g)
            doc=dict(doc,**{"global":g})
            if args.boundary is not None:
                return full_boundary(doc,profile,args.boundary,args.detail,args.omit,args.patient)
            if args.group is not None:
                return full_group(doc,profile,args.group,args.detail,args.omit)
    if args.global_overview:return overview(g,profile)
    if getattr(args,"pulse",None) is not None:return pulse(g,args.pulse,args.background,args.detail)
    if getattr(args,"state",None):return state(doc,args.state,args.detail)
    if getattr(args,"visit",None):return visit(g,args.visit,profile,args.detail)
    if getattr(args,"sufficient",None):return sufficient(g,args.sufficient,args.patient,args.detail)
    if getattr(args,"coverage",None):
        name=args.coverage
        total=g["ledger"]
        info=total["books"].get(name,total["batches"].get(name))
        if not info:return 0
        print(f"{name}　回指 {info['source']}，实质 {info['substantive']}，数学表达 {info['mathematical']}，"
              f"未决变量 {info['variable']}，仍缺 {info['partial']}，去重式 {info['formulae']}。")
        print(g["configurations"][profile],pretty(info["profiles"][profile]))
        if name in g["progress"]:print("  本批增量　"+pretty(g["progress"][name]))
        return 1
    for key,kind in (("group","group"),("boundary","input"),("core","branch")):
        i=getattr(args,key,None)
        if i is not None:return group(doc,profile,i,kind,args.detail,getattr(args,"omit",None))
    if args.binding:return binding(doc,args.binding,profile,args.detail)
    p=g["program"]
    run=g["profiles"][profile]
    if args.law is not None:
        return show_law(g,args.law,profile) if 0<=args.law<len(p["laws"]) else 0
    if args.global_case:
        case=args.global_case
        idx=p["named"].get(case,int(case) if case.isdecimal() else None)
        if idx is None or idx>=len(p["inputs"]):return 0
        print(g["configurations"][profile],"输入",case,"　",idx)
        inputs=p["inputs"][idx]
        print("  证据　"+"、".join(literal(p,n) for n in inputs))
        bad=next((m for m in run["bad"] if m["input"]==idx),None)
        if bad:
            print("  前提矛盾。反证回放如下。")
            for j in bad["derivation"]:show_law(g,j,profile)
            for typ,j in bad["reason"]:
                if typ=="denial":show_law(g,j,profile)
                else:print("  同时具有正反判断",literal(p,j))
        else:
            if run["impossible"]:print("  共有非空要求不相容，以下只显示这一输入的局部模型。")
            reached=set(run["model"][idx])
            print("  同一赋值下闭包大小",len(reached),"。未列出的事实保持未知。",sep="")
            if case.startswith(("JG17B.17@18/","JG17A.60@11/")):
                case_key=case.split("/")[0]
                stops=[p["laws"][j][1] for j in g["citations"][case_key]["laws"]]
                print("  按此方后判断　"+("须停后服" if any(v in reached for v in stops) else "前提不足，不能反推继续服用"))
            if args.detail:
                for j in run["active"]:
                    a,b,_,_=p["laws"][j]
                    if b in reached and reached.issuperset(a):show_law(g,j,profile)
            else:
                for n in sorted(reached-set(inputs)):print("  推得　"+literal(p,n))
        return 1
    return 0
