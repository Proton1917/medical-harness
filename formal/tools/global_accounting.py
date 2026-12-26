"""分项、命题、联合检验三个分母。按原分批顺序增量加入；末次仍重建完整闭包。"""
from collections import Counter, defaultdict, deque
from global_math import CONFIGS, BOOKS, VARIABLES, ASSERT, QUERY, freeze, normal_forms, PAIRED
from global_ledger import require
from global_choices import ACTIVE,OPEN
from global_closure import accepted


def status(cite,n):
    chosen=cite["use"]
    return chosen if isinstance(chosen,str) else chosen[n]


def syntactic(f):
    """只检查表达结构。不能用它单独判定中文是否已经充分释读。"""
    require(f["frame"] in VARIABLES and f["predicate"].isascii() and
            f["predicate"].isidentifier() and f["args"] is not None,f)
    require(f["quantifier"] in ("instance","forall","exists","definition","count","query","unspecified"),
            f["quantifier"])
    for field in ("subject","object"):
        arg=f[field]
        require(len(arg)==2 and all(isinstance(t,str) and t for t in arg),arg)
    if f["time"]:require(f["time"].get("op"),f["time"])
    for op in ("when","unless"):
        require(normal_forms(f[op],op=="unless"),(op,f))
    if "quantity" in f["args"] and (q:=f["args"]["quantity"]):
        for unit in q.get("terms",[q]):
            if "numerator" in unit:
                require(unit["dimension"] and unit["unit"] and type(unit["numerator"]) is int and
                        type(unit["denominator"]) is int and unit["denominator"]>0,unit)
    return True


def obligation(cite,it,form):
    # 编排和问句保留询问对象及所在论证。存在具体论断的原引仍进入实质分母。
    if it["mode"] in ("设问","语境"):
        if form["args"].get("substantive_context"):
            require(set(form["args"])-{"substantive_context","arguments","time_role"},it["id"])
            return "bound"
        return "reference"
    if it["layer"]=="目录" or (cite["kind"]=="记载" and cite["domain"]=="文献" and
         it["relation"] in ("条号","篇次","参看","篇名","署名","标题","回指","原称","卷次","目录所属","出典","书名")):
        return "reference"
    # 缺口以实际参数为据，无法补出的对应、药列或名单不能算成完整医学命题。
    if it["mode"]=="待考":
        return "partial"
    if cite.get("gap"):
        return "partial"
    if form["args"].get("antecedent_required") and "complement_of" not in form["args"] and not form["args"].get("discussion"):
        return "partial"
    return "bound"


def bind_pending(research,forms,citations,items):
    partial={}
    for case in research["readings"]:
        if case["decision"]!="未决":continue
        cid=case["id"]
        for loc in case["keys"]:
            partial[loc]=cid
    for f in forms:syntactic(f)
    for k,c in citations.items():
        f=forms[c["formula"]]
        item=items[k]
        c["math"]=obligation(c,item,f)
        if item["mode"]=="待考":
            case=partial[k.split("@")[0]]
            c["variable"]=case
            if c["math"]=="partial":
                c["gap"]=c.get("gap") or c.get("limit") or "缺少确定该项参数的书证。"
        if c["math"]=="partial" and "gap" not in c:
            c["gap"]=c.get("limit","原句的作用对象尚未确定。")


def apply_models(citations,models,signatures):
    """仅在未定量得到可执行表达和相反扩展后，将其计入有条件的数学表示。
    书证缺口另列。已知部分被约束，未知量既不作为已知，也不由固定常数代填。
    """
    for k,cell in models["items"].items():
        c=citations[k]
        cid=cell["case"]
        case=models["cases"][cid]
        require(c["variable"]==cid and case["items"][cell["position"]]==k and
             case["yes"]!=case["no"] and case["identified"] is False and cell["arguments"]
             and cell["operator"] and cell["proof"] in signatures and cell["unknown"],k)
        if case["expression"]=="部分函数":
            require("proposition" in cell and case["yes"] and case["no"],k)
        else:
            require(case["comparisons"] and
                all(case["choices"][case[n]]["goal"]==v for n,v in (("yes",True),("no",False))),k)
        c.update(math="variable",alternatives=case["parameter"],open_proof=cell["proof"],
                 unresolved=c.pop("gap",case["evidence_limit"]))


def measure(keys, citation, program, profiles):
    classes=Counter(citation[k]["math"] for k in keys)
    records=[citation[k] for k in keys]
    n=len(records)
    counters={}
    for p,config in enumerate(CONFIGS):
        mask=1<<p
        on={k for k in keys if status(citation[k],p) in ACTIVE}
        laws={j for k in on for j in citation[k].get("laws",[])
              if mask & program["laws"][j][3].get(k,0)}
        seen={k for j in laws for k,bits in program["laws"][j][3].items() if bits&mask and k in on}
        require(seen==on,("分项送验缺失",config,sorted(on-seen)[:5]))
        require(laws<=profiles[config]["checked_set"],"分项未实际送验")
        counters[config]=dict(required=len(on),submitted=len(seen),laws=len(laws),
                unreachable=len(laws & profiles[config]["dead_set"]),
                inactive=dict(Counter(status(citation[k],p) for k in keys if k not in on)))
    return dict(source=n,reference=classes["reference"],substantive=n-classes["reference"],
                mathematical=classes["bound"]+classes["variable"],variable=classes["variable"],
                partial=classes["partial"],formulae=len({c["formula"] for c in records}),
                inactive_v3=sum("purpose" in c for c in records),
                active_v3=sum("purpose" not in c for c in records),profiles=counters)


def accounts(research,citation,program,profiles):
    parts=defaultdict(list)
    for p in research["locations"]:
        parts[p["batch"]].extend(x["id"] for x in p["items"])
    keys=list(citation)
    check={name:dict(checked_set=set(x["active"]),dead_set=set(x["unreachable"])) for name,x in profiles.items()}
    batches={k:measure(ids,citation,program,check) for k,ids in parts.items()}
    books={b:measure([k for k in keys if k.startswith(b)],citation,program,check) for b in BOOKS}
    all_items=measure(keys,citation,program,check)
    require(len(batches)==213 and all_items["source"]==58051,"分批总数")
    return dict(total=all_items,batches=batches,books=books,
                unresolved=[k for k in keys if citation[k]["math"]=="variable"],
                missing=[k for k in keys if citation[k]["math"]=="partial"])


def incremental(program,links,batches,solution):
    """每加入一批只重放新增规则及其下游，其他批的全部已知事实原样保留。"""
    order={b:i for i,b in enumerate(batches)}
    waiting=defaultdict(list)
    def rank(k):
        return order[k.split(".")[0]]
    origins={"link/"+item["id"]:item["sources"] for item in links}
    origins.update({"shared/"+name:item["sites"] for name,item in program["shared"].items()})
    origins.update({"options/"+row["source"]:[row["source"]] for row in program["options"]})
    for edge in program["sequences"]:
        a,b=edge["first"],edge["second"]
        origins["chain/"+a+"~"+b]=[a,b]
    for j in solution["active"]:
        _,_,role,refs=program["laws"][j]
        times=[]
        for k,bits in refs.items():
            if not bits&4:continue
            if k in origins:times.append(max(map(rank,origins[k])))
            elif "@" in k:times.append(rank(k))
            else:times.append(0)
        require(times,("没有启用依据",j))
        waiting[min(times)].append(j)
    known,fan=defaultdict(set),defaultdict(list)
    for i,facts in enumerate(program["inputs"]):
        for a in facts:known[a].add(i)
    bad=set()
    progress={}
    count=0
    for t,b in enumerate(order):
        queue=deque(waiting[t])
        before=len(bad)
        count+=len(queue)
        updated=0
        for j in queue:
            for a in program["laws"][j][0]:fan[a].append(j)
        while queue:
            j=queue.popleft()
            body,y,*_=program["laws"][j]
            sets=sorted([known[a] for a in body],key=len)
            reach=sets[0].intersection(*sets[1:])
            if not y:
                bad.update(reach)
            elif not reach<=known[y]:
                inc=reach-known[y]
                known[y].update(inc)
                if -y in known:bad.update(inc & known[-y])
                updated+=len(inc)
                queue.extend(fan[y])
        progress[b]=dict(added=len(waiting[t]),total=count,inferences=updated,
                         new_inconsistent_inputs=len(bad)-before)
    require(bad=={r["input"] for r in solution["bad"]} and count==len(solution["active"]),
            "增量和总检的冲突输入不同")
    for i,model in enumerate(solution["model"]):
        if i not in bad:require(all(i in known[a] for a in model),"增量漏推")
    require(sum(len(m) for m in solution["model"])==sum(len(xs-bad) for xs in known.values()),
            "增量额外推断")
    return progress
