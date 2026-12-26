"""逐项复核显式排除与原同需项。固定配置后才查询，不把缺记当作明否。
撤证所指是一个有符号的前件。给齐的临床资料均是逻辑试验，未认定实际患者有这些症候。
"""
from collections import Counter,defaultdict
from itertools import product
from global_ledger import require
from global_math import CONFIGS,freeze,normal_forms
from global_program import circumstances,ordered_codes,subclaims
from global_conflicts import legal,relevant
from global_closure import consequences
from global_solver_trials import _solve,_audit

_LEAN="MedicalHarness.Global.Interpretation.Exclusions."
_PROOFS=[_LEAN+x for x in ("deny_both","deny_either","three_exceptions","separate",
                 "thirst_scope","missing_branch","other_source","not_necessary","supplement","restored")]
_PRIMARY={"direct","existence","record","subclaim"}
_CLOSED={"record","quotation","report","parameter"}


def _read(g,k,n):
    c=g["citations"][k]
    return g["parameters"].get(k,{}).get("original" if not n else "selected",g["formulae"][c["formula"]])


def _evidence(tree,negative=False):
    """每项给出所需证据的集合族。否定的作用域逐节点翻转。"""
    if type(tree) is str:return {frozenset([(tree,not negative)])}
    op,*children=tree
    if op=="not":
        require(len(children)==1,tree)
        return _evidence(children[0],not negative)
    require(op in ("and","or"),tree)
    parts=[_evidence(c,negative) for c in children]
    if (op=="or")==negative:
        family={frozenset()}
        for sub in parts:family={x|y for x in family for y in sub}
        return family
    return set().union(*parts)


def _shape(tree,negative=False):
    expected=_evidence(tree,negative)
    require(expected=={frozenset(branch) for branch in normal_forms(tree,negative)},
            ("例外与明否展开方向不符",tree))
    return expected


def _codes(g):
    return {freeze(a):i for i,a in enumerate(g["program"]["atoms"]) if i}


def _compiled(k,f,codes):
    return {ordered_codes([codes[freeze(term)]*(1 if pos else -1) for term,pos in row])
            for row in circumstances(k,f)}


def _paths(g,k,n):
    c=g["citations"][k]
    laws=g["program"]["laws"]
    return [j for j in c.get("laws",()) if laws[j][2] in _PRIMARY and laws[j][3].get(k,0)&(1<<n)]


def _status(c,n):
    return c["use"] if isinstance(c["use"],str) else c["use"][n]


def _registry(g,research,codes):
    p=g["program"]
    laws=p["laws"]
    sources={it["id"]:it for line in research["locations"] for it in line["items"]}
    raw={k for k,x in sources.items() if x["exceptions"]}
    pool=set(raw)
    for k,c in g["citations"].items():
        choices=[g["formulae"][c["formula"]],*g["parameters"].get(k,{}).values()]
        if any(f["unless"]!=["or"] or any(not sign for row in _evidence(f["when"])
                for _,sign in row) for f in choices) or any(any(x<0 for x in laws[j][0])
                for j in c.get("laws",()) if laws[j][2] in _PRIMARY):
            pool.add(k)
    refs={}
    profiles={}
    selected=defaultdict(set)
    for n,cfg in enumerate(CONFIGS):
        enabled=set(g["profiles"][cfg]["active"])
        summary=Counter()
        for k in sorted(pool):
            f=_read(g,k,n)
            ids=_paths(g,k,n)
            status=_status(g["citations"][k],n)
            explicit=f["unless"]!=["or"]
            if explicit:summary["unless"]+=1
            if any(x<0 for j in ids for x in laws[j][0]):summary["signed"]+=1
            if k in raw and not explicit:summary["moved"]+=1
            if k not in refs:
                refs[k]=dict(raw=sources[k]["exceptions"],formula=g["citations"][k]["formula"],
                             bindings=[])
            meaning="parameter" if status=="parameter" else "reference" if not ids else "active"
            if status in ("record","report"):meaning=status
            paths=[]
            require(set(ids)<=enabled,("出现停用分支",cfg,k))
            compiled=set()
            extra=set()
            for expr in [f,*subclaims(f)]:
                positive=_shape(expr["when"])
                negative=_shape(expr["unless"],True)
                if not ids or status=="parameter":continue
                # 从原式逐支展开后再交还公共的术语与主体绑定，不改变例外中否定的本来方向。
                for yes,no in product(positive,negative):
                    terms=[w if sign else ["not",w] for w,sign in sorted(yes|no)]
                    compiled.update(_compiled(k,dict(expr,when=["and",*terms],unless=["or"]),codes))
                if expr["unless"]!=["or"]:
                    prefix=dict(expr,when=["and"])
                    heads=set().union(*_compiled(k,prefix,codes))
                    fixed=set().union(*_compiled(k,dict(prefix,unless=["or"]),codes))
                    extra.update(heads-fixed)
            if ids and status!="parameter":
                require(compiled=={tuple(laws[j][0]) for j in ids},("从原读重建例外规则失败",cfg,k))
                for j in ids:
                    marked=[x for x in laws[j][0] if x<0 or x in extra]
                    if marked:
                        paths.append([j,marked])
                        if cfg=="joint" and status not in _CLOSED:
                            for x in marked:selected[j,x].add(k)
            record=[meaning,ids,paths,explicit]
            old=next((x for x in refs[k]["bindings"] if x[1:]==record),None)
            if old:old[0]|=1<<n
            else:refs[k]["bindings"].append([1<<n,*record])
            summary[meaning]+=1
        profiles[cfg]=dict(summary)
    return refs,profiles,selected


def _thirst(g,codes):
    drink=codes["observed","渴欲饮水"]
    thirst=codes["observed","thirst"]
    active=g["profiles"]["joint"]["active"]
    links=[j for j in active if "link/observation.thirst" in g["program"]["laws"][j][3]]
    for j in links:
        need,y=g["program"]["laws"][j][:2]
        require(need==[drink] and y==thirst,("渴欲饮水投影的实参变化",j))
    return links


def _examples(g,codes,add):
    p=g["program"]
    def ids(k):return _paths(g,k,2)
    def test(k,terms):
        js=ids(k)
        require(js,("无活动实例",k))
        controls=[]
        for need in sorted({tuple(x for x in p["laws"][j][0] if abs(x) not in terms) for j in js}):
            trials=[]
            for state in product((-1,0,1),repeat=len(terms)):
                facts=[*need,*[x*v for x,v in zip(terms,state) if v]]
                number=add(facts)
                hit=[j for j in js if set(p["laws"][j][0])<=set(facts)]
                if k.startswith("WB02A.3@"):expected=all(x<0 for x in state)
                elif k=="WB01D.41@2":expected=state[0]<0
                else:expected=any(x<0 for x in state)
                require(bool(hit)==expected,("例外合取或析取方向变化",k,state))
                trials.append([list(state),number,hit])
            controls.append(dict(fixed=list(need),trials=trials))
        return dict(atoms=terms,laws=js,groups=controls)
    result={}
    for j in range(1,6):
        k=f"WB02A.3@{j}"
        f=_read(g,k,2)
        require(f["unless"]==["or","暑温","湿温","温疟"],k)
        result[k]=test(k,[codes["class","WB",x] for x in f["unless"][1:]])
    k="WB01D.41@2"
    require(_read(g,k,2)["unless"]==["or","舌白滑"],k)
    result[k]=test(k,[codes["observed","舌白滑"]])
    k="SH08D.3@1"
    require(_read(g,k,2)["unless"]==["and","汗出多","渴"],k)
    result[k]=test(k,[codes["observed","汗出多"],codes["observed","thirst"]])
    # 用上焦第三十条的首支或次支所见先推手厥阴暑温，再比较舌白滑肯否。
    entry=ids("WB01D.41@1")
    issued=ids("WB01D.41@2")
    white=codes["observed","舌白滑"]
    via=[]
    for j in entry:
        fixed=p["laws"][j][0]
        require(white not in fixed and -white not in fixed and
                codes["scope","手厥阴暑温"] not in fixed,"方证入口重复给出诊断")
        via.append(dict(source_law=j,fixed=list(fixed),
                        trials=[[[v],add(fixed+([v*white] if v else [])),[]] for v in (-1,0,1)]))
    result["WB01D.41@1"]=dict(atoms=[white],laws=issued,groups=via)
    return result


def _supplements(g,selected,add):
    """补证仅从已有同一主语、同一时间和作用域的其它规则取得。
    逐项尝试所有符合该条件的已编码路径，不认定别处前件一定能同见。
    """
    p=g["program"]
    laws=p["laws"]
    scope=defaultdict(set)
    for k,c in g["citations"].items():
        if _status(c,2) in _CLOSED:continue
        for j in _paths(g,k,2):
            f=_read(g,k,2)
            key=(tuple(f["subject"]),f["frame"],f.get("recipe"),freeze(f["time"]),f.get("time_role"))
            scope[laws[j][1],key].add(j)
    trials=[]
    for (j,x),sources in sorted(selected.items()):
        body,head=laws[j][:2]
        rest=set(body)-{x}
        related=set()
        for k in sources:
            f=_read(g,k,2)
            key=(tuple(f["subject"]),f["frame"],f.get("recipe"),freeze(f["time"]),f.get("time_role"))
            related.update(scope[head,key])
        extras=[]
        for other in sorted(related-{j}):
            need=set(laws[other][0])
            if x in need or -x in need or head in need or need<=rest:continue
            if legal(p["atoms"],rest|need):
                extras.append([other,add(rest|need)])
        trials.append(dict(law=j,required=x,sources=sorted(sources),base=add(body),omit=add(rest),
                           reverse=add(rest|{-x}),supplement=extras))
    return trials


def _plan(g,codes,selected):
    shared=g["instantiation"]["profiles"]["joint"]["shared"]["forced_or_selected"]
    ids={}
    def add(xs):
        key=ordered_codes([*xs,*shared])
        if key not in ids:ids[key]=len(ids)
        return ids[key]
    trials=_supplements(g,selected,add)
    focus=_examples(g,codes,add)
    # 从实际候选前件出发的补充试验。阳性假设只用于询问该模型能否扩展，
    # 不写回原临床观察，也不把否侧等同于“已有明否记录”。
    pairs=set()
    for row in trials:
        pairs.update((row["law"],row[key]) for key in ("base","omit","reverse"))
        pairs.update((row["law"],idx) for _,idx in row["supplement"])
    for sample in focus.values():
        pairs.update((j,i) for j in sample["laws"] for r in sample["groups"] for _,i,_ in r["trials"])
    inputs=list(ids)
    queries=[]
    for j,i in sorted(pairs):
        y=g["program"]["laws"][j][1]
        queries.append([j,i,add([*inputs[i],y])])
    return dict(inputs=[list(x) for x in ids],tests=trials,focus=focus,queries=queries)


def _trace(laws,fired,inputs,goal):
    # 独立从初始证据开始。不能用循环命中代替推导。
    facts=set(inputs)
    used=[]
    while goal not in facts:
        size=len(facts)
        for j in fired:
            need,y=laws[j][:2]
            if y and y not in facts and facts.issuperset(need):
                facts.add(y)
                used.append(j)
        require(len(facts)>size,"循环或缺少正向起点")
    required={goal}
    path=[]
    for j in reversed(used):
        need,y=laws[j][:2]
        if y in required:
            required.remove(y)
            required.update(need)
            path.append(j)
    require(required<=set(inputs),"推导没有回到初始证据")
    return path[::-1]


def _judge(p,active,plan):
    laws=p["laws"]
    inputs=plan["inputs"]
    solved=_solve(p,active,inputs)
    live,hits,failed=consequences(laws,active,inputs)
    producers=defaultdict(list)
    fired=defaultdict(list)
    for j in active:
        if laws[j][1]:
            producers[laws[j][1]].append(j)
            for i in hits[j]:fired[i].append(j)
    results=[]
    traces=[]
    for j,i,positive in plan["queries"]:
        need,goal=laws[j][:2]
        local=set(inputs[i]).issuperset(need)
        if i in failed:
            results.append([local,None,"input_conflict",[],None])
            continue
        ready=i in hits[j]
        from_elsewhere=[]
        if i in live[goal]:
            status="derived"
            require(goal not in inputs[i],"查询目标误作输入")
            traces.append([len(results),_trace(laws,fired[i],inputs[i],goal)])
            require(positive not in failed,("已证目标与肯定补值冲突",i))
            if not ready:
                from_elsewhere=[z for z in producers[goal] if i in hits[z]]
                require(goal in inputs[i] or from_elsewhere,("结论无推导依据",i,j))
        elif goal in solved["model"][i]:
            # 一个选择见证只能证明能成立。不能由选择了某项反推它在所有模型中成立。
            status="selected_only"
        else:
            status="excluded" if positive in failed else "both"
        require(not local or ready and status=="derived",("触发未回代到目标",j))
        results.append([local,ready,status,from_elsewhere,i in live[-goal]])
    solved["results"]=results
    solved["traces"]=traces
    return solved


def _summary(plan,solved):
    answers={(j,i):r for (j,i,_),r in zip(plan["queries"],solved["results"])}
    kinds=Counter()
    for row in plan["tests"]:
        j=row["law"]
        base=answers[j,row["base"]]
        if base[2]=="input_conflict":
            kinds["blocked_base"]+=1
        else:
            kinds["admissible_base"]+=1
        for name in ("omit","reverse"):
            result=answers[j,row[name]]
            require(not result[0],("本项输入未实际撤证或反转",row))
            kinds[name+"_"+result[2]]+=1
            if result[2]=="derived":
                kinds[name+("_restored" if result[1] else "_other_path")]+=1
        for other,i in row["supplement"]:
            result=answers[j,i]
            kinds["supplement_"+result[2]]+=1
            if result[2]!="input_conflict":
                require(result[2]=="derived" and (result[1] or other in result[3]),("补证路径断裂",j,other))
                if not result[1]:kinds["supplement_other_path"]+=1
    return dict(kinds)


def _audit_counts(plan,solved,outside):
    # 成对比较时先按给定输入域再分基础相容性，不用解出多少来定义输入域。
    answers={(j,i):a for (j,i,_),a in zip(plan["queries"],solved["results"])}
    stats=defaultdict(Counter)
    for row in plan["tests"]:
        j=row["law"]
        allowed="blocked_base" if answers[j,row["base"]][2]=="input_conflict" else "compatible_base"
        for tag,i in [("omit",row["omit"]),("reverse",row["reverse"]),
                      *(("supplement",i) for _,i in row["supplement"])]:
            side="outside" if i in outside else "inside"
            stats[allowed+"_"+tag+"_"+side][answers[j,i][2]]+=1
    return {k:dict(v) for k,v in sorted(stats.items())}


def _thirst_trial(g,plan,codes):
    # 实际程序只撤下同次“渴欲饮水→渴”，不改第223、224条的判断。
    p=g["program"]
    links=_thirst(g,codes)
    require(len(links)==1,"共用层没有同次口渴的有据投影")
    active=[j for j in g["profiles"]["joint"]["active"] if j not in links]
    example=plan["focus"]["SH08D.3@1"]
    observations=[i for row in example["groups"] for _,i,_ in row["trials"]]
    index=sorted({i for j,i,positive in plan["queries"] if j in example["laws"] and i in observations}
                 |{positive for j,i,positive in plan["queries"] if j in example["laws"] and i in observations})
    lookup={v:i for i,v in enumerate(index)}
    subset=dict(inputs=[plan["inputs"][i] for i in index],
        queries=[[j,lookup[i],lookup[z]] for j,i,z in plan["queries"]
                 if j in example["laws"] and i in observations])
    subset.update(_judge(p,active,subset))
    return dict(removed=links,index=index,**subset)


def build(g,research):
    codes=_codes(g)
    refs,profiles,selected=_registry(g,research,codes)
    plan=_plan(g,codes,selected)
    solved=_judge(g["program"],g["profiles"]["joint"]["active"],plan)
    old=_thirst_trial(g,plan,codes)
    external=relevant(g["program"]["laws"],g["profiles"]["joint"]["active"])[0]
    common=set(g["instantiation"]["profiles"]["joint"]["shared"]["forced_or_selected"])
    outside=[i for i in sorted({idx for _,idx,_ in plan["queries"]})
             if not set(plan["inputs"][i])<=external|common]
    return dict(items=refs,profiles=profiles,**plan,**solved,without_thirst=old,
                outside_external=outside,comparisons=_audit_counts(plan,solved,set(outside)),
                summary=_summary(plan,solved),proofs=_PROOFS,
                fields=dict(bindings=["mask","role","laws","tests","has_exception"],
                            queries=["law","evidence","assume_goal"],
                            results=["local","after_closure","status","other_laws","opposite_derived"],
                            states=["明确否定","未知","明确肯定"]),
                status=dict(derived="有向前提能推出",excluded="试加目标后冲突",both="有正反模型",
                            selected_only="只核到肯定补全，反面未核",input_conflict="输入与背景冲突"),
                scope="四配置核对例外来源、合取与析取。联合试验固定同一观察与同一分支，"
                      "仅对允许用作判断的规则撤证。撤项不代表其反面。补证同一主语与时标只在试验内对齐。"
                      "其他分支也可能给出同一目标，不能把本支条件直接提升为全表必要条件。"
                      "outside_external 只含独立反转试算超出本次外给词表的列，不能据此推断允许域。")


def _blocks(g):
    full=g["exclusions"]
    active=g["profiles"]["joint"]["active"]
    yield active,full
    old=full["without_thirst"]
    require(old["removed"]==_thirst(g,_codes(g)),"撤去的不是口渴投影")
    yield [j for j in active if j not in old["removed"]],old


def _verify_results(p,active,plan):
    _audit(p,active,plan)
    active=set(active)
    failures={x["input"] for x in plan["bad"]}
    proofs=dict(plan["traces"])
    require(len(proofs)==len(plan["traces"]) and set(proofs)==
            {i for i,d in enumerate(plan["results"]) if d[2]=="derived"},"推导见证遗漏")
    inputs=plan["inputs"]
    laws=p["laws"]
    require(len(plan["queries"])==len(plan["results"]),"例外询问数量")
    for i,((j,n,extended),answer) in enumerate(zip(plan["queries"],plan["results"])):
        require(j in active and legal(p["atoms"],inputs[n]),("时间、方次或启用范围不符",j))
        need,y=laws[j][:2]
        known=set(inputs[n])
        local,ready,status,other,opposed=answer
        require(known.issuperset(need)==local and set(inputs[extended])==known|{y},("试验输入改变",j,n))
        if n in failures:
            require(status=="input_conflict" and ready is None and opposed is None,"矛盾列返回判断")
            continue
        if status=="derived":
            for step in proofs[i]:
                body,target=laws[step][:2]
                require(step in active and known.issuperset(body) and target,"推导步骤不全")
                known.add(target)
            require(y in known and y in plan["model"][n],"目标没有正向证明")
            if not ready:
                require(other and j not in other and all(a in active and laws[a][1]==y for a in other),
                        ("同目标的其他来源错误",j))
        elif status=="selected_only":
            require(y in plan["model"][n] and not ready,"任选值与前向推导混淆")
        else:
            require(status in ("both","excluded") and y not in plan["model"][n] and
                (extended in failures)==(status=="excluded"),("漏验反模型",j,n))
            if status=="both":require(y in plan["model"][extended],"漏验肯定模型")


def verify(g,research):
    data=g["exclusions"]
    require(all(x in g["signatures"] for x in _PROOFS),"例外证明未注册")
    for active,plan in _blocks(g):_verify_results(g["program"],active,plan)
    raw={i["id"] for row in research["locations"] for i in row["items"] if i["exceptions"]}
    require(raw=={k for k,x in data["items"].items() if x["raw"]},"原分项例外未全部回指")
    inputs=data["inputs"]
    for row in data["tests"]:
        a=row["required"]
        origin=set(inputs[row["base"]])
        require(a in origin and set(inputs[row["omit"]])==origin-{a} and
                set(inputs[row["reverse"]])==(origin-{a})|{-a},"撤去与反转不符")
        for other,i in row["supplement"]:
            full=origin-{a}|set(g["program"]["laws"][other][0])
            require(a not in full and -a not in full and full==set(inputs[i]),"补证把撤去项加回")
    # 逐一核回三处原文，合取的否定不能改成分别排除。
    locations={row["key"]:row["text"] for row in research["locations"]}
    for k,q in [("WB02A.3","暑溫、濕溫、溫瘧，不在此例。"),
                ("WB01D.41","舌白滑者，不可與也。"),("SH08D.3","渴欲飲水"),
                ("SH08D.7","汗出多而渴者，不可與豬苓湯")]:
        require(q in locations[k],k)
    focus=data["focus"]
    lookup={(j,i):answer for (j,i,_),answer in zip(data["queries"],data["results"])}
    for source in ("WB01D.41@1","WB01D.41@2"):
        j,=focus[source]["laws"]
        for batch in focus[source]["groups"]:
            for bits,i,_ in batch["trials"]:
                result=lookup[j,i]
                require(result[2]=={-1:"derived",0:"both",1:"excluded"}[bits[0]] and
                        (not result[0] if source.endswith("@1") else result[0]==(bits[0]<0)),
                        ("舌白滑、失载与明否未区分",source,bits))
    positive=focus["SH08D.3@1"]
    thirst=positive["atoms"][1]
    failed={row["input"] for row in data["bad"]}
    require(all((i in failed)==(bits[1]==-1) for batch in positive["groups"]
                for bits,i,_ in batch["trials"]),"渴欲饮水的同次补全被误分")
    direct=[row for row in data["tests"] if "SH08D.3@1" in row["sources"]]
    # 小便不利是两支都要的明否，汗出多且渴则是除外合取。每支都有两处负号。
    urine=-_codes(g)["observed","小便利"]
    sweat=positive["atoms"][0]
    targets={-thirst,-sweat}
    require(len(positive["laws"])==2 and len(direct)==4 and
            {row["required"] for row in direct}==targets|{urine},"猪苓汤的两支与各自明否")
    for j in positive["laws"]:
        branch=[row for row in direct if row["law"]==j]
        missing,=targets.intersection(g["program"]["laws"][j][0])
        require(len(branch)==2 and {row["required"] for row in branch}=={missing,urine} and
                all((row["base"] in failed)==(missing==-thirst) and
                    all((row[key] in failed)==(missing==-thirst and row["required"]==urine)
                        for key in ("omit","reverse")) for row in branch),
                "分支不可达与整条冲突混淆")
    require(data==build(g,research),"明否、例外、补证或推导路径错接")
    return True


def replay(g):
    from global_replay import invoke,emit
    p=g["program"]
    entries=[]
    for active,plan in _blocks(g):
        # 推导另按原输入加目标的显式反面重放。只有原推导实际到达目标才会冲突。
        proofs=[]
        for idx,steps in plan["traces"]:
            j,i,_=plan["queries"][idx]
            proofs.append([plan["inputs"][i]+[-p["laws"][j][1]],steps])
        entries.append((dict(p,inputs=plan["inputs"]),dict(plan,active=active),dict(cores=proofs)))
    print(invoke(["--run","Replay.lean"],emit(entries),len(entries)),flush=True)
