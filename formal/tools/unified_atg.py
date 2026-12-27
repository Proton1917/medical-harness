"""三书共同观察。两种不同算法核实整个可扩张域，另用原 Lean 入口重放具体模型。"""
from argparse import ArgumentParser
from itertools import combinations, product
from math import log2
from collections import ChainMap
from global_conflicts import legal, relevant
from global_closure import accepted
from global_solver_options import _options, _fan
from global_solver_labels import rows
from global_solver_trials import _solve, _audit
from global_replay import emit, invoke
from global_regions import change
from global_ledger import require
from global_named import joined
from lookup import read_document
from unified_projection import package, var, eliminate, encode

READERS = ("SH", "JG", "WB")
PERSON = 2503
PART = (1469,24128,3289,31898,6917,24082)
FORBID = ((1469,24128,3289),(1469,24128,31898),(3289,6917,24082))
CHAIN = ((38432,28608,53681),(28528,28608,53681),(25168,28359,53688))


def interface(g, reading=None):
    """只用本读法各书的直接前件选取观察，后验搜索冲突不参与选项。"""
    p = g["program"]
    laws,atoms = p["laws"],p["atoms"]
    def needs(b):
        result={}
        for j in accepted(laws,"joint",{b}):
            body,_,role,refs=laws[j]
            if role!="direct":
                continue
            for x in body:
                if atoms[abs(x)][0] == "observed":
                    for k,m in refs.items():
                        if k.startswith(b) and m&4:
                            result.setdefault(abs(x),[k,j,x])
        return result
    menus = [needs(b) for b in READERS]
    ext=relevant(laws,g["profiles"]["joint"]["active"])[0]
    avail = {x for x in ext if x>0 and -x in ext}
    axis = sorted(avail.intersection(*menus))
    require(len(axis)==22 and set(PART)<=set(axis) and PERSON in ext,"共同界面变化")
    require([atoms[x][1] for x in PART]==["腹满","腹痛","floating_pulse","脉数","cough","小便利"],
            "原子次序改变")
    for j,key,b,h in ((38432,"WB02A.4@29",[3289],16562),(28528,"SH20.16@4",[31898],16562),
         (28608,"SH20.35@2",[1469,2503,24128],37037),(53681,"norms",[16562,37037],0),
         (25168,"SH06A.45@2",[2503,3289],34667),(28359,"SH15.14@1",[6917,24082],33957),
         (53688,"norms",[33957,34667],0)):
        if j==25168 and reading is not None:
            b,h=[-721,2503,3289,33836,reading["excess"]],reading["indication"]
        require(laws[j][:2]==[b,h] and laws[j][3].get(key,0)&4,("所引七条律改变",j))
    return axis,[[x,atoms[x],*[m[x] for m in menus]] for x in axis]


def rectangles(edges):
    support=sorted({a for e in edges for a in e})
    omit=[]
    for size in range(len(support)+1):
        for choice in combinations(support,size):
            if all(set(choice).intersection(e) for e in edges) and not any(x<=set(choice) for x in omit):
                omit.append(set(choice))
    require(omit,"缺少覆盖")
    return omit


def bounds(g,axis,fixed,edges):
    """用可能含相反给证的上界逐支覆盖。它绝不作为已实现模型输出。"""
    p=g["program"]
    active=g["profiles"]["joint"]["active"]
    laws=p["laws"]
    fan=_fan(laws,active)
    opts=_options(p,"joint",active,None)[0]
    shared=set(g["instantiation"]["shared_atoms"])
    visible=set(axis)
    result=[]
    for cut in rectangles(edges):
        old=(visible-cut)|{-x for x in visible}|fixed
        seen=old.copy()
        todo=list(old)
        while todo:
            x=todo.pop()
            for j in fan.get(x,()):
                body,h=laws[j][:2]
                if h not in seen and set(body)<=seen:
                    seen.add(h)
                    todo.append(h)
        # 从头逐项核 Interface.Envelope，含所有否决、正反冲突和析取触发。
        for j in active:
            body,h=laws[j][:2]
            if set(body)<=seen:
                require(h and h in seen and abs(h) not in visible,("无封闭见证",cut,j))
        require(not any(-x in seen and abs(x) not in visible for x in seen),"隐量相反")
        require(not any(o["trigger"] in seen for o in opts.values()),"需联立真析取")
        require({x for x in seen if abs(x) in shared}==fixed-{PERSON},"共用量改变")
        require(legal(p["atoms"],{x for x in seen if abs(x) not in visible}),"时序或方次越界")
        result.append(dict(omit=sorted(cut),extra=sorted(seen-old)))
    return result


def variant(g,reading,change_set):
    p,_,_,_=change(g,reading)
    for key,j,old,new in change_set:
        body,y,k,refs=p["laws"][j]
        require(key in refs and old==body,"禁下前件改变")
        p["laws"][j]=[new,y,k,refs]
    return ChainMap({"program":p},g)


def projection(g,axis,cfg,lock):
    clauses=package(g,cfg,None,lock)[3]
    clauses[frozenset([var(PERSON)])]=["patient"]
    output,plan,pairs=eliminate(clauses,set(axis))
    signs={frozenset((-var(x),-var(-x))) for x in axis}
    require(signs<=output,"肯否相容条件消失")
    residual=[encode(c) for c in output-signs]
    require(all(not h and all(x in PART for x in b) for b,h in residual),"出现额外观察限制")
    return dict(excluded=sorted(sorted(b) for b,h in residual),pairs=pairs,
                initial=len(clauses),hidden=len(plan),remaining=len(output))


def project(g,axis,cfg,lock):
    result=projection(g,axis,cfg,lock)
    return result["excluded"],result["pairs"]


def summarize(edges):
    result={}
    for k in (2,3):
        allowed=[word for word in product(range(k),repeat=6)
                 if all(not all(word[PART.index(v)]==1 for v in e) for e in edges)]
        # 1 是明给肯定，0 在二值表是明否，在三值表中另一记号 2 为未记。
        for n in (1,2):
            for sub in combinations(range(6),n):
                require(len({tuple(w[i] for i in sub) for w in allowed})==k**n,"二项已有排除")
        result[str(k)]=dict(core=len(allowed),total=len(allowed)*k**16)
    return result


def triangle(q):
    """各端只按自己的两条边标签作选择。给出一份逐点可查的有限实现。"""
    stop=q//3
    B=[]
    for x in range(1,stop+1):
        if not any(2*y-x in B for y in B):
            B.append(x)
    rows=[(i,j,k) for i,j,k in product(range(1,q+1),repeat=3)
          if j-i in B and k-j in B and k-i in {2*u for u in B}]
    require(all(j-i==k-j for i,j,k in rows),"出现混配")
    require(all(len({(w[s],w[t]) for w in rows})==len(rows) for s,t in combinations(range(3),2)),
            "无法逐端恢复共同指标")
    require(len(rows)>=stop*len(B),"没有达到构造下界")
    return dict(q=q,b=B,entries=len(rows))


def check_rows(g,axis,fixed,edges,blocks,extra=()):
    """同一套生效律核对六项的全部三值输入。附加的诊断试例单独读，不并入计数。"""
    p=g["program"]
    active=g["profiles"]["joint"]["active"]
    shared=set(g["instantiation"]["shared_atoms"])
    inputs=[sorted(fixed|{a*b for a,b in zip(PART,word) if b})
            for word in product((0,1,-1),repeat=6)]
    n=len(inputs)
    inputs.extend(sorted(fixed|row) for row in extra)
    run=_solve(p,active,inputs)
    _audit(p,active,dict(run,inputs=inputs))
    bad={b["input"] for b in run["bad"]}
    for i,(inp,m) in enumerate(zip(inputs,run["model"])):
        if i<n:
            require((i in bad)==any(set(e)<=set(inp) for e in edges),"正向试验与消元不合")
        if m:
            require({x for x in m if abs(x) in shared}==fixed-{PERSON},"共用量改变")
            require({x for x in m if abs(x) in axis}=={x for x in inp if abs(x) in axis},"观察越界")
    if blocks is not None:
        blocks.append((dict(p,inputs=inputs),dict(run,active=active),None))
    count=summarize(edges)
    require(count["3"]["core"]==n-sum(i<n for i in bad),"六项给证数不合")
    return count,inputs,run


def analyse(g,replay=False):
    axis,anchors=interface(g)
    boundary=g["label_boundaries"]["profiles"]["joint"]
    fixed=set(boundary["fixed"])|{PERSON}
    require(boundary["topic"]==PERSON and len(fixed)==35,"公共参数变化")
    keep=set(boundary["patient"])
    cores=[(i,f,path) for i,(f,path,_) in enumerate(rows(boundary)) if i in keep
           and all(x==PERSON or abs(x) in axis for x in f)]
    require(set(tuple(sorted(set(f)-{PERSON})) for _,f,_ in cores)==
            set(tuple(sorted(e)) for e in FORBID),"旧表极小输入不吻合")
    baseline=[]
    for cfg in ("original","adopted","joint","strict"):
        cuts,n=project(g,axis,cfg,cfg!="strict")
        require(cuts==sorted(sorted(e) for e in FORBID),("基准投影差异",cfg,cuts))
        baseline.append([cfg,n])
    blocks=[] if replay else None
    results=[]
    for reading in ("direct","components"):
        for mask,alt in enumerate(g["scope_trials"]["alternatives"]):
            test=variant(g,reading,alt["changes"])
            edges=[e for i,e in enumerate(FORBID) if not ((mask | ((reading=="components")<<2))>>i)&1]
            calculated,n=project(test,axis,"joint",True)
            require(calculated==sorted(sorted(e) for e in edges),"实际消元与预测不符")
            env=bounds(test,axis,fixed,edges)
            count,_,_=check_rows(test,axis,fixed,edges,blocks)
            results.append(dict(interpretation=reading,scope=mask,excluded=calculated,
                                templates=env,pairs=n,models=count))
    if replay:
        print(invoke(["--run","Replay.lean"],emit(blocks),len(blocks)))
    d=results[0]["models"]["3"]["total"]
    require(d==28410835860 and 27*(d-1)**2<d**3,"各切割同秩的三方反例无严格间隙")
    return dict(columns=anchors,cores=cores,base=baseline,profiles=results,
                finite_triangle=triangle(24))


def pulse_classes(inputs,models):
    """对可扩充性比较全部续答。按是否明给肯定压缩前，核明否与未记在本题同答。"""
    panel={}
    for row,model in zip(inputs,models):
        a,p,f,n,c,u=(x in row for x in PART)
        pulse=f"{int(f)}{int(n)}"
        context=2*int(a and p)+int(c and u)
        answers=panel.setdefault(pulse,{})
        require(answers.setdefault(context,bool(model))==bool(model),"肯定位不足以恢复可扩充性")
    groups={}
    for pulse,answers in sorted(panel.items()):
        signature="".join(str(int(answers[i])) for i in range(4))
        groups.setdefault(signature,[]).append(pulse)
    return groups


def compare_reading(g,replay=False):
    """从两张表分别重取共同观察、消元和回代，不借用旧反证表推算新投影。"""
    from unified_reading import build
    reading=build(g)
    table=reading["table"]
    axis,anchors=interface(g)
    fixed=set(reading["fixed"])|{PERSON}
    require(interface(table,reading)[0]==axis and reading["topic"]==PERSON and
            fixed==set(g["label_boundaries"]["profiles"]["joint"]["fixed"])|{PERSON},
            "两表的共同观察、受诊者或固定参数不同")
    blocks=[] if replay else None
    results=[]
    pulse_cough={3289,6917,24082}
    extra=[pulse_cough|{33836,-721,reading["excess"]},pulse_cough|{38066}]
    for name,t in (("G4",g),("合读",table)):
        report=projection(t,axis,"joint",True)
        edges=report["excluded"]
        env=bounds(t,axis,fixed,edges)
        trials=extra if t is table else ()
        counts,inputs,run=check_rows(t,axis,fixed,edges,blocks,trials)
        models=run["model"]
        groups=pulse_classes(inputs[:3**len(PART)],models)
        d=counts["3"]["total"]
        q=d-1
        # Tensor.upper 与 TensorLower.finite_sandwich 分别给出上下界，固定 q 后取对数。
        require(q>=6 and 27*q*q<4*d**3,"非空串数或严格间隙不符")
        bits=(log2(27*q*q)-2)/3
        report.update(name=name,laws=len(t["profiles"]["joint"]["active"]),templates=env,
                      models=counts,pulses=groups,q=q,bits=bits,normalized=bits/log2(d))
        results.append(report)
        pivot=inputs.index(sorted(fixed|pulse_cough))
        indices=[inputs.index(sorted(fixed|{x})) for x in (3289,31898)]
        report["examples"]=[dict(given=sorted(set(inputs[i])-fixed),
            derived=sorted(set(models[i])-set(inputs[i])),
            rejection=[b for b in run["bad"] if b["input"]==i])
            for i in [*indices,pivot,*range(len(inputs)-len(trials),len(inputs))]]
        if t is g:
            require(edges==sorted(map(sorted,FORBID)) and not models[pivot] and len(groups)==3,
                    "原读禁组或脉类变化")
            continue
        require(edges==sorted(map(sorted,FORBID[:2])) and len(groups)==2,"合读禁组或脉类变化")
        # 原称同属一个可扩充类，病在表仍可将两份输入区分。
        floating,rapid=(models[i] for i in indices)
        require(35952 in floating and 35952 not in rapid,"病在表的区分消失")
        qualified,tai=models[-2:]
        require({35952,33957}<=set(models[pivot]) and
                {reading["indication"],35713,33957}<=set(qualified) and
                34667 not in qualified and not tai,"病位、指征、宜方或太阴独立许可不符")
    if replay:
        print(invoke(["--run","Replay.lean"],emit(blocks),len(blocks)))
    return dict(columns=anchors,fixed=sorted(fixed),profiles=results)


if __name__=="__main__":
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("--replay",action="store_true")
    ap.add_argument("--detail",action="store_true")
    ap.add_argument("--reading",action="store_true",help="同参对照 G4 与合读的禁组、脉类和对角增长率")
    args=ap.parse_args()
    g=joined(read_document()["global"])
    if args.reading:
        result=compare_reading(g,args.replay)
        print("同一受诊者",PERSON,"固定共同量",len(result["fixed"])-1,"共同观察",len(result["columns"]))
        print("四位续答按腹满且腹痛、咳且小便利的 00、01、10、11 排列，1 表示可扩充。")
        print("两位脉象依次记录脉浮、脉数，1 表示明给肯定，0 包含明否和未记。")
        for z in result["profiles"]:
            print(z["name"],"生效律",z["laws"],"初始子句",z["initial"],"消元键",z["hidden"],
                  "归结对",z["pairs"],"余行",z["remaining"],"禁组",z["excluded"])
            print("极大组",len(z["templates"]),"续答与脉类",z["pulses"],"记录数",z["models"])
            print("非空串",z["q"],"每列比特",z["bits"],"除以全部准入串数的二进对数",z["normalized"])
        print("合读中仅记脉浮或仅记脉数时，能否补全同答，病在表仍可区分。")
        print("脉浮兼咳与小便利可补，补齐伤寒、无汗、表实后指征与禁令并存。改加太阴病则受阻。")
    else:
        result=analyse(g,args.replay)
        print("共同观察",len(result["columns"]),"核心",result["cores"])
        for z in result["profiles"]:
            print(z["interpretation"],z["scope"],"极大组",len(z["templates"]),z["models"])
        d=result["profiles"][0]["models"]["3"]["total"]
        print("平面上界与取等率", (log2(d-1)/1.5+log2(3))/log2(d),
              (log2(d-1)/1.5+log2(3)-2/3)/log2(d),result["finite_triangle"])
    if args.detail:
        from json import dumps
        print(dumps(result,ensure_ascii=False,indent=2))
