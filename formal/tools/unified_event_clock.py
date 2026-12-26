"""在内存中回代时间表、完整程序及其证据列。--item 可读回每个未定时标的约束。"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path

from global_conflicts import legal, relevant
from global_document import load
from global_ledger import require
from global_math import CONFIGS
from global_named import joined
from global_program import norm
from global_solver_labels import rows
from global_solver_options import _options
from global_solver_trials import _audit, _solve
from global_temporal_domains import _form, _pair, certificate, check_certificate, verify
from unified_inference import DATA, Examiner, TOPIC

ROOT = Path(__file__).resolve().parents[2]
BOOK = {"素问":"黄帝内经", "灵枢":"黄帝内经", "金匮要略":"伤寒杂病论", "伤寒论":"伤寒杂病论"}
ORDINAL = {"day_in", "day_number", "day_index", "day_choice", "course_day"}
NOW = "本列"
ONSET = "起病日"
BIRTH = "course/分娩"
CUTOFF = "下后日浅、日深分界"
PHASE = {"初起一二日": (1,2), "得病二三日": (2,3), "三四日间": (3,4), "七八日间": (7,8)}
# 律号只作查找键，须同时核对来源、时间字段、原文及执行方向。
CASES = [
    (3598,3599,"SW31.9@2","SW31.9@3"),
    (3627,3628,"SW31.18@4","SW31.18@5"),
    (9773,9774,"SW71B.6@3","SW71B.6@4"),
    (36908,36910,"WB01D.3@16","WB01D.3@19"),
    (45993,46004,"WB06A.15@12","WB06A.15@27"),
    (40106,46999,"WB02H.20@10","WB06E.8@20"),
    (45509,45510,"WB05C.4@18","WB05C.4@19"),
    (39215,39216,"WB02D.12@3","WB02D.12@4"),
    (46755,46757,"WB06D.10@3","WB06D.10@5"),
    (46798,46799,"WB06D.14@19","WB06D.14@20"),
    (46219,46220,"WB06B.22@33","WB06B.22@34"),
]


def table(g,n):
    domain=g["temporal_domains"]
    for k,uses in domain["items"].items():
        for mask,i,pos,js,ids in uses:
            if mask & (1<<n):
                frame,role,t,desc=domain["terms"][i]
                yield k,frame,role,t,desc,pos,js,ids


def sources(doc,keys):
    lines={}
    got={}
    for loc in doc["research"]["locations"]:
        for it in loc["items"]:
            k=it["id"]
            if k not in keys:
                continue
            book=BOOK.get(loc["book"],loc["book"])
            if book not in lines:
                lines[book]=(ROOT/"corpus"/(book+".txt")).read_text(encoding="utf-8").splitlines()
            s=lines[book][loc["line"]-1]
            require(s==loc["text"] and it["quote"]==s[it["start"]:it["end"]] and k not in got,k)
            got[k]=it["quote"]
    require(got.keys()==keys,"未找全分项")
    return got


def selected(t):
    days=t.get("days",t.get("choices",[t.get("day",t.get("value"))]))
    require(days and all(type(v) is int and v>0 for v in days),t)
    return days


def span(a,b,lo,hi):
    return [(a,b,lo),(b,a,-hi)]


def verify_clock(edges):
    if not edges:
        return {"clock":{}}
    answer=certificate(edges)
    check_certificate(edges,answer)
    return answer


def realizable(edges):
    return "clock" in verify_clock(edges)


def events(t,forget=False):
    scope=t["scope"]+"/"
    if "events" in t:
        points=[scope+norm(x)+("" if forget else "#"+str(i)) for x,i in t["events"]]
        return list(zip(points,points[1:]))
    a,b,_=_pair(t,forget)
    return [(scope+a,scope+b)]


def inventory(g,n,show):
    """逐项留下词、作用域和归属。可度量部分另造变量，不向旧程序加律。"""
    pending=set(g["temporal_domains"]["profiles"][CONFIGS[n]]["residual"])
    hist=Counter()
    grouped=Counter()
    orders=Counter()
    steps=defaultdict(list)
    raw=set()
    actual=set()
    active_pairs=set()
    indexed={}
    for k,f,r,t,desc,pos,js,ids in table(g,n):
        form=_form(g,k,n)
        op=t["op"]
        if desc[0]=="order":
            orders[op]+=1
            if desc[1]=="paired" or "events" in t:
                edges=events(t)
                raw.update(edges)
                if pos in ("guard","component") or (pos=="result" and
                        form["strength"]=="actual" and form["mode"]=="陈述"):
                    actual.update(edges)
                    if desc[1]=="paired":
                        active_pairs.update(edges)
                    require(len(ids)==1 and ids[0]>0,(k,ids))
                    code=ids[0]
                    require(indexed.setdefault(code,edges)==edges,(k,code))
            elif t.get("scope")=="preparation":
                require(pos=="result" and form.get("recipe") is not None,k)
                steps[form["recipe"]].append(t["position"])
        if k not in pending:
            continue
        pending.remove(k)
        hist[op]+=1
        grouped[pos]+=1
        record=variable(k,t,desc)
        if k==show:
            print(k,f,r,t,desc,pos,"原律",js,"原子",ids,"约束",record)
    require(not pending,"剩余项未分配")
    for recipe,xs in steps.items():
        require(all(type(v) is int and v>0 for v in xs),recipe)
        # 按同方准备次序的编号大小处理；重复编号不判定同一事件。
        order=sorted(set(xs))
        require(realizable([(str(u),str(v),1) for u,v in zip(order,order[1:])]),recipe)
    ref=g["temporal_domains"]["profiles"][CONFIGS[n]]
    active={(a.split("/",1)[1],b.split("/",1)[1]) for a,b in active_pairs}
    require(active=={tuple(x["edge"][:2]) for x in ref["orders"]},"有向边与旧时间表不同")
    if n==2:
        print("待定",sum(hist.values()),dict(hist),dict(grouped))
        print("原有先后",sum(orders.values()),dict(orders),"制备方本",len(steps))
    return raw,actual,indexed


def variable(k,t,desc):
    """数值部分逐支回代。未明词义另保留所需条件，不能由数值见证消去。"""
    op=t["op"]
    origin=k+"/原点"
    end=k+"/时点"
    start=k+"/起"
    stop=k+"/止"
    tag="原词、参照与适用范围仍须成立"
    if op in ORDINAL:
        alternatives=[span(origin,end,d-1,d-1) for d in selected(t)]
    elif op=="day_gap":
        d=t["days"]
        alternatives=[span(origin,end,d,d)]
    elif op=="elapsed":
        d=t["value"]
        if t["comparison"]=="lt":
            require(k=="SW31.9@2" and d==3 and desc[1]=="exact","应按原比较符读未满")
            alternatives=[span(origin,end,0,d-1)]
        else:
            require(t["comparison"]=="ge",k)
            alternatives=[[(origin,end,d)]]
    elif op in ("sustained","persists","throughout"):
        # 按非空观察段解释。τ是待指定的本地正门槛，并未给「久」指定天数。
        tag="保留全段覆盖条件及原量、单位和精度"
        if op=="sustained":
            require(t["duration"]=="long",k)
            alternatives=[[(start,k+"/久阈",1),(k+"/久阈",stop,0)]]
        elif k=="WB05C.2@6":
            require(t["duration"]=="二日",k)
            alternatives=[span(start,stop,2,2)]
        elif k=="WB03D.15@2":
            require(t["duration"]=="十余日不解",k)
            alternatives=[[(start,stop,11)]]
        else:
            alternatives=[[(start,stop,1)]]
    elif op=="day_marker":
        value=t["count"]
        if type(value) is int:
            # 保留日序、日差两种试读，二者都不自动成为该病例的发病日。
            alternatives=[span(origin,end,d,d) for d in (value-1,value)]
        else:
            require(value==dict(dimension="time",unit="day",numerator=1,denominator=2),k)
            alternatives=[span(origin,end,1,1)]
            tag="半日为一格，仅试读时长"
    elif op=="relative":
        pos=t["position"]
        require(pos in ("先","后","次","再","继","起始"),k)
        alternatives=[[(end,origin,1) if pos in ("先","起始") else (origin,end,1)]]
        tag="相对项的比较对象须另给，先后的一格无日长含义"
    elif op=="phase":
        text=t["phase"]
        if text in PHASE:
            alternatives=[span(origin,end,d-1,d-1) for d in PHASE[text]]
        elif text=="下后日浅":
            alternatives=[[(origin,end,0),(end,CUTOFF,1)]]
        elif text=="下后日深":
            alternatives=[[(origin,CUTOFF,0),(CUTOFF,end,0)]]
        else:
            alternatives=[[(start,end,0),(end,stop,0)]]
            tag="仅为原词所指时段的成员；时点可退化为单点，周期与历义不由此决定"
    else:
        raise ValueError((k,t))
    require(all(realizable(xs) for xs in alternatives),(k,alternatives))
    return tag,alternatives


def circuits(edges):
    """枚举所有有向简单环。环从字典序最小点开始，避免重复计数。"""
    adj=defaultdict(set)
    for a,b in edges:
        adj[a].add(b)
    def walk(path):
        for v in sorted(adj.get(path[-1],())):
            if v==path[0]:
                yield path
            elif v>path[0] and v not in path:
                yield from walk(path+(v,))
    return [cycle for a in sorted(adj) for cycle in walk((a,))]


def maximal_orders(name,edges):
    """所有无直接反向对的子集扩到极大集。每个双向对择一，其余边全取。"""
    rev=sorted((a,b) for a,b in edges if (b,a) in edges and a<b)
    fixed=sorted((a,b) for a,b in edges if (b,a) not in edges)
    require(len(fixed)+2*len(rev)==len(edges),"不许自环")
    count=0
    for bits in product((0,1),repeat=len(rev)):
        chosen=fixed+[(b,a) if bit else (a,b) for (a,b),bit in zip(rev,bits)]
        require(realizable([(a,b,1) for a,b in chosen]),chosen)
        count+=1
    require(len(circuits(edges))==len(rev),"漏检长环")
    print(name,len(edges),"相反对",len(rev),"极大集",count,"全部无直接反向子集",3**len(rev)*2**len(fixed))


def occurrences(g,raw):
    loops=circuits(raw)
    print("原分项不同边",len(raw),"全体简单环",dict(Counter(map(len,loops))),"长环",[p for p in loops if len(p)>2])
    require([p for p in loops if len(p)>2]==[("treatment/咸","treatment/苦","treatment/甘")],"原分项长环变化")
    # 6 种「之主」逐处取一项次序。同一条的两味各有一项，不能重复计边。
    six=[events(_form(g,"SW74C.58@"+str(i),2)["time"])[0] for i in (3,5,7,9,11,13)]
    outcomes=Counter()
    for bits in product((0,1),repeat=6):
        edges=[(a,b,1) for i,(a,b) in enumerate(six) if bits[i]]
        two=bits[1] and bits[3]
        three=(bits[0] or bits[4]) and bits[2] and bits[5]
        require(realizable(edges)==(not two and not three),bits)
        outcomes[two,three]+=1
    print("六种主位",dict(outcomes))
    for flags in product((0,1),repeat=3):
        # 甘、咸、苦三个共用开关。每一条原边固定，撤掉同指就分次。
        edges=[(a,b if flags[(i+1)%3] else b+"#2",1)
               for i,(a,b) in enumerate(six[j] for j in (0,2,5))]
        require(realizable(edges)==(not all(flags)),flags)
    for key in ("WB02K.25@4","WB05C.12@20"):
        keys=[key] if key.startswith("WB02") else [key,"WB05C.12@21"]
        for forget in (False,True):
            pairs=[e for k in keys for e in events(_form(g,k,2)["time"],forget)]
            require(realizable([(a,b,1) for a,b in pairs])!=forget,(key,forget))
            if forget:
                print("删次别",key,circuits(set(pairs)))


def event(t,key):
    word=t.get("event") or t.get("reference")
    if not word:
        return "未指定参照/"+str(key)
    occurrence="#"+str(t["occurrence"]) if "occurrence" in t else ""
    return t.get("scope","未标域")+"/"+norm(word)+occurrence


def constraints(j,n,indexed):
    """同一列压力试设。每个有效原子给出严格先后、日差下界或本列所在点。
    端点没有同指根据时给局部变量。结果时点不回填当前观察点。
    """
    p=j["program"]
    parts={i:(list(edges),[],[]) for i,edges in indexed.items()}
    ordinal={}
    for i,a in enumerate(p["atoms"]):
        if not a:
            continue
        if a[0]=="before":
            require(i in parts and len(parts[i][0])==1,("缺输入先后",a))
            continue
        if a[0]!="time" or not a[1] or not isinstance(a[1][0],list):
            continue
        t=dict(a[1])
        op=t["op"]
        lt,days,equal=[],[],[]
        base=event(t,i)
        if op in ("before","after","after_course"):
            lt.append((NOW,base) if op=="before" else (base,NOW))
            if t.get("unit")=="日" and "values" in t:
                lo,hi=min(t["values"]),max(t["values"])
                require(t["values"]==list(range(lo,hi+1)),t)
                days+=span(base,NOW,lo,hi)
        elif op=="at" and t.get("event") and t.get("occurrence")!="each":
            equal.append(base)
        elif op in ORDINAL:
            values=selected(t)
            lo,hi=min(values),max(values)
            require(values==list(range(lo,hi+1)),("离散日期不可填洞",i,t))
            origin=t.get("anchor","illness_onset")
            origin={"delivery":BIRTH,"illness_onset":ONSET}.get(origin,origin)
            days+=span(origin,NOW,lo-1,hi-1)
            ordinal[i]=(origin,lo,hi)
            if "prior_days" in t:
                require(t["prior_days"]==[2,3] and lo>3,t)
                days+=span(origin,"251条初见",1,2)
                lt.append(("251条初见",NOW))
        elif op=="elapsed":
            origin=ONSET if i in (5624,5626) else "本段起点/"+str(i)
            if t["comparison"]=="lt":
                days+=span(origin,NOW,0,t["value"]-1)
            else:
                require(t["comparison"]=="ge",t)
                days.append((origin,NOW,t["value"]))
        elif op in ("day_gap","day_offset"):
            origin=base if "event" in t or "reference" in t else t.get("anchor")
            if origin in ("last",None):
                origin="本段起点/"+str(i)
            d=t["days"]
            days+=span(origin,NOW,d,d)
            if "elapsed" in t:
                days+=span("本传起点/"+str(i),NOW,t["elapsed"],t["elapsed"])
        elif op=="phase" and t["phase"] in PHASE:
            lo,hi=PHASE[t["phase"]]
            days+=span(ONSET,NOW,lo-1,hi-1)
        elif op=="phase" and t["phase"] in ("下后日浅","下后日深"):
            days.append(("course/下",NOW,0))
            days.append((NOW,CUTOFF,1) if t["phase"]=="下后日浅" else (CUTOFF,NOW,0))
        elif op=="interval" and t.get("unit")=="day":
            origin=t.get("anchor","course/下")
            days.append((origin,NOW,t.get("start",0)))
            if "end" in t:
                days.append((NOW,origin,-t["end"]))
        elif op=="persists" and type(t.get("duration")) is int:
            duration=t["duration"]
            days+=span("本段起点/"+str(i),NOW,duration-1,duration-1)
        elif op=="relative":
            lt.append((NOW,base) if t["position"] in ("先","起始") else (base,NOW))
        if lt or days or equal:
            require(i not in parts,i)
            parts[i]=(lt,days,equal)
    # 一端未明的陈述，与特定参照点对接。制备次序只在该方本的投影内成立。
    for k,f,r,t,desc,pos,js,ids in table(j,n):
        form=_form(j,k,n)
        if pos!="result" or form["strength"]!="actual" or form["mode"]!="陈述":
            continue
        op=t["op"]
        if desc[1]=="paired" or op not in ("after","before","relative_order"):
            continue
        for code in ids:
            require(code>0 and code not in parts,(k,code))
            end="结论/"+str(code)
            base=event(t,k)
            earlier=op=="before" or t.get("position")=="earlier"
            parts[code]=([(end,base) if earlier else (base,end)],[],[])
    require(len(ordinal)==42,ordinal)
    active=j["profiles"][CONFIGS[n]]["active"]
    present={x for ix in active for x in p["laws"][ix][0]+[p["laws"][ix][1]]}
    return {i:v for i,v in parts.items() if i in present},ordinal


def fit(parts,ids):
    """先合并试设为同时的点。按 two_scales 回代两个证书，再查原始每项。"""
    lt,days,points=[],[],set()
    for x in ids:
        edges,bounds,same=parts[x]
        lt.extend(edges)
        days.extend(bounds)
        points.update(same)
    def rep(v):
        return NOW if v in points else v
    order=[(rep(u),rep(v),1) for u,v in lt]
    distance=[(rep(u),rep(v),d) for u,v,d in days]+[(u,v,0) for u,v,_ in order]
    for label,edges in (("先后",order),("日差",distance)):
        cert=verify_clock(edges)
        if "cycle" in cert:
            return label,tuple(edges[i] for i in cert["cycle"])
        if label=="先后":
            slots=cert["clock"]
        else:
            dates=cert["clock"]
    def stamp(v):
        return dates.get(rep(v),0),slots.get(rep(v),0)
    require(all(stamp(u)<stamp(v) for u,v in lt) and
            all(stamp(u)[0]+d<=stamp(v)[0] for u,v,d in days) and
            all(stamp(v)==stamp(NOW) for v in points),("时轴回代失败",ids))
    return None


def columns(j,n,parts,indexed):
    cfg=CONFIGS[n]
    prof=j["profiles"][cfg]
    needed=set(prof["mandatory"].values())
    extras={i:set(xs) for i,xs,_ in j["option_models"][cfg]["cases"]}
    shared=j["instantiation"]["profiles"][cfg]["shared"]
    fixed=set(shared["forced_or_selected"]) if shared["extension"] else set()
    total=Counter()
    projections=set()
    for i,model in enumerate(prof["model"]):
        if not model:
            continue
        facts=set(model)|extras.get(i,set())
        if i in needed:
            facts.update(fixed)
        ids=tuple(sorted(parts.keys() & facts))
        total["有模型"]+=1
        total["规定且有模型"]+=i in needed
        total["有时标"]+=bool(ids)
        total["规定有时标"]+=bool(ids) and i in needed
        total["有先后序列"]+=bool(indexed.keys() & facts)
        total["至少两时标"]+=len(ids)>=2
        if not ids or ids in projections:
            continue
        projections.add(ids)
        error=fit(parts,ids)
        require(not error,(cfg,i,ids,error))
    print(cfg,dict(total),"不同非空投影",len(projections))
    return total


def labelled_cycles(parts):
    """同时由双向零边表达。对每个简单环枚举平行边，取全部正权环的标签集。"""
    order,date=defaultdict(set),defaultdict(set)
    for i,(lt,days,equal) in parts.items():
        for a,b in lt:
            order[a,b].add((1,i))
            date[a,b].add((0,i))
        for a,b,d in days:
            date[a,b].add((d,i))
        for a in equal:
            for edge in ((a,NOW),(NOW,a)):
                order[edge].add((0,i))
                date[edge].add((0,i))
    first,second=set(),set()
    for graph,out in ((order,first),(date,second)):
        for path in circuits(graph):
            for choice in product(*(graph[e] for e in zip(path,path[1:]+path[:1]))):
                if sum(d for d,_ in choice)>0:
                    out.add(frozenset(i for _,i in choice))
    all_sets=first|second
    minimal={c for c in all_sets if not any(d<c for d in all_sets)}
    require(all(len(c)==2 and fit(parts,c) and all(not fit(parts,c-{x}) for x in c)
                for c in minimal),"极小环撤项")
    require(all(any(d<=c for d in minimal) for c in all_sets),"漏掉环")
    return minimal,(len(first),len(second),len(all_sets)-len(minimal))


def all_obstacles(j,n,parts,detail):
    """任意原程序赋值的时标障碍。只把用于给证的标记投回允许输入。"""
    cfg=CONFIGS[n]
    p=j["program"]
    active=j["profiles"][cfg]["active"]
    rules=p["laws"]
    external=relevant(rules,active)[0]
    options=_options(p,cfg,active,None)[0]
    minimal,counts=labelled_cycles(parts)
    ancestors=set().union(*minimal)
    producers={}
    while True:
        before=len(ancestors)
        for ix in active:
            xs,y=rules[ix][:2]
            if y not in ancestors:
                continue
            require(len(xs)==1,(ix,xs))
            producers[ix]=(xs[0],y)
            ancestors.update(xs)
        if len(ancestors)==before:
            break
    require(not (ancestors & set(j["instantiation"]["shared_atoms"])) and TOPIC not in ancestors,
            "共享参数或受诊者进入时标依赖")
    require(all(a not in ancestors for o in options.values() for a,_ in o["members"]),
            "析取成员进入时标依赖")
    # 所有依赖边都是一元。取有限可达闭包，环不能自己生出依据。
    support={i:{i} if i in external else set() for i in ancestors}
    while True:
        before=sum(map(len,support.values()))
        for a,b in producers.values():
            support[b].update(support[a])
        if sum(map(len,support.values()))==before:
            break
    require(all(support.values()),"旧表从未可达的时间位置")
    lifted={frozenset(pair) for c in minimal for pair in product(*(support[i] for i in c))}
    cores={c for c in lifted if legal(p["atoms"],c)}
    require(all(len(c)==2 and c<=external for c in cores),"输入极小性")
    # 提供每对额外障碍及两个单撤的原程序完整模型，固定可用的共用量。
    fixed=set(j["clinical"]["profiles"][cfg]["common"])
    trial=sorted(cores|{c-{i} for c in cores for i in c}|{frozenset()},key=lambda c:sorted(c))
    inputs=[sorted(c|fixed|{TOPIC}) for c in trial]
    result=_solve(p,active,inputs,cfg)
    _audit(p,active,dict(result,inputs=inputs),cfg)
    require(not result["bad"],("新障碍在旧表已矛盾",cfg,result["bad"][:1]))
    for seed,model in zip(trial,result["model"]):
        ids=parts.keys()&set(model)
        require(bool(fit(parts,ids))==(seed in cores),(cfg,seed,ids))
        if n!=3:
            require({i for i in model if abs(i) in j["instantiation"]["shared_atoms"]}==fixed,"共享值变化")
    require((len(minimal),counts,len(cores),len(ancestors))==
            (828,(16,814,2),181+(n==3),92+(n==3)),("投影边界变化",cfg))
    # 逐层收回试设。同一句的历史记录“在”缺少合格参照。
    layers=[{63580,63583},{50260,50879,64355,64358},{54288,54293},{5624,5626}]
    remaining=cores
    sensitivity=[]
    for group in layers:
        remaining={c for c in remaining if not (c&group)}
        sensitivity.append(len(remaining))
    print(cfg,"时标",len(parts),"环标签集与非极小数",counts,"极小对",len(minimal),
          "前件闭包",len(ancestors),"一元律",len(producers),"原入口排除",len(lifted)-len(cores),
          "新增",len(cores),"逐撤含空组模型",len(trial),"收回试设后",sensitivity)
    if detail and n==2:
        print("余下试设",sorted(map(sorted,remaining)))
        print("全部输入对",sorted(map(sorted,cores)))
    return cores


def old_rejections(g,n,cores):
    cfg=CONFIGS[n]
    ctrl=g["label_boundaries"]["profiles"][cfg]
    data=rows(ctrl)
    # 新核按输入而非结论比较，已包括可能由旧表强制的先后。
    watched=set().union(*cores)
    tested={}
    hits=Counter()
    patients=set(ctrl["patient"])
    for i,(facts,_,_) in enumerate(data):
        key=frozenset(watched.intersection(facts))
        if key not in tested:
            tested[key]=any(c<=key for c in cores)
        if tested[key]:
            hits[key]+=1
            hits["固定受诊者"]+=i in patients
    print(cfg,"旧极小输入",len(data),"固定受诊者",len(patients),"时间输入投影",len(tested),"额外受阻",dict(hits))
    require(not hits,("需重核原反证输入域",hits))


def full_trials(j,parts,verbose):
    p=j["program"]
    prof=j["profiles"]["joint"]
    fixed=set(j["clinical"]["profiles"]["joint"]["common"])
    require(len(prof["active"])==53382 and len(fixed)==34,"完整表版本变化")
    check=Examiner(p,prof["active"],fixed,set(j["instantiation"]["shared_atoms"]))
    external=relevant(p["laws"],prof["active"])[0]
    for i,jj,a,b in CASES:
        one,two=(p["laws"][u] for u in (i,jj))
        require(one[3][a]&4 and two[3][b]&4,("来源改变",i,jj))
        facts=set(one[0]+two[0])|{TOPIC}
        model=check.model(facts)
        require(facts<=external and legal(p["atoms"],facts) and model is not None,(i,jj,facts))
        for law in (one,two):
            require(law[1] in model and check.model(facts|{-law[1]}) is None,("后件未强制",law))
            separate=check.model(set(law[0]))
            require(separate is not None and not fit(parts,parts.keys()&separate),(i,jj,"各支独立"))
        ids=parts.keys()&model
        block=fit(parts,ids)
        require(block,(i,jj,ids))
        for x in sorted(ids):
            if fit(parts,ids-{x}):
                ids.remove(x)
        require(len(ids)==2,(i,jj,ids,block))
        for x in ids:
            require(not fit(parts,ids-{x}),("未得撤项见证",x))
        if verbose:
            print("完整表",i,jj,"给证",sorted(facts),"结论",one[1],two[1],
                  "时间冲突",sorted(ids),block)
    earlier,later=p["laws"][46757],p["laws"][46778]
    require(earlier[3]["WB06D.10@5"]&4 and later[3]["WB06D.12@18"]&4 and
            _form(j,"WB06D.12@18",2)["object"][1]=="不过七日","未周岁限期")
    seed=set(earlier[0]+later[0])
    witness=check.model(seed)
    require(legal(p["atoms"],seed) and witness and {earlier[1],later[1]}<=witness and
            not fit(parts,parts.keys()&witness),"未周岁两项前件")
    for bound in (7,9,12):
        for strict in (0,1):
            for day in (7,8):
                edges=span("起","候",day,day)+[("痂","起",-bound),("候","痂",strict)]
                require(realizable(edges)==(day+strict<=bound),(bound,strict,day))
    print("完整表单列合并后受阻",len(CASES),"组，分支独立可排",2*len(CASES),"支")


def day_checks(g,j,parts,ordinal):
    p=j["program"]
    law=p["laws"][53446]
    require(law[:2]==[[10163],10171] and
            [i for i,x in enumerate(p["laws"]) if x[1] and
             p["atoms"][abs(x[1])][0] in ("time","before")]==[53446],"时标生成律变化")
    require(not any(a=="中满" and b=="病" for a,b in
                    (r[1:] for r in p["atoms"] if r and r[0]=="before")),"反向边")
    bad=Counter()
    for i,(origin,lo,hi) in ordinal.items():
        for z in (5624,5626):
            ids={i,z}
            require(legal(p["atoms"],ids),(i,z))
            fail=bool(fit(parts,ids))
            require(fail==(origin==ONSET and (lo>=4 if z==5624 else hi<=3)),(i,z))
            if fail:
                bad[z]+=1
    # 另把“满”移到第三日开端，仅作口径对照。
    shifted=parts.copy()
    shifted[5624]=([],span(ONSET,NOW,0,1),[])
    shifted[5626]=([],[(ONSET,NOW,2)],[])
    before=labelled_cycles(parts)[0]
    after=labelled_cycles(shifted)[0]
    changed=before^after
    require(all(len(c)==2 and legal(p["atoms"],c) for c in changed) and
            (len(before-after),len(after-before))==(4,5),"分界对读")
    print("第三日起算试设，退出",sorted(map(sorted,before-after)),"新入",sorted(map(sorted,after-before)))
    print("病日与满三日分界",2*len(ordinal),"试组，互斥",dict(bad))
    for key,days in (("SW31.17@15",3),("SW31.17@16",6),("SW31.18@3",3)):
        t=_form(g,key,2)["time"]
        require(t.get("day",t.get("days"))==days,key)
    require(_form(g,"SW31.18@3",2)["time"]["anchor"]=="不知人","起点")
    base=span("起","不知人",2,2)+span("起","末",5,5)
    require(realizable(base+span("不知人","末",3,3)) and
            not realizable(base+span("不知人","末",2,2)),"日差口径")
    stage=_form(g,"SH08E.25@1",2)["time"]
    late=_form(g,"SH08E.25@3",2)["time"]
    require(stage["prior_days"]==late["prior_days"]==[2,3] and
            stage["days"]==[4,5] and late["days"]==[6],"251条")
    gaps={(b-a,c-b) for a,b,c in product(stage["prior_days"],stage["days"],late["days"])}
    require(gaps=={(2,2),(3,1),(1,2),(2,1)},"诊距")
    print("251条相继日差",sorted(gaps))
    require(selected(_form(g,"WB03D.43@7",2)["time"])==[3,5],"三五日不补四日")


def stage_trial(j,n,indexed):
    """三焦首尾的单独对读。两段未治分别核对，中焦允许停留。"""
    cfg=CONFIGS[n]
    p=j["program"]
    active=j["profiles"][cfg]["active"]
    rules=p["laws"]
    js=(38464,38465,38467 if n else 38466)
    require(all(ix in active and rules[ix][3]["WB02A.5@"+str(k)] & (1<<n)
                for k,ix in enumerate(js,24)),cfg)
    fixed=set(j["clinical"]["profiles"][cfg]["common"])
    facts=set().union(*(rules[ix][0] for ix in js))
    require(facts=={3759,50185,52418,53243} and legal(p["atoms"],facts),facts)
    inputs=[sorted(facts|fixed|{TOPIC})]
    result=_solve(p,active,inputs,cfg)
    _audit(p,active,dict(result,inputs=inputs),cfg)
    require(all(rules[ix][1] in result["model"][0] for ix in js),"三焦三律未同时触发")
    (u,m),(k,l),(s,e)=[indexed[rules[ix][1]][0] for ix in js]
    base=[(u,m,1),(k,l,1),(s,e,1)]
    switches=[span(u,s if n else e,0,0),[(m,k,0)],span(l,e if n else s,0,0)]
    count=0
    for flags in product((0,1),repeat=3):
        edges=base+sum((sw for sw,flag in zip(switches,flags) if flag),[])
        feasible=realizable(edges)
        require(feasible==(n!=0 or not all(flags)),(cfg,flags))
        count+=feasible
    print(cfg,"三焦三项对应可排",count,"/ 8")


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--item",help="读取有据联合的一项未定时标")
    parser.add_argument("--detail",action="store_true",help="显示试设冲突的原律、全部给证及闭路")
    args=parser.parse_args()
    doc=load(DATA)
    g=doc["global"]
    verify(g)
    refs=g["temporal_domains"]
    if args.item:
        require(args.item in refs["profiles"]["joint"]["residual"],"此项不在有据联合的未定表")
    quotes=sources(doc,set(refs["items"]))
    sources(doc,{"WB06D.12@18","WB06D.12@16","WB06D.12@17"})
    if args.item:
        print("原文",quotes[args.item])
    print("逐条核回原文",len(quotes))
    j=joined(g)
    graphs=[]
    for n,cfg in enumerate(CONFIGS):
        raw,actual,indexed=inventory(g,n,args.item if n==2 else None)
        parts,ordinal=constraints(j,n,indexed)
        columns(j,n,parts,indexed)
        cores=all_obstacles(j,n,parts,args.detail)
        old_rejections(g,n,cores)
        graphs.append((raw,actual))
        stage_trial(j,n,indexed)
        if n==2:
            occurrences(g,raw)
            maximal_orders("输入先后",{tuple(a[1:]) for a in j["program"]["atoms"] if a and a[0]=="before"})
            maximal_orders("含陈述与五事件序列",actual)
            day_checks(g,j,parts,ordinal)
            full_trials(j,parts,args.detail)
    require(graphs[1]==graphs[2]==graphs[3],"采用、联合、强试的有序对不同")
    for first,last in zip(graphs[0],graphs[2]):
        require(first-last=={("course/始下焦","course/终上焦")} and
                last-first=={("course/始上焦","course/终下焦")} and circuits(first)==circuits(last),
                "三焦首尾异读范围变化")


if __name__=="__main__":
    main()
