"""把每份完整语义组的决策图还原到实际联合规则。Lean 按同步轮独立重算。
每一条原组可按位置恢复最小反证及全部逐撤见证，不展开数千万份重复的赋值。
"""
from collections import Counter,defaultdict
from itertools import combinations
from io import StringIO
import sys

from global_closure import accepted,consequences,supports
from global_conflicts import legal
from global_ledger import require
from global_math import CONFIGS,freeze
from global_solver_families import Index,_ZDD
from global_solver_provenance import grouping
from global_solver_options import _fan,search
from global_solver_labels import rows
from global_replay import invoke

PROOFS=["MedicalHarness.Global.Interpretation.FamilyCertificate."+s for s in
    ("menu_domain","advance_iff","rounds_based","unseeded","exact_cover","members_iff","order_independent",
     "fork_member","without_step","node_iff","union_step","product_step","missing_high","node_antichain",
     "cone_iff","cone_roots_iff","cone_certificate","cone_order","replay_completion","replay_deletion")]
PROOFS.append("MedicalHarness.Global.Solver.Options.conservative")


def _domain(g,p,cfg):
    """从全部后件和原外给项重新取反向依赖。锥外不得有通向拒绝或相反判断的产生式。"""
    active,groups,owners,grouped=grouping(p,cfg,g["citations"])
    require(active==list(accepted(p["laws"],cfg))==g["naming"]["profiles"][cfg]["active"],"整组核验的生效范围")
    domain=set(g["conflicts"][cfg]["external"])
    heads=defaultdict(list)
    for j in active:heads[p["laws"][j][1]].append(j)
    require(0 not in domain and all(k>0 and k>=len(p["atoms"]) for k in groups),"输入与组号相撞")
    possible=domain|heads.keys()
    opposites=sorted({abs(x) for x in heads if x!=0 and -x in possible})
    required=set(opposites)|{-x for x in opposites}
    todo=[0,*required]
    cone=set()
    while todo:
        for j in heads.get(todo.pop(),()):
            if j in cone:continue
            cone.add(j)
            for x in p["laws"][j][0]:
                if x not in required:
                    required.add(x)
                    todo.append(x)
    targets=required|{0}
    require(cone=={j for j in active if p["laws"][j][1] in targets}
            and all(set(p["laws"][j][0])<=required for j in cone),"反向锥未闭合")
    menu={k for j in cone for k in owners[j]}
    return dict(active=active,groups=groups,owners=owners,grouped=grouped,domain=domain,
                signed=opposites,terms=required,cone=sorted(cone),facts=domain&required,menu=menu)


def _validate(p,ctx,r):
    """不使用生成端的次序假设。任意变量排列均须双向无遗漏。"""
    index=Index(r)
    order=r["order"];nodes=r["nodes"];root=r["root"]
    facts=ctx["facts"]; goals=ctx["terms"]
    require(set(order)==ctx["menu"]|facts and r["grouped"]==ctx["grouped"],"遗漏启用的组或观察")
    summary=r["summary"]
    require(summary["active"]==len(ctx["active"]) and summary["groups"]==len(ctx["groups"]) and
            summary["external"]==len(ctx["domain"]) and summary["cone"]==len(ctx["cone"]) and
            summary["terms"]==len(goals) and summary["variables"]==len(order) and
            summary["nodes"]==len(nodes) and summary["minimal"]==index.counts[root] and
            summary["deletions"]==index.deletions[root],"整组计数依据不符")
    require(summary["first"]==index.nth(0) and summary["last"]==index.nth(summary["minimal"]-1)
            and 1<=r["rounds"]<=len(ctx["cone"])+1,"首尾或轮次错误")
    require([x for x,_ in r["upper"]]==sorted(goals) and
            len(set(map(tuple,nodes)))==len(nodes),"支持项重复或缺失")
    reached=set()
    pending=[root,*[v for _,v in r["upper"]]]
    while pending:
        q=pending.pop()
        require(type(q) is int and 0<=q<len(nodes)+2,"支持编号越界")
        if q>=2 and q not in reached:
            reached.add(q)
            pending.extend(nodes[q-2][1:])
    require(len(reached)==len(nodes),"无来源的子图")
    # 明确规定两个以上日期相交的充分条件。不同原点各自选日，不把分娩日当发病日。
    for i in facts:
        t=p["atoms"][abs(i)]
        if i>0 and t[0]=="time" and t[1] and isinstance(t[1][0],(list,tuple)):
            pos=dict(t[1])
            if pos.get("op") in ("day_in","day_choice","day_index"):
                ds=set(pos.get("days",pos.get("choices",())))
                require(ds and len(ds)==max(ds)-min(ds)+1,"未证明非连续候选日两两相交足够")
    illegal={frozenset(pair) for pair in combinations(facts,2) if not legal(p["atoms"],set(pair))}
    require(len(illegal)==len(r["invalid"]) and illegal=={frozenset(x) for x in r["invalid"]},
            "输入域遗漏或多排除了一个允许组合")
    return index


def emit(g,p,names):
    stream=StringIO()
    def line(xs):
        stream.write(" ".join(map(str,xs))+"\n")
    line([len(names)])
    for name in names:
        r=g["families"]["profiles"][name]
        ctx=_domain(g,p,name)
        index=_validate(p,ctx,r)
        order={key:i for i,key in enumerate(r["order"])}
        counts=r["summary"]
        line([len(order),len(r["nodes"]),len(ctx["facts"]),len(ctx["cone"]),len(r["invalid"]),
              len(r["upper"]),r["root"],index.counts[index.root],counts["deletions"]])
        for node in r["nodes"]:line(node)
        for key in sorted(ctx["facts"]):line([key,order[key]])
        # 对照组支持按实际所有者列出。独立回放逆序扫描同一份生效律。
        for j in reversed(ctx["cone"]):
            needs,head=p["laws"][j][:2]
            keys=ctx["owners"][j]
            line([head,len(keys),*(order[k] for k in keys),*needs])
        line(ctx["signed"])
        for a,b in r["invalid"]:line([order[a],order[b]])
        for row in r["upper"]:line(row)
    return stream.getvalue()


def replay(g,p):
    from controls import reject
    for name in CONFIGS:
        packet=emit(g,p,[name])
        print(name,invoke(["--run","ReplayFamilies.lean"],packet,1),flush=True)
        if name=="joint":
            lines=packet.splitlines()
            # 保留整张图、所有输入和声称的总数，只偷换一个非空支持根。
            n=next(i for i in range(len(lines)-1,len(lines)-1-len(g["families"]["profiles"][name]["upper"]),-1)
                   if lines[i].split()[1]!="0")
            lines[n]=lines[n].split()[0]+" 0"
            reject(lambda:invoke(["--run","ReplayFamilies.lean"],"\n".join(lines)+"\n",1),"伪造已达结论的整组支持")


def _mask(index,keys):
    # 逐结点判定是否至少有一条路径只取给定开关。0 和 1 的判据恰是空族和空集。
    bits=[False,True]
    order=index.order
    for rank,low,high in index.nodes:
        bits.append(bits[low] or order[rank] in keys and bits[high])
    return bits


def identified(g,p,cfg,index,number,*,all_deletions=True):
    """一个极小成员的原输入、受选完整规则、正向反证和撤任一开关的全部取值。"""
    r=g["families"]["profiles"][cfg]
    base=len(p["atoms"])
    keys=index.nth(number)
    require(index.rank(keys)==number,("整组编号不往返",cfg,number))
    group={n:js for n,js,_,_ in r["grouped"]}
    mask=1<<CONFIGS.index(cfg)
    def split(row):
        facts={k for k in row if k<base}
        selected={k:group.get(k,[k-base]) for k in row if k>=base}
        rules=sorted({j for subset in selected.values() for j in subset})
        require(all(0<=j<len(p["laws"]) and any(b&mask for b in p["laws"][j][3].values()) for j in rules),
                ("选中组带入停用律",number))
        return facts,selected,rules
    facts,selected,active=split(keys)
    require(facts and legal(p["atoms"],facts),"无合法初值的反证")
    _,_,bad=supports(p["laws"],active,[list(sorted(facts))])
    require(0 in bad,"整组开关实际相容")
    proof=bad[0]
    steps=list(proof["derivation"])
    steps.extend(j for kind,j in proof["reason"] if kind=="denial")
    result=dict(keys=keys,facts=sorted(facts),selected=[[k,v] for k,v in selected.items()],
                steps=steps,reasons=proof["reason"],releases=[])
    if not all_deletions:return result
    for pos,name in enumerate(keys):
        keep=set(keys)-{name}
        given,_,laws=split(keep)
        # 先重算锥内支持，再自外给项起算整个菜单。域外部分也必须逐条满足。
        bits=_mask(index,keep)
        required={a for a,q in r["upper"] if bits[q]}
        require(not bits[index.root],"撤项后仍命中冲突族")
        live,_,failed=consequences(p["laws"],laws,[sorted(given)])
        derived={a for a,z in live.items() if z}
        require(not failed and required==derived.intersection(x for x,_ in r["upper"]),
                ("逐撤后支持失联",number,pos))
        enabled=set(laws)
        any_of={i:o for i,o in enumerate(p["options"]) if o["operator"]=="any" and
                o["mask"]&mask and o["denial"] in enabled}
        model=search(p["laws"],_fan(p["laws"],laws),any_of,derived)
        require(model is not None and given<=model and not any(-x in model for x in model) and
                all(not model.issuperset(p["laws"][j][0]) or p["laws"][j][1] in model for j in laws) and
                all(o["trigger"] not in model or any(a in model and b not in model for a,b in o["members"])
                    for o in any_of.values()),("撤项赋值回放失败",cfg,number,name))
        result["releases"].append(dict(position=pos,removed=name,input=sorted(given),active=laws,
                                       model=sorted(model)))
    return result


def _uses(index):
    seen=set()
    pending=[index.root]
    while pending:
        i=pending.pop()
        if i<2 or i in seen:continue
        seen.add(i)
        _,lo,hi=index.nodes[i-2]
        pending.extend((lo,hi))
    return {index.order[index.nodes[i-2][0]] for i in seen}


def _inside(index,base,conditions):
    """列出全部原输入为这一试例子集的族下标。允许所有来源开关。"""
    allowed=set(conditions)
    possible=[False,True]
    for rank,lo,hi in index.nodes:
        k=index.order[rank]
        possible.append(possible[lo] or (k>=base or k in allowed) and possible[hi])
    todo=[(index.root,0)]
    answer=[]
    while todo:
        n,offset=todo.pop()
        if not possible[n]:continue
        if n==1:
            answer.append(offset)
            continue
        rank,lo,hi=index.nodes[n-2]
        key=index.order[rank]
        if key>=base or key in allowed:todo.append((hi,offset+index.counts[lo]))
        todo.append((lo,offset))
    return answer


def _ref(g,p,cfg):
    from global_disputes import _consequences,_goal
    from global_decisions import key_refs
    from global_named import joined
    v=joined(g)
    r=g["families"]["profiles"][cfg]
    index=Index(r)
    used=_uses(index)
    base=len(p["atoms"])
    multi={q:xs for q,xs,_,_ in r["grouped"]}
    paths=sorted({j for k in used if k>=base for j in multi.get(k,[k-base])})
    links={x["id"]:x["sources"] for x in v["correspondences"]}
    refs={j:key_refs(p,links,j,1<<CONFIGS.index(cfg)) for j in paths}
    items=sorted({k for xs in refs.values() for k in xs})
    locations=sorted({k.split("@")[0] for k in items})
    inputs,_=_consequences(v,cfg)
    topic=v["clinical"]["profiles"][cfg]["topic"]
    positions=set(v["clinical"]["profiles"][cfg]["columns"])
    seen={}
    occurrences=[]
    for kind,n in inputs:
        supplied=set(p["inputs"][n])
        if kind=="patient" or kind=="requirement" and n in positions:
            supplied.add(topic)
        hits=_inside(index,base,supplied)
        require(hits,("极小族未覆盖实际冲突",cfg,kind,n))
        for h in hits:seen.setdefault(h,kind)
        occurrences.append([kind,n,hits])
    samples={}
    for i in sorted({0,r["summary"]["minimal"]-1}|seen.keys()):
        result=identified(g,p,cfg,index,i)
        kind,argument=_goal(p,result["steps"],result["facts"])
        result.update(kind=seen.get(i,"conditional"),reason=kind,argument=argument,
                      sources=sorted({k for j in result["steps"] for k in refs[j]}))
        samples[str(i)]=result
    types=Counter(seen.values())
    types["conditional"]=r["summary"]["minimal"]-len(seen)
    return dict(items=items,locations=locations,paths=[[j,refs[j]] for j in paths],
                occurrences=occurrences,counts=dict(types),sample=samples)


def add_ledger(g,p):
    from global_disputes import _evidence
    family=g["families"]
    family.update(proofs=PROOFS,
        ledger={cfg:_ref(g,p,cfg) for cfg in CONFIGS},
        reconstruction="按 order 和 nodes 取第 i 个选择。小于原子表长度的是有符号外给项。完整规则组由 grouped 回查，"
         "其余单律组以组号减原子表长得律号。给定其余开关从外给起算，按 upper 取锥内支持，"
         "按剩余规则正向补全并为已触发的析取选择可取项。重建入口 global_family_check.identified。"
         "paths 及 items 按曾入极小组的全部律和依据计。逐组具体步骤可含更少的分支和引文。")
    family["evidence"]=_evidence(g,family["ledger"])


def _erase(r,base,topic):
    """从完整选择族消去规则组变量，再消去普通受诊者，保留包含极小输入。"""
    d=_ZDD(r["order"])
    table=[0,1]
    for rank,lo,hi in r["nodes"]:
        a,b=table[lo],table[hi]
        k=r["order"][rank]
        if k>=base or k==topic:value=d.union(a,b)
        else:value=d.node(rank,a,d.without(b,a))
        table.append(value)
    from global_solver_families import _compact
    diagram,root,_=_compact(d,table[r["root"]],{})
    return Index(dict(nodes=diagram,root=root,order=r["order"]))


def _projection(g,p,cfg):
    r=g["families"]["profiles"][cfg]
    fixed=g["label_boundaries"]["profiles"][cfg]
    raw=rows(fixed)
    topic=fixed["topic"]
    patient=set(fixed["patient"])
    base=len(p["atoms"])
    ordinary=_erase(r,base,None)
    personal=_erase(r,base,topic)
    require(ordinary.counts[ordinary.root]==len(raw) and personal.counts[personal.root]==len(patient),
            "完整冲突族的固定输入投影数与直接求解不同")
    for n,(xs,_,_) in enumerate(raw):
        require(ordinary.rank(xs) is not None,("完整选择未覆盖直接反证",n))
        if n in patient:
            require(personal.rank([x for x in xs if x!=topic]) is not None,("同一受诊者投影缺失",n))


def verify(g,p):
    from controls import reject
    from global_disputes import _evidence
    family=g["families"]
    require(family["format"]=="minimal-group-zdd-v1" and family["proofs"]==PROOFS and
            set(family["profiles"])==set(CONFIGS)==set(family["ledger"]) and
            all(name in g["dependencies"] for name in PROOFS),"极小整组证书范围或证明缺失")
    missing=[k for k,x in family["evidence"].items() if "text" not in x and "feature" not in x]
    require(not missing and family["evidence"]==_evidence(g,family["ledger"]),
            ("完整命名表的冲突来源缺失或裁读错位",missing))
    prior=sys.getrecursionlimit()
    try:
        sys.setrecursionlimit(max(prior,12000))
        for cfg in CONFIGS:
            r=family["profiles"][cfg]
            ctx=_domain(g,p,cfg)
            _validate(p,ctx,r)
            _projection(g,p,cfg)
            require(freeze(_ref(g,p,cfg))==freeze(family["ledger"][cfg]),("极小选择的裁读来源错位",cfg))
            corrupt=dict(r,grouped=r["grouped"][1:])
            reject(lambda:_validate(p,ctx,corrupt),"多处分项来源遗漏")
            print(f"{cfg} 完整语义组 {r['summary']['minimal']}，逐删位置 {r['summary']['deletions']}，"
                  f"已逐项核对固定规则及固定受诊者两种投影。",flush=True)
    finally:
        sys.setrecursionlimit(prior)
    return True
