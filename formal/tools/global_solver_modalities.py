"""同一动作、同一次决定下规范的解释试验。只在试验中切换排斥或追加遵从假设。
低两位控制宜禁、可禁。高三位仅检验宜必行、可必行、禁必不行这三种额外强读。
所有书中直接律、发生与后果的关系原样保留。主模型不因本试验改变。
"""
from collections import Counter, defaultdict
from itertools import product

from global_closure import accepted, supports
from global_conflicts import certificate, relevant, propagate
from global_ledger import require
from global_math import freeze
from global_program import ordered_codes
from global_replay import emit, invoke
import global_solver_provenance as provenance
from global_solver_options import _options, _structure

NORM = {"advised":1, "permitted":2}
LINK = {"advised":4, "permitted":8, "forbidden":16}
LABELS = ["同次宜禁互斥","同次可禁互斥","宜则必行","可则必行","禁则必不行"]
BASE = 3


def _system(g):
    p, profile = g["program"], g["profiles"]["joint"]
    active = profile["active"]
    require(active == list(accepted(p["laws"],"joint")), "有据联合原表已变化")
    atoms = p["atoms"]
    ids = {freeze(a):i for i,a in enumerate(atoms) if i}
    # 只取已经有同名实际发生字段的动作，不把“汗出”当作“施行发汗”。
    extra, switch, linked = [], {}, []
    for x,term in enumerate(atoms):
        if not term or term[0]!="happened":
            continue
        for mode,bit in LINK.items():
            k = ids.get((mode,"act",*term[1:]))
            if not k:continue
            j = len(p["laws"])+len(extra)
            switch[j] = bit
            extra.append([[k],-x if mode=="forbidden" else x,"bridge",{"modal/"+mode:4}])
            linked.append([bit,j,k,x])
    require({bit for bit,*_ in linked}==set(LINK.values()),"缺少可对照的同一动作发生字段")
    laws = p["laws"]+extra
    full = dict(p,laws=laws)
    active = list(accepted(laws,"joint"))
    choices,_,blocks = _options(full,"joint",active,None)
    _structure(full,active,choices,blocks)
    # 完整前件含同次排斥的每条律均单独归组，不能因此删除提出宜、可、禁的分项。
    for j in active:
        need,head,role,sources = laws[j]
        if "norms" in sources:
            kinds = {atoms[n][0] for n in need}
            require(role=="integrity" and not head and len(need)==2 and set(sources)=={"norms"}
                    and "forbidden" in kinds and atoms[need[0]][1:]==atoms[need[1]][1:],j)
            switch[j] = NORM[(kinds-{"forbidden"}).pop()]
    options = {}
    for z,o in choices.items():
        kinds = {atoms[x][0] for x,_ in o["members"]}
        if kinds & NORM.keys():
            require(len(kinds)==1 and all(b>0 for _,b in o["members"]),o)
            bit = NORM[kinds.pop()]
            options[z]=bit
            switch[o["denial"]]=bit
    # 解除拒绝律后，候选仍须有明确成员。不得因解除宜禁而忽略原有其他后继。
    for j in active:
        for x in laws[j][0]:
            if x in blocks and atoms[x][0] in NORM:
                require(switch.get(j)==NORM[atoms[x][0]],("候选另有未核的联动",j))
    fixed=sorted(set(profile["mandatory"].values()))
    shared=g["instantiation"]["profiles"]["joint"]["shared"]
    require(shared["extension"] and fixed,"联合背景的固定参数未得到见证")
    return dict(program=full,active=active,switch=switch,choices=choices,option_bits=options,
                bridge=extra,links=linked,fixed=fixed,common=shared["forced_or_selected"])


def _classification(g, spec, raw, cert):
    """原分支证书与语义组双向核对。移除拒绝分支后，也要排除另一条证成路径。
    对每条原始反证，检查使它成立的最少开关处已有语义组反证。
    因此任一超集也由该组覆盖。只对这份固定扩展表及明列的五个开关成立。
    """
    p,switch = spec["program"],spec["switch"]
    _,groups,owners,_=provenance.grouping(p,"joint",g["citations"])
    base=len(p["atoms"])
    def mask(steps):
        bits=0
        for j in steps:bits |= switch.get(j,0)
        return bits
    by_key, buckets = {},defaultdict(list)
    for i,(keys,steps,_) in enumerate(cert["cores"]):
        key=frozenset(keys)
        need=mask(steps)
        by_key[key]=need
        buckets[need].append(i)
        require(all(any(group in key for group in owners[j]) for j in steps),
                ("冲突步骤没有语义组",i))
    # 先查等组；另一证明多用组时，再查子集。只要移除一支使同组的另一条路径
    # 改变所需开关，此处就须拒绝复用投影，不能按计数猜测。
    for facts,steps in raw["cores"]:
        enable=mask(steps)
        for own in product(*(owners[j] for j in steps)):
            support=frozenset(facts).union(own)
            if support in by_key and not by_key[support] & ~enable:
                continue
            require(any(core<=support and not need & ~enable for core,need in by_key.items()),
                    ("移除拒绝分支后有遗漏反证",steps))
    old=g["provenance"]["joint"]
    _,previous,_,_=provenance.grouping(g["program"],"joint",g["citations"])
    def meaning(keys,mapping):
        return frozenset((0,k) if k<base else (1,mapping[k]) for k in keys)
    origin={meaning(keys,previous):i for i,(keys,_,_) in enumerate(old["cores"])}
    retained=[[i,origin[meaning(keys,groups)]] for i,(keys,_,_) in enumerate(cert["cores"])
              if not mask(cert["cores"][i][1]) & ~BASE]
    require(sorted(j for _,j in retained)==list(range(len(old["cores"]))),
            "反事实表回到原开关时语义组冲突不符")
    return dict(buckets=[[k,v] for k,v in sorted(buckets.items())],original=retained)


def _allowed(spec, mask):
    return [j for j in spec["active"] if not spec["switch"].get(j,0) & ~mask]


def _case_models(spec, mask, holds, failed):
    """只添加在当前解释下确实可选的析取成员。先沿用不依赖放宽的见证。"""
    models=[[] for _ in spec["program"]["inputs"]]
    for x,indices in holds.items():
        for i in indices:
            if i not in failed:models[i].append(x)
    for z,opt in spec["choices"].items():
        for i in holds[opt["trigger"]]-failed:
            candidates=[x for x,b in opt["members"] if i not in holds[b]]
            if not candidates and spec["option_bits"].get(z,0) & ~mask:
                candidates=[x for x,_ in opt["members"]]
            require(candidates,("候选全部受阻",z,i))
            if not any(x in models[i] for x in candidates):
                models[i].append(candidates[0])
    return [sorted(m) for m in models]


def _sources(laws, steps):
    return sorted({k for j in steps for k,mask in laws[j][3].items()
                   if mask&4 and "@" in k and "/" not in k})


def _bad(errors,allow):
    out=[]
    for i,e in errors.items():
        why=[[kind,j] for kind,j in e["reason"] if kind!="denial" or j in allow]
        if why:out.append(dict(input=i,reason=why,derivation=e["derivation"]))
    return out


def _row(g,spec,mask,holds,hits,errors,buckets):
    p=spec["program"]
    laws=p["laws"]
    a=_allowed(spec,mask)
    bad=_bad(errors,set(a))
    failed={b["input"] for b in bad}
    models=_case_models(spec,mask,holds,failed)
    old=g["profiles"]["joint"]
    before={r["input"] for r in old["bad"]}
    other=set(old["unreachable"])
    options={i:added for i,added,_ in g["option_models"]["joint"]["cases"]}
    changed=[]
    for i,new in enumerate(models):
        if i in failed:continue
        was=set(old["model"][i]).union(options.get(i,()))
        if not (len(was)==len(new) and was.issuperset(new)):
            changed.append([i,sorted(set(new)-was),sorted(was-set(new))])
    # 对每条直接律都检查最小输入。删掉一项排斥，可能使原来冲突的输入重新成为见证。
    by_body={tuple(inp):n for n,inp in enumerate(p["inputs"])}
    direct=[j for j in a if laws[j][2] not in ("integrity","detail","bridge")]
    dead=[j for j in direct if by_body[tuple(laws[j][0])] in failed]
    require(len(direct)==old["branches"] and all(not hits[j]-failed for j in dead),
            ("前件未验或可达性不一致",mask))
    for b in bad:
        i=b["input"]
        b["items"]=_sources(laws,[j for j in a if i in hits[j]])
    def normcount(m):return sum(len(ids) for k,ids in buckets if not k & ~m)
    unchanged=normcount(mask&BASE)
    lost=sorted(other-set(dead))
    added=sorted(set(dead)-other)
    return dict(mask=mask,checked=len(a),branches=len(direct),reachable=len(direct)-len(dead),
                unreachable=dead,unreachable_added=added,unreachable_removed=lost,
                affected_items=_sources(laws,added+lost),bad=bad,models_changed=changed,
                conflicts_added=sorted(failed-before),conflicts_removed=sorted(before-failed),
                impossible=[key for key,i in old["mandatory"].items() if i in failed],
                groups=normcount(mask),groups_removed=normcount(BASE)-unchanged,
                groups_added=normcount(mask)-unchanged)


def _rows(g,spec,classification):
    p=spec["program"]
    rows=[None]*32
    # 只切换空结论时，正向闭包不变。每组发生假设单独重算一次，排斥逐组回代。
    for high in range(0,32,4):
        live,hits,errors=supports(p["laws"],_allowed(spec,high|3),p["inputs"])
        for m in range(high,high+4):
            rows[m]=_row(g,spec,m,live,hits,errors,classification["buckets"])
    return rows


def _activation(spec):
    """按直接来源和受影响输入列出实际依据，不混入仅作为对照的假设。"""
    p=spec["program"]
    laws=p["laws"]
    active=spec["active"]
    _,hits,_=supports(laws,active,p["inputs"])
    trace=[]
    for j,bit in sorted(spec["switch"].items()):
        need,head,_,_=laws[j]
        if not hits[j]:continue
        producers = [n for n in active if laws[n][1] in need and hits[n]&hits[j]]
        trace.append(dict(law=j,switch=bit,inputs=sorted(hits[j]),produced_by=producers,
                          items=_sources(laws,producers)))
    return trace


def _expand_and_check(g,spec,rows):
    """同一模型在多份配置中复用时只回代一次，仍记下它要满足的全部开关。
    普通列与加入全局共同参数的固定实例都回代。前件只需有一个相容完备的赋值。
    """
    p=spec["program"]
    laws=p["laws"]
    old=g["profiles"]["joint"]
    fixed=set(spec["fixed"])
    shared=set(spec["common"])
    common_atoms=set(g["instantiation"]["shared_atoms"])
    cases={i:extra for i,extra,_ in g["option_models"]["joint"]["cases"]}
    base=[tuple(sorted(set(v).union(cases.get(i,())))) for i,v in enumerate(old["model"])]
    by_body={tuple(xs):i for i,xs in enumerate(p["inputs"])}
    primary=[j for j in old["active"] if laws[j][2] not in ("integrity","detail","bridge")]
    required=defaultdict(list)
    for j in primary:required[by_body[tuple(laws[j][0])]].append(j)
    core=set(old["unreachable"])
    failures={x["input"] for x in old["bad"]}
    values={}
    errors={}
    for m,r in enumerate(rows):
        require(m==r["mask"],"解释组合顺序")
        active=set(_allowed(spec,m))
        relevant={j for j in active if j in spec["switch"]}
        require(active-relevant==set(_allowed(spec,0)) and len(active)==r["checked"],"删除直接律")
        bad=set()
        for b in r["bad"]:
            i=b["input"]
            require(i not in bad and b["reason"],"冲突重复或空反证")
            bad.add(i)
            known=set(p["inputs"][i])
            for j in b["derivation"]:
                needs,head=laws[j][:2]
                require(j in active and head and known.issuperset(needs),("反证使用未启用律",m,i,j))
                known.add(head)
            for kind,j in b["reason"]:
                if kind=="opposite":
                    require(j in known and -j in known,("无正反同见",m,i,j))
                else:
                    require(kind=="denial" and j in active and not laws[j][1] and
                            known.issuperset(laws[j][0]),("拒绝律未触发",m,i,j))
            errors[i,tuple(b["derivation"]),tuple(map(tuple,b["reason"]))]=b
        dead=sorted(j for i in bad for j in required[i])
        require(dead==r["unreachable"] and len(primary)==r["branches"] and
                r["reachable"]==len(primary)-len(dead) and r["unreachable_added"]==sorted(set(dead)-core)
                and r["unreachable_removed"]==sorted(core-set(dead)),("可达判定",m))
        require(r["conflicts_added"]==sorted(bad-failures) and r["conflicts_removed"]==sorted(failures-bad)
                and r["impossible"]==[k for k,i in old["mandatory"].items() if i in bad],("冲突范围",m))
        changed={i:(add,remove) for i,add,remove in r["models_changed"]}
        require(len(changed)==len(r["models_changed"]) and not bad.intersection(changed),"模型变动与反证重复")
        for i,original in enumerate(base):
            if i in bad:continue
            result=original
            if i in changed:
                add,remove=changed[i]
                require(set(original).issuperset(remove) and not set(original).intersection(add),"增减位置错误")
                result=tuple(sorted((set(original)-set(remove)).union(add)))
            tag=(i,result)
            values[tag]=values.get(tag,0)|m
    require(len(rows)==32,"解释组合未全")
    # 同一个观测集的不同补全分别校验。不能让不同决策上的许可和禁止互相抵消。
    models=[]
    for (i,m),mask in values.items():
        models.append((i,m,mask))
        if i in fixed:
            full=tuple(sorted(shared.union(m)))
            require({a for a in full if abs(a) in common_atoms}==shared,("固定量参数改变",i))
            if full!=m:models.append((i,full,mask))
    columns=defaultdict(set)
    enabled=defaultdict(set)
    for n,(i,v,m) in enumerate(models):
        w=set(v)
        require(w.issuperset(p["inputs"][i]) and all(x and -x not in w for x in w),
                ("模型漏输入或正反冲突",i,m))
        for x in w:columns[x].add(n)
        for bit in (*NORM.values(),*LINK.values()):
            if bit&m:enabled[bit].add(n)
    for j in spec["active"]:
        needs,head=laws[j][:2]
        joint=set.intersection(*(columns[x] for x in needs))
        bit=spec["switch"].get(j)
        if bit:joint.intersection_update(enabled[bit])
        require(joint<=columns[head],("整表回代失败",j))
    for z,o in spec["choices"].items():
        picks=set()
        bit=spec["option_bits"].get(z)
        for a,b in o["members"]:
            excluded=columns[b] & enabled[bit] if bit else columns[b]
            picks.update(columns[a]-excluded)
        require(columns[o["trigger"]]<=picks,("没有满足析取",z))
    return models,list(errors.values())


def _meta(spec):
    return dict(names=LABELS,base=BASE,links=spec["links"],extra=spec["bridge"],
                switch=sorted([[j,bit] for j,bit in spec["switch"].items()]),
                fixed=len(spec["fixed"]),shared=spec["common"],
                scope="仅试验同一人、同次决定、同一处置上的语气。解除互斥时保留直接规则和全部候选。"
                      "只对已有对应事件的发汗另试三种强制联结。均非从规范断定实际行为。",
                coverage="原表与扩展表分别核验。组数按有来源规则组及合法外给输入共同可撤的包含极小集合计，"
                         "不等于实际送验病例的冲突数。每组按所需开关分桶，启用其全部位才保留。"
                         "逐删见证对应各极小集合，不表示历次解释均成立。",
                proofs=["MedicalHarness.Global.Solver.Provenance."+x for x in
                        ("exact_cover","core_sound","fixed_rules")]+
                        ["MedicalHarness.Global.Solver.Options.conservative",
                         "MedicalHarness.Global.Replay.sound","MedicalHarness.Global.Replay.trace_sound"])


def _edges(rows,activation,projection):
    """每次只改一项解释。触发分项由 activation 的下标回查，前后两个方向都可核。"""
    out=[]
    for bit in (*NORM.values(),*LINK.values()):
        hits=[i for i,r in enumerate(activation) if r["switch"]==bit]
        for before in rows:
            prior=before["mask"]
            if prior & bit:continue
            new=prior|bit
            after=rows[new]
            a={e["input"] for e in before["bad"]}
            b={e["input"] for e in after["bad"]}
            old=set(before["unreachable"])
            now=set(after["unreachable"])
            lost=set(before["impossible"])
            gained=set(after["impossible"])
            # 固定扩展表上的这一步只加强约束。若日后引入替换式解释，必须另行计算。
            require(a<=b and old<=now and lost<=gained,("单开关发生非单调替换",prior,new))
            affected=[k for k,ids in projection["buckets"] if k&bit and not k & ~new]
            count=sum(len(ids) for k,ids in projection["buckets"] if k in affected)
            require(count==after["groups"]-before["groups"],("语义组增量不符",prior,new))
            out.append(dict(before=prior,after=new,switch=bit,activated=hits,
                            groups_added=count,buckets_added=affected,
                            conflicts_added=sorted(b-a),unreachable_added=sorted(now-old),
                            impossible_added=sorted(gained-lost)))
    return out


def build(g):
    spec=_system(g)
    p=spec["program"]
    support=propagate(p,spec["active"])
    raw=certificate(p,spec["active"],support,lazy=True)
    augmented=provenance.build(p,"joint",g["citations"],raw,support)
    families=_classification(g,spec,raw,augmented)
    rows=_rows(g,spec,families)
    _expand_and_check(g,spec,rows)
    activation=_activation(spec)
    return dict(_meta(spec),activation=activation,cover=augmented,projection=families,rows=rows,
                edges=_edges(rows,activation,families))


def verify(g):
    from global_conflicts import review as review_raw
    spec=_system(g)
    p=spec["program"]
    data=g["modal_trials"]
    for k,v in _meta(spec).items():
        require(data[k]==v,("语气解释范围变动",k))
    raw=certificate(p,spec["active"],lazy=True)
    review_raw(p,spec["active"],raw)
    provenance.review(p,"joint",g["citations"],raw,data["cover"])
    projection=_classification(g,spec,raw,data["cover"])
    require(data["projection"]==projection,"按解释开关投影不符")
    require(data["activation"]==_activation(spec),"触发项或引文错接")
    require(data["rows"]==_rows(g,spec,projection),"前件、发生假设或冲突变化不符")
    require(data["edges"]==_edges(data["rows"],data["activation"],projection),"逐项开关对照错位")
    _expand_and_check(g,spec,data["rows"])
    return len(data["rows"]),len(data["cover"]["cores"])


def _blocks(g,spec):
    """公共规则核验每一份不同的输入和补全；额外开关分别核验其全部适用列。
    冲突在具体配置中已经逐步核验启用项，另由 Lean 重放原律及附加桥接的反证。
    """
    p=spec["program"]
    models,errors=_expand_and_check(g,spec,g["modal_trials"]["rows"])
    yield (dict(p,inputs=[p["inputs"][i] for i,_,_ in models]),
           dict(active=_allowed(spec,0),model=[v for _,v,_ in models],bad=[]),None)
    for bit in (*NORM.values(),*LINK.values()):
        js=[j for j,b in spec["switch"].items() if b==bit]
        if not js:continue
        scope={x for j in js for x in [*p["laws"][j][0],p["laws"][j][1]] if x}
        # 单个开关的律只访问 scope 内的原子；逐列取全投影，相同投影仅核一次。
        points=sorted({tuple(x for x in v if x in scope) for _,v,m in models if bit&m})
        require(points,("没有开关见证",bit))
        yield dict(p,inputs=[[] for _ in points]),dict(active=js,model=points,bad=[]),None
    if errors:
        # 全表成立的一份真实见证。错误序列只使用各自配置已启用的律。
        i,v,_=next(x for x in models if x[2]==31)
        payload=[p["inputs"][i]]+[p["inputs"][e["input"]] for e in errors]
        yield dict(p,inputs=payload),dict(active=spec["active"],model=[v]+[[] for _ in errors],
            bad=[dict(e,input=j+1) for j,e in enumerate(errors)]),None


def replay(g):
    spec=_system(g)
    blocks=list(_blocks(g,spec))
    print(invoke(["--run","Replay.lean"],emit(blocks),len(blocks)),flush=True)
    p=spec["program"]
    raw=certificate(p,spec["active"],lazy=True)
    packet=dict(program=p,citations=g["citations"],conflicts={"joint":raw},
                provenance={"joint":g["modal_trials"]["cover"]})
    print(invoke(["--run","ReplayProvenance.lean"],provenance.emit(packet,["joint"]),1),flush=True)
