"""固定同书分类投射，求原外给域的全部极小冲突。所有生效律始终开启。

cores 每行是 [有符号输入, 反证律号, 逐删模型号]。行内第 i 个模型包含其余
全部输入且不含第 i 项。同一完整模型可见证多次撤项，额外补值不代表必然结论。
patient 仅列固定受诊者后保留的原行号，撤项位置仍用原行序。upper 是支持上界，
只用于证明没有漏掉另一组反证。原规则表、原子编号和先定允许域均不改写。
"""
from collections import defaultdict,deque
from itertools import chain
from io import StringIO

from global_closure import accepted
from global_conflicts import (Frontier,CoverIndex,conjunction,legal,minimal_keys,
                              relevant,residual_indices)
from global_instantiation import _boundary,_shared
from global_ledger import require
from global_math import CONFIGS
from global_program import ordered_codes
from global_replay import emit,invoke
from global_solver_archive import Rows,_encode,SUPPORT
from global_solver_options import _fan,_options,_structure,search
from global_solver_patient import _topic
from global_solver_projection import _verification_index
from global_solver_trials import _audit

COLUMNS=("facts","laws","witnesses")
PROOFS=["MedicalHarness.Global."+k for k in (
    "Joint.cover_exact","Joint.support_bound","Joint.no_uncovered",
    "Replay.trace_sound","Replay.sound","Solver.Options.conservative",
    "Solver.Patient.projected_cover","Solver.Patient.minimal_covered",
    "Interpretation.LabelClosure.signed_cover_iff","Interpretation.LabelClosure.all_inputs_iff")]
SCOPE=("原外给域上固定全部生效规则。cores 的三个字段依次是外给项、反证步骤、按位置撤项的模型号。"
       "模型只见证存在，额外补值不作病历。patient 保留原行号，受诊者不再可撤。"
       "有共同参数的配置按同一份共享量回代。原规定列无法共存时仅给局部见证，不宣称整体可满足。")


def _links(g,p):
    old=g["program"]
    n=len(old["laws"])
    require(old["atoms"]==p["atoms"] and old["options"]==p["options"]
            and p["laws"][:n]==old["laws"],"分类投射改动了原表")
    extra=p["laws"][n:]
    if "naming" in g:require(extra==g["naming"]["laws"],"分类续表与原分项登记不符")
    pairs=set()
    for body,h,role,origins in extra:
        require(len(body)==1 and role=="bridge" and origins and
                all(s.startswith("link/state.") and bits==15 for s,bits in origins.items()) and
                all(type(x) is int and 0<x<len(p["atoms"]) for x in (*body,h)) and
                body[0]!=h and p["atoms"][h][0] in ("class","scope"),"新增分类边不符合声明")
        for key in origins:
            source=key.removeprefix("link/state.").removeprefix("name.")
            heads={old["laws"][j][1] for j in g["citations"][source]["laws"]
                   if old["laws"][j][2]=="direct" and old["laws"][j][3].get(source)==15}
            require(heads=={body[0]},("分类起点没有唯一的原文判断",source))
        pairs.add((body[0],h))
    require(len(pairs)==len(extra),"同端点的分类边没有合并来源")
    return extra


def _context(g,p,name):
    laws=p["laws"]
    active=list(accepted(laws,name))
    n=len(g["program"]["laws"])
    old=g["profiles"][name]
    require(active==old["active"]+list(range(n,len(laws))),"扩展表生效范围不符")
    external,signed,targets,cone=relevant(laws,active)
    original=relevant(laws,old["active"])[0]
    require(external==original and all(law[1] in external for law in laws[n:]),
            ("投射目标超出原外给域",name))
    topic=_topic(g)
    require(topic in external and -topic not in external,"受诊者条件不在原输入域")
    shared=_boundary(g["program"])
    params=_shared(g["program"],old,shared)
    if "instantiation" in g:
        require(g["instantiation"]["profiles"][name]["shared"]==params,
                "原共同参数不同")
    fixed=sorted(params["forced_or_selected"]) if params["extension"] else []
    require(not any(abs(x) in shared for x in chain(external,targets)) or not params["extension"],
            "共用量进入冲突依赖，需要另核共同参数")
    options,_,blocks=_options(p,name,active,None)
    domain,_=_structure(p,active,options,blocks)
    require(not any(-x in blocks for x in fixed),"共用量直接排除了析取候选")
    return dict(active=active,external=external,signed=signed,targets=targets,cone=cone,
                topic=topic,shared=shared,fixed=fixed,uniform=params["extension"],
                options=options,domain=sorted(set(domain).union(fixed)))


def _solve(p,ctx):
    """每个前件只保留外给项的包含极小集。反证步骤不进入极小性比较。"""
    laws=p["laws"]
    support={a:Frontier() for a in ctx["targets"] if a}
    for a in ctx["external"] & ctx["targets"]:
        support[a].insert(frozenset((a,)),())
    fan=defaultdict(list)
    todo=deque()
    denials=[]
    for j in ctx["cone"]:
        body,head=laws[j][:2]
        if head:
            todo.append(j)
            for x in body:fan[x].append(j)
        else:denials.append((body,(j,)))
    pending=set(todo)
    while todo:
        j=todo.popleft()
        pending.remove(j)
        body,h=laws[j][:2]
        for facts,path in conjunction([support[x] for x in body]):
            if legal(p["atoms"],facts) and support[h].insert(facts,tuple(dict.fromkeys(path+(j,)))):
                for k in fan[h]:
                    if k not in pending:pending.add(k);todo.append(k)
    denials.extend(([a,-a],()) for a in ctx["signed"])
    candidates={}
    for body,ending in denials:
        for facts,path in conjunction([support[x] for x in body],terminal=True):
            if legal(p["atoms"],facts):
                candidates.setdefault(facts,tuple(dict.fromkeys(path+ending)))
    kept=sorted(minimal_keys(candidates),key=ordered_codes)
    return [(list(ordered_codes(xs)),list(candidates[xs])) for xs in kept],support


def _patients(cores,topic):
    projected={frozenset(xs)-{topic}:i for i,(xs,_) in enumerate(cores)}
    require(len(projected)==len(cores) and all(projected),"原边界非反链或受诊者单给即冲突")
    return [projected[k] for k in minimal_keys(projected)]


class _Models:
    """尽量复用已构造的赋值。仅在新增输入与全部原取值可共存时才扩充。"""
    def __init__(self,p,ctx):
        self.p=p
        self.ctx=ctx
        self.fan=_fan(p["laws"],ctx["active"])
        self.sensitive={i for i,x in enumerate(p["atoms"]) if x and x[0] in ("time","before","formulation")}
        self.models=[]
        self.has=defaultdict(int)
        self.blocked=defaultdict(int)

    def extend(self,old,add):
        # old 已闭合，只有至少使用一个新增项的规则才可能被首次触发。
        known=set(add)
        todo=list(known)
        while todo:
            x=todo.pop()
            if not x or -x in old or -x in known:return None
            for j in self.fan.get(x,()):
                need,h=self.p["laws"][j][:2]
                if h in known or h in old:continue
                if all(a in known or a in old for a in need):
                    known.add(h)
                    todo.append(h)
        if not legal(self.p["atoms"],self.sensitive.intersection(old|known)):return None
        return known

    def add(self,given,omit):
        # 已有被撤项的模型必不能见证此项。单项扩充失败后，扩大该模型仍不能补入它。
        available=((1<<len(self.models))-1)&~self.has[omit]
        for x in given:available &= ~(self.blocked[x]|self.has[-x])
        while available:
            bit=available & -available
            available-=bit
            i=bit.bit_length()-1
            old=self.models[i]
            delta=given-old
            more=self.extend(old,delta)
            if more is not None:
                require(omit not in more,"撤去后又推出被撤项")
                old.update(more)
                for a in more:self.has[a]|=bit
                return i
            if len(delta)==1:self.blocked[next(iter(delta))]|=bit
        model=self.extend(set(),given.union(self.ctx["fixed"]))
        require(model is not None and omit not in model,("撤项后仍有冲突",sorted(given),omit))
        i=len(self.models)
        self.models.append(model)
        for x in model:self.has[x]|=1<<i
        return i

    def references(self,xs,patient):
        # 第 i 位代表第 i 个模型。前缀与后缀取交，恰得除当前项外全部命中的模型。
        t=self.ctx["topic"]
        need_topic=patient and t not in xs
        initial=(1<<len(self.models))-1
        if need_topic:initial &= self.has[t]
        left=[initial]
        for x in xs:left.append(left[-1]&self.has[x])
        right=initial
        refs=[0]*len(xs)
        for i in range(len(xs)-1,-1,-1):
            x=xs[i]
            live=left[i]&right&~self.has[x]
            if live:refs[i]=(live&-live).bit_length()-1
            else:
                given=set(xs)-{x}
                if need_topic:given.add(t)
                refs[i]=self.add(given,x)
            right &= self.has[x]
        return refs

    def finish(self):
        result=[]
        for m in self.models:
            model=search(self.p["laws"],self.fan,self.ctx["options"],m)
            require(model is not None and legal(self.p["atoms"],model),"模型的析取或时序不合法")
            if self.ctx["uniform"]:
                require({x for x in model if abs(x) in self.ctx["shared"]}==set(self.ctx["fixed"]),
                        "撤项模型改变共同参数")
            result.append(sorted(model))
        return result


def _summary(ctx,n,deleted,models,patient,pdeleted):
    return dict(active=len(ctx["active"]),external=len(ctx["external"]),cone=len(ctx["cone"]),
                minimal=n,deletions=deleted,models=models,shared=ctx["uniform"],
                patient=patient,patient_deletions=pdeleted)


def _profile(g,p,name):
    ctx=_context(g,p,name)
    cores,support=_solve(p,ctx)
    upper=[[x,_encode((list(ordered_codes(s)) for s in items),SUPPORT,256)]
           for x,items in sorted(support.items())]
    del support
    patient=_patients(cores,ctx["topic"])
    keep=set(patient)
    pool=_Models(p,ctx)
    encoded=_encode(([xs,path,pool.references(xs,i in keep)] for i,(xs,path) in enumerate(cores)),
                    COLUMNS,256)
    model=pool.finish()
    deleted=sum(len(xs) for xs,_ in cores)
    pdeleted=sum(len(cores[i][0])-(ctx["topic"] in cores[i][0]) for i in patient)
    return dict(summary=_summary(ctx,len(cores),deleted,len(model),len(patient),pdeleted),
                cores=encoded,model=model,upper=upper,patient=patient,fixed=ctx["fixed"],
                topic=ctx["topic"])


def build(g,program):
    """program 为在原规则末尾追加同书命名关系后的完整表。"""
    return dict(links=_links(g,program),profiles={k:_profile(g,program,k) for k in CONFIGS},
                proofs=list(PROOFS),scope=SCOPE)


def rows(record):
    """按下标读一组，或按页遍历。"""
    return Rows(record["cores"],COLUMNS)


def witness(record,index,position,*,patient=False):
    """取实际撤后输入和完整赋值。位置和边界编号均从零开始，患者层沿用同一编号。"""
    xs,trace,refs=rows(record)[index]
    t=record["topic"]
    require(type(position) is int and 0<=position<len(xs),"撤项编号越界")
    if patient:require(index in record["patient"] and xs[position]!=t,"固定受诊者不可撤或边界已吸收")
    n=refs[position]
    require(type(n) is int and 0<=n<len(record["model"]),"模型编号越界")
    actual=set(xs)-{xs[position]}
    if patient:actual.add(t)
    model=record["model"][n]
    require(actual<=set(model) and xs[position] not in model,"见证不符合实际撤项")
    return dict(facts=xs,trace=trace,omitted=xs[position],input=list(ordered_codes(actual)),
                fixed=record["fixed"],reference=n,model=model)


def _check_models(p,ctx,record):
    models=record["model"]
    require(ctx["fixed"]==record["fixed"] and ctx["topic"]==record["topic"],"受诊者或公共量改变")
    fixed=set(ctx["fixed"])
    inputs=[]
    presence=defaultdict(int)
    for i,m in enumerate(models):
        vals=set(m)
        require(all(type(x) is int for x in m) and m==sorted(vals) and
                all(0<abs(x)<len(p["atoms"]) for x in m) and legal(p["atoms"],vals),
                ("公共见证正反、时钟、方本或事件次序不合法",i))
        if ctx["uniform"]:
            require({x for x in vals if abs(x) in ctx["shared"]}==fixed,("公共参数改变",i))
        inputs.append(sorted(fixed.union(vals & ctx["external"])))
        for x in m:presence[x]|=1<<i
    return inputs,presence


def _trace(laws,active,facts,path):
    """只用真实外给项启动反证，不假定见证中额外补入的任何项。"""
    known=set(facts)
    require(path and len(path)==len(set(path)),"反证为空或步骤重复")
    for n,j in enumerate(path):
        require(type(j) is int and j in active,"反证步骤越界或停用")
        body,h=laws[j][:2]
        require(known.issuperset(body),("反证缺前件",j))
        if not h:
            require(n+1==len(path),"拒绝后仍使用后续步骤")
            return
        known.add(h)
    require(any(-a in known for a in known),"没有拒绝或正反冲突")


def _positions(xs,refs,limit,presence,topic,patient):
    """每个删项位置都显式指定一个模型。第 i 项须在其余所有模型中，且在自己的模型中缺席。"""
    require(len(xs)==len(refs)==len(set(refs)) and
            all(type(i) is int and 0<=i<limit for i in refs),"撤项模型引用错误")
    bits=sum(1<<i for i in refs)
    for x,i in zip(xs,refs):
        require(presence[x]&bits==bits^(1<<i),("撤项见证缺余项或仍有被撤项",i,x))
    if patient and topic not in xs:
        require(presence[topic]&bits==bits,"固定受诊者后缺少实际受诊者")
    return bits


def _coverage(p,ctx,record,cores):
    """从登记上界逐个检查各条产生式。任一拒绝或相反判断都要命中登记边界。
    此处不调用生成器的队列和证明路径。与允许域互斥的前缀不能给出合法的反例。
    """
    families={}
    for x,encoded in record["upper"]:
        require(type(x) is int and x not in families,"支持上界重号")
        choices=[]
        for xs in Rows(encoded,SUPPORT):
            fs=frozenset(xs)
            require(fs and fs<=ctx["external"] and len(fs)==len(xs) and legal(p["atoms"],fs),
                    ("上界支持不是合法的原外给项",x))
            choices.append(fs)
        families[x]=choices
    require(set(families)==ctx["targets"]-{0},"上界缺失依赖列")
    covers={0:CoverIndex(cores)}
    selectors={}
    for x,sets in families.items():
        cov=covers[x]=CoverIndex(set(sets))
        require(len(sets)==len(cov.keys) and not any(map(cov.smaller,sets)),("非极小或重复支持",x))
        if x in ctx["external"]:require(frozenset([x]) in cov.keys,("遗漏外给支持",x))
        if len(sets)>1:selectors[x]=residual_indices(sets)

    def closed(needs,xs,h):
        if covers[h].covered(xs) or not legal(p["atoms"],xs):return True
        if not needs:return False
        x,*rest=needs
        options=families[x]
        ids=selectors[x](xs) if x in selectors else range(len(options))
        return all(closed(rest,xs|options[i],h) for i in ids)

    for j in ctx["cone"]:
        need,h=p["laws"][j][:2]
        require(closed(sorted(need,key=lambda x:len(families[x])),frozenset(),h),
                ("支持没有覆盖生效规则",j))
    for a in ctx["signed"]:
        require(closed(sorted((a,-a),key=lambda x:len(families[x])),frozenset(),0),
                ("正反冲突未覆盖",a))
    del closed


def _verify_profile(g,p,name,record):
    ctx=_context(g,p,name)
    inputs,presence=_check_models(p,ctx,record)
    models=record["model"]
    _audit(p,ctx["active"],dict(inputs=inputs,model=models,bad=[]),name)
    active=set(ctx["active"])
    topic=ctx["topic"]
    patient=record["patient"]
    source=rows(record)
    require(patient==sorted(set(patient)) and all(type(i) is int and 0<=i<len(source) for i in patient),
            "受诊者投影下标无效")
    selected=set(patient)
    originals=[]
    prev=()
    used=deleted=pdeleted=0
    for i,(xs,path,refs) in enumerate(source):
        fs=frozenset(xs)
        ordered=ordered_codes(xs)
        require(tuple(xs)==ordered and ordered>prev and fs<=ctx["external"] and legal(p["atoms"],fs),
                ("输入不合法或编号顺序改变",i))
        prev=ordered
        _trace(p["laws"],active,fs,path)
        used|=_positions(xs,refs,len(models),presence,topic,i in selected)
        deleted+=len(xs)
        if i in selected:pdeleted+=len(xs)-(topic in fs)
        originals.append(fs)
    require(used==(1<<len(models))-1,"有未用于撤项的见证")
    expected=_summary(ctx,len(source),deleted,len(models),len(patient),pdeleted)
    require(record["summary"]==expected,"固定标签边界计数不符")
    _coverage(p,ctx,record,set(originals))
    # 每条原边界投影后必须包含某个保留项；保留项之间不存在包含。
    residual=[originals[i]-{topic} for i in patient]
    require(all(residual),"受诊者单给即冲突")
    lookup=_verification_index(residual)
    for i,fs in enumerate(originals):
        hit=lookup(fs-{topic})
        require(hit and (i not in selected or [patient[k] for k in hit]==[i]),
                ("患者投影遗漏或保留了非极小项",i))
    return expected


def _header(g,p,data):
    require(data["links"]==_links(g,p) and set(data["profiles"])==set(CONFIGS) and
            data["proofs"]==PROOFS and data["scope"]==SCOPE,"新增有向规则、配置或结论范围不同")
    if "dependencies" in g:
        require(all(k in g["dependencies"] for k in PROOFS),"新增标签的证明依据缺失")


def verify(g,program,data):
    """与建证过程分开，核验反证、完整赋值、逐删引用、支持封闭与固定患者后的覆盖。"""
    _header(g,program,data)
    controls()
    return {k:_verify_profile(g,program,k,data["profiles"][k]) for k in CONFIGS}


def _option_data(p,ctx,inputs,models):
    """原生效律和真析取按同一配置回放，仅传送实际触发选择的见证。"""
    buffer=StringIO()
    def write(xs):buffer.write(" ".join(map(str,xs))+"\n")
    write([1])
    index={j:i for i,j in enumerate(ctx["active"])}
    choices=ctx["options"]
    triggers={x["trigger"] for x in choices.values()}
    activated=[i for i,m in enumerate(models) if not triggers.isdisjoint(m)]
    write([len(index),len(choices),len(activated)])
    for j in index:
        need,h=p["laws"][j][:2]
        write([h,*need])
    for c in choices.values():
        write([c["trigger"],index[c["denial"]],*chain.from_iterable(c["members"])])
    write(ctx["domain"])
    for i in activated:
        write(inputs[i]);write(models[i])
    return buffer.getvalue()


def replay(g,program,data):
    """逐配置回放全体反证与逐删见证。每份模型一次回代，复用处逐位置核对。"""
    _header(g,program,data)
    for name in CONFIGS:
        ctx=_context(g,program,name)
        rec=data["profiles"][name]
        models=rec["model"]
        inputs,presence=_check_models(program,ctx,rec)
        fixed=set(rec["patient"])
        def traces():
            for i,(xs,path,ids) in enumerate(rows(rec)):
                _positions(xs,ids,len(models),presence,ctx["topic"],i in fixed)
                yield xs,path
        block=(dict(program,inputs=inputs),dict(active=ctx["active"],model=models,bad=[]),
               dict(cores=traces()))
        print(invoke(["--run","Replay.lean"],emit([block]),1),flush=True)
        print(invoke(["--run","ReplayOptions.lean"],_option_data(program,ctx,inputs,models),1),flush=True)


def controls():
    """新增正标可与原域明否相遇。未给不充当否定，错误复用见证应被拒绝。"""
    from controls import reject
    toy=dict(atoms=[None,["observed","A"],["actual","B"],["class","SH","C"]],
             laws=[[[1],2,"direct",{}],[[2],3,"bridge",{}]])
    ctx=dict(external={1,3,-3},targets={0,1,2,3,-3},cone=[0,1],signed=[3])
    cores,support=_solve(toy,ctx)
    require(cores==[([1,-3],[0,1])],"漏掉分类结论与外给明否的冲突")
    stored=dict(upper=[[x,_encode((list(s) for s in sets),SUPPORT,8)] for x,sets in support.items()])
    _coverage(toy,ctx,stored,{frozenset({1,-3})})
    reject(lambda:_coverage(toy,ctx,stored,set()),"遗漏分类冲突")
    witness_masks=defaultdict(int,{1:2,-3:1,2:3})
    _positions([1,-3],[0,1],2,witness_masks,2,True)
    reject(lambda:_positions([1,-3],[1,0],2,witness_masks,2,True),"错用撤项模型")
    reject(lambda:_positions([1,-3],[0,1],2,witness_masks,3,True),"受诊者缺席")
