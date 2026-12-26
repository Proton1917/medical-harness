"""从整组极小证书回指采用范围、实际参与的规则和逐项文本裁读。
切片、命题、完整规则组与撤项见证各存一份。按诉求汇总不等同于冲突数量。"""
from collections import Counter,defaultdict
from global_math import CONFIGS,freeze,PAIRED
from global_ledger import require
from global_decisions import key_refs
from global_solver_provenance import grouping

CAUSE={
    "requirement":"规定必须存在的输入已足以触发这组反证。当前配置没有满足全部非空要求的共同模型。",
    "patient":"将临床分支的适用对象作为同一受诊者时触发。先核跨篇病类和动作是否允许如此解释。",
    "antecedent":"一个原有前件已足以触发。须查本条其余分支、排除语义和代表条件，不能把一支当作整条。",
    "test":"命中预先列出的试设。共现是试验的另给前提，不是多篇共同记录的一个病例。",
    "conditional":"还要同给本组列出的外部输入。没有证据据此断定该组合必有实例。"}
RULES={
    "norm":"限同人同病程同一次处置且方法、部位、受事都相同才要求宜禁或可禁互斥。未断言处置已实施。",
    "options":"触发要求确有可取成员，且每一个候选都被挡住。另须核‘或’是否仅列举，以及选择范围。",
    "order":"只在同一病程同一对事件上考察严格先后。重发、不同次事件不强合。",
    "name":"同一体系的肯定和明否。另体系的标签不能单独否定本体系的判断。",
    "property":"同一观察的同一命题同时出现肯定和明否。需同一病者、诊部、时刻和取法。",
    "amount":"把三篇同名经脉同一分量强制为一个常数。血与气分开，各篇原数均存。",
    "taste":"强制每味所走只有一处。保留原五味表与同时允许多去向的关系模型，未将入与走互换。",
    "post":"同一服次，强求两书次日资格一致。只读各自资格条件不会得到直接相反的服药指令。",
    "taxonomy":"先承认两个方向的跨书转用，再要求同一体系中的两项并列互斥。三项均为试设。"}
# 同一组可以有多项限定。位值只用于索引，在导出中同时给出名称和含义。
AXES=(
    ("strong","含在有据联合中未启用的严格试设。须逐条看启用来源。"),
    ("report","转述作本次禁令是附加假设。两处转述同指，不按两个独立禁令计算。"),
    ("pulse","同一时点、同脉位和脉名的读法见脉象试验。未由相同特征自动扩大全称域。"),
    ("sweat","从同次明示的汗候取汗出。局部汗、既往汗和施行汗法另列。"),
    ("projection","经已列出的单向观察或归类对应，条件不能倒传。"),
    ("illness","有受诊对象与当次在病分列。患者说法、实测、医者所判不互代。"),
    ("timing","有时间实参或顺序假设，须核是否针对同一事件。"),
    ("variant","涉及底本、采用或未决选项的来源，不能同时采用互斥读法。"),
    ("exclusion","含明列例外或显式否定，不从未见记载推断不成立。"),
    ("shared","涉及必须跨列固定的对应参数或两书方后资格。"),
    ("scope","含对主体、动作或事件同指的对应。比较时仍须逐一检查原文范围。"))
FLAGS={k:1<<i for i,(k,_) in enumerate(AXES)}
_PROOFS=["MedicalHarness.Global.Solver.Provenance."+n for n in (
    "exact_cover","fixed_rules","deletions_sound","redundant_citation","restored_iff","indispensable_iff")]


def _goal(p,steps,keys):
    law=p["laws"][steps[-1]]
    if law[1]:
        # 冲突可能由明示外给与推得判断相反，或者两个来源先后给出正反。
        h=law[1]
        if -h not in keys and not any(p["laws"][j][1]==-h for j in steps):
            available=set(keys)
            for j in steps:
                h=p["laws"][j][1]
                if -h in available:break
                available.add(h)
            else:raise ValueError("无正反目标")
        a=p["atoms"][abs(h)]
        reason={"common_amount":"amount","eligible":"post","class":"name"}.get(a[0],"property")
        return reason,freeze(a)
    ids=law[3]
    atoms=[p["atoms"][abs(x)] for x in law[0]]
    if "norms" in ids:
        require(atoms[0][1:]==atoms[1][1:],"不是同一处置")
        return "norm",freeze(atoms[0][1:])
    if "strict_order" in ids:return "order",freeze(atoms[0])
    if "link/class.exclude" in ids:return "taxonomy",("class","NJ","湿温","温病")
    if any(k.startswith("options/") for k in ids):return "options",freeze(atoms[0])
    if any(k.startswith("shared/taste.") for k in ids):return "taste",("taste",next(iter(ids)).split(".")[1])
    raise ValueError(("未裁读的拒绝律",ids))


def _consequences(g,cfg):
    """只用预先指定的原输入和同人试验，逐组检查冲突条件是否已由必需输入给出。"""
    p=g["program"]
    run=g["profiles"][cfg]
    clinical=g["clinical"]["profiles"][cfg]
    obligations=set(run["mandatory"].values())
    seeds={tuple(p["laws"][j][0]) for j in run["unreachable"]}
    rows=[]
    for event in run["bad"]:
        j=event["input"]
        row=p["inputs"][j]
        kind="requirement" if j in obligations else "antecedent" if tuple(row) in seeds else "test"
        rows.append((kind,j,row))
    for event in clinical["bad"]:
        i=event["input"]
        if i>=len(clinical["columns"]):continue
        col=clinical["columns"][i]
        rows.append(("requirement" if col in obligations else "patient",col,
                     [*p["inputs"][col],clinical["topic"]]))
    rank=("requirement","antecedent","patient","test")
    rows.sort(key=lambda row:rank.index(row[0]))
    membership=defaultdict(int)
    for i,(_,_,xs) in enumerate(rows):
        for a in xs:membership[a]|=1<<i
    return [[kind,j] for kind,j,_ in rows],dict(membership)


def _links(g,cfg,steps):
    p=g["program"]
    refs={x["id"]:x["sources"] for x in g["correspondences"]}
    mask=1<<CONFIGS.index(cfg)
    plain=set(g["profiles"]["joint"]["active"])
    edges={}
    for j in sorted(steps):
        xs,y,role,origin=p["laws"][j]
        flags=0 if j in plain or cfg!="strict" else FLAGS["strong"]
        ks=key_refs(p,refs,j,mask)
        for k,v in origin.items():
            if not v&mask:continue
            if k in PAIRED:flags|=FLAGS["report"]
            if k.startswith(("link/sweat.","link/profuse.")): flags|=FLAGS["sweat"]
            if k.startswith(("link/observation.","link/state.")):flags|=FLAGS["projection"]
            if k.startswith("link/person."):flags|=FLAGS["illness"]
            if k.startswith("shared/"):flags|=FLAGS["shared"]
            if k.startswith(("link/","chain/")):flags|=FLAGS["scope"]
        for k in ks:
            c=g["citations"][k]
            f=g["parameters"].get(k,{}).get("original" if cfg=="original" else "selected",g["formulae"][c["formula"]])
            if f["time"]:flags|=FLAGS["timing"]
            if k in g["parameters"] or c.get("anchors"):flags|=FLAGS["variant"]
            if f["unless"]!=["or"]:flags|=FLAGS["exclusion"]
            if "脉" in str(f["when"]) or k.startswith(("SH06A.43@","SH06A.44@","SH06A.45@","SH06A.46@")):
                flags|=FLAGS["pulse"]
        if any(a<0 for a in xs):flags|=FLAGS["exclusion"]
        edges[j]=(flags,ks)
    return edges


def _profile(g,cfg):
    p=g["program"]
    base=len(p["atoms"])
    cert=g["provenance"][cfg]
    steps={j for _,path,_ in cert["cores"] for j in path}
    related=_links(g,cfg,steps)
    rows,bitmap=_consequences(g,cfg)
    full=(1<<len(rows))-1
    goals={}
    catalogue={}
    assignments=[]
    causes=Counter(); totals=Counter(); by_row=defaultdict(list)
    for i,(keys,path,withdraw) in enumerate(cert["cores"]):
        require(path and len(keys)==len(withdraw),"极小反证失去回放引用")
        target=_goal(p,path,keys)
        which=goals.setdefault(target,len(goals))
        touched=full
        for a in keys:
            if a>=base or not touched:break
            touched&=bitmap.get(a,0)
        reason="conditional"
        if touched:
            reason=rows[(touched&-touched).bit_length()-1][0]
            while touched:
                bit=touched&-touched
                by_row[bit.bit_length()-1].append(i)
                touched-=bit
        flags=0
        for j in path:flags|=related[j][0]
        bucket=(which,reason,flags)
        assignments.append(catalogue.setdefault(bucket,len(catalogue)))
        causes[reason]+=1;totals[which]+=1
    affected=sorted({k for _,ks in related.values() for k in ks})
    def lists(t):return [lists(x) for x in t] if type(t) is tuple else t
    return dict(goals=[[a,lists(b),totals[i]] for (a,b),i in goals.items()],
              kinds=[list(k) for k in catalogue],index=assignments,counts=dict(causes),
              occurrences=[[a,b,by_row[i]] for i,(a,b) in enumerate(rows)],
              steps=[[j,z,ks] for j,(z,ks) in related.items()],items=affected,
              locations=sorted({k.split("@")[0] for k in affected}))


def _evidence(g,profiles):
    pages={k:[scope,"items",k] for scope,z in g["causes"].items() for k in z["items"]}
    lexical=defaultdict(list)
    for x in g["correspondences"]:
        if x["id"].startswith("sweat."):
            for k in x["sources"]:lexical[k].append(x["id"])
    rows={}
    for k in sorted({k for x in profiles.values() for k in x["items"]}):
        row={}
        if k in pages:row["text"]=pages[k]
        if k in lexical:row["feature"]=lexical[k]
        if k in g["clinical"]["reviewed"]:row["visit"]=True
        if k in g["sense_scope"].get("inactive",[]):row["inactive_sense"]=True
        if k in g["parameters"]:row["choice"]=list(g["parameters"][k])
        if k in g["correspondence_index"]:row["links"]=g["correspondence_index"][k]
        rows[k]=row
    return rows


def build(g):
    parts={name:_profile(g,name) for name in CONFIGS}
    refs=_evidence(g,parts)
    missing=[k for k,v in refs.items() if not (v.get("text") or v.get("feature"))]
    return dict(profiles=parts,evidence=refs,missing=missing,axes=[list(row) for row in AXES],
          reasoning=RULES,consequence=CAUSE,proofs=_PROOFS,
          scope="同一目标按冲突的实际肯否或处置参数计数。index 的位置就是 provenance.cores 编号，"
                "其值指向 kinds 的目标、适用层次和附加条件位。证据据 steps 回原句，各项限度按 evidence 查。"
                "多个引文合用一条完整规则，撤去的是规则组或试设输入，并非删改底本。")


def verify(g):
    d=g["disputes"]
    require(d==build(g) and all(n in g["dependencies"] for n in _PROOFS),"反证与裁读或证明依赖不符")
    require(not d["missing"] and not g["clinical"]["pending"],("缺少语境裁读",d["missing"],g["clinical"]["pending"]))
    for cfg,x in d["profiles"].items():
        cert=g["provenance"][cfg]
        require(sum(row[2] for row in x["goals"])==sum(x["counts"].values())==len(cert["cores"])==len(x["index"]),
                "反证组数、目标数不同")
        require(all(0<=w<len(x["kinds"]) for w in x["index"]) and
            all(row[0] in RULES for row in x["goals"]) and all(row[1] in CAUSE for row in x["kinds"]),"反证归属缺页")
        require(bool(x["counts"].get("requirement"))==bool(g["profiles"][cfg]["impossible"]),"必需输入失去反证")
        require(set(x["items"])<=set(g["decisions"]["profiles"][cfg]["touched_items"]),"整组反证出现新引文")
    return True


def detail(g,cfg,i):
    """从一份最小选择查实际支、替代来源与撤每项后验证过的全赋值。"""
    p=g["program"]
    d=g["disputes"]
    row=d["profiles"][cfg]
    key,reason,flags=row["kinds"][row["index"][i]]
    target,argument,count=row["goals"][key]
    cert=g["provenance"][cfg]
    keys,steps,refs=cert["cores"][i]
    _,groups,owners,_=grouping(p,cfg,g["citations"])
    given=[a for a in keys if a not in groups]
    selected=[a for a in keys if a in groups]
    origins={}
    for j,_,ks in row["steps"]:
        if j in steps:
            origins[j]=dict(groups=sorted(set(selected)&set(owners[j])),items=ks)
    releases=[]
    for a,r in zip(keys,refs):
        keep=[v for v in selected if v!=a]
        m=sorted({x for x in given if x!=a}|set(cert["models"][r]))
        releases.append(dict(omit=a,model=r,groups=keep,values=m))
    return dict(meaning=d["reasoning"][target],target=argument,similar=count,
                status=reason,consequence=d["consequence"][reason],
                assumptions=[s for bit,(_,s) in enumerate(d["axes"]) if flags>>bit&1],
                facts=given,selected=selected,steps=steps,evidence=origins,releases=releases)
