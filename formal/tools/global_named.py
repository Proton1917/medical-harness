"""复用原有的类标。在每一配置下同时送入原有整表和命名后的单向推论。
这次补入的标签都是原先允许外给的正项。规则和原输入均保留，未将标签当作额外病史。
"""
from collections import ChainMap,defaultdict
from global_ledger import require
from global_math import CONFIGS,freeze
from global_closure import explain,accepted,consequences
from global_accounting import incremental
from global_instantiation import _shared
from global_conflicts import relevant,legal
from global_solver_trials import _solve,_audit
from global_replay import emit,invoke
import global_clinical as clinical
import global_carriers
import global_scope_trials
import global_subjects
import global_polarity
import global_solver_options as options
import global_witness as witness
import global_solver_derivations as derivations
import global_solver_patient as patient
import global_state_space
import global_patient_methods
import global_stage_trials
from global_books import jg_reports

# 先有作者的具体归属判断，再接同一诊次本书使用的分类。太阳及阳明的分称保留经别。
DEFINITIONS=(
    ("SH05A.3@1","太阳中风","中风","第2条在太阳病四候齐备时命名。保留太阳限定。"),
    ("SH05A.4@1","太阳伤寒","伤寒","第3条的发热两支都保留太阳病、恶寒、体痛、呕逆和阴阳俱紧。"),
    ("SH08B.5@1","阳明中风","中风","第190条须在阳明病能食的语境中，与不能食的中寒对举。"),
    ("SH06C.34@11","阳明","阳明","服柴胡汤已而渴，同一次服后判断。"),
    ("SH08B.2@4","阳明","阳明病","第187条至七八日大便硬，不能回写到先前系太阴的时点。"),
    ("SH08E.8@1","阳明","阳明","第240条烦热、汗出则解、又如疟状及日晡发热合读。"),
    ("SH08E.11@1","阳明","阳明","第243条食谷欲呕时所属，不向得汤反剧后的新病位倒传。"),
    ("WB01B.49@3","温病","温病","上焦第十五条仅在反不渴、舌绛而干、两寸脉大的本例复核。"),
    ("WB01D.2@1","暑温","暑温","上焦第二十二条形似伤寒而两侧脉不同，须本条口渴甚、面赤和汗大出等全部观察。"),
    ("WB01D.3@7","温热","温热","纯热不兼湿归前条温热例，不据单一发热命名。"),
    ("WB01E.3@2","暑温","暑温","第三十五条在所论暑兼湿热的范围内，以偏热归暑温。"),
    ("WB01E.3@5","湿温","湿温","同一条以偏湿归湿温。没有把偏湿和偏热设为穷尽或互斥。"),
    ("WB01F.2@1","湿温","湿温","第四十三条同一人七组表现具备，名曰湿温。"),
    ("WB01G.2@1","温疟","温疟","第五十条的疟病具备所举四组表现。"),
    ("WB01G.3@5","温病","温病","第五十条注判温疟亦为温病之类，与首条类属同向。"),
    ("WB02C.8@2","湿温","湿温","中焦第十九条阳明温病另见不渴而舌滑，归湿温。"),
    ("WB02K.1@6","湿疟","湿疟","中焦第八十五条所举舌白脘闷、寒起四末、渴喜热饮三组同在。"),
)
# 两篇中的“某经受病”可接同段表现，不能据此命名为该经病或反推脉候。
# 热论首日所见本已按巨阳受之的同一组条件发出，不增加巨阳和太阳的全局等同。
RECEIVED=(
    ("太阳","SH03.14@1",None),("阳明","SH03.14@6","SW31.6@4"),
    ("少阳","SH03.14@13","SW31.6@11"),("太阴","SH03.15@1","SW31.7@1"),
    ("少阴","SH03.15@6","SW31.7@5"),("厥阴","SH03.15@12","SW31.7@10"))
DEFINITIONS+=tuple((sh,name+"受病",name+"受病","《伤寒例》尺寸两候齐备，转入本段"+name+"受病的判断，不反推发病日。")
                   for name,sh,_ in RECEIVED)
DEFINITIONS+=tuple((sw,name+"受病",name,f"《热论》顺次受病第{day}日转入本段{name}受病，症候仍查原日次。")
                   for day,(name,_,sw) in enumerate(RECEIVED,1) if sw)
TYPED={"太阳中风","太阳伤寒","阳明中风","湿疟"}|{name+"受病" for name,_,_ in RECEIVED}
PROOFS=["MedicalHarness.Global.Interpretation.LabelClosure."+n for n in (
    "closure","fits_iff","safe_iff","possible_iff","forced_iff","lift_witness","opposite",
    "signed_cover_iff","finite_core_iff","all_inputs_iff","switch_minimal_iff","deletion_iff")]
PROOFS+=["MedicalHarness.SemanticAudit."+n for n in (
    "bearer_erasure_iff","distinct_bearers","thirst_exception","report_exam")]


def _f(g,k):
    return g["formulae"][g["citations"][k]["formula"]]


def _laws(p,c,k):
    return [j for j in c[k].get("laws",()) if p["laws"][j][2]=="direct" and
            p["laws"][j][3].get(k)==15]


def rules(g):
    p=g["program"];c=g["citations"]
    codes={freeze(v):i for i,v in enumerate(p["atoms"]) if i}
    offsets={}
    extra=[]
    links=[]
    base=len(p["laws"])
    for k,target,word,why in DEFINITIONS:
        f=_f(g,k)
        require(f["object"][1]==word and f["mode"]=="陈述" and f["strength"]=="actual" and
                f["predicate"] in ("classification","called","named_as","assessment","causal_relation") and
                k not in g["parameters"],("命名没有实际分书依据",k))
        if target in TYPED:
            if target.endswith("受病"):
                require((k.startswith("SH") and word==target and len(f["args"]["pulse_sites"])==2) or
                        (k.startswith("SW") and word+"受病"==target and f["relation"]=="受病" and f["time_role"]=="guard"),k)
            elif k.startswith("SH"):require(f["subject"][1].removesuffix("病")+word==target,k)
            else:require(word==target,k)
            label=("scope",target)
        else:
            require(word.removesuffix("病")==target.removesuffix("病"),k)
            label=("class",k[:2],target)
        src,={p["laws"][j][1] for j in _laws(p,c,k)}
        dst=codes[label]
        require(src>0 and dst>0 and src!=dst,("命名方向",k))
        slot=offsets.setdefault((src,dst),len(extra))
        if slot==len(extra):extra.append([[src],dst,"bridge",{}])
        name="state.name."+k
        extra[slot][3]["link/"+name]=15
        links.append(dict(id=name,law=base+slot,configs=15,sources=[k],scope=why,
                          target=list(label),premises=_laws(p,c,k)))
    return dict(laws=extra,links=links,offset=base,proofs=PROOFS)


def program(g,record=None):
    rec=record if record is not None else g["naming"]
    p=g["program"]
    require(len(p["laws"])==rec["offset"],"命名续表地址改变")
    return dict(p,laws=p["laws"]+rec["laws"])


def joined(g,rec=None):
    """只覆盖重算的字段。保留命名归约前的引文、公式、原子和独立证书。"""
    rec=rec if rec is not None else g["naming"]
    p=program(g,rec)
    links=g["correspondences"]+rec["links"]
    by_key=dict(g["correspondence_index"])
    for link in rec["links"]:
        k,=link["sources"]
        by_key[k]=by_key.get(k,[])+[link["id"]]
    return ChainMap(dict(program=p,correspondences=links,correspondence_index=by_key),rec,g)


def _local(p):
    from global_export import restricted
    return restricted(p,p["inputs"],p["named"])


def _probes(g,rec):
    p=g["program"]
    rules=p["laws"]
    tests=[]
    indices={}
    def add(xs):
        row=tuple(sorted(set(xs),key=abs))
        return indices.setdefault(row,len(indices))
    def affected(x):
        return [j for j in g["profiles"]["joint"]["active"]
                if x in rules[j][0] and j<rec["offset"]]
    for r in rec["links"]:
        k,=r["sources"]
        j=r["law"]
        a=rules[j][1]
        for i in r["premises"]:
            b=rules[i][0]
            tests.append(dict(item=k,source=i,rule=j,target=a,downstream=affected(a),
                full=add(b),opposite=add([*b,-a]),omit=[add(set(b)-{x}) for x in b]))
    return tests,[list(row) for row in indices]


def _test(g,rec):
    tests,inputs=_probes(g,rec)
    p=g["program"]
    joint=g["profiles"]["joint"]["active"]
    fixed=g["instantiation"]["profiles"]["joint"]["shared"]["forced_or_selected"]
    data=[sorted(set(x)|set(fixed)) for x in inputs]
    proof=_solve(p,joint,data)
    live,hit,bad=consequences(p["laws"],joint,data)
    require(set(bad)=={v["input"] for v in proof["bad"]},"明否对照失败")
    for r in tests:
        i=r["full"];opp=r["opposite"];k=r["item"]
        require(i not in bad and i in hit[r["source"]] and i in hit[r["rule"]] and i in live[r["target"]]
                and opp in bad and opp in hit[r["source"]],("给齐后未参与推论",k))
        r["hits"]=[j for j in r["downstream"] if i in hit[j]]
        r["restored"]=[n for n,h in enumerate(r["omit"]) if h in hit[r["source"]]]
        r["alternative"]=[n for n,h in enumerate(r["omit"]) if h in live[r["target"]]]
        if k=="WB01F.2@1":
            require(not r["restored"] and not r["alternative"] and
                all(set(g["citations"][src]["laws"])&set(r["hits"]) or any(i in hit[j]
                     for j in g["citations"][src]["laws"]) for src in ("WB01A.3@6","WB01A.20@1")),
                "湿温命名未回到温病总类和本书汗禁")
    return dict(rows=tests,inputs=data,**proof)


def _core_view(g,rec,research):
    p=program(g,rec)
    profiles={name:explain(p,name,p["inputs"],p["named"]) for name in CONFIGS}
    rec["profiles"]=profiles
    rec["option_models"]={name:options.build(p,name,x) for name,x in profiles.items()}
    v=joined(g,rec)
    keys=set(g["instantiation"]["shared_atoms"])
    for name,x in profiles.items():
        require(_shared(p,x,keys)==g["instantiation"]["profiles"][name]["shared"],
                ("分类改变公共量或共存要求",name))
    rec["local"]=_local(p)
    rec["clinical"]=clinical.build(v,research)
    rec["carrier_tests"]=global_carriers.build(v)
    rec["reported_case"]=jg_reports.build(v,research)
    rec["tests"]=_test(v,rec)
    return v


def build(g,research):
    rec=rules(g)
    v=_core_view(g,rec,research)
    rec["scope_trials"]=global_scope_trials.build(v)
    rec["subject_use"]=global_subjects.index(v)
    rec["polarities"]=global_polarity.index(v)
    rec["progress"]=incremental(v["program"],v["correspondences"],g["ledger"]["batches"],v["profiles"]["joint"])
    rec["joint_witness"]=witness.build(v)
    rec["state_space"]=global_state_space.build(v)
    rec["patient_methods"]=global_patient_methods.build(v)
    rec["stage_trials"]=global_stage_trials.build(v)
    rec["derivations"]=derivations.build(v)
    topic=patient._topic(v)
    rec["patient_projection"]=dict(topic=topic,derivations=patient._supports(v,topic))
    rec["scope"]="各配置完整理论均为 program.laws 与本表 laws 顺次相接。两表共用原子与输入。新增命名按本次本书病类取值，不反推齐备的诊察条件。"
    return rec



def _verify_edges(g,v):
    """从正式分项、标签、出现的全部原律再按配置独立恢复命名边。"""
    rec=g["naming"]
    base=g["program"];p=v["program"]
    require(rec["offset"]==len(base["laws"]) and rec["proofs"]==PROOFS and
            all(name in g["dependencies"] for name in PROOFS),"命名投射的证明或基表错位")
    refs={r["sources"][0]:r for r in rec["links"]}
    require(len(refs)==len(rec["links"])==len(DEFINITIONS),"命名来源丢失或重复")
    got={}
    keys=defaultdict(set)
    for j,(body,h,role,sources) in enumerate(p["laws"]):
        for source in sources:
            if source in refs and role=="direct":keys[source].add(j)
        if j<rec["offset"]:continue
        require(role=="bridge" and len(body)==1 and h>0 and body[0]>0 and
                p["atoms"][h][0] in ("class","scope"),"命名投射不是正的单向推论")
        for k,bits in sources.items():
            require(k.startswith("link/state.name.") and bits==15 and k not in got,"命名归属或配置变化")
            got[k]=j
    require(set(got)=={"link/state.name."+k for k in refs} and len(set(got.values()))==len(rec["laws"]),
            "多送或漏送一条命名约束")
    for k,target,word,why in DEFINITIONS:
        r=refs[k];j=r["law"]
        body,h,role,sources=p["laws"][j]
        f=_f(v,k)
        expected=["scope",target] if target in TYPED else ["class",k[:2],target]
        require(f["object"][1]==word and f["mode"]=="陈述" and f["strength"]=="actual" and
                got["link/state.name."+k]==j and r["id"]=="state.name."+k and r["sources"]==[k] and
                r["scope"]==why and r["configs"]==15 and expected==list(p["atoms"][h])==r["target"] and
                r["premises"]==sorted(keys[k]) and {p["laws"][i][1] for i in keys[k]}==set(body) and
                all(p["laws"][i][3][k]==15 for i in keys[k]),("临床分类或推断方向改变",k))
    for name in CONFIGS:
        row=v["profiles"][name];basis=g["profiles"][name]
        active=list(accepted(p["laws"],name))
        require(active==row["active"]==basis["active"]+list(range(rec["offset"],len(p["laws"])))
                and row["checked"]==len(active) and row["mandatory"]==basis["mandatory"],
                ("原生效规则或非空要求受损",name))
        external=relevant(p["laws"],active)[0]
        require(external==set(g["conflicts"][name]["external"]) and
                all(h in external for _,h,_,_ in rec["laws"]),("分类进入未声明的输入域",name))
        # 永不将中途得到的类标当新的自由证据。只验证归约所需的域封闭性，正反相撞另行拒绝。
        require(legal(p["atoms"],{h for _,h,_,_ in rec["laws"]}),"新标签之间互斥")
        for j in set(got.values()):
            cls={k[:2] for k,r in refs.items() if r["law"]==j}
            require(all(j in v["local"][c]["active"] for c in cls),("分书未验命名",j))
    return True


def _verify_columns(g,v):
    p=v["program"]
    extra=g["naming"]["laws"]
    for cfg in CONFIGS:
        row=v["profiles"][cfg]
        inputs=p["inputs"]
        known,_,errors=consequences(p["laws"],row["active"],inputs)
        labels=[set() for _ in inputs]
        for (a,),h,_,_ in extra:
            for i in known[a]:labels[i].add(h)
        extended=[list(set(xs)|ys) for xs,ys in zip(inputs,labels)]
        again,_,fails=consequences(g["program"]["laws"],g["profiles"][cfg]["active"],extended)
        require(set(errors)==set(fails) and all(known[a]==again[a] for a in set(known)|set(again)),
                ("补入分类与整表同步求解不等价",cfg))
        require(_shared(p,row,set(g["instantiation"]["shared_atoms"]))==
                g["instantiation"]["profiles"][cfg]["shared"],("共用量不一致",cfg))


def verify(g,research):
    from verify_global import verify_model,check_stop
    from global_instantiation import verify_instantiation
    from controls import reject
    rec=g["naming"];v=joined(g)
    p=v["program"]
    _verify_edges(g,v)
    _verify_columns(g,v)
    for name in CONFIGS:
        verify_model(v,name)
        options.review(p,name,v["profiles"][name],v["option_models"][name])
    require(check_stop(v)==16 and v["local"]==_local(p) and
            v["progress"]==incremental(p,v["correspondences"],g["ledger"]["batches"],v["profiles"]["joint"]),
            "含命名的分批联合结果改变")
    require(not v["clinical"]["pending"],("同诊命名后新增判断待读",v["clinical"]["pending"]))
    verify_instantiation(v,research)
    clinical.verify(v,research)
    global_carriers.verify(v)
    global_scope_trials.verify(v)
    global_polarity.verify(v,research)
    witness.verify(v)
    jg_reports.verify(v,research)
    for module in (global_state_space,global_patient_methods,global_stage_trials,derivations):
        module.verify(v)
    t=patient._topic(v)
    plan=rec["patient_projection"]["derivations"]
    require(rec["patient_projection"]["topic"]==t and plan==patient._supports(v,t),"固定受诊者的充分条件读回差异")
    derivations._verify(v,patient._unpack(plan,t),derivations.Search(v))
    require(rec["tests"]==_test(v,rec),"命名实参与连用依据变化")
    _audit(p,v["profiles"]["joint"]["active"],rec["tests"])
    # 复查同一补入律的证据。检验实际缺一律或将结论换名的伪证，不能只比计数。
    def trial(**kw):
        revised=dict(rec,**kw)
        changed=ChainMap({"naming":revised},g)
        _verify_edges(changed,joined(changed))
    reject(lambda:trial(laws=rec["laws"][:-1]),"实际漏掉同书命名")
    candidate=next(r for r in rec["links"] if r["sources"]==["WB01F.2@1"])
    slot=candidate["law"]-rec["offset"]
    altered=list(rec["laws"])
    altered[slot]=list(altered[slot])
    altered[slot][1]=p["atoms"].index(["class","NJ","湿温"])
    reject(lambda:trial(laws=altered),"吴氏命名被替换为难经同名")
    return True


def replay(g):
    v=joined(g)
    p=v["program"]
    tests=g["naming"]["tests"]
    jobs=[(p,v["profiles"][cfg],None) for cfg in CONFIGS]
    scoped=v["scope_trials"]
    jobs.append((dict(p,inputs=scoped["inputs"]),dict(scoped,active=v["profiles"]["joint"]["active"]),None))
    jobs.extend(global_scope_trials.blocks(v))
    jobs.append((dict(p,inputs=tests["inputs"]),dict(tests,active=v["profiles"]["joint"]["active"]),None))
    reports=v["reported_case"]["controls"]
    jobs.append((dict(p,inputs=reports["inputs"]),dict(reports,active=v["profiles"]["joint"]["active"],bad=[]),None))
    print(invoke(["--run","Replay.lean"],emit(jobs),len(jobs)),flush=True)
    for module in (options,witness,clinical,global_carriers,global_state_space,global_stage_trials,global_patient_methods,derivations):
        module.replay(v)
    extension=v["patient_projection"]
    derivations.replay(v,patient._unpack(extension["derivations"],extension["topic"]))

