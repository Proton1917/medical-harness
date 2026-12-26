"""保留背景标识的跨模型判断。先声明输入、解释与目标，再核验正反两侧。
脉候、规范和传本按三套已有理论分别处理，未联合送验的参数不作笛卡尔积。
"""
from collections import defaultdict,Counter
from global_ledger import require
from global_math import CONFIGS,freeze
from global_conflicts import legal
from global_pulse_terms import A,B,C,F,N,T,BAN,P
from global_regions import FAMILIES,HYPOTHESES,TARGETS,PHASES,table
from global_solver_regions import verify as verify_regions

_PREFIX="MedicalHarness.Global.Interpretation.Robustness."
_PROOFS=[_PREFIX+s for s in ("possible_iff","reachable_iff","robust_iff","unchecked_blocks",
    "incompatible_not_forced","input_conflict","disagreement_iff","project",
    "strengthen","positive_model","negative_model","narrowing","possible_in_each_not_forced")]
# 疑问的目标均为某个命题是否成立。否侧指该命题不成立，不要求模型另有相反文字。
_ACTIONS={"A":A,"B":B,"C":C,"F":F,"N":N,"T":T,"P":P,"ban":BAN,
          "advice":("advised","act","induced_sweating"),"done":("happened","induced_sweating")}
_OBSERVATIONS=("脉浮","咽喉干燥","脉浮且咽喉干燥","伤寒兼风自汗",
    "下后49/未记复诊脉","下后49/复诊仍称浮数","下后49/复诊同位浮且数",
    "尺迟50/浮紧原称","尺迟50/同次另见脉浮","已发汗/疮家","已发汗/淋家","已发汗/衄家",
    "阳明201/只知浮","阳明201/浮且紧","阳明201/浮且不紧","阳明201/浮数不紧","阳明201/浮不数不紧",
    "太阳37/未明细否","太阳37/不细","太阳37/不紧","阳明232/但浮","阳明232/另无余证")


def classify(rows):
    """每项为 (状态,正模型号,反模型号)。0 是合法模型号。"""
    groups={"inconsistent":[],"input_conflict":[],"unchecked":[],"necessary":[],"excluded":[],"open":[]}
    yes,no=[],[]
    for i,(status,a,b) in enumerate(rows):
        if status!="live":
            require(a is None and b is None and status in ("inconsistent","input_conflict","unchecked"),
                    "未验或矛盾配置夹带模型")
            groups[status].append(i)
            continue
        require(a is not None or b is not None,"已报相容背景缺少任何一侧的模型")
        if a is not None:yes.append([i,a])
        if b is not None:no.append([i,b])
        groups["open" if a is not None and b is not None else
               "necessary" if a is not None else "excluded"].append(i)
    uncertain=bool(groups["unchecked"])
    verdict=("未检查" if uncertain else "未定" if yes and no else
             "必然" if yes else "排除" if no else
             "无相容输入" if groups["input_conflict"] else "无相容配置")
    def exists(side):
        return True if side else None if uncertain else False
    return dict(status=verdict,possible=exists(yes),opposite_possible=exists(no),
                necessary=(not no) if not uncertain and (yes or no) else None,
                all_live_can=(not groups["excluded"]) if not uncertain and (yes or no) else None,
                every_background_live=not (uncertain or groups["inconsistent"] or groups["input_conflict"]),
                opposing=bool(groups["necessary"] and groups["excluded"]),
                within=bool(groups["open"]),groups=groups,yes=yes,no=no)


def _intern():
    cache={}
    values=[]
    def insert(row):
        key=freeze(row)
        if key not in cache:
            cache[key]=len(values)
            values.append(row)
        return cache[key]
    return values,insert


def _answers(g):
    r=g["regions"]
    names=list(FAMILIES)
    labels=list(HYPOTHESES)+list(TARGETS)
    require(set(names)==set(r["experiments"]) and len(labels)==len(set(labels)),"背景或目标变化")
    projections={}
    for name in names:
        exp=r["experiments"][name]
        proof=exp["proof"]
        require(proof["switches"]==labels[:8] and proof["goals"]==labels[8:] and
                len(proof["rows"])==256,("缺少开关或目标",name))
        # 见证不只保留命题结果，按模型号逐个映回原观察赋值与全局宽窄参数。
        pool=exp["rule52"]
        projected=[[m["parameter"],[exp["points"][i] for i in m["points"]]] for m in proof["models"]]
        require(all(points and all(r["pools"][pool]["model"][i] for i in points)
                    for _,points in projected),("投影为空或包含失败状态",name))
        projections[name]=dict(pool=pool,models=projected,requirements=proof["requirements"],
                               forward=exp["forward"],followup=exp["followup"])
    decisions,record=_intern()
    rows=[]
    for mask in range(256):
        answers={q:[] for q in labels}
        for name in names:
            row=r["experiments"][name]["proof"]["rows"][mask]
            require(row["mask"]==mask,"脉候开关错位")
            live=row["status"]=="sat"
            for key in labels:
                x=row["hypotheses" if key in HYPOTHESES else "targets"][key]
                answers[key].append(("live" if live else "inconsistent",x["yes"],x["no"]))
        result=[record(classify(answers[key])) for key in labels]
        rows.append(dict(mask=mask,answers=result))
    stats={}
    for q,key in enumerate(labels):
        # 被直接设为前提的假设不计作由其他开关推出。
        usable=[decisions[r["answers"][q]] for r in rows if q>=8 or not (r["mask"]>>q)&1]
        stats[key]=dict(without_assuming=len(usable),status=dict(Counter(x["status"] for x in usable)),
                        split=sum(x["opposing"] for x in usable),open=sum(x["within"] for x in usable))
    require(r["phases"]==list(PHASES),"观察阶段顺序变化")
    return dict(backgrounds=names,questions=labels,projections=projections,rows=rows,
        decisions=decisions,summary=stats,
        scope="每一开关组单独合并有模型的背景。H1 至 H8 是全称条件，交差目标问所选域内是否有例。"
              "同名问题按各自背景解释，额外诊断限定、复诊与脉位假设不跨背景移用。"
              "模型号限本背景，投影依次给出全局宽窄位及原观察池行号。"
              "所问假设本身已启用时仍回查模型，但不作为从其余假设推出的证据。")


def _changes(region):
    """逐次只开一位。补强后无模型不能登记为推出新结论。"""
    questions=region["questions"]
    row=region["rows"]
    values=region["decisions"]
    names=region["backgrounds"]
    result=[]
    for bit in range(8):
        changes=Counter()
        examples={}
        for mask in range(256):
            if mask>>bit & 1:continue
            new=mask|(1<<bit)
            for q,question in enumerate(questions):
                old_answer=values[row[mask]["answers"][q]]
                new_answer=values[row[new]["answers"][q]]
                for side in ("yes","no"):
                    before={i for i,_ in old_answer[side]}
                    after={i for i,_ in new_answer[side]}
                    require(after<=before,("加前提扩大可行侧",mask,bit,question,side))
                if q==bit:continue
                for kind in ("necessary","excluded"):
                    newly=set(new_answer["groups"][kind])-set(old_answer["groups"][kind])
                    for i in sorted(newly):
                        require(i in old_answer["groups"]["open"],"把矛盾背景计为新推论")
                        changes[kind]+=1
                        examples.setdefault((question,kind),[mask,new,i])
        result.append(dict(switch=questions[bit],transitions=128*len(names),counts=dict(changes),
                           examples=[[k,v,*x] for (k,v),x in examples.items()]))
    return result


def _common(g):
    program=g["program"]
    ids={freeze(a):i for i,a in enumerate(program["atoms"]) if i}
    targets={k:ids[a] for k,a in _ACTIONS.items()}
    tests={name:program["named"][name] for name in _OBSERVATIONS}
    require(len(set(tests.values()))==len(tests),"同一证据列重复命名")
    # 允许域与是否有模型分开确定。不可把主配置专用外给量直接认作各版本均已允许。
    excluded={}
    for cfg in CONFIGS:
        external=set(g["conflicts"][cfg]["external"])
        excluded[cfg]=[i for i,x in enumerate(program["inputs"])
                       if not external.issuperset(x) or not legal(program["atoms"],x)]
    joint=set(excluded["joint"])
    return dict(named=tests,targets=targets,size=len(program["inputs"]),
        excluded=excluded,shared_size=len(program["inputs"])-len(set().union(*excluded.values())),
        common_named=[k for k,i in tests.items() if all(i not in xs for xs in excluded.values())],
        modal_named=[k for k,i in tests.items() if i not in joint])


def _declared(g,kind):
    profiles=g["joint_witness"]["profiles"]
    if kind=="joint":
        for cfg in CONFIGS:
            summary=profiles[cfg]
            require(summary["overall"] in ("model","incompatible"),("总配置状态",cfg))
            yield cfg,cfg,summary["overall"]=="model",summary["blocked_by"],g["profiles"][cfg]
    else:
        m=g["modal_trials"]
        require([r["mask"] for r in m["rows"]]==list(range(32)),"规范开关范围")
        for r in m["rows"]:
            yield r["mask"],"joint",not r["impossible"],r["impossible"],r


def _fan(laws,active):
    fan=defaultdict(list)
    for j in active:
        need,head=laws[j][:2]
        require(need,("空前件未被纳入初值",j))
        for x in need:fan[x].append(j)
    return fan


def _closure(laws,fan,switch,mask,inputs,alternatives):
    """从给定输入独立构造最小闭包。失败时保留有序推导和最后的拒绝依据。
    析取另给可选成员，不让任选的补值成为目标必然性的证据。
    """
    facts=set(inputs)
    todo=sorted(facts)
    steps=[]
    for x in todo:
        if -x in facts:return None,[steps,"opposite",abs(x)]
        for j in fan.get(x,()):
            if switch.get(j,0)&~mask:continue
            need,y=laws[j][:2]
            if y in facts or not facts.issuperset(need):continue
            if not y:return None,[steps,"denial",j]
            steps.append(j)
            if -y in facts:return None,[steps,"opposite",abs(y)]
            facts.add(y)
            todo.append(y)
    for trigger in sorted(facts.intersection(alternatives)):
        for row in alternatives[trigger]:
            unbound=switch.get(row["denial"],0)&~mask
            eligible=[x for x,b in row["members"] if (unbound or b not in facts) and -x not in facts]
            require(eligible,("无析取补全",trigger))
            if not facts.isdisjoint(eligible):continue
            for a in eligible:
                witness,_=_closure(laws,fan,switch,mask,facts|{a},alternatives)
                if witness is not None:return witness,steps
            raise ValueError("未找到合格的析取成员，不能由此声称无解")
    return sorted(facts),steps


def _axis(g,kind,domain):
    modal=kind=="modal"
    mt=g["modal_trials"]
    p=g["program"]
    laws=p["laws"]+(mt["extra"] if modal else [])
    switch=dict(mt["switch"]) if modal else {}
    conflicts,store_bad=_intern()
    models,store_model=_intern()
    paths,store_path=_intern()
    tests=domain["named"]
    targets=domain["targets"]
    plans=[]
    fan_cache={}
    decisions=defaultdict(list)
    for name,cfg,valid,why,receipt in _declared(g,kind):
        bad={h["input"] for h in receipt["bad"]}
        failed=sorted(bad)
        require(len(failed)==len(receipt["bad"]),("重复冲突证书",kind,name))
        excluded=set(domain["excluded"][cfg])
        linked=g["joint_witness"]["profiles"][cfg]["common_model"]
        status="live" if valid else "inconsistent"
        require(not valid or linked is not None,"缺少固定背景见证")
        plan=dict(background=name,status=status,reasons=why,failed=failed,
                  comparable=domain["size"]-len(excluded),
                  compatible=domain["size"]-len(excluded|bad) if valid else None,
                  tests=[])
        plans.append(plan)
        if valid and cfg not in fan_cache:
            active=g["profiles"][cfg]["active"]+(list(range(len(p["laws"]),len(laws))) if modal else [])
            fan_cache[cfg]=_fan(laws,active)
        alternatives=defaultdict(list)
        for opt in p["options"]:
            if opt["operator"]=="any" and opt["mask"]&(1<<CONFIGS.index(cfg)):
                alternatives[opt["trigger"]].append(opt)
        for title,i in tests.items():
            tag=status
            if tag=="live" and i in excluded:tag="unchecked"
            elif tag=="live" and i in bad:tag="input_conflict"
            if tag!="live":
                plan["tests"].append(dict(status=tag))
                for key in targets:decisions[title,key].append((tag,None,None))
                continue
            initial=set(p["inputs"][i])|set(linked["common"])
            fan=fan_cache[cfg]
            def close(seed):
                return _closure(laws,fan,switch,name if modal else 0,seed,alternatives)
            facts,steps=close(initial)
            require(facts is not None,("已验输入合并共同量后失败",kind,name,title))
            derived=initial|{laws[j][1] for j in steps}
            require(derived.intersection(targets.values())==set(facts).intersection(targets.values()),
                    ("析取任选值不能当作必然",title))
            base=store_model(facts)
            witnesses=[]
            for key,goal in targets.items():
                if goal in facts:
                    yes,no=base,None
                    witnesses.append([yes,no,None])
                else:
                    # 原有模型中查不到，只证明有一份目标不成立的补全。
                    # 另加目标后若出现拒绝链才排除该侧。
                    extra,proof=close(initial|{goal})
                    yes,no=store_model(extra) if extra is not None else None,base
                    witnesses.append([yes,no,store_bad(proof) if extra is None else None])
                decisions[title,key].append(("live",yes,no))
            plan["tests"].append(dict(status=tag,base=base,derivation=store_path(steps),answers=witnesses))
    summarized,record=_intern()
    by_input={title:[record(classify(decisions[title,k])) for k in targets] for title in tests}
    return dict(plans=plans,models=models,derivations=paths,refutations=conflicts,
                results=summarized,by_input=by_input,
                order=["yes","no","refutation"],
                scope="问题是共同参数下该证据列是否强制某个正原子。否侧由缺少该原子的相容模型见证，"
                      "不把未给原子读成明文否定。命题必然须有可回放的正向推导，排除须有加入目标后的反证。"
                      "输入域按各配置的外给原子及合法性判据预定，未纳入该域标未检查。")


def _modal_edges(g,axis,domain):
    """逐对记录单个开关造成的有效域收缩和同一输入的结论变化。"""
    plans=axis["plans"]
    result=[]
    tests=list(domain["named"])
    targets=list(domain["targets"])
    for e in g["modal_trials"]["edges"]:
        a,b=e["before"],e["after"]
        require(a|e["switch"]==b and a^b==e["switch"],"未作单开关变化")
        first,last=plans[a],plans[b]
        require(not (first["status"]=="inconsistent" and last["status"]=="live"),
                ("增强约束解除矛盾",a,b))
        probes=[]
        for name,left,right in zip(tests,first["tests"],last["tests"]):
            if right["status"]!="live":
                if left["status"]=="live":probes.append([name,right["status"]])
                continue
            require(left["status"]=="live",("增强约束新增相容输入",a,b,name))
            for key,x,y in zip(targets,left["answers"],right["answers"]):
                for i,change in enumerate(("excluded","necessary")):
                    require(x[i] is not None or y[i] is None,("补强后新增目标值",a,b,name,key))
                    if x[i] is not None and y[i] is None:
                        probes.append([name,change,key])
        result.append(dict(before=a,after=b,switch=e["switch"],changes=probes))
    require(len(result)==80,"规范开关边遗漏")
    return result


def _narrowings(g):
    """同一分释及输入空间内，逐点投影到弱背景。不同第52条读法不互作子域。"""
    groups=g["regions"]
    pairs=[("open","projection"),("open","retained"),("retained","reexamined"),
           ("rapid_only","reexamined"),("open","rapid_only"),("open","dry_float"),
           ("without_alignment","open")]
    source={name:table(groups["pools"],name)[0] for name in {k for p in pairs for k in p}}
    result=[]
    for weaker,stronger in pairs:
        a,b=(groups["experiments"][x] for x in (weaker,stronger))
        u,v=source[weaker],source[stronger]
        require(a["rule52"]==b["rule52"],"不能借改变第52条读法宣称论域缩小")
        index={(row,theta):i for i,(row,theta) in enumerate(zip(a["points"],u["parameters"]))}
        back=[index[row,theta] for row,theta in zip(b["points"],v["parameters"])]
        require(len(set(back))==len(back) and all(u["masks"][x]==v["masks"][i] for i,x in enumerate(back)),
                ("同点的 H 假设含义变化",weaker,stronger))
        for key,ids in u["targets"].items():
            cover=set(ids)
            require([i for i,x in enumerate(back) if x in cover]==v["targets"][key],
                    ("投影改变查询区域",weaker,stronger,key))
        domains={}
        for key,ids in u["domains"].items():
            # “未强制同位”的复诊要求只需尺迟支有例。原背景要求该支另有同位浮紧，
            # 因而可用更强的 conditional50 见证反投影。
            mapped="conditional50" if key=="followup" and weaker=="without_alignment" else key
            domains[key]=mapped
            require(set(back[i] for i in v["domains"][mapped])<=set(ids),
                    ("弱背景要求在强背景中没有见证",weaker,stronger,key))
        lost=[]
        counts=Counter()
        for x,y in zip(a["proof"]["rows"],b["proof"]["rows"]):
            if x["status"]=="sat" and y["status"]=="unsat":lost.append(x["mask"])
            if y["status"]=="unsat":continue
            for part in ("hypotheses","targets"):
                for k,r in x[part].items():
                    after=y[part][k]
                    require(all(after[s] is None or r[s] is not None for s in ("yes","no")),
                            ("增强背景新增可行侧",weaker,stronger,x["mask"],k))
                    if after["status"]!=r["status"]:counts[after["status"]]+=1
        result.append(dict(weaker=weaker,stronger=stronger,point_map=back,domain_map=domains,
                           incompatible_added=lost,verdict_changes=dict(counts)))
    return result


def build(g):
    reg=_answers(g)
    reg["changes"]=_changes(reg)
    reg["narrowings"]=_narrowings(g)
    domain=_common(g)
    modal=_axis(g,"modal",domain)
    modal["transitions"]=_modal_edges(g,modal,domain)
    return dict(regions=reg,domain=domain,modal=modal,joint=_axis(g,"joint",domain),
                proofs=_PROOFS,
                scope="只对同一目标及先定背景作并列比较。inconsistent 为配置及共存要求无共同模型，"
                      "input_conflict 是配置有模型但另加该输入冲突，unchecked 保留未检查项。"
                      "每组 yes、no 均给出背景序号和模型号。within 表示同一背景内有两种模型，"
                      "opposing 表示两背景分别必然和排除。不可据一项试设失败判定整部原文矛盾。"
                      "脉候与规范试验不相乘。")


def _trace(laws,active,known,steps):
    facts=set(known)
    for j in steps:
        require(j in active and facts.issuperset(laws[j][0]) and laws[j][1],("使用停用或缺前件步骤",j))
        facts.add(laws[j][1])
    return facts


def _check_axis(g,kind,out,domain):
    modal=kind=="modal"
    mt=g["modal_trials"]
    p=g["program"]
    laws=p["laws"]+(mt["extra"] if modal else [])
    switch=dict(mt["switch"]) if modal else {}
    used=set()
    fans={}
    declared=list(_declared(g,kind))
    require(len(out["plans"])==len(declared),("解释行数",kind))
    for i,(name,cfg,valid,why,receipt) in enumerate(declared):
        r=out["plans"][i]
        require(r["background"]==name and r["reasons"]==why and len(r["tests"])==len(domain["named"]),
                ("解释或输入顺序",name))
        if not valid:
            require(why and all(x=={"status":"inconsistent"} for x in r["tests"]),
                    ("矛盾背景不能给目标见证",name))
            continue
        if cfg not in fans:
            original=g["profiles"][cfg]["active"]
            fans[cfg]=_fan(laws,original+(list(range(len(p["laws"]),len(laws))) if modal else []))
        fan=fans[cfg]
        active=set(g["profiles"][cfg]["active"])
        if modal:
            active.update(range(len(p["laws"]),len(laws)))
            active.difference_update(j for j,bit in switch.items() if bit&~name)
        require(len(active)==receipt.get("checked",len(active)),("开关计数",kind,name))
        enabled=[x for x in p["options"] if x["operator"]=="any" and x["mask"]&(1<<CONFIGS.index(cfg))]
        checked=set()
        def inspect(idx,seed):
            require(type(idx) is int and 0<=idx<len(out["models"]),("模型号",idx))
            values=out["models"][idx]
            m=set(values)
            require(m.issuperset(seed),"遗漏给定证据")
            if idx not in checked:
                require(values==sorted(m) and not any(-a in m for a in m) and
                        all(type(a) is int and 0<abs(a)<len(p["atoms"]) for a in m),"非法模型")
                for a in m:
                    for j in fan.get(a,()):
                        if j in active and m.issuperset(laws[j][0]):
                            require(laws[j][1] in m,("原表回代失败",kind,i,j,idx))
                for o in enabled:
                    if o["trigger"] in m:
                        require(any(a in m and (o["denial"] not in active or b not in m)
                                    for a,b in o["members"]),("析取无证",name,idx))
                checked.add(idx)
            used.add(idx)
            return m
        errors={b["input"] for b in receipt["bad"]}
        for (label,case),x in zip(domain["named"].items(),r["tests"]):
            if case in domain["excluded"][cfg]:
                require(x=={"status":"unchecked"},"域外输入被认作已验")
                continue
            if case in errors:
                require(x=={"status":"input_conflict"},"已知冲突输入不得返回查询模型")
                continue
            seed=set(p["inputs"][case])|set(g["joint_witness"]["profiles"][cfg]["common_model"]["common"])
            known=_trace(laws,active,seed,out["derivations"][x["derivation"]])
            require(known<=inspect(x["base"],seed),"正向推导未在基准模型中成立")
            require(len(x["answers"])==len(domain["targets"]),"遗漏目标")
            for a,(y,n,bad) in zip(domain["targets"].values(),x["answers"]):
                if y is not None:
                    require(a in inspect(y,seed) and bad is None,"肯定见证错置")
                else:
                    require(bad is not None,"负判断缺排除证书")
                    steps,op,key=out["refutations"][bad]
                    facts=_trace(laws,active,seed|{a},steps)
                    if op=="opposite":
                        require(key in facts and -key in facts,"没有正反冲突")
                    else:
                        require(op=="denial" and key in active and not laws[key][1] and
                                facts.issuperset(laws[key][0]),"拒绝条件不成立")
                if n is not None:
                    require(a not in inspect(n,seed),"反模型中目标成立")
                else:
                    require(a in known,"无反模型而缺必然推导")
    require(used==set(range(len(out["models"]))),"存在未回代模型")


def _check_regions(g,out):
    raw=g["regions"]
    # 由候选点和非空要求核查正反两侧，无模型的一边也不能只看状态字段。
    for name in out["backgrounds"]:
        exp=raw["experiments"][name]
        args,points=table(raw["pools"],name)
        require(exp["points"]==points and exp["rule52"]==FAMILIES[name][0],"脉域投影语义变化")
        verify_regions(**args,cert=exp["proof"])
    for frame in out["rows"]:
        mask=frame["mask"]
        for key,idx in zip(out["questions"],frame["answers"]):
            answer=out["decisions"][idx]
            yes=dict(answer["yes"]);no=dict(answer["no"])
            for i,name in enumerate(out["backgrounds"]):
                root=raw["experiments"][name]["proof"]
                row=root["rows"][mask]
                claim=row["hypotheses" if key in HYPOTHESES else "targets"][key]
                require(claim["yes"]==yes.get(i) and claim["no"]==no.get(i),("模型号越背景",mask,key,i))
                if row["status"]=="unsat":
                    require(i in answer["groups"]["inconsistent"],"冲突分支进入目标结论")
            if key in HYPOTHESES and mask&(1<<list(HYPOTHESES).index(key)):
                require(not no,"开启的假设仍有违反模型")
            if mask&96==96:
                require(not yes and not no,"严格包含与相等不能同时成立")


def _transformations(g,out):
    m,j=out["modal"],out["joint"]
    names=out["domain"]["named"]
    # 还原同次宜禁和可禁互斥，解除行为联结，结果必须回到有据联合的同一组查询。
    base=g["modal_trials"]["base"]
    joint=list(CONFIGS).index("joint")
    for k in names:
        for a,b in zip(m["by_input"][k],j["by_input"][k]):
            left=m["results"][a]["groups"]
            right=j["results"][b]["groups"]
            require(all((base in left[tag])==(joint in right[tag]) for tag in left),
                    ("还原有据联合开关后同输入结论改变",k))
    # 与任一真实模型编号无关的逻辑负对照。不同背景相反与同一背景未定不能混报。
    split=classify([("live",0,None),("live",None,0)])
    both=classify([("live",0,1)])
    gap=classify([("live",0,None),("unchecked",None,None)])
    require(split["opposing"] and not split["within"] and both["within"] and not both["opposing"]
            and gap["necessary"] is None and gap["opposite_possible"] is None,"跨背景未定分类")
    require(classify([("inconsistent",None,None)])["necessary"] is None and
            classify([("input_conflict",None,None)])["status"]=="无相容输入","矛盾被误作必然")


def verify(g):
    out=g["robustness"]
    require(out["proofs"]==_PROOFS and all(k in g["signatures"] for k in _PROOFS),"稳健性证明未接入")
    require(out["domain"]==_common(g),"查询前声明的输入域发生变化")
    _check_regions(g,out["regions"])
    for kind in ("joint","modal"):_check_axis(g,kind,out[kind],out["domain"])
    _transformations(g,out)
    require(out==build(g),"跨背景状态或证书与原表不一致")
    return True
