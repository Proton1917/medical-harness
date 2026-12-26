"""在全体生效规则上计算最小闭包。一个输入号只表示本次验证的证据集，
同样的病程证据共用号。把 A 的真值反向存成令它成立的全部输入，交集就是合取。
"""
from collections import Counter, defaultdict, deque
from global_math import BOOKS, CONFIGS, SENSES, freeze
from global_ledger import require
from global_program import STOPS, norm, sign, TOPIC, ordered_codes
from global_pulse_terms import A,B,C,F,N,T,THIN,CHI,PAST
from global_class_keys import OBSERVED_SUBJECT
from global_senses import BIND as TYPED_SUBJECT

PROOFS = ["MedicalHarness.Global.Joint."+s for s in
          ("least","canonical","joint_iff","reachable_iff","shared_model","corpus_iff","unsafe_extension")]


def within(key,books):
    if key in ("norms","strict_order"):return True
    if key.startswith(("chain/","options/")):return key.split("/")[1][:2] in books
    if key.startswith("link/"):
        label=key[5:]
        if label.startswith("person."):
            return ("SW" if label=="person.normal" else "NJ" if label=="person.current" else label[7:9]) in books
        if label.startswith("sweat."):
            # 同诊观察的结构性投影。若本书没有该前件，不在本书单验时启用。
            return True
        if label.startswith("observation."):
            return bool(books.intersection(("SH","JG","WB"))) if label=="observation.thirst" else label[12:14] in books
        if label.startswith("state.name."):
            return label.removeprefix("state.name.")[:2] in books
        if label.startswith("state."):
            part=label[6:]
            if part=="exterior" or part.startswith("SH"):return "SH" in books
            if part.startswith(("coexisting.","WB")):return "WB" in books
            if part.startswith("pulse."):return "NJ" in books
            return False
        if label in ("forecast.jin","eye.pus","yin.blood","yin.stasis","shizao.JG"):return "JG" in books
        if label.startswith(("intestinal.","retained.")):return "JG" in books
        if label=="tongue.pericardium":return "WB" in books
        if label=="forecast.nan":return "NJ" in books
        if label.startswith("yangming.") or label in ("severity.history","shizao.SH","pulse.named"):return "SH" in books
        return False
    if key.startswith("shared/post."):
        return (key.startswith("shared/post.song.") and "SH" in books or
                key.startswith("shared/post.jin.") and "JG" in books)
    return key[:2] in books


def accepted(laws, profile, books=None):
    mask=1<<CONFIGS.index(profile)
    if books:
        seen={a for need,y,role,refs in laws
              if role in ("direct","record","existence","subclaim") and
                 any(k[:2] in books and b&mask for k,b in refs.items()) for a in need}
    for j,(_,_,kind,sources) in enumerate(laws):
        if books and any(k.startswith("link/sweat.") for k in sources) and laws[j][0][0] not in seen:continue
        if any((bits & mask) and (books is None or within(k,books)) for k,bits in sources.items()):
            yield j


def consequences(laws, active, inputs):
    """按列传播。禁止项的结论为 0，只用来检出矛盾，不从矛盾另推事实。"""
    fan=defaultdict(list)
    for j in active:
        for a in laws[j][0]:
            fan[a].append(j)
    holds=defaultdict(set)
    for i,x in enumerate(inputs):
        for a in x:holds[a].add(i)
    q=deque(holds)
    scheduled=set(holds)
    hits=defaultdict(set)
    while q:
        x=q.popleft()
        scheduled.remove(x)
        for j in fan[x]:
            need,y,_,_=laws[j]
            sources=sorted((holds[k] for k in need),key=len)
            firing=sources[0].intersection(*sources[1:])
            if not firing or firing<=hits[j]:continue
            hits[j].update(firing)
            if y and not firing<=holds[y]:
                holds[y].update(firing)
                if y not in scheduled:scheduled.add(y);q.append(y)
    errors=defaultdict(list)
    for j in active:
        if laws[j][1]==0:
            for i in hits[j]:errors[i].append(["denial",j])
    for x in list(holds):
        if x>0 and -x in holds:
            for i in holds[x]&holds[-x]:errors[i].append(["opposite",x])
    return holds,hits,dict(sorted(errors.items()))


def supports(laws,active,inputs):
    """同一赋值逐条回代。只对联合前件真值所要求的输入计命中。"""
    holds,hits,errors=consequences(laws,active,inputs)
    failed=set(errors)
    # 同一行可能同时触发多条。只在本行实际命中的规则中恢复推导，仍按全表顺序。
    fired=defaultdict(list)
    for j in active:
        body,head,*_=laws[j]
        require(body,("无来源激活",j))
        joint=set.intersection(*(holds[x] for x in body))
        require(joint==hits[j] and (joint<=holds[head] if head else joint<=failed),
                ("闭包回代",j))
        if head:
            for i in joint & failed:fired[i].append(j)
    checks={}
    for i in failed:
        facts=set(inputs[i])
        trail=[]
        needed=set()
        for reason,v in errors[i]:
            needed.update(laws[v][0] if reason=="denial" else [v,-v])
        def trace(x):
            if x not in facts:
                # 原因必须先于结果。环中有多个理由时按首次可推导的路径选择。
                return False
            return True
        while not all(trace(x) for x in needed):
            old=len(facts)
            for j in fired[i]:
                if laws[j][1] not in facts and set(laws[j][0])<=facts:
                    facts.add(laws[j][1]);trail.append(j)
            require(len(facts)>old,"循环冒充独立依据")
        used=[]
        for j in reversed(trail):
            if laws[j][1] in needed:
                needed.remove(laws[j][1]);needed.update(laws[j][0]);used.append(j)
        checks[i]={"reason":errors[i],"derivation":list(reversed(used))}
    return holds,hits,checks


def probe_inputs(program):
    from global_class_keys import patients
    codes={tuple(x):j for j,x in enumerate(program["atoms"]) if x and all(type(i) not in (dict,list) for i in x)}
    def atom(t):return codes[t]
    def observation(s):
        t,b=sign(s)
        return atom(t)*(1 if b else -1)
    out={}
    for k,rx in STOPS.items():
        refs=[n for need,_,_,cites in program["laws"] if k in cites for n in need
              if program["atoms"][abs(n)][0]=="formulation"]
        require(len(set(refs))==1, k)
        for m in range(8):
            ev=["呕止","一服汗出","病瘥"]
            out[f"{k}/{m}"]=[refs[0],
                *(observation(x) for n,x in enumerate(ev) if m&(1<<n))]
    for x in ("脉浮","咽喉干燥"):
        out[x]=[atom(TOPIC),observation(x)]
    out["脉浮且咽喉干燥"]=out["脉浮"]+[observation("咽喉干燥")]
    out["伤寒兼风自汗"]=[atom(("class","WB","伤寒")),observation("自汗"),observation("兼风")]
    for tag,values in (("只知浮",[F]),("浮且紧",[F,T]),("浮且不紧",[F,-atom(T)]),
                       ("浮数不紧",[F,N,-atom(T)]),("浮不数不紧",[F,-atom(N),-atom(T)])):
        out["阳明201/"+tag]=[atom(("class","SH","阳明")),*[v if isinstance(v,int) else atom(v) for v in values]]
    for name,exclude in (("未明细否",[]),("不细",[-atom(THIN)]),("不紧",[-atom(T)])):
        out["太阳37/"+name]=[atom(("class","SH","太阳")),observation("十日已去"),atom(F),*exclude]
    out["阳明232/但浮"]=[atom(TOPIC),observation("但浮")]
    out["阳明232/另无余证"]=out["阳明232/但浮"]+[observation("无余证")]
    initial=[atom(TOPIC),atom(PAST),observation("下后"),observation("身重"),observation("心悸")]
    out["下后49/未记复诊脉"]=initial
    out["下后49/复诊仍称浮数"]=initial+[atom(B)]
    out["下后49/复诊同位浮且数"]=initial+[atom(F),atom(N)]
    out["尺迟50/浮紧原称"]=[atom(TOPIC),atom(C),atom(CHI)]
    out["尺迟50/同次另见脉浮"]=out["尺迟50/浮紧原称"]+[atom(A)]
    for ns,subjects in [("NJ",["中风","伤寒分称","湿温","热病","温病"]),
                        ("WB",["风温","温热","温疫","温毒","暑温","湿温","秋燥","冬温","温疟"])]:
        for s in subjects:out[ns+"/"+s]=[atom(("class",ns,s))]
    for n in ("疮家","淋家","衄家"):
        out["已发汗/"+n]=[atom(("patient_class",norm(n))),atom(("happened","induced_sweating"))]
    for x in ("热病","湿家"):
        out[x]=[atom(("patient_class",norm(x)))]
    out["湿家身烦疼"]=out["湿家"]+[observation("身烦疼")]
    out["先热后中满"]=[atom(TOPIC),atom(("before","热","中满"))]
    out["冬伤藏精未知"]=[atom(("scope","人")),observation("冬伤寒")]
    out["同冬冬伤且藏精"]=out["冬伤藏精未知"]+[observation("冬藏精")]
    out["同冬冬伤且未藏精"]=out["冬伤藏精未知"]+[-observation("冬藏精")]
    out["初起痉项强"]=[atom(("scope","病候")),observation("痉"),observation("项强"),observation("初起")]
    out["初起痉项强另有湿因"]=out["初起痉项强"]+[observation("湿因")]
    if ("observed",norm("兼寒")) in codes:
        out["湿家身烦疼兼寒"]=out["湿家身烦疼"]+[observation("兼寒")]
        out["湿家身烦疼不兼寒"]=out["湿家身烦疼"]+[-observation("兼寒")]
    out["第五禁刺校读"]=out["热病"]+[observation(a) for a in ("汗不出","呕","下血")]
    out["第五禁刺原引"]=out["热病"]+[observation(a) for a in ("汗大出","呕","下血")]
    out["先渴后呕"]=[atom(TOPIC),observation("渴"),observation("呕"),atom(("before","thirst","vomiting"))]
    out["先呕后渴"]=[atom(TOPIC),observation("渴"),observation("呕"),atom(("before","vomiting","thirst"))]
    out["渴呕未定先后"]=[atom(TOPIC),observation("渴"),observation("呕")]
    out["见肝病"]=[atom(("scope","上工")),observation("见肝病")]
    # 例外的小前提只针对此条。原读只给时令适用，采用支按校读的月集合判断。
    seasons={freeze(x[2]):j for j,x in enumerate(program["atoms"]) if x and x[0]=="season_applicable"}
    regular=seasons[(3,6,9,12)]
    base=out["见肝病"]+[observation(a) for a in ("脾旺","不受邪")]
    out["肝病脾旺例外原读"]=base+[seasons[None]]
    out["肝病脾旺例外"]=base+[regular]
    for month in range(1,13):
        out[f"肝病例外/{month}"]=base+[regular if month in (3,6,9,12) else -regular]
    out["肝病常例"]=out["见肝病"]+[-observation("脾旺")]
    follow=atom(("follow_up","十枣汤"))
    evacuated=atom(("response","shizao","purged"))
    persists=atom(("response","shizao","illness_persists"))
    out.update({"十枣已下未除":[follow,evacuated,persists],"十枣未下":[follow,-evacuated],
        "十枣已下已除":[follow,evacuated,-persists],"十枣下否未知":[follow],
        "十枣已下病除未定":[follow,evacuated]})
    out["方后对照/一般下后"]=[follow,observation("下后"),persists]
    for key in ("SH07B.6@12","JG12B.5@13"):
        j,=[j for j,law in enumerate(program["laws"]) if key in law[3] and law[2]=="direct"]
        before=program["laws"][j][0]
        form,=[i for i in before if program["atoms"][abs(i)][0]=="formulation"]
        out["方后对照/"+key+"/本剂"]=before
        out["方后对照/"+key+"/他次下后"]=[form,observation("下后"),persists]
    for label in ("手少阴气绝","寒气客于脉外","寒饮食入胃"):
        out[label]=[atom(("scope",norm(label)))]
    out.update(patients(program))
    from global_books import jg_reports
    out[jg_reports.NAME]=jg_reports.probe(program)
    return out


def corpus_inputs(program):
    ids={}
    def index(row):
        g=ordered_codes(row)
        if g not in ids:ids[g]=len(ids)
        return ids[g]
    for need,_,role,_ in program["laws"]:
        if role not in ("integrity","detail","bridge"):index(need)
    named={key:index(xs) for key,xs in probe_inputs(program).items()}
    return [list(g) for g in ids],named


def explain(program,profile,inputs,named,books=None):
    rules=program["laws"]
    active=list(accepted(rules,profile,books))
    live,hits,errors=supports(rules,active,inputs)
    failed=set(errors)
    ids={tuple(xs):j for j,xs in enumerate(inputs)}
    def idx(j):return ids[tuple(rules[j][0])]
    paths=[j for j in active if rules[j][2] not in ("integrity","detail","bridge")]
    dead=[j for j in paths if idx(j) in failed]
    require(all(idx(j) in hits[j] for j in paths),"规则前件没有实际送验")
    require(all(not hits[j]-failed for j in dead),"非单调的不可达判定")
    # 最小输入可行时是可达见证。非空集在生成病例前由语义任务指定。
    samples={k:i for k,i in named.items() if k.startswith(("NJ/","WB/","JG17","十枣")) or
             k in ("已发汗/淋家","先渴后呕","先呕后渴","见肝病","肝病常例","肝病脾旺例外",
                   "湿家身烦疼","第五禁刺校读","第五禁刺原引","脉浮","咽喉干燥")}
    for j in paths:
        if rules[j][2]=="existence":
            samples["instance/"+str(j)]=idx(j)
        elif len(rules[j][0])==1 and (program["atoms"][abs(rules[j][0][0])][0] in (
                "formulation","material","class","scope","channel","selected_formula","patient_class")
                or any((k in OBSERVED_SUBJECT or k in TYPED_SUBJECT) and mask&(1<<CONFIGS.index(profile))
                       for k,mask in rules[j][3].items())):
            # 把临床主体接到已存在的观察词后，依旧要求其本来的单项非空见证。
            samples["domain/"+str(idx(j))]=idx(j)
    models=[[] for _ in inputs]
    for a,xs in live.items():
        for j in xs:
            if j not in failed:models[j].append(a)
    for m in models:m.sort()
    choices=[]
    for z,row in enumerate(program["options"]):
        if row["operator"]!="any" or not row["mask"]&(1<<CONFIGS.index(profile)):continue
        if books and row["source"][:2] not in books:continue
        possible=[]
        for i in sorted(live[row["trigger"]]-failed):
            eligible=[a for a,block in row["members"] if i not in live[block]]
            require(eligible,("析取没有允许的选项",row["source"],i))
            possible.append([i,eligible])
        choices.append([z,possible])
    return dict(active=active, checked=len(active), model=models,options=choices, bad=[
        dict(input=i,**errors[i]) for i in sorted(errors)], mandatory=samples,
        impossible=[k for k,i in samples.items() if i in failed],
        unreachable=dead,branches=len(paths),reachable=len(paths)-len(dead),
        proof=PROOFS)
