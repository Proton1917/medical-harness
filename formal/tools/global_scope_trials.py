"""有据联合表上的同人对照。试加目标及明否，区分本支不够和目标被排除。"""
from collections import Counter
from global_math import freeze
from global_ledger import require
from global_program import ordered_codes,TOPIC
from global_conflicts import legal
from global_solver_trials import _solve,_audit

PROOFS=["MedicalHarness.SemanticAudit."+k for k in
        ("observation_scope","time_guard","joint_quantities","silver_doses","bearer_erasure_iff",
         "repeated_condition","distinct_instances","expectation_open","signed_observation_iff",
         "observation_projection_iff","directed_feature_iff","strict_feature","compound_guard")]


def _cases(g):
    p=g["program"]
    ids={freeze(a):i for i,a in enumerate(p["atoms"]) if i}
    patient=ids[TOPIC]
    given=set(g["instantiation"]["profiles"]["joint"]["shared"]["forced_or_selected"])
    active=set(g["profiles"]["joint"]["active"])
    trials=[]
    packed={}
    def put(xs):
        key=ordered_codes(given|xs|{patient})
        return packed.setdefault(key,len(packed))
    def rules(k):
        return [j for j in g["citations"][k]["laws"] if j in active and
                p["laws"][j][2]=="direct" and p["laws"][j][3][k]&4]
    def rule(k):
        j,=rules(k)
        return j
    def body(k):return set(p["laws"][rule(k)][0])
    def add(title,k,conditions,want,others=(),j=None,removed=None,support=None):
        if j is None:j=rule(k)
        h=p["laws"][j][1]
        require(h and h not in conditions and -h not in conditions and
                abs(h) not in {abs(x) for x in given},("目标已给",k,j))
        signed=sorted(z for z in conditions if z>0 and -z in conditions)
        admissible=legal(p["atoms"],conditions|{patient})
        require(admissible or want=="冲突",("输入本身不合法",title,k))
        require(admissible or signed,("须另列非肯否的域外限制",title,k))
        trials.append(dict(name=title,item=k,sources=[k,*others],law=j,goal=h,removed=removed,support=support,
                      input_legal=admissible,opposites=signed,
                      input=put(conditions),sides=[put(conditions|{h}),put(conditions|{-h})],expected=want))

    # 相同原词不能跨受事传递。显式同一特征的肯否仍必须相冲。
    hard,soft,numb="SH07A.46@6","SH07A.46@8","LS47.26@13"
    heart=ids["observed","心下痛"]
    pain=ids["observed_on",("condition","痛痹"),"痛"]
    require(heart in body(hard) and -heart in body(soft) and pain in body(numb),"心下与痛痹")
    add("心下痛和人迎紧",numb,body(hard)|(body(numb)-{pain}),"未定",[hard])
    add("心下不痛并见痛痹",numb,body(soft)|body(numb),"必然",[soft])
    add("同处同时给痛与明否",soft,body(soft)|{heart},"冲突",[hard])
    gate,white="SW60.21@2","SH07A.32@9"
    kidney=ids["observed_on",("site","胃之关"),"不利"]
    response=-ids["observed_on",("prescription","三物白散"),"利"]
    require(kidney in body(gate) and response in body(white),"关门不利与方后反应")
    add("关门不利与白散制本",white,body(gate)|(body(white)-{response}),"未定",[gate])
    add("白散不利与关门",gate,body(white)|(body(gate)-{kidney}),"未定",[white])
    fresh,late,added="WB02K.7@9","WB02K.7@10","WB01F.16@3"
    throat,abdomen=ids["observed","咽痛"],ids["observed","腹痛"]
    require(-abdomen in body(late) and abdomen in body(fresh) and -throat in body(added),"滞下与咽痛")
    add("腹不痛不能代咽不痛",added,body(late)|(body(added)-{-throat}),"未定",[late])
    add("初起腹痛与咽不痛同见",added,body(fresh)|body(added),"必然",[fresh])
    add("初起不能代日久",late,{x for x in body(late) if p["atoms"][abs(x)][0]!="time"}|
        {x for x in body(fresh) if p["atoms"][abs(x)][0]=="time"},"未定",[fresh])
    prior,rx="SH08B.22@1","SH06D.46@6"
    history=-ids["observed_on",("history","同一病程"),"下"]
    require(history in body(prior),"阳明不下的读法")
    add("方后不下不能代此前未下",prior,body(rx)|(body(prior)-{history}),"未定",[rx])
    text,quoted,other="JG07.36@1","JG07.59@4","JG07.62@4"
    require(rule(text)==rule(quoted) and rule(text)!=rule(other),"肺痈原条和附方")
    add("桔梗白散方名不能反推肺痈",quoted,
        {x for x in body("JG07.59@3") if p["atoms"][abs(x)][0]=="formulation"},"未定",["JG07.59@3"])
    add("同候诊断不须预给方本",quoted,body(text),"必然",[text])
    add("苇茎汤附方四候不补齐桔梗汤证","JG07.36@2",body(other),"未定",[other])
    # 《伤寒例》寸尺同候与《热论》病日分别给出受病依据。
    received="SH03.14@6"
    sign="SH03.14@9"
    long={ids["pulse_feature",s,"long"] for s in ("寸","尺")}
    require(body(received)==long|{patient},"阳明受病须尺寸俱长")
    add("尺寸俱长时续入身热",sign,long,"必然",[received])
    for x in sorted(long):
        add("仅有一处脉长",sign,long-{x},"未定",[received],removed=x)
    add("顺次受病第二日","SW31.6@7",body("SW31.6@4"),"必然",["SW31.6@4"])
    # 明给同诊脉浮与只给浮特征分开。禁下、许可发汗和实际执行也分别取值。
    pulse="WB02A.4@29"
    floating=ids["observed","floating_pulse"]
    agitated=ids["observed","脉躁"]
    require(body(pulse)=={floating} and body("SH06A.45@2")=={floating,patient} and
            body("SW17.35@1")=={floating,-agitated} and body("SW17.35@3")=={floating,agitated},
            "同诊脉浮的前件或脉躁的极性不符")
    add("明给脉浮时禁下",pulse,{floating},"必然",["SH06A.45@2"])
    add("明给脉浮时许可发汗","SH06A.45@2",{floating},"必然",[pulse])
    add("浮特征不足以补名",pulse,{ids["pulse_feature","examined","floating"]},"未定")
    add("病人躁不补脉躁","SW17.35@3",{floating,ids["observed","躁"]},"未定")
    add("诸浮且明言脉不躁","SW17.35@1",{floating,-agitated},"必然")
    add("诸浮兼脉躁","SW17.35@3",{floating,agitated},"必然")
    add("同见脉浮与腹中满痛",pulse,body("SH20.35@2")|{floating},"冲突",["SH20.35@2"])
    # 先判给定证据是否自相矛盾，再判全部规则能否为该输入提供补全。
    abdomen="SH08C.1@3"
    full=ids["observed","腹满"]
    report="JG16.11@11"
    require(-full in body(report) and full not in body(abdomen),"自述、实见与推出的腹满")
    add("同次直接给入腹满与腹不满",report,{full,-full},"冲突",[abdomen])
    add("明否腹满却由第208条推出腹满",abdomen,body(abdomen)|{-full},"冲突",[report])
    add("仅有自言满不补检查",report,body(report)-{-full},"未定",["JG16.11@10"])
    add("腹不满与自言满并见",report,body(report),"必然",["JG16.11@10"])
    small,denied,tide_ban="SH08C.8@1","SH08C.8@2","SH08C.1@10"
    coarse,fine,tide=(ids["observed",t] for t in ("便硬","便微硬","潮热"))
    require(fine in body(small) and -coarse in body(denied) and
            tide in body(small)&body(denied) and -tide in body(tide_ban),"第208、209条同次热候和便质")
    add("同次直接给入潮热与热不潮",tide_ban,body(tide_ban)|body(small),"冲突",[small])
    add("明否便硬与微硬的单向推论",small,{fine,-coarse},"冲突",[denied])
    add("便硬不足以反推微硬",small,body(small)-{fine}|{coarse},"未定",[denied])
    add("微热和不潮仍可同见",tide_ban,body(tide_ban),"必然")
    add("未记潮热不等于热不潮",tide_ban,body(tide_ban)-{-tide},"未定")
    add("后得小便利与先前不利", "SH06B.5@3",body("SH06B.5@3"),"必然")
    add("后得小便利不能代原先不利","SH06B.5@3",body("SH06B.5@3")|set() if False else
        body("SH06B.5@3")-{-ids["observed","小便利"]},"未定")
    wuling="JG13.6@5"
    add("单给脉浮不补同条其余三候",wuling,{floating},"未定",["JG13.6@1","JG13.6@2"])
    add("金匮四候不补太阳病和发汗后","SH06B.44@3",body(wuling),"未定",[wuling])
    add("第71条六项也具金匮四候",wuling,body("SH06B.44@3"),"必然",["SH06B.44@3"])
    add("浮特征不补五苓散支的脉浮",wuling,body(wuling)-{floating}|
        {ids["pulse_feature","examined","floating"]},"未定")
    # 以同一受诊者为背景。删去任何一项后查结论能否另得，不将未触发当作否定。
    for k in (hard,soft,numb,gate,white,fresh,late,added,prior,rx,text,other,
              "WB02K.25@5","WB02K.25@7","WB02B.43@4","WB06B.3@5","WB06B.3@8",
              "SW31.6@7","LS19.37@73","LS19.37@74","JG13.6@3","JG13.6@4",wuling,"JG13.30@1",
              "SH06B.44@3"):
        js=rules(k)
        require(js,("没有生效分支",k))
        for j in js:
            need=set(p["laws"][j][0])
            add("条件齐备",k,need,"必然",j=j)
            for x in sorted(need-given-{patient},key=abs):
                if k in (hard,soft) and x==ids["observed","柴胡汤证具"]:
                    add("撤证后由上文再得",k,need-{x},"必然",["SH07A.46@1"],j,x,
                        ["SH07A.46@1","link/observation.SH07A.46@1",k])
                elif k=="SW31.6@7" and p["atoms"][abs(x)][0]=="time":
                    add("撤病日后另有伤寒例的身热判断",k,need-{x},"必然",["SH03.14@9"],j,x,
                        ["SH03.14@9"])
                else:add("撤一项",k,need-{x},"未定",j=j,removed=x)
    return dict(inputs=[list(x) for x in packed],cases=trials,profile="joint",proofs=PROOFS,
        scope="完整有据联合表，同一受诊者和共同参数，逐项撤除与受事替换。缺证不推相反。")


def _results(g,data):
    failed={t["input"] for t in data["bad"]}
    chains={t["input"]:t["derivation"] for t in data["bad"]}
    stats=Counter()
    for row in data["cases"]:
        i=row["input"]
        yes,no=(n not in failed for n in row["sides"])
        status="冲突" if i in failed else ("未定" if yes and no else ("必然" if yes else "排除"))
        require((i not in failed)==(yes or no) and status==row["expected"],
                ("同诊试验变化",row,status))
        if "input_legal" in row and status=="冲突":
            # 同一输入可能另有宜禁相斥的长证明。只要已经正反同给，空推导就是更短的反证。
            if row["input_legal"]:
                require(chains[i] and not row["opposites"],("合法输入缺少反证链",row))
            else:
                require(row["opposites"] and all({z,-z}<=set(data["inputs"][i]) for z in row["opposites"]),
                        ("域外输入缺少肯否对",row))
        if row["support"]:
            trace=chains[row["sides"][1]]
            origins=[g["program"]["laws"][j][3] for j in trace]
            require(len(trace)==len(row["support"]) and all(o.get(k,0)&4
                    for o,k in zip(origins,row["support"])),("撤证后的替代依据有变",row,trace))
        stats[status]+=1
    return dict(stats)


def _variation(g,mask):
    """完整表上改变两处禁下语句的释读，其他条件、语气、各自来源一律保留。
    此处只判所列观测的局部补全，不给读法重建整套非空证书。
    """
    p=g["program"]
    ids={freeze(a):i for i,a in enumerate(p["atoms"]) if i}
    laws=list(p["laws"])
    live=set(g["profiles"]["joint"]["active"])
    fixed=set(g["instantiation"]["profiles"]["joint"]["shared"]["forced_or_selected"])
    patient=ids[TOPIC]
    def law(k):
        j,=[v for v in g["citations"][k]["laws"] if v in live and
            laws[v][2]=="direct" and laws[v][3][k]&4]
        return j
    def body(k):return set(p["laws"][law(k)][0])
    def extra(k,facts):
        j=law(k)
        b,h,role,refs=p["laws"][j]
        require(refs=={k:15} and facts-set(b),("改读误及别处或未改变前件",k))
        laws[j]=[list(ordered_codes(set(b)|facts)),h,role,refs]
        changed.append([k,j,b,laws[j][0]])
    ban="WB02A.4@29"
    rapid="SH20.16@4"
    full=body("WB02A.3@4")
    duration={ids["scope","脉久数不止"],ids["observed","有热"]}
    changed=[]
    if mask&1:extra(ban,full)
    if mask&2:
        for key in (rapid,"SH20.16@5","SH20.16@6"):extra(key,duration)
    use=dict(p,laws=laws)
    trial=dict(assumptions=mask,changes=changed,inputs=[],cases=[])
    head=laws[law(ban)][1]
    require(head==laws[law(rapid)][1]==ids["forbidden","act","下"],"两禁令所指不同")
    def put(xs):
        trial["inputs"].append(list(ordered_codes(xs|fixed|{patient})))
        return len(trial["inputs"])-1
    def probe(label,xs,expected):
        trial["cases"].append(dict(name=label,input=put(xs),goal=head,
            sides=[put(xs|{head}),put(xs|{-head})],expected=expected,support=None))
    a,b=body(ban),body(rapid)
    permitted=body("SH08E.31@1")
    purging=body("SH20.35@2")
    probe("仅明给脉浮",a,"未定" if mask&1 else "必然")
    probe("另具白虎汤支全部条件",full|a,"必然")
    probe("仅具白虎汤支，未另给脉浮",full,"未定")
    probe("明给脉浮兼腹中满痛",a|purging,"排除" if mask&1 else "冲突")
    probe("仅明给脉数",b,"未定" if mask&2 else "必然")
    probe("脉数且久数不止而有热",b|duration,"必然")
    probe("第257条另见脉数",b|permitted,"排除" if mask&2 else "冲突")
    probe("第257条另见脉数，久数不止而有热",b|permitted|duration,"冲突")
    probe("第257条仅再给浮数合名",permitted|{ids["observed","浮数"]},"排除")
    probe("同时另给脉浮与脉数",a|b|permitted,"排除" if mask==3 else "冲突")
    return use,trial


def _compare(g):
    plans=[]
    for mask in range(4):
        program,d=_variation(g,mask)
        d.update(_solve(program,g["profiles"]["joint"]["active"],d["inputs"]))
        d["counts"]=_results(g,d)
        plans.append(d)
    return plans


def blocks(g):
    active=g["profiles"]["joint"]["active"]
    trials=g["scope_trials"]
    require(len(trials["alternatives"])==4,"两禁令读法覆盖不足")
    for mask,d in enumerate(trials["alternatives"]):
        program,goal=_variation(g,mask)
        require(all(v==d[k] for k,v in goal.items()) and _results(g,d)==d["counts"],"禁下试验错位")
        yield dict(program,inputs=d["inputs"]),dict(d,active=active),None


def build(g):
    d=_cases(g)
    d.update(_solve(g["program"],g["profiles"]["joint"]["active"],d["inputs"]))
    d["counts"]=_results(g,d)
    d["alternatives"]=_compare(g)
    return d


def verify(g):
    d=g["scope_trials"]
    require(all(d[k]==v for k,v in _cases(g).items()) and _results(g,d)==d["counts"] and
            all(n in g["dependencies"] for n in PROOFS),"同诊反例、结论或证明错位")
    _audit(g["program"],g["profiles"]["joint"]["active"],d)
    for program,record,_ in blocks(g):_audit(program,record["active"],record)
