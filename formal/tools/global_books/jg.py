"""《金匮要略》分项和方后。保留版本 3 原值，只在联合解释中纠正条件错接。"""
from itertools import product

from .sh import audit_bindings, classify, collect, expect, require

LEAN = "MedicalHarness.Global.Books.JG."


def corrected_conditions(item):
    if item["id"] == "JG17B.17@18":
        require(item["subject"] == "桂枝汤" and item["quote"] == "停後服"
                and item["conditions"] == ["呕止"], item["id"])
        return ["一服汗出", "病瘥"]
    return item["conditions"]


def post(rows, studies):
    a = expect(rows,2661,11,"停後服","禁","后服",["呕止"])
    b = expect(rows,2701,18,"停後服","禁","后服",["呕止"])
    previous = expect(rows,2661,10,"嘔止","陈述","呕止")
    prior = expect(rows,2701,17,"若一服汗出病瘥","陈述","一服汗出且病瘥")
    for n,batch,form,title in [(2661,"JG17A","生姜半夏汤",2659),(2701,"JG17B","桂枝汤",2699)]:
        item = rows[n]["items"][-1]
        for group,tag in [("branches",form),("formulae",f"方题行{title}")]:
            records = studies[f"{batch}.{group}"]["data"]["branches"]
            require(any(r["line"] == n and r["required"] == [tag]+corrected_conditions(item)
                        and "停后服" in r["conclusion"] for r in records), item["id"])
    require(rows[2086]["text"] == rows[2700]["text"] and rows[2087]["text"] != rows[2701]["text"]
            and "停後服" not in rows[2087]["text"], "JG17B.samePost")
    verdicts = []
    for n in (2661,2701):
        item = rows[n]["items"][-1]
        rule = math_binding(rows[n],item)
        expected_form = "生姜半夏汤" if n==2661 else "桂枝汤"
        expected_needs = ["呕止"] if n==2661 else ["一服汗出","病瘥"]
        binding = rule["bind"]
        require(binding["prescription"] == expected_form == item["subject"] and
                binding["requires"] == rule["conditions"] == expected_needs and
                rule.get("guard",["and",*expected_needs]) == ["and",*expected_needs] and
                rule["joint"] == ([previous,a] if n==2661 else [prior,b]),item["id"])
        for sweat,better,vomit in product((False,True), repeat=3):
            facts = {x for x,v in zip(["一服汗出","病瘥","呕止"],[sweat,better,vomit]) if v}
            match = set(rule["conditions"]) <= facts
            expected = sweat and better if n==2701 else vomit
            require(match == expected,facts)
            verdicts.append(dict(prescription=item["subject"],item=item["id"],evidence=sorted(facts),
                                 supported=match,ban_models=[True] if match else [False,True]))
    return dict(item=b, condition_source=prior, parallel=a, parallel_source=previous,
                old=rows[2701]["items"][-1]["conditions"],
                effective=corrected_conditions(rows[2701]["items"][-1]),
                studies=["JG17A.branches","JG17A.formulae","JG17B.branches","JG17B.formulae","JG17B.samePost"],
                proofs=[LEAN+"stop_sources",LEAN+"stop_iff",LEAN+"misplaced",LEAN+"stop_query",LEAN+"stop_in_corpus"],
                same_list_distinct_post=[rows[n]["key"] for n in (2087,2701)], trials=verdicts)


def thirst(rows,studies):
    cond = ["先渴","后呕"]
    water = expect(rows,2308,1,"先渴後嘔，為水停心下","陈述","水停心下",cond,time="渴先于呕")
    drink = expect(rows,2308,2,"此屬飲家","陈述","饮家",cond)
    formula = expect(rows,2308,3,"小半夏茯苓湯主之","陈述","小半夏茯苓汤",cond,time="渴先于呕")
    easing = expect(rows,2585,1,"先嘔卻渴者，此為欲解","陈述","欲解")
    sign = expect(rows,2585,2,"先渴卻嘔者，為水停心下","陈述","水停心下")
    group = expect(rows,2585,3,"此屬飲家","陈述","饮家")
    require([x["subject"] for x in rows[2585]["items"]] == ["先呕后渴","先渴后呕","先渴后呕"]
            and "JG12.2308.1" in rows[2261]["readings"] and
            any(ref["line"] == 2308 and ref["targets"] == [2261] for ref in
                studies["JG12B.formulae"]["data"]["references"]), "JG12.2308.1")
    # 两条证据共用一个比较条件，删去其中一条仍保留另一条的支持。
    forward = {"水停心下":[water,sign], "饮家":[drink,group], "小半夏茯苓汤":[formula]}
    reverse = {"欲解":[easing]}
    def compare(thirst, vomit):
        if thirst[0] != vomit[0] or thirst[2] is None or vomit[2] is None:
            return []
        return list(forward if thirst[2]<vomit[2] else reverse if vomit[2]<thirst[2] else {})
    # 每例固定同一病程，以发作号、事件号、时标定位。
    t,v,t2 = [0,0,1],[0,1,2],[0,2,3]
    tests = [(t,v), (t2,v), (t,[1,1,2]), (t,[0,1,None]), (t,[0,1,1])]
    trials = [dict(thirst=a,vomit=b,supported=compare(a,b)) for a,b in tests]
    require([s["supported"] for s in trials] == [list(forward),["欲解"],[],[],[]], "JG12B.branches")
    return dict(forward=forward, reverse=reverse, trials=trials,
                local_pointer=[rows[2308]["items"][3]["id"],rows[2261]["key"]],
                cases=["JG12.2308.1","JG.2585.reading"],
                studies=["JG12B.branches","JG17A.branches","JG12B.formulae"],
                proofs=[LEAN+x for x in ("extension","legacy","matched","cross_episode","open_time","relapse")])


def spleen(rows, studies):
    forecast = expect(rows,1502,2,"知肝傳脾","陈述","肝传脾",["见肝之病"])
    fortify = expect(rows,1502,3,"當先實脾","宜","实脾",["见肝之病","知肝传脾"],["四季脾旺不受邪"],"先")
    avoid = expect(rows,1502,4,"四季脾旺不受邪，即勿補之","禁","补脾",["四季","脾旺","不受邪"])
    model = studies["X01.minimum"]["data"]
    require(model["premises"] == ["时令适用","脾旺","不受邪","实脾气转实脾","实脾转补脾"], "X01.minimum")
    def cases(active):
        # 时令、脾旺、不受邪三项是事实。开关未启用时仍可为真。
        for season,strong,resist,f,b in product((False,True),repeat=5):
            exc = season and strong and resist
            if not (f or exc) or (exc and b):
                continue
            values = [season,strong,resist,f,not f or b]
            if all(v or k not in active for k,v in zip(model["premises"], values)):
                yield [season,strong,resist,f,b]
    witnesses = []
    for trial in model["trials"]:
        w = next(cases(trial["active"]),None)
        require((w is None) == trial["conflict"],trial)
        witnesses.append(w)
    require(len({tuple(t["active"]) for t in model["trials"]}) == 32 and
            witnesses.count(None)==1,"X01.minimum")
    trials = []
    for vals in product((None,False,True), repeat=3):
        result = [fortify] if False in vals else [] if None in vals else [avoid]
        trials.append(dict(evidence=list(vals), direct=result))
    return dict(assume=["见肝之病","知肝传脾"], forecast=forecast, exception=[fortify,avoid],
                trials=trials, case="JGA.1503.1",
                studies=["JG01A.near","JG01A.far","X01.reference","X01.fixed","X01.transfer","X01.minimum"],
                witness_order=["时令适用","脾旺","不受邪","实脾","补脾"],
                witnesses_by_minimum_trial=witnesses,
                proofs=[LEAN+"exception_rules",LEAN+"exception_open","MedicalHarness.Studies.Conflict.transfer_core"])


def check(research):
    rows,studies,data = collect(research,"JG")
    data.update(candidate_tests=candidate_tests(research,rows), legacy_choices=old_choices(research),
                binding=audit_bindings(rows,data,math_binding,original_binding),
                post=post(rows,studies), thirst=thirst(rows,studies), spleen=spleen(rows,studies),
                sequences=sequences(rows,studies))
    return data


# 禽畜、食材及物候不能用患者的同名体征来满足。混合条件中食用动作仍属食者。
_BEARERS = {
    "JG23.30":"狗屎", "JG23.40":{"栉浮":"栉","栉沉":"栉"},
    "JG24.4":"取肝之畜", "JG24.6":"肉或肝", "JG24.7":"猪肉",
    "JG24.8":{"狗不食":"狗","鸟不啄":"鸟"}, "JG24.9":"诸肉", "JG24.10":"肉",
    "JG24.11":"六畜肉", "JG24.14":"五脏或鱼", "JG24.16":"自死之兽",
    "JG24.18":{"北首及伏地":"兽"}, "JG24.21":{"藏米瓮中":"脯"},
    "JG24.32":"马", "JG24.36":"白马", "JG24.37":"白马", "JG24.48":"牛",
    "JG24.51":{"见虫如马尾":"牛肺"}, "JG24.53@3":"牛", "JG24.63@1":"羊蹄甲",
    "JG24.64":{"黑头":"白羊"}, "JG24.74":{"自死":"白犬","不出舌":"白犬"},
    "JG24.82":"鸟", "JG24.84":"鸡", "JG24.85":"乌鸡", "JG24.93":"鸟兽",
    "JG24.95":{"如连珠至脊上":"鱼"}, "JG24.96@1":"鱼", "JG24.97@1":"鱼",
    "JG24.98":"鱼", "JG24.99":"鱼", "JG24.110":"鳖", "JG24.113":"虾",
    "JG24.126":"蟹", "JG24.132":"蟹", "JG24.134":{"多集食上":"蜂蝇虫蚁"},
    "JG25.3":{"落地":"果子","经宿":"果子","虫蚁食之":"虫蚁"},
    "JG25.4":{"停留多日":"生米","有损处":"生米"}, "JG25.6":"杏酪",
    "JG25.19@1":"木耳","JG25.19@2":"木耳","JG25.19@3":"菌",
    "JG25.23@3":"芋","JG25.24@1":"蜀椒","JG25.41":{"被霜":"生菜"},
    "JG25.42":{"初生芽":"葱韭"},"JG25.55@4":"葵","JG25.69@2":"水莨菪",
    "JG25.90@1":"水","JG25.90@2":"酒","JG25.94":{"原述征象具备":"饮食"},
    "JG25.106@1":{"入六畜耳":"六畜"},"JG25.107":"苦楝",
}


def math_binding(loc,item):
    from .sh import math_binding as shared, measure
    out = shared(loc,item)
    n,rel,sub,obj = loc["line"],item["relation"],item["subject"],item["object"]
    bind = out.get("bind",{})
    bearer=_BEARERS.get(item["id"],_BEARERS.get(loc["key"]))
    if isinstance(bearer,str):
        bind["observation_bearer"]=bearer
    elif bearer:
        targets={v:bearer[v] for v in item["conditions"] if v in bearer}
        if item["id"]=="JG25.106@1":
            targets={"入六畜耳":"六畜","入六畜未指部位":"六畜"}
        if targets:
            bind["observation_bearers"]=targets
    if n in (2308,2585) and item["layer"]=="正文":
        first,second = ("呕","渴") if sub=="先呕后渴" else ("渴","呕")
        out.update(guard=["and",first,second],
                   time=dict(op="before",first=first,second=second,scope="episode"),
                   basis="本条比较同次发作内指定的渴与呕两次事件，17.2 的先后条件在主体中")
        bind.update(first_event=first,second_event=second,subject_variable="episode")
        if rel=="所用方":
            bind["prescription"]=obj
        if obj=="欲解":
            out["strength"]="expected"
    if n==2308 and rel=="方文回指":
        out.update(predicate="prescription_reference",basis="依 JG12.2308.1 限本条回指省加字")
        bind.update(prescription=sub,referent="小半夏加茯苓汤",scope="local_reference")
    if n==1502 and rel in ("预见","治法"):
        bind.update(practitioner=sub,origin="肝",target="脾")
        if rel=="预见":
            out.update(strength="forecast",predicate="transmission")
        else:
            bind.update(action=obj[0], exception_guard=["and","四季","脾旺","不受邪"],
                        season_months=[3,6,9,12],season_scope="spleen_exception")
            out["basis"]="JGA.1502.1 浅注明举每季末月，须同有脾旺与不受邪。仅此例采用。"

            if obj=="实脾":
                out.update(time=dict(op="priority",action="实脾"))
                bind["exception_policy"]="exclude"
            else:
                bind["exception_policy"]="require"
    if n==1503 and rel in ("补用","助用","益用","适用","治法"):
        bind.update(origin="肝",method="酸补、焦苦助、甘益调之",reference_scope="near",
                    method_parts=[["补","酸"],["助","焦苦"],["益","甘味之药调之"]],includes_prior_fortification=False)
        out["basis"]="依 JGA.1503.1 取此法近指，不以虚实改写首段实脾要求"
    if n==2220 and rel=="加量":
        bind.update(prescription=sub,action="increase",quantity=measure(obj))
    if n in (2661,2701) and rel in ("停服条件","续服"):
        a,b = loc["items"][-2:]
        cond = corrected_conditions(b)
        require({a["relation"],b["relation"]}=={"停服条件","续服"} and
                a["subject"]==b["subject"] and a["object"]=="且".join(cond),b["id"])
        out.update(joint=[a["id"],b["id"]],role="premise" if item==a else "result",
                   basis="按同一方后紧接的条件和停后服句，另核第十七篇正文分支与方后表")
        bind.update(prescription=sub,action="repeat_dose",requires=cond)
        if rel=="续服":
            out["conditions"]=list(cond)
            if n==2701:
                out["guard"]=["and",*cond]
                bind["prior_dose"]=1
                out["basis"]="JG17B.17@17 明载若一服汗出病瘥。呕止仅在 JG17A.60，不移入桂枝汤"
    elif rel.endswith("条件") and item["mode"]=="陈述" and n in (2714,2729,2807,2962):
        out.update(predicate="stop_dosing" if rel=="停服条件" else "repeat_application",
                   conditions=[obj],role="result",basis="原句连写条件和动作，条件不能单作既成事实")
        bind.update(prescription=sub,action="stop" if rel=="停服条件" else "apply_again")
    elif item["layer"]=="方文" and item["mode"] in ("陈述","宜","禁","可"):
        # 单列“加味条件”等不表示患者已经满足，这类项与条件所辖动作共享前件。
        here = loc["items"]
        guards = [x for x in here if x["relation"].endswith("条件") and x["mode"]=="陈述"]
        for result in here:
            uses = [g for g in guards if g["object"] in result["conditions"] and g["start"]<=result["start"]]
            if not uses or item not in uses+[result]:
                continue
            siblings = [v for v in here if v["conditions"]==result["conditions"] and v["subject"]==result["subject"]]
            out.update(joint=[x["id"] for x in uses+siblings],role="premise" if item in uses else "result")
            bind["requires"]=list(result["conditions"])
            break
    key=item["id"]
    pos=int(key.split("@")[1])
    if n==2206 and pos in (3,4):
        # 先欲自利，继而有利，利后再看心下。不可由普通自利补得快感。
        needs=["脉伏","欲自利","自利"]
        if pos==4:
            needs.append("利反快")
        out.update(conditions=needs,quantifier="instance",
                   basis="第12.18条其人承病者脉伏、欲自利。利反快限本次自利，虽利续接本例，后查心下仍坚满。")
        bind.update(shared_course=True,event="自利")
    if key=="JG05.47@7":
        out.update(object="脾风",basis="JGA3.1787.1 限千金方本段所引，依辑义采肉极论的脾风。")
    if n==2230 and pos in (2,3,4):
        bind.update(first_prescription="木防己汤")
        if pos==3:
            out.update(time=dict(op="day_number",value=3,anchor="first_dose"),time_role="result")
        if pos==4:
            out.update(time=dict(op="after",event="复发再服木防己汤",scope="course"),time_role="guard")
            bind.update(requires_non_recovery=True,prior_dose=2,relapse_day=3)
    if n in (2168,2170) and obj=="痰饮":
        bind.update(designation="痰饮",sense="named_type",parent="饮")
        out["basis"]="JG12.2168.1 限四饮枚举与相应说明。"
    if n==2197:
        bind.update(designation="痰饮",sense="collective",action="和",material_kind="温药")
        out["basis"]="JG12.2168.1、JG12.2197.1 此处按通称，不将和改为补。"
    if key=="JG12A.4@1":
        bind.update(site="心下",motion="悸动",intensity="坚而有力")
        out["basis"]="JG12.2172.1 限水在心的心下坚筑。"
    if n==2191:
        bind.update(pulse="弦",hand_count=1 if pos==3 else 2)
        out["basis"]="JG12.2191.1、JG12.2191.2 双弦为两手，善虚承双弦且大下后。"
    if n==2281 and pos==1:
        bind.update(posture="倚物而息",cannot_lie_down=True)
        out["basis"]="JG12.2281.1 倚息和不得卧并存。"
    if n==2296 and pos==7:
        bind.update(counted_action="服",per_day=3)
        out["basis"]="JG12.2296.1 日三承上文温服，心典有服字。"
    if n==2383 and pos in (5,6):
        bind.update(pulse="沉绝",sense="深伏难见",local_conditions=["腹大","小便不利"])
        out["basis"]="JG.2383.reading 限本处水病腹大，小便不利。"
    if n==2268 and rel=="服法":

        out.update(object="白米饮送服",basis="JG12.2268.1 五苓散白饮，依校读取白米饮。")
        bind["vehicle"]="白米饮"
    if n==2470 and pos in (5,6):
        out.update(time=dict(op="priority",action=obj),time_role="result",
                   basis="酒黄疸脉浮者先吐、沉弦者先下。先限定所宜次序，不要求已经实施或另具先时证据。")
    if n==2482:
        if pos==1:
            bind.update(disease_duration=18,unit="day")
        if pos==2:
            out.update(time=dict(op="interval",unit="day",start=10,anchor="treatment_start",
                                 inclusive=True),time_role="result")
    if n in (2569,2574) and pos in (1,2):
        first,second=("便","血") if n==2569 else ("血","便")
        out.update(subject="下血",conditions=[first,second],
                   time=dict(op="before",first=first,second=second,scope="episode"),
                   time_role="guard",basis="JG.2569.reading 同一病者同次发作，远近及方证均须核对便血先后。")
        bind.update(first_event=first,second_event=second,subject_variable="episode")
    if n==2618:
        out.update(basis="JG.2618.reading 先呕吐后思水。末句按金鉴与水后仍呕且有饮，非原文明言。")
        if pos in (1,2):
            out.update(time=dict(op="before",first="呕吐",second="思水",scope="episode"),time_role="guard")
        else:
            out.update(conditions=["与水后仍呕","有水饮"],time=dict(op="after",event="与水",scope="episode"),
                       time_role="guard")
            bind.update(prescription="猪苓散")
    if key=="JG17A.61@1":
        out.update(predicate="prescribed",subject="病者",object="橘皮汤",
                   conditions=["干呕","哕","手足厥"],basis="JG.2663.reading 取三候并见，反向不由橘皮汤推出症候。")
        bind.update(prescription="橘皮汤",alternate_guard=["and",["or","干呕","哕"],"手足厥"])
    if n==2401 and pos in (2,3,4,5):
        blood=pos in (2,3)
        first,second=("经水断","病水") if blood else ("病水","经水断")
        out.update(subject="病者",conditions=[first,second],
                   time=dict(op="before",first=first,second=second,scope="episode"),time_role="guard",
                   joint=[f"{loc['key']}@{j}" for j in ((2,3) if blood else (4,5))],
                   role="classification" if pos in (2,4) else "prognosis",
                   basis="第14.20条原读、JG14B.branches 均以事件先后定血分或水分，不从类名反推具体病史。")
        bind.update(first_event=first,second_event=second,subject_variable="episode")
        if pos in (2,4):
            out.update(predicate="classification",relation="名为",object=sub)
    if n==2298 and pos==4:
        out.update(conditions=["水去","呕止","形肿","遂痹","逆而内麻黄"],
                   basis="JG12B.branches 的本证仍须承水去呕止形肿，再有遂痹及逆加。")
    if n==2303:
        out.update(time=dict(op="after",event="加杏仁",scope="course"),time_role="history",
                   basis="第12.40条承前加杏仁后，另有面热如醉。")
    if n==2404:
        if pos in (15,16):
            out.update(conditions=["误作留饮","大下"],basis="JG14B.branches 取病水案误作留饮而大下后。")
        elif 18<=pos<=22:
            out.update(conditions=["大下","后重吐"],time=dict(op="before",first="大下",second="重吐",scope="course"),
                       time_role="history",basis="先大下，后重吐。本问答的胃虚烦至浮肿五候均承此前情。")
        elif 24<=pos<=27:
            out.update(conditions=["与葶苈丸",*item["conditions"]],basis="JG14B.branches 先与葶苈丸，复肿另需食饮过度。")
        elif pos==29:
            out.update(conditions=["冲气未止"],basis="第14.21条先攻冲气，止后乃治咳。")
    if n==2432 and pos in (10,11,12):
        needs=["身体肿","发热","汗出","渴","色正黄如柏汁","脉沉"]
        if pos==11:
            needs.extend(["黄汗","汗出入水中浴"])
        out.update(conditions=needs,basis="第14.28条师答承前黄汗所举诸候，JG.2432.reading 取身体肿。")
    if n==2550:
        signs=["胸满","唇痿","舌青","口燥","只欲漱水","不欲咽","无寒热","脉微大来迟","腹不满"]
        if pos<=9:
            out.update(subject="病人",role="observation",quantifier="instance",
                       joint=[f"{loc['key']}@{j}" for j in range(1,10)],
                       basis="第16.10条所列前九项都是这次病者所见，不能由瘀血倒推各候。")
            bind.update(observations=signs)
        elif pos==11:
            out.update(conditions=[*signs,"自言满"],basis="JG16.branches 病者腹不满与自言满均须给出。")
    if n==2975 and 5<=pos<=9:
        out.update(conditions=["饮食如故","烦热不得卧","反倚息",*item["conditions"]],
                   basis="第22.19条答语、治法均限于问中妇人所举三候，利小便则愈另有条件。")
    if n==2935 and 9<=pos<=13:
        history=["年五十所","下血数十日不止","暮热","少腹里急","腹满","手掌烦热","唇口干燥"]
        out.update(conditions=list(dict.fromkeys(history+item["conditions"])),
                   basis="第22.9条师答承前七项。依 JG.2935.reading 采用下血，底本下利另验。")
    if n==2935 and pos<=7:
        out.update(quantifier="instance",role="observation",joint=[f"{loc['key']}@{j}" for j in range(1,8)],
                   basis="第22.9条问中五十岁左右妇人的同一例，不泛化到所有妇人。")
        bind.update(subject_variable="patient",age_approx_years=50)
        if pos==2:
            out.update(time=dict(op="persists",event="下血",duration="数十日",scope="course"),
                       time_role="history")
    if n==2996:
        season=item["time"][0]
        out.update(time=dict(op="season_in",seasons=[season]),time_role="guard",
                   basis="JG.2996.reading 春夏秋分别以冬方为基准，增减不累计。")
        bind.update(prescription="柴胡饮子",season=season,base_season="冬")
        if rel=="组成":
            from .sh import adjust
            term=adjust(dict(item,relation="加味"))
            bind.update(material=term["material"],quantity=term["quantity"])
    if n==3228:
        out.update(time=dict(op="interval",unit="day",end=4,anchor="食糖蜜",inclusive=True),time_role="guard")
    specific_args(loc,item,out,bind)
    if bind:
        out["bind"]=bind
    from .sh import temporal_role
    temporal_role(item,out)
    return out


def old_choices(research):
    """同一组指定实例上合并十题。数量取值保留分母，不在表外换算。"""
    findings = {f["id"]:f for group in research["studies"] if group["batch"].startswith(("SH","JG"))
                for f in group["findings"]}
    by_switch = {
        "staticChills":["SH08A.stage"], "questionNow":["SH08A.questions"],
        "broad":["SH03.double"],"alignSoft":["SH04.soft"],
        "realize":["SH06A.joint","JG10.actual","SH12A.persist"],
        "countHead":["SH08E.yellow"],"transfer":["SH11B.powder"],
        "sameDose":["SH22.quantities"],"far":["JG01A.far"],
    }
    ids = {k for related in by_switch.values() for k in related}
    require(ids-{"SH12A.persist"} == {k for k,v in findings.items() if v["status"]=="前提矛盾"},
            "十题范围")
    changes = findings["SH22.quantities"]["data"]
    trial_rows = []
    for inherit,enable in product((False,True),repeat=2):
        diffs = [d["line"] for d in changes if (inherit or not d["inferred_from_base"]) and
                 (enable or not d["tentative"]) and d["source_numerator"]!=d["appendix_numerator"]]
        require(508 in diffs and 1007 in diffs and all(c["divisor"]>0 for c in changes), "卷末方")
        trial_rows.append(dict(inheritDose=inherit,candidate=enable,mismatch=diffs))
    # 取原表约束的直接对应，先给齐共同背景的完整见证。
    witness = dict(chills=[True,False],dies_if_dual=True,soft_chills=[False,True],
                   predicts_diarrhea=True,vomit_only=True,diarrhea=False,plus=True,
                   predicts_stop=True,stopped=False,blood=True,throat=False,
                   yellow=True,powder=True,caution=False,
                   measures=[[v["source_numerator"],v["appendix_numerator"],v["divisor"]] for v in changes],
                   liver_deficient=False,exception=False,fortify=True,flavors=False,
                   pulse=True,expected_full=True,full=False,difficult=True)
    def fits(c,w,amounts):
        earlier,now=w["chills"]
        return (earlier and not now and not (c["staticChills"] and earlier) and
                (not c["questionNow"] or now) and w["dies_if_dual"] and
                not (c["broad"] and w["dies_if_dual"]) and
                w["soft_chills"]==[False,True] and
                (not c["alignSoft"] or len(set(w["soft_chills"]))==1) and
                w["predicts_diarrhea"] and w["vomit_only"] and not w["diarrhea"] and w["plus"] and
                w["predicts_stop"] and not w["stopped"] and w["blood"] and not w["throat"] and
                (not c["realize"] or w["diarrhea"] and w["stopped"] and w["full"]) and
                w["yellow"] and not (c["countHead"] and w["yellow"]) and
                w["powder"] and not w["caution"] and (not c["transfer"] or w["caution"]) and
                (not c["sameDose"] or not amounts["mismatch"]) and
                not w["liver_deficient"] and not w["exception"] and w["fortify"] and not w["flavors"] and
                not (c["far"] and w["fortify"]) and w["pulse"] and w["expected_full"] and
                not w["full"] and w["difficult"])
    compatible = 0
    for bits in product((False,True),repeat=len(by_switch)):
        for trial in trial_rows:
            ok = fits(dict(zip(by_switch,bits)),witness,trial)
            # joint_choices、old_choices 的反向蕴含排除见证外的替代模型。
            require(ok == (not any(bits)),bits)
            compatible += ok
    return dict(questions=by_switch,proofs=["MedicalHarness.Global.Books.SH.old_choices",LEAN+"joint_choices"],
                models=compatible,combinations=len(trial_rows)*2**len(by_switch),
                parameters=trial_rows,witness=witness,
                minimum=[[k] for k in by_switch],
                scope="仅限旧题固定例和上述开关。第334条复用预期兑现假设，未重复计作旧前提矛盾。")


def original_binding(loc,item):
    """只对照底本可见的字句。后世选择中其余候选并不自动成为本地原读。"""
    if not loc["readings"]:
        return {}
    n,k=loc["line"],item["id"]
    if k in ("JG01A.2@3","JG01A.2@4"):
        args=dict(math_binding(loc,item)["bind"])
        args.update(season_months=None,unresolved_slots=["season_months"])
        return dict(bind=args,basis="JGA.1502.1 原文称四季，未列月份。不能由未列推出全年。")
    if n==2935 and 9<=int(k.split("@")[1])<=13:
        observation=math_binding(loc,item)["conditions"]
        return dict(conditions=["下利数十日不止" if x=="下血数十日不止" else x for x in observation],
                    basis="JG.2935.reading 师答及方证均承问中症候，原读保留下利字。")
    if n==2891:
        return dict(subject="妇人乳中虚",bind={},basis="JG.2891.reading 底本乳中，采用读法另据蓐中。")
    if n==3179:
        return dict(object="致鞄",bind=dict(outcome="鞄",exposure="多集食上而食之"),
                    basis="JG.3120.reading 两处鞄同取校读，底本后处止于鞄。")
    if n==2265:
        return dict(conditions=["脐下有悸","吐涎沫","癫眩"],basis="JG12.2265.1 底本作癫眩，头眩义属于所取解释。")
    if k=="JG12B.64@7":
        return dict(object="日三",bind=dict(prescription=item["subject"],per_day=3,counted_action=None,
                                           unresolved_slots=["counted_action"]),
                    basis="JG12.2296.1 本地日三，按原数记每日三次，所计动作在心典补明。")
    if n==1898:
        return dict(conditions=["大逆上气","咽喉不利"],basis="JGA3.1898.1 原作大逆，采用火逆是注家释读。")
    if n==1562:
        return dict(conditions=["其证备","身体强","𠘧𠘧然","脉反沉迟"],basis="JGA.1562.1 暂保留原状词。")
    if n==2283 and item["time"]=="服小青龙汤后":
        return dict(time=dict(op="after",event="青龙汤下已",scope="course"),time_role="guard",
                    basis="JG12.2283.1 底本未写小字，所接病程不直接指为服小青龙汤。")
    if n==2484 and item["conditions"] and "部（" in item["conditions"][0]:
        return dict(conditions=[item["conditions"][0].split("（")[0]],
                    basis="JG.2484.reading 阴部阳部按底本原词，表里脏腑另属释义。")
    if n==1521:
        before="浮者在前" if k.endswith("@1") else "浮者在后"
        return dict(conditions=[before,*item["conditions"][1:]],basis="JGA.1521.1 关前关后是定位解释，底本只记前后。")
    if n==2618:
        if k.endswith("@1"):
            return dict(conditions=["病在膈上","后思水"],basis="JG.2618.reading 与水后不复呕是注家限定。")
        if k.endswith("@3"):
            return dict(conditions=[],bind={"prescription":"猪苓散"},time=None,
                        basis="JG.2618.reading 末句只说思水者，不把仍呕及有饮写成经文明文。")
    if k in ("JG22.36@2","JG22.36@5"):
        return dict({"object":"脏坚癖不止","bind":dict(premise="脏坚癖不止",component="脏坚癖不止",polarity=True)} if k.endswith("@2") else
                    {"conditions":["经闭不利","脏坚癖不止","中有干血","下白物"]},
                    basis="JG.2959.reading 不据注家将脏先指为子脏。")
    differences={
        "JG01B.3@15":("JGA.1509.2","便难"),"JG01B.13@13":("JGA.1529.2","咽"),
        "JG01B.14@7":("JGA.1530.2","前"),"JG03.33@12":("JGA3.1671.1","声喝"),
        "JG05.9@3":("JGA3.1741.1","瘫痫"),"JG05.26@11":("JGA3.1764.1","四属断绝"),
        "JG05.47@7":("JGA3.1787.1","厉风气"),"JG10.49@1":("JGA3.2081.1","抵当乌头桂枝汤"),
        "JG11.2@3":("JGA3.2117.1","身运而重"),"JG11.8@1":("JGA3.2129.1","常欲蹈其胸上"),
        "JG11.17@4":("JGA3.2144.1","皮目瞤瞤"),"JG12B.44@3":("JG12.2268.1","白饮送服"),
        "JG12B.53@1":("JG12.2283.1","青龙汤下已"),"JG13.2@6":("JG.2312.reading","不肯止"),
        "JG13.4@5":("JG.2315.reading","大坚"),"JG14B.5@33":("JG.2404.reading","先治新病，病当在后"),
        "JG17B.46@2":("JG.2741.reading","气利"),"JG20.2@12":("JG.2818.reading","绝之"),
        "JG22.18@2":("JG.2935.reading","下利数十日不止"),"JG22.23@1":("JG.2941.reading","阴靏肿"),
        "JG22.48@7":("JG.2975.reading","胞系了戾"),"JG22.56@4":("JG.2985.reading","绵缠筋如茧"),
        "JG22.57@1":("JG.2987.reading","阴吹而正暄"),"JG24.75@1":("JG.3120.reading","发鞄疮"),
        "JG24.78@5":("JG.3123.reading","利下肉方"),"JG24.107@3":("JG.3152.reading","麦中"),
        "JG25.64@1":("JG.3245.reading","食躁式躁"),"JG25.94@1":("JG.3275.reading","犀角嶐搅后沫出"),
        "JG25.106@2":("JG.3287.reading","水银则吐"),
    }
    if k in differences:
        case,word=differences[k]
        require(case in loc["readings"],k)
        out=dict(object=word,bind={},basis=f"{case} 保留底本字面，局部校字或释义只用于采用分支。")
        if k=="JG01B.13@13":
            out.update(predicate="member",bind=dict(collection="阴病所列九候",position=5,
                member="咽",sense=None,unresolved_slots=["sense"]))
        if k=="JG17B.46@2":
            out.update(predicate="textual_reading",bind=dict(expression="气利",gloss=None,
                attested_prescription="诃黎勒散",unresolved_slots=["gloss"]))
        if k=="JG20.2@12":
            out.update(predicate="textual_reading",bind=dict(action="绝",pronoun="之",target=None,
                antecedents=["医治逆","加吐下"],unresolved_slots=["target"]))
        if k=="JG24.78@5":
            out.update(predicate="textual_reading",bind=dict(fragment="利下肉方",preceding_recipe="犬肉不消方",
                final_graph="方",segment_role=None,unresolved_slots=["segment_role"]))
        if k=="JG01B.14@7":
            out.update(bind=dict(agent="风",position_word="前",dimension=None,unresolved_slots=["dimension"]))
        if k=="JG12B.53@1":
            out.update(bind=dict(expression="青龙汤下已",prescription="青龙汤",event_sense=None,
                                 unresolved_slots=["event_sense"]))
        if k=="JG14B.5@33":
            out.update(bind=dict(ordered_targets=["新病","病"],referents=None,unresolved_slots=["referents"]))
        if k=="JG22.56@4":
            out.update(bind=dict(material="绵",support="筋",shape="如茧"))
        if k=="JG24.75@1":
            out.update(bind=dict(exposure="食狗鼠余",outcome="鞄疮"))
        if k=="JG25.94@1":
            out.update(bind=dict(tool="犀角嶐",action="搅饮食",sign="沫出"))
        if k=="JG25.106@2":
            out.update(bind=dict(subject="水银",action="吐",sense=None,unresolved_slots=["sense"]))
        if k=="JG22.18@2":
            out.update(bind={"subject_variable":"patient","age_approx_years":50},time=dict(op="persists",event="下利",duration="数十日",scope="course"),time_role="history")
        if k=="JG24.107@3":
            out["bind"]={"foods":["青鱼鲊","麦中"]}
        if k=="JG25.64@1":
            out.update(subject="食躁式躁方",predicate="prescription_heading",
                       bind=dict(caption="食躁式躁方",title_only=True,indication=None,unresolved_slots=["indication"]))
        return out
    changes={
        "JG01B.14@5":("JGA.1530.1",dict(subject="䅽饪之邪")),
        "JG03.33@14":("JGA3.1671.1",dict(conditions=["蚀于上部","声喝"])),
        "JG05.22@1":("JGA3.1759.1",dict(conditions=["身体魁羸" if t=="身体尪羸" else t for t in item["conditions"]])),
        "JG07.49@1":("JGA3.1924.1",dict(conditions=["涎唾多","心中温温液液"])),
        "JG09.26@1":("JGA3.1994.1",dict(conditions=["缓急"])),
        "JG10.56@1":("JGA3.2089.1",dict(conditions=["数而紧"])),
        "JG10.73@1":("JGA3.2113.1",dict(conditions=["脉紧","头痛风寒"])),
        "JG11.18@1":("JGA3.2146.1",dict(conditions=["浮取大坚","按之如覆杯洁洁","状如摇"])),
        "JG15.13@1":("JG.2480.reading",dict(conditions=["舌痿黄","燥不得睡"])),
        "JG25.5@3":("JG.3186.reading",dict(subject="今人",conditions=[],predicate="textual_reading")),
        "JG25.22@1":("JG.3203.reading",dict(subject="食枫柱菌者",conditions=["哭不止"])),
        "JG25.47@1":("JG.3228.reading",dict(conditions=["后食生葱蒜"])),
        "JG25.51@1":("JG.3232.reading",dict(conditions=["多病"],predicate="textual_reading")),
        "JG25.81@1":("JG.3262.reading",dict(subject="荍麦面")),
        "JG25.105@1":("JG.3286.reading",dict(conditions=["傅头疮","药成入脑"])),
        "JG25.107@1":("JG.3288.reading",dict(subject="苦练")),
    }
    if k in changes:
        case,delta=changes[k]
        require(case in loc["readings"],k)
        if k=="JG25.5@3":
            delta["bind"]=dict(subject="今人",condition="淋沥寒热病",linked_to_previous=None,
                               unresolved_slots=["linked_to_previous"])
        elif k=="JG25.51@1":
            delta.update(conditions=[],bind=dict(material="莼",phrase="多病",outcome="动痔疾",
                         grammatical_role=None,unresolved_slots=["grammatical_role"]))
        elif k=="JG01B.14@5":
            delta["bind"]=dict(agent="䅽饪之邪",route="从口入",name="宿食")
        elif k=="JG25.22@1":
            delta["bind"]=dict(exposure="食枫柱菌",manifestation="哭不止",reference="前方")
        elif k=="JG25.81@1":
            delta["bind"]=dict(food="荍麦面",quantity="多食",outcome="发落")
        elif k=="JG25.107@1":
            delta["bind"]=dict(material="苦练",restriction="无子",outcome="杀人")
        return dict(delta,basis=f"{case} 限此条原文字词及所涉前件，未按注家替换。")
    return {}


def candidate_tests(research,rows):
    """用已有书证逐层检验三案候选，候选共性不跨入缺方。"""
    cases={x["id"]:x for x in research["readings"]}
    def anchor(n,phrase):
        record=cases[f"JG.{n}.reading"]
        idx=[j for j,x in enumerate(record["sources"]) if phrase in x["quote"]]
        require(record["decision"]=="未决" and idx,(n,phrase))
        return idx
    source=next(x for x in research["locations"] if x["key"].startswith("SH") and x["line"]==371)
    def main(loc):
        return [x["object"] for x in loc["items"] if x["relation"] in ("组成","列药") and x["mode"]=="陈述"]
    witnesses=[main(source),["麻黄","甘草","杏仁"],main(rows[1596])]
    common=set.intersection(*map(set,witnesses))
    require(common==set(witnesses[1]) and [len(x) for x in witnesses]==[4,3,4] and
            ["石膏" in x for x in witnesses]==[True,False,False],"杏子汤三种对照")
    require("膠艾湯主之" in rows[2827]["text"] and
            "膠薑湯主之" in rows[2947]["text"] and "杏子湯方：（未見" in rows[2428]["text"],"两处缺方")
    require(not any(i["relation"]=="组成" and i["mode"]=="陈述"
                    and i["subject"] in ("杏子汤","胶姜汤","胶艾汤")
                    for loc in rows.values() for i in loc["items"]),"未见三方主列")
    return {
        "JG.2428.reading":dict(proof=LEAN+"candidate_intersection",
            evidence=[anchor(2428,x) for x in ["麻黃杏仁甘草石膏湯","麻黃甘草杏仁三味","麻杏甘薏湯"]],
            parallel_lists=[source["key"],None,rows[1596]["key"]],proposals=witnesses,
            common=sorted(common),attested=None),
        "JG.2947.reading":dict(proof=LEAN+"ginger_variants",
            evidence=[anchor(2947,x) for x in ["即芎歸膠艾湯","加乾薑一兩","乾薑、阿膠","生薑、阿膠"]],
            base=rows[2827]["key"],base_list=None,delta=dict(material="干姜",unit="两",amount=1),
            paired=[["干姜","阿胶"],["生姜","阿胶"]],paired_common=["阿胶"],attested=None),
        "JG.3247.reading":dict(main=rows[3247]["items"][0]["id"],note=rows[3247]["items"][-1]["id"],
            leaf_only=[anchor(3247,"葉與芥相似"),anchor(3247,"又一種葉似黃精")],
            not_leaf_limited=[anchor(3247,"鉤吻、茱萸、食芹相似"),anchor(3247,"鉤吻與食芹相似")],
            unresolved="黄字所系。叶部的比较不能用来确认整物相同。"),
    }


def sequences(rows,studies):
    """同一事件表内重算正反次序。不把转引或释读中的附加情形塞入原句。"""
    ordered = []
    for n,phrase,name,rx in ((2569,"先便後血","远血","黄土汤"),(2574,"先血後便","近血","赤小豆当归散")):
        line=rows[n]
        a,b=line["items"][:2]
        require(phrase in line["text"] and [a["object"],b["object"]]==[name,rx],n)
        details=[math_binding(line,i) for i in (a,b)]
        require(details[0]["time"]==details[1]["time"] and
                all(x["conditions"]==[phrase[1],phrase[3]] and x["time_role"]=="guard" for x in details),n)
        require(any(r["line"]==n and r["required"]==["下血",phrase.replace("後","后")]
                    for r in studies["JG16.branches"]["data"]["branches"]),n)
        ordered.append(dict(source=[a["id"],b["id"]],order=details[0]["time"]))
    line=rows[2618]
    item=line["items"][2]
    adopted=math_binding(line,item)
    original=original_binding(line,item)
    require(item["subject"]=="思水者" and "思水者，猪苓散主之" in line["text"]
            and adopted["conditions"]==["与水后仍呕","有水饮"] and not original["conditions"],item["id"])
    want=[]
    for desire,vomit,retained in product((False,True),repeat=3):
        evidence={t for t,ok in zip(["思水","与水后仍呕","有水饮"],(desire,vomit,retained)) if ok}
        result=["思水" in evidence and set(x["conditions"])<=evidence for x in (original,adopted)]
        require(result==[desire,desire and vomit and retained],item["id"])
        want.append(dict(evidence=sorted(evidence),original=result[0],adopted=result[1]))
    orange=rows[2663]["items"][0]
    guard=math_binding(rows[2663],orange)["conditions"]
    require(guard==["干呕","哕","手足厥"] and "乾嘔、噦，若手足厥者" in orange["quote"],orange["id"])
    return dict(orders=ordered,desire=want,citrus=orange["id"],
                studies=["JG16.branches","JG17A.branches"], cases=["JG.2569.reading","JG.2618.reading","JG.2663.reading"],
                proofs=[LEAN+"blood_order",LEAN+"water_readings"])


def specific_args(loc,item,out,bind):
    """从各项原句分别定位次序、目的、量词和限定；保留复用的医义参数。"""
    key,r,s,v=(item[t] for t in ("id","relation","subject","object"))
    if r=="发现":
        bind.update(finder=s,work=v,setting="馆阁")
    elif r=="断言" and key=="JG00.3@45":
        bind.update(speaker=s,attribute="活人",claimed_author="仲景",direction="attribute_to_author")
    elif r=="校定":
        order=[x for x in loc["items"] if x["relation"]=="校定"]
        bind.update(editor=s,work=v,ordinal=order.index(item)+1,sequence=[x["object"] for x in order])
        out.update(joint=[x["id"] for x in order],role="step")
    elif r=="医治":
        bind.update(patient_class=s,entry="经络",prior_to="流传脏腑")
    elif r=="应色":
        bind.update(condition=s,expected_colour=v)
    elif r=="应为":
        bind.update(bearer=s,expected_state=v)
    elif r=="急救":
        bind.update(target=v,urgency="urgent")
    elif r=="治" and s in ("痼疾加卒病","妇人吐涎沫"):
        order=[x for x in loc["items"] if x["relation"]=="治" and x["subject"]==s]
        require(len(order)==2,key)
        bind.update(target=v,priority=order.index(item)+1,ordered_targets=[x["object"] for x in order])
        out.update(joint=[x["id"] for x in order],role="first" if order[0]==item else "second")
    elif r=="治":
        bind.update(disease=s,treatability="possible")
    elif r in ("趋势","常规预期","原述预期"):
        bind.update(bearer=s,projected=v,actual=None)
        if key=="JG23.42@20":
            out.update(conditions=["前述施法","两人以管吹其两耳"],strength="expected",
                basis="无不活承接若向令两人以管吹其两耳，只据原述预期，不作实际疗效。")
            bind.update(scope="described_case",quantified_result="all")
    elif r=="助汗":
        bind.update(prescription=s,action=v,goal="助汗")
    elif r=="设例":
        bind.update(reporter=s,hypothesis=v)
    elif r=="救治":
        bind.update(disease=s,stage=item["time"],salvageable=True)
        out.update(strength="possible",basis="始萌可救仅指可救性。")
    elif r=="前置服方":
        bind.update(before=s,previous_prescription="小青龙汤",prior_amount=1,unit="剂")
    elif r=="必有":
        bind.update(bearer=s,necessary_feature=v)
        out["strength"]="necessary"
    elif r=="给药":
        bind.update(prescription=v,action="给药")
    elif r=="转移":
        bind.update(bearer=s,site=v,motion="relocation")
    elif r=="治法归属":
        bind.update(condition=s,treatment_class=v)
    elif r=="治疗目的":
        bind.update(means=s,intended=v,realized=None)
    elif r=="再施":
        bind.update(actor=s,prior="大下",subsequent=v)
    elif r=="变候":
        bind.update(patient=s,change=v,after_months=1)
    elif r=="失于":
        bind.update(subject=s,required="养",actual=False,gestational_month=7)
    elif r=="例外":
        bind.update(base_window="暮至旦",duration_contrast="夜短于昼",exceptional_result=v)
    elif r=="文中另列":
        bind.update(source=s,listed=v,role="reported_material")
    elif r=="戒语":
        bind.update(material=s,action=v,months=[3,4,5])
    elif r=="所涉":
        bind.update(context="食鱼后",event="中毒")
    elif r=="食用":
        bind.update(food=s,required_stage="按时令释熟")
    elif r=="扩及":
        bind.update(material=s,domains=["饮食","药中"])
    elif r=="所述方":
        bind.update(context=s,prescription=v,ingredients=["甘草","荠苨"])
    if key=="JG01B.13@13":
        bind.update(collection="阴病所列九候",position=5,member=v)
    elif key=="JG17B.46@2":
        out.update(object="气与便俱失",basis="JG.2741.reading 据心典与辑义，俱指两者同失。")
        bind.update(expression="气利",joint_loss=["气","便"])
    elif key=="JG24.78@5":
        out.update(object="利下肉片",basis="JG.3123.reading 方校作片，不另起方名。")
        bind.update(expected_discharge="肉片")
    elif key=="JG25.64@1":
        bind.update(caption="食躁或躁方",title_only=True,indication=None)
        out.update(predicate="prescription_heading",basis="JG.3245.reading 限方题的式字校作或，未据字面分成两种病。")
