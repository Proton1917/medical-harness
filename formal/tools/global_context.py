"""省略成分与共用实例。只在原文或既有专门表可核实时补足。"""
from collections import Counter,defaultdict
from global_ledger import require
from global_modal import modal_scope
from global_pulse_terms import annotate
from global_books import jg_reports,sw_food,jg_anaphora,wb_anaphora,ls_context,sw_anaphora,wb_named
from global_books import sh_named,ls_binding

# 原文的“病者”不指所有病人。所列症状共同绑定为示例的输入参数，并在同病程检验后续。
SCENES = {
    "SH02.6":(["发热烦极"], [1]),
    "JG03.45":(["脉数","无热","微烦","默默但欲卧","汗出"],[1,2,3,4,5]),
    "JG12A.23":(["脉伏","欲自利"],[1,2]),
    "JG16.11":(["胸满","唇痿舌青","口燥只欲漱水不欲咽","无寒热","脉微大来迟","腹不满","自言满"],[10]),
    "JG16.12":(["似热而渴","如热状","烦满","口干燥渴","脉反无热"],[1,2,3,4]),
}
# 不定量也可以在原单位和原参照物内表达，不补入现代换算。
SIZES = {
  "如鸡子大":dict(comparison="same_size_as",reference="鸡子"),
  "如鸡子大三枚":dict(comparison="same_size_as",reference="鸡子",count=3,unit="枚"),
  "少许":dict(comparison="qualitative",level="little"),
  "如手大":dict(comparison="same_size_as",reference="手"),
  "如中指节":dict(comparison="same_size_as",reference="中指节"),
  "二七个":dict(op="product",factors=[2,7],unit="个"),
  "二、三升":dict(op="one_of",values=[2,3],unit="升",dimension="capacity"),
}


def bind_context(loc,it,b):
    k,seq=it["id"].split("@")
    pos=int(seq)
    out=dict(b)
    args=dict(out.get("bind",{}))
    if k in SCENES:
        features,indices=SCENES[k]
        if pos in indices:
            out.update(quantifier="instance",role="observation",
                joint=[k+"@"+str(j) for j in indices],
                basis="病者所举观察共用一次病程的实参，不泛化到所有病者。")
            args.update(observations=features)
        if k=="JG03.45" and pos in (6,7,9,10):
            days=["三四日目赤如鸠眼","七八日目四眦黑"]
            out.update(conditions=features if pos in (6,7) else features+days+["能食"]+
                    (["脓已成"] if pos==10 else []),basis="依第3.13条前述脉症和两段目候，先后共用病程。")
            if pos in (6,7):
                out.update(time={"op":"day_in","days":[3,4] if pos==6 else [7,8],"scope":"course"})
            args.update(trajectory=[dict(days=[3,4],sign="目赤如鸠眼"),dict(days=[7,8],sign="目四眦黑")])
        elif k=="JG16.12" and pos in (5,6,7):
            out.update(conditions=features[1:]+(["阴伏","瘀血"] if pos==7 else []),
                       basis="以第16.11条如热状、烦满、口干燥而渴、脉反无热为同一组，原诊为阴伏、瘀血。")
    if k=="LS04.23" and pos in (49,50):
        out.update(conditions=["寒痹所刺处药熨后"],basis="承本篇刺寒痹内热、药熨及拭身段，末句起步内中、无见风。")
    if k=="JG05.18" and pos==10:
        out.update(conditions=["汗出入水中","水伤心","历节痛","黄汗出"],basis="历节命名限第5.4条所述前情。")
    if k=="SH06C.30" and pos==12:
        signs=[x["object"] for x in loc["items"]]
        require(signs[4:11]==["胸中烦而不呕","渴","腹痛","胁下痞硬","心下悸且小便不利","不渴而身微热","咳"],k)
        out.update(guard=["and",*signs[:3],["or",signs[3],["and","胸中烦","不呕"],*signs[5:8],
                ["and","心下悸","小便不利"],["and","不渴","身微热"],signs[10]]],
            basis="SH.481.1 分伤寒五六日与中风。依原分项前四组和 SH.497.1 展开或支，保留每支内部合取。")
        args.update(contexts=["伤寒五六日","中风"],alternative_group=True)
        out.pop("gap",None)
    if k=="JG25.106" and pos==1:
        out.update(guard=["or","入人耳","入六畜耳"],basis="及六畜等暂按承前耳字，另存六畜受事部位未说的读法。")
        args.update(route_readings=[["入人耳","入六畜耳"],["入人耳","入六畜未指部位"]],quantified_scope="enumerated")
        out.pop("gap",None)
    if out.get("gap","").startswith("并列后项"):
        args.update(scope_options=["necessary","separate"],scope_bearer="coordinated_clause")
        out["basis"]=out.pop("gap")
    if out.get("gap","").startswith("原量使用") and it["object"] in SIZES:
        args["quantity"]=SIZES[it["object"]]
        out["basis"]=out.pop("gap")
    if it["id"]=="WB04A.3@22":
        args["prior_conditions"]=["阴精有余","阳气不足","寒邪相搏","汗不能自出"]
        out.update(conditions=args["prior_conditions"],
                   basis="《汗论》末称大较，‘此’承上文不能自出者。卷一总说与本项并存。")
    if it["id"] in ("SH06A.43@1","SH06A.44@1","SH06A.44@2"):
        out.update(subject="本条病者",quantifier="forall")
    if it["id"]=="WB01D.12@3":
        out.update(strength="necessary")
    if args:out["bind"]=args
    return out


def recipes(research):
    """方文实例按药列、量及后法绑定。共享名与药列不强制方后同一。"""
    forms, templates, scope = [],{}, {}
    # 只归到本处制本。校语不计为方文，是否采纳补数仍由各配置判定。
    additions={"WB02K.32@14":"白蔻仁","WB02L.5@8":"生甘草","WB02L.10@2":"牛乳"}
    lines={(p["batch"][:2],p["line"]):p for p in research["locations"]}
    for batch in research["studies"]:
        code=batch["batch"][:2]
        if code not in ("JG","WB","SH"):continue
        for q in batch["findings"]:
            end={"JG":".formulae","WB":".recipes","SH":".formulas"}[code]
            if not q["id"].endswith(end):continue
            data=q["data"]
            for f in data["forms"] if isinstance(data,dict) else data:
                head=f.get("heading_line", f.get("line"))
                herbs=f[{"SH":"ingredients","JG":"items","WB":"entries"}[code]]
                members=[e["wording"] for e in herbs]
                refs={head}
                refs.update(e.get("line",f.get("listLine",head+1)) for e in herbs)
                if code=="JG" and f.get("postLine"):refs.add(f["postLine"])
                if code=="WB":refs.update(x["line"] for x in f["directions"])
                if code=="SH" and f["directions"]:
                    require(lines[(code,head+2)]["text"]==f["directions"],(code,head))
                    refs.add(head+2)
                locs=[lines[code,n] for n in sorted(refs)]
                # 表内各位置共用一组实参。重复文字不另设医学对象。
                recipe_name=f["display"].removesuffix("方")
                instructions=[(x["relation"],x["object"],tuple(x["conditions"]),tuple(x["exceptions"]),x["mode"],x["time"])
                       for p in locs for x in p["items"] if x["layer"]=="方文" and
                       x["relation"] not in ("方名","方题","题名","入方","组成","列药","原量","用量","处理","制法","炮制")]
                identity=(recipe_name,tuple(members),tuple(instructions))
                if identity not in templates:
                    templates[identity]=len(forms)
                    forms.append(dict(name=recipe_name,members=members,clauses=[],occurrences=[]))
                index=templates[identity]
                info=forms[index]
                info["occurrences"].append(dict(finding=q["id"],locations=[p["key"] for p in locs]))
                for p in locs:
                    for x in p["items"]:
                        if x["layer"]=="方文" or x["id"] in additions:
                            if x["id"] in additions:
                                require(x["layer"]=="校语" and x["mode"]=="异文" and
                                    x["subject"]==recipe_name+"中"+additions[x["id"]],x["id"])
                            require(scope.setdefault(x["id"],index)==index,x["id"])
                            info["clauses"].append(x["id"])
    require(sum(len(g["occurrences"]) for g in forms)==524,"方剂实例")
    require(additions.keys()<=scope.keys(),"方中校补数量未绑定制本")
    return forms,scope

# 论述方向须以原句“故令、此为、主之”分别核实；不得把“某病的原因”
# 当作“有此病就一定有此因”。转引保留自身的前件。
POSTPARTUM = {
    "JG21.2@5":("痉",["新产血虚","多汗出","喜中风"]),
    "JG21.2@6":("郁冒",["亡血复汗","寒多"]),
    "JG21.2@7":("大便难",["亡津液","胃燥"]),
    "WB05A.7@7":("痉",["新产血虚","多汗出","喜中风"]),
    "WB05A.7@8":("郁冒",["亡血复汗"]),
    "WB05A.7@9":("大便难",["亡津液","胃燥"]),
}
DISJUNCTIONS={
    "SH01.20@2":["曾发汗","曾吐","曾下","曾亡血"],
    "JG24.52@1":["楮木蒸炙","桑木蒸炙"],"JG24.24@1":["食郁肉中毒","食漏脯中毒"],
    "LS04.28@3":["以手直心痛所","以手直背痛所"],
    "NJ53.16@5":["贲豚上行","贲豚下行"],
    "WB01C.16@36":["十二枚","十四枚","十五枚"],
    "WB02A.30@3":["脉实","脉滑疾","脉不实"],
    "WB02F.2@4":["脾阳","脾阴","胃阳","胃阴","脾胃两伤"],
    "WB01E.6@2":["头晕片刻","头晕半日"],
    "WB04A.3@16":["汗自出","汗不出"],
}
NOT_ALTERNATIVES=set(("WB01B.27@5","WB01C.36@4","WB01H.25@6","WB02G.19@10","WB03F.3@55","WB03H.46@1","WB03H.46@8","WB06B.25@6","SW72.11@3","JG25.64@1"))
POSSIBLE=set("功能 寿命 结果 推至 作用 预后 预期 推知 关系 功效 取效方式 识别 表现 传 后果 避免 生于 后行 推数 数至 转变 使 知 所述效果 可能 趋向 兼症 可知 先见 功用 能令 察知 测 推测 见于 出现 能力 能 判断 原因 归属 预测 辨 察 价值 影响 伤及".split())


def qualify(loc,it,b):
    key=it["id"]
    if key.startswith("LS"):b=ls_context.bind(loc,it,b)
    s=it["subject"]
    r=it["relation"]
    v=it["object"]
    out=bind_context(loc,it,b)
    args=out.setdefault("bind",{})
    if key=="JG01B.8@5":
        require(v=="冬至后甲子夜半",key)
        args["parameters"]=dict(type="calendar_start",bearer="少阳",after="冬至",
                                day_of_cycle="甲子",phase="夜半")
    if key=="WB04A.9@62":
        require("四時皆有早暮之變" in it["quote"],key)
        out.update(quantifier="forall",basis="四时皆有，分配到四季。所论为风的早暮变化，不扩为每天必变。")
        args.update(domain="season",members=["春","夏","秋","冬"],distribution="each",
                    phenomenon="风",change=["早","暮"],period="season",daily=False)
    if key=="WB04A.9@63":
        require("不若夏日之數而易見" in it["quote"],key)
        args.update(order="greater",focus="夏",compared_to=["春","秋","冬"],phenomenon="风",
                    attributes=["变化频度","易见程度"],metric="ordinal",numeric_gap=None)
        out.update(basis="承四时早暮之变，夏日变动较频而易察。只作次序比较，未给倍数。")
    if key=="SH15.21@6":
        require("夫病脈浮大" in loc["text"] and "言但便鞕爾" in loc["text"] and "何以故" in loc["text"],key)
        out.update(conditions=["浮大","但便硬"],quantifier="instance",
                   basis="可发汗篇‘何以故’答本例。按原文另有脉浮大及病者自述但便硬，本项不扩成所有受诊者的治法。")
        args.update(pulse_label="脉浮",reported_sign="但便硬",case_pulse="浮大",
                    answer_to="汗出而解",evidence_mode="patient_report")
    if key=="JG12A.23@3":
        out.update(predicate="observed_sign")
        out["basis"]=out.get("basis","")+"本例‘利反快’是病者自利时的感受，不能由快反推下利之因。"
    if key in ("SH07B.6@12","JG12B.5@13"):
        args.update(response_to="十枣汤",same_dose_event=True)
    if key in ("WB01D.42@10","WB01D.42@13"):
        # 注文的“故曰”复述本条的“舌白滑者，不可与也”。
        require(s=="舌白滑" and "若舌白滑" in loc["text"],key)
        out.update(subject="手厥阴暑温",conditions=[s],quantifier="forall",
                   basis="上焦第三十条与本条注文同判。舌白滑是所见，沿用所释手厥阴暑温的范围。")
        args.update(patient_class="手厥阴暑温",observation=s)
    if key in ("LS19.5@3","LS74.21@56","LS60.3@5"):
        bearer,sites,duration={
            "LS19.5@3":("针",["三阴之上","阴陵泉"],"久"),
            "LS74.21@56":("针",["项太阳"],"久"),
            "LS60.3@5":("邪",[],None)}[key]
        args.update(retained=bearer,sites=sites,duration_term=duration)
        if key=="LS19.5@3":args["until"]="热行"
        out.update(basis="‘留’须有受事。取穴后久留指针，‘邪不可留’指邪，并未规定时长。")
    if key in ("JG03.45@9","JG03.45@10") or key.startswith("JG18.8@") and int(key.split("@")[1])>=7:
        args.update(lesion="目候所诊病灶" if key.startswith("JG03") else "肠痈",same_focus=True)
    if key=="JG03.45@5":
        args["observation_window"]="illness"
    if key in ("SH06A.39@1","JG14A.5@6"):
        args["outcome_after"]="复下" if key.startswith("SH") else "汗出"
    if key in POSTPARTUM:
        target,need=POSTPARTUM[key]
        out.update(predicate="result",subject="新产妇人",conditions=need,object=target,
                   quantifier="forall",basis="X14 按故令人病的方向解释。只在原答郁冒支加寒多。")
        args.update(causes=need,consequence=target,direction="causes_to_result")
    if key in ("SH11B.29@1","SH11B.29@2","WB03C.32@2","WB03C.32@3"):
        second=it["object"]=="桔梗汤"
        args.update(first_prescription="甘草汤",second_prescription="桔梗汤",
                    first_days=[2,3] if key.startswith("SH") else None,
                    requires_non_recovery=second)
        if second:
            out.update(time=dict(op="after",event="服甘草汤",scope="course"),
                basis="X13 第311条二三日限制甘草汤首项。桔梗汤另须已与初方而不差，未另限复诊日。")
    if key in ("SH08C.1@1","SH08C.1@2","SH08C.1@3","SH08C.1@4"):
        out.update(guard=["and","脉迟","汗出","不恶寒"],basis="第208条汗出与不恶寒并需，是否为必然后果另按本项范围。")
    if key=="WB06A.15@7":
        out.update(strength="necessary",predicate="necessary_condition",subject="痉",
                   conditions=["初起","湿因"],quantifier="forall",basis="X06 限吴氏初起湿痉，兼风只作必要条件。")
        args.update(required_cause="风",direction="only_if")
    if key in ("SH08A.3@3","SH08A.4@1"):
        args.update(definiens="胃家实",definiendum=s,directions=["forward","reverse","both"])
        out.update(predicate="definition",quantifier="definition")
    if key=="WB02B.24@1":
        out.update(conditions=["下后","无汗","脉不浮","脉数"],time={"op":"after","event":"下","scope":"course"},
                   basis="第十四条下后无汗是同句先行条件，脉不浮而数作合取。")
    if key in ("SH06D.42@4","SH06D.42@5"):
        args.update(inferred_history="先极吐下",same_history=True)
    if key in ("JG17A.3@1","JG17A.3@2","JG17A.3@3"):
        out["subject"]="病者"
    if key=="SW63.22@22":
        require(it["conditions"]==["不能饮"] and "不已，以竹管吹其兩耳" in loc["text"],key)
        out.update(conditions=["不已","不能饮"],basis="《缪刺论》承五络俱竭，前法不已方有后法。不能饮指本方。")
    if key in ("SW35.10@9","SW35.10@10"):
        day=25 if key.endswith("@9") else 26
        out.update(time=dict(op="day_number",value=day,anchor="出风府"),
                   basis="循膂日下一节，从出风府起数。不能用另一次病程的病日替代。")
    if key in ("WB02D.12@7","WB02D.12@8","WB02D.12@9","WB02D.12@10"):
        require("輕與者肺燥而咳，脾滑而泄，熱反不除，渴反甚也，百日死。" in loc["text"],key)
        out.update(time=dict(op="after",event="轻与承气",scope="course"),time_role="result",
                   basis="百日是句末死候的时点。前四项叙轻与承气的后果，未限定第百日才见。")
    if key=="WB02D.12@11":
        args.update(reference_readings=["发病","轻与承气"],reference_fixed=False)
    if key=="WB01D.2@1":
        require("形似伤寒" in it["conditions"],key)
        out.update(subject="病者",basis="上焦第二十二条形似伤寒是给定表现，不另要求先识得一种同名病证。")
    if key=="WB01B.49@3":
        require("今反不渴" in loc["text"] and it["conditions"]==["舌绛而干","两寸脉大"],key)
        out.update(subject="病者",guard=["and","不渴",*it["conditions"]],
                   basis="第十五条注反不渴仍是本次明确不渴。还须舌绛而干，两寸脉大。")
    if key in ("JG12B.73@3",):
        out["predicate"]="prescribed"
    if key.startswith("JG14A.5@") and key.endswith(("@1","@3","@4","@5")):
        out.update(quantifier="instance", role="observation",
                   basis="第14.4条脉浮而紧、反不痛、身重酸、不渴合为一例风水。")
        args.update(observations=["脉浮紧","骨节反不痛","身重酸","不渴"])
    if key=="JG14A.5@6":
        out.update(conditions=["脉浮紧","骨节反不痛","身重酸","不渴","汗出"],
             basis="第14.4条汗出即愈限所述风水症候。与第45条复下不愈不可先按同一事件合并。")
    if key=="WB02H.4@1":
        out.update(strength="necessary",time=dict(op="throughout",scope="course"))
    if key.startswith("WB03C.27@") and it["relation"]=="表现":
        out.update(quantifier="instance",role="observation",
                   basis="下利、咽痛、胸满、心烦是同例四项，不反推温病少阴必有四症。")
        args.update(observations=["下利","咽痛","胸满","心烦"])
    if key=="WB03C.32@1":
        args["observations"]=["咽痛"]
        out.update(quantifier="instance",role="observation",basis="第二十五条咽痛是甘草汤支观察条件。")
    if it["mode"]=="可" and r in POSSIBLE:
        out["strength"]="possible"
    if out.get("role")!="premise" and it["mode"] in ("陈述","否定","可","禁","宜") and "或" in v:
        choices=DISJUNCTIONS.get(key,[t for t in v.split("或") if t])
        if key not in NOT_ALTERNATIVES and len(choices)>=2:
            args.update(alternatives=choices,
                choice_op="forbid_each" if it["mode"]=="禁" else "not_any" if it["mode"]=="否定" else "any",
                exclusive=False)
        elif v.startswith(("或","亦或")) and it["mode"]=="陈述":
            out["strength"]="possible"
    if r in ("结果","预期","预见","所断预后","法当") and v.startswith("必"):
        args.update(embedded_strength="necessary")
    if "且" in v and len(v.split("且"))==2 and all(v.split("且")) and r in ("兼症","表现","症状","反见"):
        args["conjunction"]=v.split("且")
    modal_scope(it,out)
    annotate(loc,it,out)
    for module in (sw_food,jg_reports,jg_anaphora,wb_anaphora,sw_anaphora,wb_named,sh_named,ls_binding):
        out=module.bind(loc,it,out)
    return out
