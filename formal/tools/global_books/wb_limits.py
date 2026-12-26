"""《温病条辨》旧限定项与新增释义。只在本书指定分项内展开，不设全书通用替换。"""
from collections import Counter
from copy import deepcopy
from itertools import product
from pathlib import Path

def require(ok,where):
    if not ok:
        raise ValueError(f"温病条辨适用范围核对失败，{where}")


def _group(block):
    result={}
    for line in block.strip().splitlines():
        span,reason=line.split(maxsplit=1)
        loc,seq=span.split("@")
        for n in seq.split(","):
            key=f"WB{loc}@{n}"
            require(key not in result, key)
            result[key]=reason
    return result


# 复合条件逐项复核，分项号仅用于寻回原句。已在旧校读中分过的沿用旧树。
BRANCH = _group("""
00A.14@3,5 胃阳未复或苦寒伤胃只给少用刚的例外，不抹去兼湿与不兼湿之分。
00B.18@14,15 从七、八日脉候分别取不躁、虽躁而不散数。三日无汗是后一判断的附加条件。
00B.21@8,9 老人、婴儿是两类对象，均需热与腹满。
00B.21@15,16 咳与衄共同限定，汗不出与出不至足是两种情形。
01A.10@1 脉不缓不紧而动数或两寸独大，两支都承尺肤热以下所列证；或渴或不渴不强定。
01A.19@23,24 再不解与小便短任一可取，仍属银翘散加味段。
01A.20@22 限达原饮施于温疫，及字并举膏粱纨绔及不甚壮实人，非两者皆需。
01C.12@15,16 共同条件有善治和不得汗。两个日数组均说邪郁，亦可只作可能性。
01D.41@1 目常开不闭与喜闭不开分支，其前脉证共用。
01I.11@1 无汗限定甚弦及紧两种脉候。
01I.23@15 酒炒仍指大黄，重用枳朴与两支同需。
01I.44@1 金疮和棒疮分列，主治仍限有瘀滞者。
02A.3@5 甚则脉体反小而实为变支，保留中焦首条共同证群和明列例外。
02A.4@7 呼与吸都粗才合本条，来去只一粗或均不粗列为三种对照。
02A.22@1 沉伏或脉厥两支都承阳明温病六条其余证候。
02B.7@5,6 吴氏自述。体虚温病一支，前医误伤津液而不大便、半虚半实另一支。
02B.31@1,2 热不退或退不尽与舌苔干黑或金黄分别选取，脉沉有力及弱分方，皆下后数日。
02B.37@1,2 两支共享下后二三日与下证复现。沉而无力不可只取无力。
02B.43@4 腹响与转矢气皆为欲便的依据，不能直接当作已得便。
02C.14@5,6 不渴在主体，白滑、灰滑、淡黄滑皆为苔象。
02D.18@1 发黄及神昏谵语共限前列病类。另本发黄并列说见 WBC.yellow。
02F.18@1 甚则灰指舌，不能将甚单独作药方前件。
02F.31@1 舌白滑与甚灰分别取，腹痛甚则肢逆另列。
02G.19@10 病来迅速承两或，延医不及与医不识分列。相传治法不作作者亲验。
02H.51@1,2 渴不多饮与不渴各为一支，复热先后及内外湿合不省略。
02K.7@13 老年久衰时实大、小弱都难治，不向所有年龄推广。
02K.7@16 一二行及或有或无的说法按本段频度限定，无不脱离行次单独取义。
03C.1@7,8 两条欲作战汗的过程承久羁、甲错及正虚等。肌肉尚盛仍是复脉汤支的例外。
03C.16@3 里虚同时限定下利稀水和便脓血。
03D.39@12,13 兼症两支只承病后肌肤枯燥、小便溺管痛，未继承前方一月至一年。
03D.43@12 初病重为误表、误攻、误燥、误凉共同背景。
03D.43@38 阳气素虚与误伤凉药分列，为病后调理变法的限定。
03E.23@4,5 病种和寒热分支分别取。无寒与但潮热同需，咳否均可。
03F.49@7 舌候及痛处分列两组，渴否另按本项不渴处理。
03F.59@4 痛处与牵引各有分支。下引睾丸或掣胁、下掣腰，末句是否共承另试。
03G.13@20,21 大恐或房劳限引作对照的虚劳肛痛，不能移至本条浊湿肛痛。
03I.2@6,7,8 干咳或不咳均可，非只给咳就满足久燥伤阴。三方分别列主之。
04B.9@52 所引旧说的遇寒、怒动厥阴两支，非作者通则。
04C.6@25 采用 CM069 在等证后句断，重用之承酒客便溏频数。底本逗号另留取义变量。
04C.8@19 风温或温热共承阳复阴亏；暑温、湿温均另作例外。
05A.11@20 产后血虚液短且邪少虚多，微有外感或外感大半已去时可选，非七方合用。
05A.11@22 误用风药或误用辛温刚燥后须有津液受伤，限产后。
05B.2@7,8,9,10 张石顽引说。血下多且晕或神昏烦乱，三种加味同属芎归汤。吴氏随后提出异议。
05C.8@16 产后或劳伤两支同受下焦阴阳两伤限定。
06A.17@7 风寒致痉与风湿致痉共得寒证分类。
06A.17@8 风温、风热、风暑、燥火分别承致痉。
06C.4@30 止后数日或数月复发仍同需时作时止和不待治自止。
06D.10@1 旧说数十粒与百余粒各需根颗圆绽，不当作精确粒数。
06E.4@14 热病后、小儿痘后两支都需外感已尽等限定。
06E.4@16 正盛同时限定风寒和风温。别方中加桑皮或加地骨，均须有加用事件。
""")

# 承前指代的实指、回查位置及必要对照。与旧 resolve 相同的由原绑定继续给出条件。
REFS = {
    "01D.3@1":("暑温第二十二条","01D.2@1","01D.2@3"),
    "01D.6@22,25":("太阳中暍","01D.5@1","01D.5@12"),
    "01D.36@4":("两太阴暑温","01D.35@1"),
    "01D.37@1":("第二十九条两太阴暑温证","01D.35@1","01D.31@1"),
    "01D.47@3":("手厥阴暑温","01D.46@1","01D.46@2"),
    "01D.54@6":("小儿暑温","01D.53@1"),
    "01E.8@4":("冬月所见证","01E.7@1"),
    "01I.8@15":("杏苏散证","01I.7@1"),
    "02A.4@35":("舌苔边白但见中微黄即加大黄","02A.4@34"),
    "02B.25@3,11,12":("温病","02B.24@1"),
    "02B.40@13":("宣白承气汤法","02B.39@4"),
    "02C.36@3":("阳明温病","02C.35@1"),
    "02F.3@1":("中焦第四十三条","02F.2@1","02F.2@2"),
    "02H.12@5":("三香汤","02H.9@1"),
    "02H.36@3,4":("秽湿着里","02H.35@1"),
    "02I.12@4,5":("第六十七条风暑寒湿杂感","02I.11@1","02I.6@4"),
    "02I.24@1,2,3,4":("第七十条夏秋疸病","02I.23@1","02I.23@2","02I.23@3","02I.23@4"),
    "03C.28@1,5":("温病少阴猪肤汤证","03C.27@5"),
    "03D.16@3,4":("热病","03D.15@8","03D.15@9"),
    "03G.13@10":("久留浊湿","03G.12@6"),
    "03H.6@9":("老年久痢双补汤证","03H.5@5","03H.1@3"),
    "05B.2@15":("芎归汤加人参泽兰童便","05B.2@7","05B.2@10"),
}
ANAPHORA={}
for _span,(_topic,*_sources) in REFS.items():
    _key,_indices=_span.split("@")
    for _n in _indices.split(","):
        ANAPHORA["WB"+_key+"@"+_n]=(_topic,["WB"+x for x in _sources])

# 分配频度、引文分布与比喻。仅有“多”或“大半”时不反推精确数值。
RATES = {
    "WB01A.4@1":("text_distribution","九类病名","王叔和伤寒例"),
    "WB01I.6@13":("text_distribution","伏暑内发新凉外加","叶氏医案伏暑类"),
    "WB01I.6@14":("text_distribution","金匮相关证","腹痛疟疝门"),
    "WB01I.24@3":("observed_share","须发已白","车某须发"),
    "WB02F.2@6":("approximate_ratio","伤脾胃阴","中焦湿证"),
    "WB03E.24@3":("typical","胁痛","伏暑湿温积留支饮悬于胁下"),
    "WB03F.40@6":("stop_threshold","衰其大半","本次饮势"),
    "WB03F.50@5":("seasonal","秋月","寒湿疝"),
    "WB05C.6@5":("approximate_ratio","心气虚","产后"),
}
for _tag in ("00B.25@12","01D.3@22","04A.9@72","06A.15@34"):
    RATES["WB"+_tag]=("metaphor","思过半","领会所论")
UNMEASURED={"WB01B.37@1":"酌量","WB01C.43@6":"不拘多少","WB02G.38@1":"不拘分两","WB06C.9@35":"不拘多少"}

# 反问保留问题和受其限定的论元。不从反问词形自动取肯定或否定答案。
PREFACE = {
 "00A.3@2":("responsibility",["吴瑭","立德","立功","立言"],[1]),
 "00A.3@26":("justification",["著述","传信后世"],[25]),
 "00A.3@41":("possible_benefit",["汪瑟庵劝著书","民生"],[39,40]),
 "00A.7@1":("criticism",["吴瑭","晋唐以来名家"],[]),
 "00A.13@16":("effect_if",["甘草","不假以重权","能否为功"],[12,13,15]),
 "00A.13@18":("ability_if",["医者","不能用甘草","用他药"],[16]),
 "00A.13@19":("qualification_if",["医者","不能用甘草","言医"],[16]),
 "00A.13@23":("justified_if",["小儿痘证","大黄日加至十三四朝","咬牙寒战","灰白塌陷","仍下"],[20,21,22]),
 "05A.3@5":("cause",["母产子","气化","产难"],[3,4,6,7]),
 "06A.3@1":("cause",["儿难","天时","人事"],[2,3]),
 "06A.3@7":("cause",["难于天","五行之偏"],[8,9,11,12]),
 "06A.3@15":("partition",["人难","父母","庸陋之医"],[16,17]),
 "06A.3@19":("existence",["父母","不欲其儿生"],[18,21]),
 "06A.3@20":("cause",["难于父母","恐儿饥","恐儿寒"],[21,24,27,28,29]),
 "06A.3@42":("cause",["儿难","医者"],[37,38,39,40,41]),
 "06A.3@46":("counterfactual",["难于天与父母","怨"],[43,44]),
 "06A.3@48":("contrast",["难于医者","无怨"],[43,44,47]),
 "06A.3@49":("cause",["医愈多","儿难愈广"],[63,64,65,68]),
 "06A.3@85":("termination",["儿难","能否终止"],[86,89]),
 "06A.3@87":("authorship",["前代贤医","辨难","未成书"],[86,89]),
}
QUESTIONS={"WB"+k:v for k,v in PREFACE.items()}
# 设问的可检验目标。正文已经另给答案时只作题内关联。
QUESTIONS.update({
    "WB00B.8@22":("restriction",["藏精","温病","其他病患"],[21]),
    "WB01A.8@10":("organ_function",["肺","皮毛","主表"],[]),
    "WB01A.11@9":("differential",["太阴温病","太阳中风"],[8,10,11,12,13]),
    "WB01E.4@25":("existence",["中暑","动而得"],[26]),
    "WB01E.4@26":("existence",["中热","静而得"],[25]),
    "WB02C.34@11":("universal",["温热发黄","下法"],[]),
    "WB02H.50@1":("universal",["四时兼气","体质","藿香正气散"],[]),
    "WB03F.48@14":("contrast",["溢饮","寒治","热治"],[]),
    "WB03F.48@36":("contrast",["胸痹","通","补"],[]),
    "WB05C.12@5":("universal",["桑寄生汤","人人适用"],[3,4]),
    "WB06A.7@33":("identity",["小儿纯阳","盛阳"],[1,3,4,5,6]),
    "WB06A.15@1":("compatibility",["诸痉皆属湿","六淫致痉","湿痉"],[2,3,7]),
    "WB06C.6@19":("necessity",["寒病","发汗"],[1,20]),
    "WB06C.6@29":("necessity",["提阳","辛温"],[27]),
    "WB06D.8@84":("universal",["归宗汤","天下小儿"],[]),
    "WB06E.6@10":("universal",["一方","四时"],[]),
})
SCOPES={"WB01A.2":"上焦","WB02A.2":"中焦","WB03A.2":"下焦"}
LABELS=["风温","温热","温疫","温毒","冬温"]
CONTEXT={
 "WB00A.3@34":("comparison",["医术不精","死于医","不学医"],[35,36]),
 "WB02H.2@1":("appendix",["疟","痢","疸","痹"],[]),
 "WB02K.8@1":("scope",["滞下","易治","难治"],[]),
 "WB03B.30@1":("scope",["存阴退热","诸方之禁"],[2,3,4,5]),
}


def _context(loc,it,out,args):
    line,k=loc["key"],it["id"]
    if k in QUESTIONS or k in CONTEXT:
        op,values,linked=(QUESTIONS if k in QUESTIONS else CONTEXT)[k]
        out.update(predicate="inquiry" if k in QUESTIONS else "discourse_scope",
                   basis="据本段语义记录提问对象或编排所及，保留原语气，不由问句生成独立断语。")
        args.update(substantive_context=True,operator=op,terms=list(values),asserted=False)
        if linked:
            out["joint"]=[k,*[line+"@"+str(j) for j in linked]]
        if k=="WB00A.13@23":
            args.update(start_days=[1,2],end_days=[13,14],daily_additions=[[1,2],[3,5]],unit="钱")
        if k=="WB02K.8@1":
            out["joint"]=[k,*["WB02K.7@"+str(j) for j in range(8,33)]]
        if k=="WB03B.30@1":
            out["joint"]+=["WB03B.29@"+str(j) for j in range(1,5)]
    if line in SCOPES:
        out.update(predicate="chapter_membership",role="member",
                   joint=[x["id"] for x in loc["items"]],basis="按三焦各篇题下列名记录本节范围。列名不保证已有病例，也不是每条方证的共同前件。")
        members=it["object"].split("、")
        require(all(x in LABELS for x in members),k)
        args.update(substantive_context=True,region=SCOPES[line],members=members,
                    count=len(LABELS),disjointness="unspecified",asserted=False)
    if k in ("WB02K.8@1","WB03B.30@1"):
        out["role"]="scope"


def _frequency(k,out,args):
    if k in RATES:
        op,feature,base=RATES[k]
        value=dict(operator=op,feature=feature,domain=base,exact=False)
        if op=="approximate_ratio":
            value.update(scale=10,spoken_numerators=[9] if k=="WB05C.6@5" else [1,2],
                         observed_population=None)
        if op=="metaphor":
            value.update(numerical_interpretation=False)
        if op in ("seasonal","typical","text_distribution","approximate_ratio"):
            out["strength"]="typical"
        args.update(quantification=value)
    if k in UNMEASURED:
        args.update(quantity=dict(op="unspecified",expression=UNMEASURED[k]))

QIN="WB04C.6@25"
SANG="WB06E.4@16"
TEST_OLD=["or","阳亢不寐","火腑不通等证","酒客便溏频数"]
QIN_GUARD=["and","酒客","便溏","频数"]
SANG_GUARD=["and",["or","风寒正盛","风温正盛"],
            ["or",["and","用桑皮","用地骨"],["and","别方","加桑皮"],["and","别方","加地骨"]]]
CM069="https://jicheng.tw/tcm/book/溫病條辨_1/index.html"
PARALLELS={
    QIN:"如陽亢不寐，火腑不通等證。於酒客便溏瀕數者，則重用之",
    SANG:"如風寒風溫正盛之時，而用桑皮，地骨，或于別方中加桑皮，或加地骨",
    "WB03H.63@3":"蓋噤口日久，有責在胃者，上條是也。亦有由於腎關不開，而胃關愈閉者，則當以下焦為主。",
}


def original(it):
    if it["id"]!=QIN:
        return {}
    return dict(predicate="textual_reading",quantifier="unspecified",
                bind=dict(unresolved_slots=["scope_of_examples","conditional_attachment"],
                          examples=["阳亢不寐","火腑不通"],conditional_subject="酒客便溏频数者",
                          possible_guards=[TEST_OLD,QIN_GUARD,
                                           ["and",["or","阳亢不寐","火腑不通等证"],"酒客便溏频数"]],
                          action="重用芩连", selected_punctuation=None),
                conditions=[],basis="底本等证后逗号不能独定前举二例与重用之的关系，保留文字、候选及各自触发结果。",
                gap="前两例承上说明甘寒监制，还是下属重用一支，单据底本句读未决。")


def _governance(it,out,args):
    k=it["id"]
    if k in ("WB04C.6@16","WB04C.6@19"):
        out.update(relation="用药",predicate="treatment",object="轻用"+it["subject"],
                   basis="轻用是所论动作，不是处方名。原词不另定为小剂量。")
        args.update(action="轻用"+it["subject"],material=it["subject"],prescription=None,patient_class=None)
    if k==QIN:
        out.update(predicate="treatment",relation="用药",object="重用芩连",guard=deepcopy(QIN_GUARD),
                   basis="据 CM069 等证后句断。阳亢不寐、火腑不通列在甘寒监制之后，重用之限酒客便溏频数者。")
        args.update(action="重用芩连",materials=["黄芩","黄连"],prescription=None,patient_class=None,
                    selected_punctuation="等证后句断")
    if k==SANG:
        out.update(guard=deepcopy(SANG_GUARD),basis=BRANCH[k],joint=[k,"WB06E.4@17"],role="result")
        args.update(common_scope="风寒或风温正盛",carried_phrase="于别方中加")
    if k=="WB02F.36@22":
        out.update(object="甲木",predicate="correspondence",basis="胆乃甲木、从少阳两句主语是胆，主开泄改以少阳为主语，生发之机另述快慢。")
        args.update(clauses=[
            dict(predicate=p,relation=r,subject=[t,s],object=[b,v],mode="陈述",strength="actual")
            for p,r,t,s,b,v in (("correspondence","从","organ","胆","channel","少阳"),
                               ("governs","主","channel","少阳","function","开泄"),
                               ("attribute","速度","mechanism","生发之机","degree","最速"))])
    if k in ("WB02G.2@4","WB02G.2@5"):
        out.update(conditions=["霍乱","未辨轻重而一概使用藿香正气散",*it["conditions"]],
                   strength="possible" if k.endswith("@4") else "forecast",
                   basis="承霍乱及不问轻重一概用方。轻者可愈之理为可能性，重者是吴氏预断，不代作每次已经发生。")
        args.update(setting="时医不辨轻重",disease="霍乱",outcome=it["object"])
    if k in ("WB03H.63@3","WB03H.63@4"):
        stomach=k.endswith("@3")
        out.update(quantifier="exists",subject="日久噤口痢",joint=[k,"WB03H.56@5" if stomach else "WB03H.62@2"],
                   basis="有责在胃者指上条，亦有肾关不开致胃关愈闭者指本条。两类各有其例，未言互斥或穷尽。")
        args.update(partition_exhaustive=False,branch="胃" if stomach else "肾关不开致胃关愈闭")
        if stomach:
            out.update(object="胃",predicate="disease_site")
        else:
            args.update(theme="日久噤口痢",cause="肾关不开",effect="胃关愈闭")
    if k=="WB03H.63@5":
        out.update(conditions=["日久","肾关不开","胃关愈闭"],basis="承第七十七条及注文亦有分支，不能由上条胃病直接取下焦治法。")


def _branches(k,it,out,args):
    if k in ("WB01C.12@15","WB01C.12@16"):
        args.update(day_choices=[[2,3],[3,5]],event="邪郁")
    if k=="WB01I.23@15":
        out["guard"]=["and",["or","轻用大黄","酒炒大黄"],"重用枳朴"]
    if k=="WB02A.4@7":
        out["guard"]=["or",["and","来粗","去不粗"],["and","来不粗","去粗"],["and","来不粗","去不粗"]]
    if k in ("WB02B.7@5","WB02B.7@6"):
        out.update(guard=["or",["and","体虚","温病"],["and","前医误伤津液","不大便","半虚半实"]],
                   attribution="reported_observation",attributed_to="吴瑭",quantifier="instance")
    if k=="WB02G.19@10":
        out.update(guard=["and","病来迅速",["or","不及延医","医不识"]])
        args.update(implements=["钱","瓷碗口"],liquids=["姜汤","麻油"],attributed_to="相传")
    if k=="WB02K.7@16":
        out.update(guard=["or","一二行","有时无行"])
        args.update(counts_if_present=[1,2],intermittent=True)
    if k=="WB03F.59@4":
        out.update(guard=["and","寒疝",["or","少腹","脐旁"],
                          ["or","下引睾丸",["and","掣胁","下掣腰"]],"痛不可忍"])
        args["alternate_common"]="下掣腰"
    if k=="WB05A.11@20":
        out.update(guard=["and","产后","血虚","液短",["or","微有外感","外感大半已去"],"邪少虚多"])
    if k=="WB05A.11@22":
        out.update(guard=["and","产后",["or","误用风药","误用辛温刚燥"],"津液受伤"])
    if k in ("WB05B.2@7","WB05B.2@8","WB05B.2@9","WB05B.2@10"):
        out.update(guard=["or",["and","血下多","晕"],["and","神昏","烦乱"]],
                   joint=[f"WB05B.2@{n}" for n in (7,8,9,10)],role="component")
        args["prescription"]="芎归汤"
    if k=="WB05C.8@16":
        out["guard"]=["and",["or","产后","劳伤"],"下焦阴阳两伤"]
    if k in BRANCH:
        out.setdefault("basis",BRANCH[k])


def bind(loc,it,out,args):
    k=it["id"]
    _context(loc,it,out,args)
    _frequency(k,out,args)
    _branches(k,it,out,args)
    _governance(it,out,args)
    if k in ANAPHORA:
        name,keys=ANAPHORA[k]
        args.update(antecedent_required=False,referent=name)
        out.update(subject=name,joint=[k,*keys],basis="按所承条文及原句限定指代，所指为"+name+"。")
        for field in ("classified","bearer","document","context","consequence","topic","judgment","source"):
            if args.get(field)==it["subject"]:
                args[field]=name
        if k in ("WB02B.25@11","WB02B.25@12"):
            out["object"]="吴又可下后间服缓剂法" if k.endswith("@11") else "吴又可清燥汤原方"
        if k=="WB02H.12@5":
            out["basis"]="三香汤方论用轻指方药轻重，限定本条邪从上焦出。"
        if k=="WB01D.6@25":
            out["basis"]="沈目南所言限太阳中暍，吴氏随后指出此证不合。"
    if k=="WB01D.6@22":
        args["qualified_permission"]=True


def refine_limit(it,limit):
    """只收回已经逐处解决的旧警示。频度和疑难句保留真正未定部分。"""
    k=it["id"]
    if k in BRANCH:
        return {
            QIN:"底本逗号只给候选，采用语句按另本断在等证之后。",
            "WB03F.59@4":"下掣腰是否为两支共同条件未定，另列宽窄读法。",
            "WB02K.7@16":"一二行及或有或无未给连续观察的周期，不能推定逐日次数。",
            "WB01I.23@15":"酒炒承大黄，是否同时要求轻用另有读法。",
        }.get(k,"")
    if k in ANAPHORA:
        return ""
    if k in RATES:
        role=RATES[k][0]
        return {"approximate_ratio":"十为原文比拟尺度，实际样本及分母未记。",
                "typical":"本段仅言多，未给样本或分母。",
                "seasonal":"只称秋月多见，不推出某月的发生率。",
                "text_distribution":"只知所指书证范围，未给逐项命中数。",
                "stop_threshold":"衰其大半未给可精确计算的阈值。",
                "observed_share":"大半只形容本案须发，未逐一计数。"}.get(role,"")
    return limit


def _paths(f):
    from global_math import normal_forms
    return [dict(present=[s for s,p in pos+neg if p],absent=[s for s,p in pos+neg if not p])
            for pos,neg in product(normal_forms(f["when"]),normal_forms(f["unless"],True))]


def _case_valid(guard,yes,no):
    if isinstance(guard,str):
        return guard in yes
    op,*rest=guard
    if op=="not":
        return _case_valid(rest[0],no,yes)
    require(op in ("and","or"),guard)
    return (all if op=="and" else any)(_case_valid(t,yes,no) for t in rest)


def _refuted(tree,present,absent):
    if isinstance(tree,str):
        return tree in absent
    op,*rest=tree
    if op=="not":
        return _case_valid(rest[0],present,absent)
    require(op in ("or","and"),op)
    return (all if op=="or" else any)(_refuted(t,present,absent) for t in rest)


def _comparison(read,overrides):
    old=overrides[QIN]["original"]
    require(old["predicate"]=="textual_reading" and old["args"]["unresolved_slots"] and
            read(QIN)["when"]==QIN_GUARD,QIN)
    # 复合词的三项原标注与条件展开同时检验，显式给齐才算酒客支。
    inputs=[["阳亢不寐"],["火腑不通等证"],["便溏","频数"],["酒客","便溏","频数"],
            ["阳亢不寐","酒客","便溏","频数"]]
    tests=[]
    for terms in inputs:
        facts=set(terms)
        if set(QIN_GUARD[1:])<=facts:
            facts.add("酒客便溏频数")
        tests.append(dict(evidence=terms,supports=[_case_valid(g,facts,set())
                     for g in old["args"]["possible_guards"]]))
    return dict(labels=["旧表三支任选","等证后句断","前举诸证兼酒客便溏频数"],
                selected=1,original=None,controls=tests)


def generate(research,read,overrides):
    locs={p["key"]:p for p in research["locations"] if p["book"]=="温病条辨"}
    items={x["id"]:x for p in locs.values() for x in p["items"]}
    branches={}
    for k,reason in BRANCH.items():
        item=items[k]
        require(any("或" in t for t in item["conditions"]+item["exceptions"]),k)
        branches[k]=dict(basis=reason,branches=_paths(read(k)))
    references={}
    for k,(referent,keys) in ANAPHORA.items():
        require(all(p in items for p in keys) and read(k)["args"]["referent"]==referent and
                read(k)["subject"][1]==referent,k)
        references[k]=dict(antecedents=keys,referent=referent)
    context={k:read(k)["args"]["operator"] if k in CONTEXT or k in QUESTIONS else "chapter_membership"
             for k,x in items.items() if read(k)["args"].get("substantive_context")}
    rates={k:read(k)["args"]["quantification"] for k in RATES}
    return dict(branches=branches,anaphora=references,rates=rates,
        unknown_amounts={k:read(k)["args"]["quantity"] for k in UNMEASURED},
        contexts=context,comparison=_comparison(read,overrides),
        parallels={k:dict(title="温病条辨（CM069）",url=CM069,quote=q) for k,q in PARALLELS.items()},
        gallbladder=dict(item="WB02F.36@22",claims=[["胆","甲木"],["胆","少阳"],["少阳","开泄"],["生发之机","最速"]],
                         not_entailed=["胆","开泄"]),
        sites=dict(items=["WB03H.56@5","WB03H.62@2","WB03H.63@3","WB03H.63@4","WB03H.63@5"],
                   models=[dict(stomach=[0],kidney=[1]),dict(stomach=[0,1],kidney=[1])],
                   limit="有与亦有各要求有例，不能推出每例都责在胃，亦未设互斥。"),
        severity=dict(items=["WB02G.2@3","WB02G.2@4","WB02G.2@5"],
                      mild=["可能愈","未保证愈"],severe="吴氏预期死不旋踵",
                      limit="只限本段所批评的不分轻重一概用方。未给轻重则不能取任一结局。"),
        disputed=dict(waist={"source":"WB03F.59@4","require_in_both":None,
                           "distinguishes":["寒疝","少腹","下引睾丸","痛不可忍"]},
                       rhubarb={"source":"WB01I.23@15","stir_fried_with_wine_requires_small_amount":None}))


def verify(research,read,overrides,data):
    require(generate(research,read,overrides)==data,"限定表读回")
    require((len(data["branches"]),len(data["anaphora"]),len(data["rates"]))==(70,32,13),"复核范围")
    book=Path(__file__).resolve().parents[2]/".lake"/"tmp"/"library"/"溫病條辨_1.txt"
    page=book.read_text(encoding="utf-8")
    for entry in data["parallels"].values():
        require(entry["quote"] in page,entry["quote"])
    for k,review in data["branches"].items():
        f=read(k)
        def yes(present,absent):
            return _case_valid(f["when"],present,absent) and _refuted(f["unless"],present,absent)
        for branch in review["branches"]:
            p,n=set(branch["present"]),set(branch["absent"])
            require(not p&n and yes(p,n),k)
            require(all(not yes(p-{x},n) for x in p) and all(not yes(p,n-{x}) for x in n),k)
    require([x["supports"] for x in data["comparison"]["controls"]]==[
        [True,False,False],[True,False,False],[False,False,False],[True,True,False],[True,True,True]],QIN)
    for weather in ("风寒正盛","风温正盛"):
        for facts,expected in ((["地骨"],False),(["加地骨"],False),(["用桑皮","用地骨"],True),
                               (["别方","加地骨"],True),(["别方","加桑皮"],True)):
            require(_case_valid(read(SANG)["when"],set([weather,*facts]),set())==expected,SANG)
    f=read("WB02F.36@22")
    require([[c["subject"][1],c["object"][1]] for c in [f,*f["args"]["clauses"]]]
            ==data["gallbladder"]["claims"],"少阳开泄的主体")
    require(all(read(f"WB03H.63@{j}")["quantifier"]=="exists" for j in (3,4)),"久噤口的两种归责")
    for model in data["sites"]["models"]:
        require(model["stomach"] and model["kidney"],"噤口痢两支非空")
    require([bool(set(m["stomach"])&set(m["kidney"])) for m in data["sites"]["models"]]==[False,True],
            "两类可同见，亦可分见")
    for j,level,s in ((4,"轻证","possible"),(5,"重证","forecast")):
        f=read(f"WB02G.2@{j}")
        require(f["when"]==["and","霍乱","未辨轻重而一概使用藿香正气散",level] and f["strength"]==s,level)
    require(all(not x["exact"] for x in data["rates"].values()),"不得补造精确分母")
    require(all(x["op"]=="unspecified" for x in data["unknown_amounts"].values()),"原量未知")
    for line in SCOPES:
        listed=[v for k in data["contexts"] if k.startswith(line+"@") for v in read(k)["args"]["members"]]
        require(listed==LABELS,line)
    for k in data["contexts"]:
        require(read(k)["mode"] in ("语境","设问") and read(k)["args"]["asserted"] is False,k)
