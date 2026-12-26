"""吴氏注文的先行词及省略的条件。分项号只作回指，不充当诊察对象。"""
from copy import deepcopy
from global_ledger import require

# 每组保留原句的主语、作用域、时序和肯否。目标与来源分列，不把注文写成又一位患者。
_RULES={}


def _register(area,nums,subject,sources,reason,*conditions):
    for j in nums:
        k=f"WB{area}@{j}"
        require(k not in _RULES,k)
        _RULES[k]=(subject,["WB"+s for s in sources.split()],reason,list(conditions))


_register("00B.12",[1],"刺志论","00B.11@1 00B.11@2","‘此’是对刺志论气盛身寒、气虚身热两句的提要。")
_register("00C.20",[1],"刺法论","00C.19@3 00C.19@4","‘此言’承刺法论五疫相染问答，所说避疫为引文题旨。")
_register("00B.29",[5],"热病","00B.29@1","间有可治限本段热病已得汗而脉尚躁、喘者，不是所有热病的预后。",
          "已得汗","脉尚躁","喘")
_register("01C.6",[13,14],"化斑汤","01C.3@1 01C.4@1","化斑汤方论云本论独加元参、犀角，承本方与前人白虎汤比较。")
_register("01C.36",[28],"普济消毒饮去柴胡升麻","01C.35@5","此方承温毒第十八条，反问升、柴仍是设问。")
_register("01D.11",range(1,6),"手太阴暑温","01D.2@1 01D.10@1","‘证如上条’依作者随即列出的形似伤寒、右脉洪大、左手反小、面赤口渴作解释，汗候由下一句另辨。")
_register("01E.4",[1],"暑兼湿热","01E.3@1","承上起下是对暑温湿温两门所作编排说明。")
_register("01E.8",[16],"冬月所见证","01E.7@1","故曰回指第三十七条所列整组，保留冬月及自注的季节说。",
          "头痛","微恶寒","面赤","烦渴","舌白","脉濡而数")
_register("01F.2",[1],"病者","","第四十三条由所列诸候命名湿温，主体是具此证群的病者，无须另给同名病类。")
_register("01F.3",[2],"病者","01F.2@1 01F.3@1","脉弦濡者非伤寒承上文头痛恶寒、身重疼痛有似伤寒，不作所有脉弦濡者的排除。",
          "头痛恶寒","身重疼痛")
_register("01F.3",[3],"病者","01F.2@1","舌白不渴、面色淡黄以下另辨偏火之伤暑；仅取本句明列条件。")
_register("01F.28",[1],"太阳中暍","01F.27@4","此为一物瓜蒂汤所治的中暍，身热疼痛而脉微弱，并有夏月伤冷水、水行皮中。",
          "身热疼痛","脉微弱","夏月伤冷水","水行皮中")
_register("01I.4",[4,5],"诸气膹郁诸痿喘呕咳出白血","01I.4@3","此证承前文诸证的成因之争，固多、亦不少均非全部。")
_register("01I.17",[1,6],"燥金司令","01I.16@1","金胜克木与仍从足经例承第四条，疝瘕痛是甚者另见。",
          "头痛","身寒热","胸胁痛")
_register("01I.27",[7],"补秋燥胜气论","01I.26@1","此特补指本篇燥延下焦搏于血分之论，保留篇次供回查。")
_register("01I.56",[38],"燥金寒湿之疫","01I.56@4 01I.56@9 01I.56@16","前证承本段所论燥金寒湿之病，俗名称痧，不作痧的全称定义。")
_register("02A.21",[9,10,11],"调胃承气汤","02A.20@2","取芒硝、大黄、甘草而不取枳朴，解释已与牛黄丸仍不大便时的调胃承气汤配伍。",
          "阳明温病","无汗","小便不利","谵语","已与牛黄丸","不大便")
_register("02A.30",[2],"阳明温病","02A.29@1 02A.29@2","取大黄而不用芒硝解小承气支。按第九条分脉实、滑疾和不实，不能移给脉不实的开窍支。",
          "下利","谵语",["or","阳明脉实","脉滑疾"])
_register("02A.30",[5],"阳明温病","02A.29@3 02A.29@4","芳香开窍承第九条脉不实支，不能仅以本论为主体取得治法。",
          "下利","谵语","脉不实")
_register("02C.22",[2,3],"调胃承气汤","02C.22@1","本方指斑疹兼阳明证而用调胃承气汤微和，得通则已，不可令大泄。",
          "斑疹","具阳明证","外出不快","内壅特甚")
_register("02C.22",[4],"斑疹","02C.22@1 02C.22@3","大泄则内陷仍在本段微和之证，禁令不推出已大泄。",
          "具阳明证","外出不快","内壅特甚","大泄")
_register("02C.28",[8],"阳明温毒","02C.25@1 02C.27@1","杨梅疮条上法指前条斑疹法随其所在而攻之。","杨梅疮")
_register("02G.39",[6,8,9],"九江赴任前案例","02G.36@1 02G.37@1","上例为方讱庵赴九江前吴氏所叙一女子痧病。方讱庵的疑问与吴氏所记用药及所见结果各有归属。")
_register("02H.12",[4],"人参泻心汤加白芍","02H.3@1","三香汤方论比较前条人参泻心汤加白芍，以邪出下焦解释用药之重。")
_register("02H.31",[1],"三焦湿郁","02H.24@1 02H.25@2","上条明指第五十八条一加减正气散，升降中焦与本条兼顾经络相对。",
          "升降失司","脘连腹胀","大便不爽")
_register("02J.37",[1],"太阴脾疟","02J.31@6","纯是太阴虚寒限定第八十条露姜饮证，不能移作下一条脉兼弦者。",
          "脉濡寒热","疟来日迟","腹微满","四肢不暖")
_register("02K.1",[5,6],"病者","02K.1@1 02K.1@2 02K.1@3 02K.1@4","由明列证候辨湿蕴、称湿疟，不以湿疟一名自证。",
          "舌白脘闷","寒起四末","渴喜热饮")
_register("02K.2",[7],"湿疟","02K.1@4 02K.1@7","反喜热饮是注释正文渴喜热饮这一前件；与当喜凉饮对比，未另断同病皆有此候。",
          "舌白脘闷","寒起四末","渴喜热饮","湿蕴")
_register("03B.2",[9,10,45],"少阴温病","03B.1@5","此证指第十一条黄连阿胶汤证，后文大风一起另有前提。",
          "真阴欲竭","壮火复炽","心中烦","不得卧")
_register("03B.16",[12],"下焦温病","03B.15@5","此证承第十四条三甲复脉汤，心中痛为甚者加见。",
          "热深厥甚","脉细促","心中憺憺大动")
_register("03B.15",[4],"下焦温病","03B.15@1 03B.15@2 03B.15@3","甚则心中痛承热深厥甚、脉细促、心中憺憺大动，不是所有下焦温病的表现。",
          "热深厥甚","脉细促","心中憺憺大动")
_register("03B.16",[10,14,15],"心痛","03B.15@4 03B.15@5","这里所释是本条心中动甚而痛，与寒客心胸的心痛对举。",
          "下焦温病","热深厥甚","脉细促","心中憺憺大动")
_register("03C.22",[1,2],"温病","03C.16@2 03C.16@3","上条指第二十二条下利稀水一支，注中脉不数而濡小和下利稀水同时限定虚寒判断与温涩法。",
          "脉不数濡小","下利稀水")
_register("03F.26",[53],"秋湿冬寒","03F.25@14","如此症承第四十七条，伏湿痰饮据自注明列四项判断，不由脉名倒推。")
_register("03H.6",[10,11],"酒客久痢","03H.1@3 03H.2@1 03H.2@2","上条指第六十三条，饮食如故、无他证与脏真未伤相应，不移给第六十四条老年久痢。",
          "无他证","饮食如故")
_register("03H.6",[12,13],"老年久痢","03H.5@5","此条以老年下虚、脾肾两伤与上文酒客对举，滞下未净的限定另存。",
          "脾阳受伤","食滑便溏","肾阳亦衰")
_register("03I.7",[24,25,26,27],"专翕大生膏","03I.5@1","本方指未加三味的专翕大生膏，与下文加方取数分开。")
_register("04A.9",[75],"前人治风用桂枝及羌防柴葛之说","04A.9@73 04A.9@74","皆字收上两句，限吴瑭所评的两种前说。")
_register("05B.2",[65],"达生篇所载孕九月后服达生汤多服尤妙说","05B.2@63 05B.2@64","‘庸人自忧’专评达生汤下怀孕九月后服、多服尤妙，不否定上文所赞的静镇待自然。")
_register("05B.2",[67],"孕妇","05B.2@66","承孕妇须问身体脉象，沉涩之脉是可服达生汤的前件。九月后多服是所批引文，未作吴氏条件。","脉沉涩")
_register("05B.2",[68,69,70],"孕妇","05B.2@66 05B.2@68","若字另举孕妇脉流利洪滑，禁令限再用辛走气。","脉流利洪滑")
_register("05B.2",[71],"孕妇","05B.2@68 05B.2@70","风险承流利洪滑支再用辛走气，不由禁令推已经施药。","脉流利洪滑","妄用辛走")


def bind(loc,it,out):
    k=it["id"]
    if k in ("WB03B.1@1","WB03B.1@2"):
        require("真陰欲竭，壯火復熾，心中煩，不得臥者" in loc["text"],k)
        out.update(role="premise",joint=[k,"WB03B.1@5"],
                   basis="真阴欲竭、壮火复炽与心中烦不得卧同为本条用方前件，不据少阴温病病名反推实邪盛。")
        out.setdefault("bind",{}).update(premise=it["object"],component=it["object"],shared_course=True)
        return out
    if k=="WB03B.16@11":
        require(it["layer"]=="引文" and "陰維為病主心痛" in it["quote"],k)
        out.update(relation="病候",predicate="disease_sign",attribution="quoted",attributed_to=it["speaker"],
                   basis="引文说阴维为病时所见的心痛。可对读难经二十九难苦心痛，保留此处主字，不作方药主治。")
        args=out.setdefault("bind",{})
        for name in ("role","indication","material","content"):args.pop(name,None)
        args.update(bearer="阴维病",feature="心痛")
        return out
    old=out.get("subject",it["subject"])
    if k in _RULES:
        subject,links,reason,additional=_RULES[k]
    elif loc["book"]=="温病条辨" and old in ("本论","本书"):
        subject,links,reason,additional="温病条辨",[],"本论、本书在此均为作者自指同一著作。",[]
    else:return out
    args=out.setdefault("bind",{})
    # 仅替换取主体值的槽；“上条”原词与被说明的对象仍可分开回查。
    if old!=subject:
        for name in ("theme","bearer","diagnosis","context","patient_class","prescription","source",
                     "document","measured","expression","actor","judgment","topic","situation","work"):
            if args.get(name)==old:args[name]=subject
        if "arguments" in args:
            args["arguments"]={n:subject if v==old else v for n,v in args["arguments"].items()}
    out["subject"]=subject
    out["basis"]=out.get("basis","")+reason
    args.update(antecedents=[ref for ref in links if ref!=k],prior_subject=old)
    if k.startswith("WB01D.11@"):
        out["predicate"]="denotes"
        args.update(expression="证如上条",shared_signs=["形似伤寒","右脉洪大","左脉反小","面赤","口渴"],
                    referent=it["object"],replaced="汗大出",current="无汗",source_is_definition=True)
        additional=[*args["shared_signs"],"无汗"]
    if k=="WB04A.3@21":
        out["predicate"]="principle"
        args.pop("patient_class",None)
        args.update(work=subject,topic="温热病",principle=it["object"])
    if k.startswith("WB02G.39@"):
        out.update(attribution="reported_observation",attributed_to="吴瑭",quantifier="instance",
                   role="case_component",joint=["WB02G.39@6","WB02G.39@8","WB02G.39@9"])
        args.update(case_subject="九江赴任前案例",shared_course=True)
        if k.endswith(("@8","@9")):
            args.update(prescription="独胜散",replaced="马粪",material="骡粪",aged=False)
            args["antecedents"].append("WB02G.39@6")
        if k.endswith("@9"):
            additional=["已用非陈骡粪"]
            args["antecedents"].append("WB02G.39@8")
    if k=="WB05B.2@67":
        out["object"]="达生汤"
        args.update(patient_class="孕妇",prescription="达生汤")
    if k in ("WB05B.2@68","WB05B.2@69"):
        out["predicate"]="assessment"
        args.update(observation="脉流利洪滑",patient_class="孕妇")
    if k=="WB02C.28@8":
        args.update(expression="上法",referent="治温痘法")
    if args.get("reference_type")=="context":
        args.update(antecedent_required=False,referent=subject)
    if k=="WB02K.2@7":
        args.update(quoted_observation="渴喜热饮",contrast="当喜凉饮")
    if k in ("WB02C.22@2","WB02C.22@3"):
        args.update(prescription=subject,degree="微和")
    if k.startswith("WB02A.21@"):
        out.update(time=dict(op="after",event="与牛黄丸",scope="course"))
        args.update(time_role="history",prescription=subject)
    if additional:
        # 先前的析取仍在原位，新增限定只在其外作合取。
        original=out.get("guard",["and",*out.get("conditions",it["conditions"])])
        previous=original[1:] if original[0]=="and" else [original]
        out["guard"]=["and",*deepcopy(additional),*[v for v in previous if v not in additional]]
    return out


def verify(g):
    """直接在本轮程序检验有号前件、逐撤与异段不串用。分项号不参与处置匹配。"""
    from global_math import freeze
    from global_closure import accepted,consequences
    from global_program import circumstances
    p=g["program"]
    laws,refs=p["laws"],g["citations"]
    codes={freeze(a):i for i,a in enumerate(p["atoms"]) if a}
    def read(k):return g["formulae"][refs[k]["formula"]]
    def direct(k):
        return [j for j in refs[k].get("laws",()) if laws[j][2] in ("direct","existence","record")
                and laws[j][3][k]&4]
    def body(k):
        j,=direct(k)
        return set(laws[j][0])
    def test(k):
        a=read(k)
        return [set(codes[freeze(t)]*(1 if positive else -1) for t,positive in branch)
                for branch in circumstances(k,a)]
    tests=[];verify_hits=[]
    for k,(subject,links,_,need) in _RULES.items():
        f=read(k)
        require(f["subject"][1]==("$patient" if subject=="病者" else subject),("回指主体",k))
        require(all(v in refs for v in links) and f["args"]["antecedents"][:len([v for v in links if v!=k])]
                ==[v for v in links if v!=k],("原文回指",k))
        if not direct(k):
            require(f["mode"] in ("设问","语境") and not refs[k].get("laws"),k)
            continue
        branches=test(k)
        require(all(t in f["when"][1:] for t in need),("漏承条件",k))
        require(all(set(laws[j][0]) in branches for j in direct(k)) and
                all(any(b==set(laws[j][0]) for j in direct(k)) for b in branches),("实际前件",k))
        for j in direct(k):
            xs=set(laws[j][0])
            verify_hits.append((j,len(tests),True,k))
            tests.append(xs)
            for a in xs:
                verify_hits.append((j,len(tests),False,k))
                tests.append(xs-{a})
    pairs=[
        ("WB01F.2@1","WB02K.2@7"),("WB01F.2@1","WB01I.17@1"),
        ("WB01F.2@1","WB01F.28@1"),("WB01F.2@1","WB02A.30@2"),
        ("WB01F.2@1","WB03B.16@12"),("WB03C.22@1","WB02J.37@1"),
        ("WB02J.37@1","WB03C.22@2"),("WB02C.22@3","WB03I.7@24"),
        ("WB00B.12@1","WB00C.20@1"),("WB05B.2@67","WB05B.2@70"),
    ]
    for a,b in pairs:
        for j in direct(b):verify_hits.append((j,len(tests),False,(a,b)))
        tests.append(body(a))
    # 仅取原文列明的肯定或明否；撤项不置反号。
    _,hits,errors=consequences(laws,list(accepted(laws,"joint")),tests)
    for j,i,expected,k in verify_hits:
        require((i in hits[j])==expected,("回指条件闭包",k,i,j))
    require(not errors,("回指新增受阻",list(errors)[:8]))
    require(body("WB03C.22@1")==body("WB03C.22@2") and
            body("WB03H.6@10")==body("WB03H.6@11")==body("WB03H.2@2"),"上条同证两断")
    require(read("WB01F.2@1")["when"][1:]==["头痛恶寒","身重疼痛","舌白不渴","脉弦细而濡","面色淡黄","胸闷不饥","午后身热"]
        and "渴喜热饮" in read("WB02K.2@7")["when"],"湿温与湿疟各取本条所见")
    for j in range(1,6):
        a=read(f"WB01D.11@{j}")
        require(a["when"]==read("WB01D.10@1")["when"] and a["when"][-1]=="无汗"
                and a["predicate"]=="denotes" and a["args"]["expression"]=="证如上条"
                and "汗大出" not in a["when"] and a["args"]["shared_signs"]==a["when"][1:-1],"如上条的例外")
    for k in ("WB03B.1@1","WB03B.1@2"):
        term=read(k)["object"][1]
        require(refs[k]["use"]=="parameter" and refs[k]["role"]=="premise" and
            direct(k)==direct("WB03B.1@5") and codes["observed",term] in body("WB03B.1@5"),("少阴命题缺前件",k))
    require(read("WB03B.16@11")["predicate"]=="disease_sign" and refs["WB03B.16@11"]["use"]=="quotation",
            "阴维病心痛不得作药材主治")
    require(read("WB02G.39@8")["args"]["case_subject"]==read("WB02G.39@9")["args"]["case_subject"] and
            all(refs[f"WB02G.39@{j}"]["use"]=="report" for j in (6,8,9)) and
            read("WB02G.39@9")["when"]==["and","已用非陈骡粪","不得马粪"],"单案得药与结果")
    require(read("WB05B.2@67")["object"]==["prescription","达生汤"] and
            read("WB05B.2@67")["when"]==["and","脉沉涩"] and
            all(refs[f"WB05B.2@{n}"]["use"]=="quotation" for n in (63,64)),"达生汤引说与吴氏治法")
    require(all(read(k)["subject"][1] not in ("本书","本论","本条","本例","本证","上例","上条","上法","本方","此说","如上条")
                for k in refs if k.startswith("WB")),"温病主体仍为裸代词")
    return True


def gains(research,read,overrides):
    """同诊只补病者身份。引文保留原切片，另据同行和异本确认指称、前件与方向。"""
    from outline import FORMAL
    pages=(FORMAL/".lake"/"tmp"/"library"/"溫病條辨_1.txt").read_text(encoding="utf-8").splitlines()
    def cite(n,q,reason):
        line=pages[n-1]
        require(q in line,("湿温、湿疟异本短引",q))
        return dict(archive="溫病條辨_1",line=n,start=line.index(q),quote=q,scope=reason)
    warm=cite(263,"頭痛惡寒，身重疼痛，舌白不渴，脈弦細而濡，面色淡黃，胸悶不飢，午後身熱，狀若陰虛，病難速已，名曰濕溫。",
              "七候接名曰湿温。状若阴虚是形似，不把阴虚确诊当成输入。")
    mal=cite(820,"舌白脘悶，寒起四末，渴喜熱飲，濕蘊之故，名曰濕瘧，",
              "三组所见之后分别有湿蕴之故和名曰湿疟。未用病名反推表现。")
    why=cite(821,"當喜涼飲，而反喜熱飲者，濕為陰邪，瀰漫於中，喜熱以開之也。",
              "当喜凉饮是所期，喜热饮承本次所见，不从渴一项增补饮水偏好。")
    summer=cite(185,"形似傷寒，但右脈洪大而數，左脈反小於右，口甚渴，面赤，汗大出者，名曰暑溫",
            "底本‘口渴甚’与此本‘口甚渴’同指本句的渴甚。形似伤寒列为表现。")
    rows={v["key"]:v for v in research["locations"] if v["key"] in ("WB01F.2","WB02K.1","WB01D.2")}
    result={}
    for k,target,terms,refs,note in (
        ("WB01D.2@1","暑温",["形似伤寒","右脉洪大而数","左脉小于右","口渴甚","面赤","汗大出"],
         [summer],"第二十二条先给所见，再称暑温。形似伤寒不等于另有伤寒病名。"),
        ("WB01F.2@1","湿温",["头痛恶寒","身重疼痛","舌白不渴","脉弦细而濡","面色淡黄","胸闷不饥","午后身热"],
         [warm],"上焦第四十三条。同一人七组所见齐备，才用此条称湿温。不要求先给本证这一代词，也不推出患者已用三仁汤。"),
        ("WB02K.1@5","湿蕴",["舌白脘闷","寒起四末","渴喜热饮"],
         [mal,why],"中焦第八十五条。由舌白脘闷、寒起四末、渴喜热饮解释湿蕴，不能从一般湿蕴反推上述表现。"),
        ("WB02K.1@6","湿疟",["舌白脘闷","寒起四末","渴喜热饮"],
         [mal],"中焦第八十五条。同组所见既给出湿蕴的解释，又给出湿疟之名。此处列的是病名，不推出全部疟疾属湿，也不由病名启动该方。")):
        code,pos=k.split("@")
        loc=rows[code]
        x=loc["items"][int(pos)-1]
        require(k==x["id"] and x["quote"]==loc["text"][x["start"]:x["end"]],k)
        for f in [read(k),*overrides.get(k,{}).values()]:
            require(f["subject"][1]=="$patient" and f["object"][1]==target and
                    f["when"]==["and",*terms] and f["unless"]==["or"],k)
        result[k]=dict(line=loc["line"],chapter=loc["chapter"],clause=loc["clause"],quote=x["quote"],
                       scope=note,evidence=refs)
    return result
