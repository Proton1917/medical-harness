"""吴氏本书的题域、当次所见与既往处置。只对逐处列明的同指取同一份证据。"""
from global_ledger import require

BIND={}
BASIS={}
CONDITIONS={}
_ADD={}


def _keys(spec):
    for item in spec.split():
        stem,nums=item.split("@")
        for n in nums.split(","):
            yield f"WB{stem}@{n}"


def _scope(term,spec,why):
    for k in _keys(spec):
        require(term not in CONDITIONS.setdefault(k,[]),k)
        CONDITIONS[k].append(term)
        BASIS[k]=BASIS.get(k,"")+why


# 正文开列一类病证，方证复取该病名时只用同一题域。兼证、脉候、病日、例外仍另取。
for _line in """
寒疝 03F.54@4 03F.59@4 下焦五十三、五十四条各以寒疝为题，胁下偏痛与下引睾丸分支不互换。
支饮 03F.36@2 下焦四十九条支饮兼不得息，不能从支饮倒推不得息。
热入血室 03D.6@6 03D.11@4 03E.22@2 下焦二十八、二十九条及第四十条同用热入血室。邪去其半与邪去八九分别记录。
疟伤胃阳 02J.15@10 中焦七十七条开头的疟伤胃阳即方证所承，不能替换下条胃阴。
疟伤胃阴 02J.21@8 中焦七十八条取本条胃阴受伤，仍须见所列潮热等证。
太阴脾疟 02J.26@5,6 02J.31@6 02J.36@7,8,9 中焦七十九至八十一条均明言太阴脾疟，方药加减各依脉证。
中焦疟 02J.41@3 中焦八十二条中焦疟为同一类名，不概括为一切疟。
少阳疟 02J.48@2,3,4,5 02J.49@9,10,12,13,14 中焦八十四条及注同论少阳疟，正文如伤寒证和注中如伤寒少阳证仍按原句区别。
滞下 02K.26@4 中焦九十条滞下已经成立，与八十七条欲作分开。
噤口痢 03H.49@4 03H.52@7 03H.56@5 03H.62@2 下焦七十四至七十七条同病异支。热气上冲、胃关不开等不可相代。
欲作滞下 02K.9@5 中焦八十七条注明作而未遂，故欲作滞下不与滞下合并。
湿温下利 02K.34@3 中焦九十二条湿温下利另须脱肛，未并入久痢。
久痢 02K.38@2 03H.9@3 03H.13@4 03H.21@3 03H.1@3 03H.5@5 中焦九十三条及下焦痢门同取久痢，另列酒客、老年、瘀血等条件。
久痢 02K.14@3 02K.34@3 四苓合芩芍汤方后与湿温下利分支保留久痢例外。缺记久痢不能代替已排除。
气虚下陷 02K.63@3 中焦九十八条以气虚下陷为本支，另需门户不藏。
内虚下陷 02K.68@5 中焦九十九条称内虚下陷，不凭下陷二字并作上条气虚。
燥伤胃阴 02L.2@2,3 中焦第一百条二方同承燥伤胃阴，未据同证断为合用。
胃液干燥 02L.7@3 中焦一百零一条另要外感已净。
燥证 02L.12@2 中焦一百零二条燥证兼气血两燔，未由病名补证。
温病误表 03A.5@5 下焦第二条误表为本支既往，复脉法仍承津液被劫等所列条件。
温病耳聋 03A.7@2,3 下焦第三条以温病耳聋为同一病证，系少阴、用柴胡汤或六七日以后仍依各支。
下焦温病 03A.33@2 03B.15@5 03B.16@10,14,15 下焦第十、十四条及十四条注明指下焦温病，不等于一切下焦病。
热邪深入 03A.17@2,3 下焦第八条两支共承热邪深入，少阴与厥阴分支并存。
少阴温病 03B.1@5 03B.2@6,7,8 下焦第十一条及注同一病证。不得卧有本段所指，未由少阴病名补出真阴欲竭。
热自阴来 03B.6@5 下焦第十二条夜热早凉、热退无汗之外只取一次热自阴来，不改病机方向。
热邪久羁 03B.24@9 下焦第十六条久羁未定日数，仍辨误表与妄攻。
妇女温病 03D.1@6,7,8 下焦二十七条同一主体，邪陷发痉一支另需相应病程。
温病愈后 03D.21@4 03D.34@7 03D.39@7,8 下焦三十一、三十四、三十五条同言愈后，未并入解后。三十五条一月至一年另取。
温病解后 03D.31@5 下焦三十三条同一解后时段，仍需脉迟、身凉如水、冷汗自出。
暑邪误治 03E.12@9 下焦三十八条误治为本段既往，不从暑邪预断已有误治。
暑邪久热 03E.17@7 下焦三十九条以暑邪久热起句，未以久热代替其余表现。
湿久不治 03F.5@6 下焦四十三条湿久且不治，不并作下条湿久。
湿久 03F.10@4 下焦四十四条同一湿久病程，脾肾阳衰另需证据。
湿久伤阳 03F.15@5 下焦四十五条湿久伤阳是同支前件，不从湿久反推阳伤。
小肠寒湿 03F.20@3 下焦四十六条小肠寒湿另辨先便后血，不能倒序。
饮家阴吹 03F.43@5 下焦五十一条同为饮家阴吹，仍需脉弦而迟。
湿温久羁 03G.2@6 下焦五十五条湿温久羁不等于仅有湿温病名。
湿凝气阻 03G.7@4 下焦五十六条以湿凝气阻为本支，三焦俱闭与二便不通均保留。
劳疟 03G.17@8 下焦五十八条因疟成劳称劳疟。加味异功汤仍须本条其余证候。
太阴三疟 03G.28@4 下焦六十条太阴三疟另须腹胀不渴及呕水。
少阴三疟 03G.33@8 03G.34@17 下焦六十一条及注称少阴三疟，发时不渴另限发作之时。
厥阴三疟 03G.38@5 03G.39@7,8 下焦六十二条及注称厥阴三疟，气逆欲呕限此例。
久痢伤肾 03H.25@5 03H.26@2 下焦六十九条伤肾与下条伤阴分开。
久痢伤阴 03H.29@6 下焦七十条久痢伤阴与单称久痢不同。
霍乱 02G.2@4,5 中焦五十一条注举霍乱误用藿香正气散，轻重分别判断。
太阴湿温 06B.17@14,15 湿痉篇所举加法承上焦第四十七条太阴湿温喘促，不要求已经发痉。
疸病 02I.22@21,22,23,24,25,26,27,28 中焦黄疸总论本段分论疸病。各条的湿在上下、酒客等条件另取。
暑病 01D.12@1 暑温第二十四条注排除暑病，不能从未写暑病推出无暑病。
伏暑 03E.23@4,5,6 下焦第四十一条并列伏暑、湿温，伏暑接本书同名病种，不把两者合一。
斑疹 02C.22@2,3 02D.18@1 调胃承气汤方后及中焦三十六条复取斑疹之名，不能据此断斑与疹同见。
温痘 02D.18@1 中焦三十六条列温痘为分支，不与温疮、温毒混称。
杨梅疮 02C.27@1,2,3 02C.28@8 中焦二十六条及注同言杨梅疮，原证所列条件另取。
蓄血 03E.22@1 下焦四十条指向前论蓄血一门，不把前论方证全部回填。
暑邪入厥阴 03E.2@6 下焦暑温篇暑邪入厥阴兼麻痹一支，不能从厥阴反推暑病。
内伤饮食痉 06B.22@13,14,15,16 内伤饮食痉论仍以该类痉为题，虚寒甚另需明证。
痘证 06D.4@10 痘证篇举本病误用表药，不由病名推已施表药。
每三月殒胎 05C.12@6,8,9,10,11 保胎论指每次妊至三月殒胎，不是每隔三个月发作一次。
""".strip().splitlines():
    _term,*_ids,_why=_line.split()
    _scope(_term," ".join(_ids),_why)

# 同次病程。取主体当作所见时，原条另有的病类、阶段或治疗背景不得遗失。
def _seen(spec,term,why,*extra,scope=None):
    for k in _keys(spec):
        require(k not in BIND,k)
        BIND[k]=term
        BASIS[k]=BASIS.get(k,"")+why
        if scope:
            if scope not in CONDITIONS.get(k,[]):CONDITIONS.setdefault(k,[]).append(scope)
            extra_terms=[scope,*extra]
        else:extra_terms=list(extra)
        if extra_terms:_ADD[k]=extra_terms


_seen("03B.16@10,14,15","心痛","下焦十四条注明言心中动甚而痛，保留热深厥甚、脉细促等条件，不并入寒气客于心胸。")
_seen("05B.4@24","发汗","产后篇汗之则痉取实际发汗法，仍须产后血虚；自汗或仅有汗法建议均不足。")
_seen("02A.27@2,3","哕","中焦第八条依本书病位对读取本次哕，仍各须连声或断续且时微时甚。俗名说明另列。")
_seen("02F.32@3,4","脉迟","中焦四十八条注以足太阴寒湿下脉迟说阳困、来去俱迟，不移到温病解后。",scope="足太阴寒湿")
_seen("02F.32@5","不食","同条注以不食释胃阳痹。",scope="足太阴寒湿")
_seen("02F.32@6","不寐","同条注说中焦湿聚阻阳，不据病后不寐作此判断。",scope="足太阴寒湿")
_seen("02F.32@7","大便窒塞","同条以窒塞释脾与大肠阳不下达。",scope="足太阴寒湿")
_seen("03B.2@6,7,8","不得卧","少阴温病条所论不得卧在真阴欲竭、壮火复炽、心中烦支。","真阴欲竭","壮火复炽","心中烦",scope="少阴温病")
_seen("03G.34@17","形寒嗜卧","下焦六十一条注解释少阴三疟的所见。",scope="少阴三疟")
_seen("03G.39@7,8","气逆欲呕","下焦六十二条注取本次欲呕，不要求已呕。",scope="厥阴三疟")
_seen("03H.26@2","肠腻滑下","第六十九条注以之解释下焦不固，不能由下焦不固倒推。",scope="久痢伤肾")
_seen("03H.10@2","小便不通","久痢支小便不通释阴液涸，不代替中焦列举的其他辨因。",scope="久痢")
_seen("03H.10@3","厌食欲呕","久痢支同诊厌食欲呕，欲呕非已呕。",scope="久痢")
_seen("03H.22@2","肛坠尻酸","久痢阴伤气陷之肛坠尻酸，不能只取肛坠。","阴伤气陷",scope="久痢")
_seen("03H.57@3","积少痛缓","第七十六条注说明噤口痢这一支，非任意痛缓。",scope="噤口痢")
_seen("03H.57@4","舌白","第七十六条噤口痢注以舌白辨无热，保留本证不渴，非见白苔即无热。","不渴",scope="噤口痢")
_seen("03F.55@6","胁下偏痛","下焦五十三条寒疝支解释胁下偏痛。",scope="寒疝")
_seen("03F.55@7","发热","下焦五十三条寒疝发热，不能用霍乱发热替代。",scope="寒疝")
_seen("02G.2@33","四肢拘急","中焦五十一条注解释霍乱吐利汗出支，未说一切拘急均脾阳不荣。","吐利汗出",scope="霍乱")
_seen("02G.2@31","发热","同一霍乱吐利汗出支发热者浮阳在外。","吐利汗出",scope="霍乱")
_seen("02G.2@30","汗出","霍乱吐利而汗出方有此释，未把发汗法当成汗出。","吐利",scope="霍乱")
_seen("02G.15@3","转筋","中焦五十二条注解释霍乱兼转筋，病种不省。",scope="霍乱")
_seen("02G.15@9","寒甚脉紧","中焦五十二条再加附子支，须霍乱兼转筋。","兼转筋",scope="霍乱")
_seen("02K.2@2","舌白脘闷","中焦八十五条湿疟注首句承舌白脘闷，与寒起四末、渴喜热饮合参。","寒起四末","渴喜热饮")
_seen("02K.2@3","寒起四末","本条湿疟寒起四末兼舌白脘闷、渴喜热饮，非一切寒起四末。","舌白脘闷","渴喜热饮")
_seen("02K.10@13,15,16","小便短","八十七条注解释欲作滞下的小便短。",scope="欲作滞下")
_seen("02K.48@2,4,5","自利","本条甚承自利不渴，另须各自所列的甚或病甚。","不渴")
_seen("01F.3@4","胸闷不饥","上焦四十三条注以胸闷不饥说明湿闭清阳，限该条证候。","头痛恶寒","身重疼痛","舌白不渴","脉弦细而濡","面色淡黄","午后身热")
_seen("01A.11@5","两寸独大","上焦第三条注直释两寸独大。另一脉支不能替代。")
_seen("01A.11@6,7","尺肤热","上焦第三条注承本次尺肤热，非尺部脉热。")
_seen("01A.11@29,30,31","午后热甚","上焦第三条注承午后热甚，与仅午后身热分开。")
_seen("01D.42@1","夜寐不安","手厥阴暑温条本次夜寐不安。",scope="手厥阴暑温")
_seen("01D.42@3","时有谵语","手厥阴暑温条时有谵语，未并作下条时时谵语。",scope="手厥阴暑温")
_seen("01D.42@6,7","目常开不闭","手厥阴暑温条目常开不闭，不能据一次睁眼替代。",scope="手厥阴暑温")
_seen("03A.27@1,2,3","下后","下焦九条注下后承同次先行下法。法当数日不便是常态，今反溏而频数为本支所见，两者不作同诊实见。")
_seen("02B.15@2","下后汗出","中焦十二条注限下后邪解汗出，未从下后或发汗建议补汗出。","邪解")
_seen("05B.2@43,44","腹痛","产后瘀血实证以本次腹痛且痛处拒按辨轻重，不移作其他腹痛。","瘀血",scope="产后")
_seen("05B.4@43,44","腹痛","产后篇本段分别按腹痛拒按与喜按辨治。",scope="产后")
_scope("产后","01I.42@1 05A.11@20,22 05C.6@12,13 05C.8@16 05C.12@34","产后指本次分娩后的病程，不能用孕中、劳伤或仅曾经生育代替。")
_scope("孕妇","02G.34@10","孕妇禁例限当前妊娠，不从既往妊娠推得。")
_scope("邪入心包","01F.7@1,2 06B.17@8,9,10,11","湿温例所举邪入心包为辨证病势，清宫汤加减另据各支。")
_scope("燥气延入下焦","01I.26@2","本条燥气延入下焦承上，不能只凭癥字转用。")

# 词形相同而取证有别者留存。审查分组本身不产生任何推导。
HELD={
 "病、温、寒、热、燥、厥":"原病篇与卷四或释病名、词义，或论外邪偏胜。见寒热、晕厥不能替代这些题域。",
 "男女、儿母、酒客":"生长年龄、父母禀赋及作者泛论不同于本次受诊者的性别、年龄与饮食史。",
 "医籍、方药、经脉":"所举方名、制方理由、药性和经脉论述不证明服药史、脉诊或现症。",
 "咳、呕、舌黄、耳聋、头痛、面赤、脉弦、发热":"跨篇有不同背景。咳在上焦第三条释肺气郁，桑菊饮条释热伤肺络。无两条各自背景时不借裸词接续。",
 "心痛、腹痛、下血、疼痛轻重":"寒客心胸与阴维病心痛不同；无辨因与时点不通借。腹痛按诊须限同一痛处。下血有寒湿、热湿之辨。",
 "汗出、汗多、误汗、再下":"自汗、发汗、误汗分开。加药须有方本，再下须有前次行下，治法判断不充实际病史。",
 "形似伤寒、如伤寒太阳证、清窍不利":"比拟及列举不把每个例示症状都断成当次事实。伤燥不痛所指仍未定。",
 "有汗为柔痉与柔痉有汗":"寒痉分诊与卷六举例不同。不据柔痉之名倒推个体汗候。",
 "脉浮、脉浮洪、脉弦迟":"脉浮另按专表。脉浮洪在太阴温病与下后无汗支仍需核对其他证候。脉弦迟不得拆成同人所有诊次均弦且迟。",
 "愈后与解后、欲作滞下与滞下":"病程原词不相代。欲作明确未遂，解后、愈后未定同一观察时刻。",
 "利与滞、瘀血与蓄血":"俗称、症状、病类及所辨病机不等同，不按一个字作全书等价。",
 "风温、暑温、湿温、温疟":"原为吴氏分类的保留 class。所引异家病类及方题不能替代。"
}

_AFTER="WB02D.13@7"
_LOCAL=set(_keys("02F.32@4 03G.34@17 03H.26@2 03H.10@2,3 03H.22@2 03H.57@3,4"))
BASIS[_AFTER]="中焦第三十三条注承阳明温病下后，病势有别，存阴退热之论仍须排除所列邪气复聚等证。不能只给下后。"


def bind(loc,it,out):
    k=it["id"]
    if k not in BASIS:return out
    a=out.setdefault("bind",{})
    why=BASIS[k]
    if why not in out.get("basis",""):out["basis"]=out.get("basis","")+why
    if k in BIND:
        require(out.get("subject",it["subject"])==BIND[k],k)
        a.setdefault("scope","episode")
    if k in _ADD:
        old=out.get("guard",["and",*out.get("conditions",it["conditions"])])
        terms=old[1:] if old[0]=="and" else [old]
        out["guard"]=["and",*terms,*(w for w in _ADD[k] if w not in terms)]
        # 注所解释的本次观察不因此升为所有病证的通则。
        if not it["conditions"] and not it["exceptions"] and not it["time"] and it["mode"] not in ("宜","禁","可"):
            out.setdefault("quantifier","unspecified" if k in _LOCAL else "instance")
    if k==_AFTER:
        require("下後邪氣復聚，大熱大渴，面正赤，脈躁甚，不在此例" in loc["text"] and
                it["exceptions"]==["邪气复聚大热大渴面正赤脉躁甚"],k)
        out.update(subject="阳明温病",guard=["and","下后"])
        a.update(patient_class="阳明温病",shared_course=True,antecedents=["WB02D.12@1","WB02D.12@3"])
    if k in ("WB03A.27@1","WB03A.27@2","WB03A.27@3"):
        require("下後法當數日不大便，今反溏而頻數" in loc["text"],k)
        a.update(shared_course=True,antecedents=["WB03A.26@1","WB03A.26@2"])
        if k.endswith("@1"):
            out.update(strength="expected")
            a.update(observed=None)
        else:
            out["guard"]=["and",["or","便溏频数",["and","大便溏甚","周十二时三四行"]]]
            if k.endswith("@2"):out["quantifier"]="unspecified"
    return out


def verify(g,research):
    from global_math import freeze,normal_forms
    from global_program import norm,sign
    p=g["program"]
    refs=g["citations"]
    source={it["id"]:(loc,it) for loc in research["locations"] if loc["book"]=="温病条辨"
            for it in loc["items"] if it["id"] in BASIS}
    require(source.keys()==BASIS.keys(),"吴氏主体及条件回指")
    def read(k):return g["formulae"][refs[k]["formula"]]
    def bodies(k):
        return [{(freeze(p["atoms"][abs(x)]),x>0) for x in body} for j in refs[k].get("laws",())
                for body,_,role,src in [p["laws"][j]] if role in ("direct","existence","record") and src[k]&4]
    for k,(loc,it) in source.items():
        require(it["quote"]==loc["text"][it["start"]:it["end"]] and it["quote"] and BASIS[k],k)
        f=read(k)
        rows=bodies(k)
        require(rows,k)
        if k in BIND:
            require(f["subject"][1]==BIND[k] and all(sign(BIND[k]) in row for row in rows),k)
        if k in CLASS_CONDITIONS:
            for word in CLASS_CONDITIONS[k]:
                expected={v for tree,invert in ((f["when"],False),(f["unless"],True))
                          for branch in normal_forms(tree,invert) for t,v in branch if t==word}
                require(expected and {v for row in rows for atom,v in row if atom==("class","WB",word)}==expected,k)
                require(all(sign(word)[0] not in {atom for atom,_ in row} for row in rows),k)
                if word in f["unless"][1:]:
                    require(all((("class","WB",word),False) in row for row in rows),k)
        if k in CONDITIONS:
            for word in CONDITIONS[k]:
                polarity={v for tree,invert in ((f["when"],False),(f["unless"],True))
                          for branch in normal_forms(tree,invert) for t,v in branch if t==word}
                mapped=("scope",norm(word))
                require(polarity and {v for row in rows for atom,v in row if atom==mapped}==polarity,k)
                require(all(sign(word)[0] not in {atom for atom,_ in row} for row in rows),k)
                if f["subject"][1]==word:require(all((mapped,True) in row for row in rows),k)
    require(all(refs[f"WB04C.8@{n}"]["use"]=="report" for n in range(19,24)),"气复浮肿自述层")
    require("WB00B.33@18" not in CLASS_CONDITIONS and
            all((("class","WB","湿温"),False) in row and (("class","WB","暑温"),False) in row
                for row in bodies("WB01D.17@8")),"暑温湿温例外")
    # 只给题域、只给脉迟、只有脉迟与解后，均不得越过足太阴寒湿的前件。
    pulse=sign("脉迟")
    cold=(("scope","足太阴寒湿"),True)
    for k in ("WB02F.32@3","WB02F.32@4"):
        row,=bodies(k)
        require({cold,pulse}<=row and not row<={pulse,(("scope","温病解后"),True)},k)
    for k in ("WB03A.27@2","WB03A.27@3"):
        rows=bodies(k)
        require(len(rows)==2 and all(sign("下后") in row and len(row)>1 for row in rows) and
                any({sign("大便溏甚"),sign("周十二时三四行")}<=row for row in rows),k)
    require(read("WB03A.27@1")["strength"]=="expected" and
            all(sign("下后") in row and (("class","WB","阳明温病"),True) in row and
                sign("邪气复聚大热大渴面正赤脉躁甚",False) in row for row in bodies(_AFTER)),_AFTER)


# 限吴氏本人的分类用法。上焦第四条、中焦首条、下焦首条已有专门接法。
# 原病篇“既得溫熱之陽病”在阴阳对举中可为泛称，不取上焦第一条九分法。
CLASS_CONDITIONS={}
def _class_terms(spec,terms,reason):
    for k in _keys(spec):
        require(k not in CLASS_CONDITIONS and not set(terms)&set(CONDITIONS.get(k,[])),k)
        CLASS_CONDITIONS[k]=terms
        BASIS[k]=BASIS.get(k,"")+reason


_class_terms("01A.20@20,22",["温疫"],"银翘散方论中吴氏评论达原饮施于温疫病者，承上焦第一条温疫。此处限吴氏评语，不替吴又可改定病类。")
_class_terms("01D.12@1",["湿温"],"第二十四条注下文湿温论中另说辛温，故湿温按本书病类作例外。暑病仍用原名，未径改为暑温。")
_class_terms("01D.17@8,9,10",["暑温","湿温"],"暑温第二十五条注若暑温、湿温则又不然，两项均须明排。不把此处转折移到银翘散方论。")
_class_terms("02B.13@13",["湿温"],"中焦评张、喻甘温辛热法为湿温有可用之处，仍要兼苦泄淡渗，未称一律可用。")
_class_terms("02B.30@4",["湿温"],"中焦评吴又可治燥之法，吴氏另指湿温门中不禁。仅作本句例外。")
_class_terms("02D.18@1",["温毒"],"中焦三十六条将温毒与斑疹、温痘、温疮并举。依 WBC.yellow 保留发黄与神昏谵语两条件，未把四类并为同义。")
_class_terms("03E.23@4,5,6",["湿温"],"下焦四十一条并列伏暑、湿温。前者取伏暑题域，后者取吴氏湿温，均另辨胁痛和寒热。")
_class_terms("04C.8@9,10",["风温","温热"],"卷四风温、温热气复论据篇题及若温热大伤阴气之后辨气复浮肿。仲景风水皮水及吴又可之说不在本句。")
_class_terms("04C.8@19,20,21,22,23",["风温","温热","暑温","湿温"],"吴氏余治是证一段承本篇风温、温热，末句明排暑温、湿温。限作者自述，不作普遍疗效。")
_class_terms("06A.9@44",["湿温"],"儿科用药论惟湿温门中指本书湿温一门，苦寒与辛淡合用，不推一切患儿宜苦寒。")
HELD["温热之阳病"]="原病篇老人婴儿条以阳病对腹满之阴病，无从限定为春末夏初一类温热。"
