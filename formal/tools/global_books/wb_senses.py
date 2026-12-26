"""《温病条辨》同名主体的适用域。保留病类、经脉、脏象、气运、药味和具体用药的分别。"""
from global_ledger import require

# 只在已核同一主语的范围替换。此处的“经”不说明该经正在受病。
BIND={}
_NOTES={}
_HELD={}


def _put(term,entries):
    for row in entries.strip().splitlines():
        parts,why=row.split(maxsplit=1)
        for part in parts.split("/"):
            loc,indices=part.split("@")
            for n in indices.split(","):
                k="WB"+loc+"@"+n
                require(k not in _NOTES,k)
                _NOTES[k]=why
                if term is None:_HELD[k]=why
                else:BIND[k]=tuple(term.split())


_put("channel 太阳","""
00B.33@37 前称手太阳与足太阳交于颧，太阳属水承两太阳之总称。不能用它指定单独的手经或足经。
""")
_put("channel 厥阴","""
00B.33@40 与厥阴脉争见，论厥阴属木，未指定手足。
""")
_put("channel 少阳","""
00B.33@48 颊前两少阳交，少阳属相火承二经。
01C.36@10 少阳主相火紧接少阴少阳之脉皆循喉咙。
02J.47@1 本条注明言伤寒、疟同在少阳一经，但另说受邪之源不同，取同经而不推同方。
""")
_put("channel 少阴","""
00B.33@50/01C.36@9 争见或循喉咙的少阴脉与君火相联。未单指心或肾。
03C.28@7 柯氏所论少阴脉循喉咙，保留引述，未倒推所有咽痛均为少阴病。
""")
_put("channel 手 太阳","00B.33@35 明言手太阳循行，与足太阳相交而不相等。")
_put("channel 手 少阳","00B.33@45 明言手少阳出耳前，交足少阳。")
_put("channel 手 厥阴","00C.5@8 承手厥阴心包病，肝热争是前提。")
_put("channel 足 厥阴","00C.5@17 本脏指肝，所刺足厥阴。")
_put("channel 足 少阳","00C.5@18 刺足厥阴、少阳并举，少阳为厥阴之腑。")
_put("channel 足 太阳","""
00C.14@5,10 肾热病注以过腨、下项的太阳脉解释病候，兼言脏病移腑，取足太阳。
04B.11@14,15,16 足太阳喻大门、由外统内、主营卫阴阳，与下文手太阴对举。
""")
_put("channel 手 太阴","""
01A.8@26 始手太阴后接太阴金也，此处以肺经为论。
01A.12@1,2 承上焦第二条始手太阴、第三条肺主卫和咳候。只明确手经；温病类别、初起、风寒、口渴和四项例外仍按各自原条件。
04B.11@17,18,19,20,21 手太阴为华盖，与足太阳对举，二者都主营卫阴阳而非同经。
06C.6@31 太阴本燥标湿紧接温暑伤手太阴、火克金。限手太阴肺经，不能写作所有太阴的气运常数。
""")
_put("site 膀胱 太阳","01A.8@4,38 论足太阳膀胱属水，太阳阳腑承前。未称所有太阳病俱病膀胱。")
_put("site 小肠 太阳","01D.6@3,4 张石顽所说手太阳小肠属火并上应心包，与足太阳膀胱分开。")
_put("site 肺 太阴","01A.8@51 太阴阴脏承肺与手太阴经，勿把这里的脏名和本篇太阴病同时触发。")
_put("site 脾 太阴","02J.5@20 太阴阴土承温散脾中寒湿，末言适合其脏腑之宜。")
_put("site 胃 阳明","""
00C.10@14 脾病胃不能独治下说阳明主约束，限胃与脾相对的脏腑语境。
01G.8@4 温疟注重胃气，明说阳明于脏象为阳土，与下一项气运区分。
02A.5@2 阳明如市紧接胃为十二经之海。比拟不等于疾病诊断。
02J.5@18 疮家湿疟注阳明阳土与太阴阴土对举，末句点明脏腑。
03A.4@2 温邪久羁中焦，阳明阳土与少阴癸水相对，另辨胃中结粪。
03H.41@4 厥阴久痢论木犯阳明，阳明腑与肝为刚脏对举。
""")
_put("site 肾 少阴","03A.18@2 热邪深入条自注以少阴藏精、乙癸同源解释复脉，取肾的所藏。并非药材功效。")
_put("site 肝 厥阴","03A.18@3 二经与乙癸同源承下焦肝肾，保留少阴精足的前提方向。")
_put("site 脏象 少阴","06D.2@19,20 明列人身少阴所辖心与肾两脏，不令任一单脏指代两项。")
_put("movement 太阳","""
01I.2@37,38 正化对化、标本和司天同段，太阳本寒标热与对化为火均为气化陈述。
06C.6@20,22,23,24 此处论寒水之本与标热之阳。寒邪内合、仅存寒水及否定语气仍分别取本项限定。
""")
_put("movement 阳明","""
01G.8@5/02E.16@7 明说气运为燥金、气运属金色白，不是给患者增加阳明病名。
01I.2@8 阳明本燥标阳在正化、对化之论。
01I.6@9,10/01I.56@16,17 阳明之上燥气治之、中见太阴、从中均属标本中气，引用处保留来源。
04B.13@8 引素问阳明所至为清劲，只就所至之气立论。
""")
_put("movement 太阴","02F.11@1 经谓太阴所至发为䐜胀，所至者为气，不能由太阴病名直接取得。")
_put("calendar 少阳","04B.2@4 初春余寒未消、风温属少阳之气，紧承厥阴指次序。")
_put("movement 厥阴","04B.2@5 厥阴根乎寒水说气的所本，不能用作肝病起点。")
_put("class SH 阳明","02A.4@2 吴瑭称伤寒论谓，所转述是阳明病。只是引说，宋本第48条二阳并病与第206条用语各异。")
_put("class SH 太阳","01A.13@2,3 引仲景太阳病名下的温病说，吴氏所引桂枝汤不据此回写宋本第6条。")

# 先看是否确在说味。个别物、配伍与误用后果均不能由泛称苦味直接取得。
_put("taste 苦","""
02D.9@3/03I.3@25,26,27/04C.6@5,6/06A.9@24,35,36 所说苦能泻、渗湿、先入心、化燥属苦味，由明指苦味的用语回指。无从直接推出任何一味药已经致病。
""")
_put("taste 甘","03A.10@2,3/03I.3@24 甘能益气、凡甘皆补、凡甘能补，论甘味，不把具体处方一概称为补方。")
_put("taste 辛","03F.42@29 所引内经辛能润为味义，不能以此单独证明饮咳兼症或辛药可用。")
_put("taste 水仙花 苦","01C.41@5,9 水仙花味苦微辛、寒滑无毒。底本升火与校读降火改变所述作用，不改变药物与味。")
_put("taste 水仙花 辛","01C.41@6 同物微辛一面，未把苦、辛、寒、滑四项等同。")
_put("taste 皂荚 辛","03G.3@33 承皂荚辛咸性燥。辛为所列一味，不把燥性当作辛味。")
_put("taste 茵陈白芷汤 辛","03H.2@6 酒客久痢方论说风药之辛，未单独指定某一药味的剂量。")
_put("taste 茵陈白芷汤 苦","03H.2@7 同方佐以苦味入肠，渗湿清热是本段所取作用，不能据此转用整方。")
_put("exposure 温热恣用苦寒","04C.6@8,9,10,11 前有温热先用辛温而不衰，继而恣用大队苦寒、愈服愈燥、燥气化火。齿、舌、唇的结果不从单一苦味取得。")
_put("exposure 小儿重用苦寒","06A.9@37,38 儿科重用苦寒的叙述。直致痉厥而死者有之不改为必死。")
_put(None,"""
01C.6@3 阳明主肌肉见化斑汤论，不能唯一判为手足哪一经，亦非说所有阳明温病皆发斑。
02A.4@25 两阳合明是释名。虽在中焦首条注，不能仅凭释名赋患者阳明温病或仲景阳明病。
02J.5@19,21 疮家湿疟方论，清阳明热湿、温散脾中寒湿各有配伍。仅据胃或脾的部位标签不应触发本方取法。
03E.29@20,24 苦寒、苦咸寒治法中分别说苦从火化和苦从火味。味义明，所评寒热治法是否能外推一切苦味未定。
02A.4@1 阳明之脉荣于面，手足两阳明均须辨，不能以本句擅定一经。
02E.16@9 阳明之药多兼走肺，含药类、兼走及频度，不是肺与阳明同一。
03E.16@2 王晋三来复丹方论以易象说少阳生气所出，保留引说，不由此判胆病或历法。
01A.13@1 如太阳证只是所引的相似表现，不凭相似取得太阳病。
01D.35@1/01D.36@4 两太阴暑温兼足太阴湿土。一个手经标签或一个足经标签均不足以单独表示两者。
02F.19@5 两太阴同气在本条有向解释中作条件，不能取作手足两经无条件等同。
02D.9@4 服之不应、愈化愈燥另有用药经过，不能只凭苦味触发。
06A.9@3,5,44,45 苦寒药与苦味有别。小儿、湿温合用辛淡、燥火三处不能即凭一个味名转用。
01B.8@4 微苦含程度限定，不由苦味反推微苦。
00B.6@31 苦心力学形容用功。
00C.14@9 苦渴数饮说患者受渴所苦，与药味无关。
06D.14@32 疾苦说患儿所受之苦。
03C.41@8,9,10,11 王晋三引文中苦酒为所用之物，不可拆取苦字作为本项的味断言。
""")

# 此表是已在主模型分开的病名与回指依据，不注册第二套标签。
_LINKS={
    "WB01A.7@2":"始手太阴限于起病经脉，不保证当前仍只在上焦。",
    "WB01A.10@1":"本书太阴之病以脉候等命名温病，不能从温病一名反推全部证。",
    "WB01B.38@1":"本书太阴病取二三日、无中焦证等，不能从太阴经自动得到方证。",
    "WB01C.41@3":"水仙花味苦微辛，苦与辛分别列入同一物的味。",
    "WB01C.41@4":"寒滑无毒另论，不能由苦反推寒。",
    "WB01D.36@2":"吴氏释两太阴为兼足太阴湿土。",
    "WB02A.3@1":"传至中焦是病位判断。",
    "WB02A.3@2":"同条阳明温病为吴氏病名，不能直接移为伤寒论阳明。",
    "WB02A.5@1":"问者提足经，不能将问句本身当作已作的诊断。",
    "WB02J.4@1":"疮家湿疟忌发散，不能泛作部位所指。",
    "WB02J.4@2":"湿疟本方需疮家湿疟，不随阳明或太阴部位流转。",
    "WB03G.3@29":"皂荚味辛咸而性燥，不能据其味将燥性移给水仙花。",
    "WB03A.8@4":"脏之所藏，另与下焦藏精对读。",
    "WB03A.18@5":"少阴厥阴用复脉，以乙癸同源作解释。",
    "WB03I.3@7":"下焦秋燥条明言乙癸同源，故肝肾并称。",
    "WB04C.6@2":"恣用苦寒的前文叙述。",
    "WB06A.9@2":"论儿科重用苦寒的原由，保留吴氏所评层次。",
    "SH05A.7@1":"宋本伤寒论第6条所给温病判断，未在本句给桂枝汤。",
    "SH06A.42@7":"宋本第48条设面色缘缘正赤，属二阳并病语境。",
    "SH08A.4@1":"宋本第180条胃家实。释义方向另核，不能仅凭部位同名搬用。",
    "SH08B.21@1":"宋本第206条阳明病面合色赤，不能按字面相近改写第48条。",
    "SH10.3@1":"宋本第273条太阴之为病，所列脾胃证候与吴氏上焦太阴分开。",
}


def _flavours(research):
    cross={"SW74D.25@4","SW21.37@4","SW21.42@6","LS60.18@9","LS78.7@43","WB06A.9@35"}
    data={}
    for v in research["locations"]:
        for x in v["items"]:
            if x["id"] not in cross:continue
            require(x["subject"]=="苦" and x["quote"]==v["text"][x["start"]:x["end"]],x["id"])
            data[x["id"]]=dict(book=v["book"],chapter=v["chapter"],clause=v["clause"],line=v["line"],
                               quote=x["quote"],relation=x["relation"],target=x["object"])
    require(data.keys()==cross,"五味对读")
    destinations={r:sorted({x["target"] for x in data.values() if x["relation"]==r})
                  for r in ("入","先入","走")}
    return dict(sources=data,destinations=destinations,
        scope="儿科用药论与至真要大论同说苦先入心。只可对读这一方向，不得以入代走。若另设所有走向相同且唯一，骨与血仍然无法同取。",
        material=dict(water_narcissus=dict(taste=["苦","微辛"],other=["寒","滑","无毒"]),
                      soap_pod=dict(taste=["辛","咸"],other=["燥"])),
        limit="具体药物有某味只给该物的属性，不由味名倒推出物名、药性、制法或误用经历。")


def _tests(read):
    from global_books.wb_limits import _case_valid,_refuted
    # 固定初起及明排例外，只改经脉与脏象是否混用。另撤一项例外检查假阴性。
    k="WB01A.12@1"
    f=read(k)
    def calls(key,classes,facts,no,flatten):
        own=(key[-1]==BIND[k][-1]) if flatten else key==BIND[k]
        return own and any(t in classes for t in f["args"]["classes"]) and _case_valid(
            f["when"],facts,no) and _refuted(f["unless"],facts,no)
    tests=[]
    for source in ("WB01A.8@26","WB02J.5@20","WB02F.11@1","SH10.3@1"):
        key=BIND[source] if source in BIND else ("class","SH","太阴")
        tests.append(dict(origin=source,subject=list(key),onset=True,
            issued=[calls(key,["风温"],["恶风寒"],f["unless"][1:],force) for force in (False,True)]))
    for classes,yes,no in (([],["恶风寒"],f["unless"][1:]),(["风温"],[],f["unless"][1:]),
                           (["风温"],["恶风寒"],f["unless"][1:-1])):
        require(not calls(BIND[k],classes,yes,no,False),"限定或例外遗漏")
    # 同人允许多种分类。表内未提供对方病名，不自动推出也不自动否定。
    g=read("WB02A.3@2")
    diagnoses=[]
    for extra in (False,True):
        for remove in (False,True):
            yes=g["when"][1:-1] if remove else g["when"][1:]
            no=g["unless"][1:]
            got=_case_valid(g["when"],yes,no) and _refuted(g["unless"],yes,no)
            diagnoses.append(dict(positive=yes,excluded=no,wb_warm=True,wb_yangming=got,
                sh_yangming_given=extra,sh_yangming_supported=extra,
                if_names_identified=extra or got))
    # 在同一味名上查询所许可的主体入口。仅查范围，不把“有之”读成某位患儿已经发病。
    targets=["WB03I.3@26","WB01C.41@5","WB03H.2@7","WB04C.6@8","WB06A.9@38"]
    taste=[]
    for src in ("WB02D.9@3","WB01C.41@5","WB03H.2@7","WB04C.6@8","WB06A.9@38"):
        taste.append(dict(source=src,same_subject=[t for t in targets if BIND[t]==BIND[src]],
                          if_bitter_only=[t for t in targets if read(t)["subject"][1]=="苦"]))
    return dict(guizhi=tests,yangming=diagnoses,taste=taste,
        directions=["初起、风温、恶风寒、四项例外已逐一排除。比较按义项选取与只保留太阴二字的两种入口。",
            "同人已有温病，另给中焦首条全部证候或撤去日晡加重。另一书病名未给表示未知。两名强作同义时才从阳明温病移入仲景阳明。",
            "口苦、苦渴和疾苦不在药味入口。苦味作单一通用索引会错取具体方药及误用情境；按味检索不等于可互推主治。"])


def generate(research,read,overrides):
    refs={**_NOTES,**_LINKS}
    rows={}
    for v in research["locations"]:
        if v["book"] not in ("温病条辨","伤寒论"):continue
        for x in v["items"]:
            k=x["id"]
            if k not in refs:continue
            f=read(k)
            require(v["text"][x["start"]:x["end"]]==x["quote"] and x["quote"],k)
            rows[k]=dict(book=v["book"],chapter=v["chapter"],clause=v["clause"],line=v["line"],
                         layer=x["layer"],speaker=x["speaker"],quote=x["quote"],basis=refs[k],
                         subject=f["subject"],mode=f["mode"],object=f["object"],when=f["when"],
                         status="binding" if k in BIND else "held" if k in _HELD else "reference")
    require(rows.keys()==refs.keys(),["温病义项引文缺失",sorted(refs.keys()-rows.keys())])
    return dict(bindings={k:list(t) for k,t in BIND.items()},items=rows,
                tests=_tests(read),flavours=_flavours(research),
                variants={name:f["object"] for name,f in overrides.get("WB01C.41@5",{}).items()},
                limit="只对同义主体共用入口。引文仍限所署来源，方后仅说本方，时点和兼证均独立保留。未定处不从相同字形取得患者分类、已用药或治疗结论。")


def verify(research,read,overrides,data):
    require(data==generate(research,read,overrides),"温病主体义项读回不符")
    for k,token in BIND.items():
        for form in overrides.get(k,{}).values():
            require(form["subject"]==read(k)["subject"],k)
        require(token[0] in ("site","channel","movement","calendar","class","taste","exposure"),k)
    for k in ("WB03A.8@4","WB03A.18@2"):
        f=read(k)
        require(f["relation"]=="藏" and f["predicate"]=="property" and f["object"]==["entity","精"]
                and f["subject"][0]!="remedy" and f["args"]["stored"]=="精"
                and "material" not in f["args"] and "role" not in f["args"],k)
    require(read("WB03A.18@2")["subject"]==["organ","肾"] and
            read("WB03A.18@2")["args"]["source_term_text"]=="少阴","少阴所藏与原称")
    require(BIND["WB01G.8@4"]==BIND["WB02J.5@18"]!=BIND["WB01G.8@5"]==BIND["WB02E.16@7"],"脏象与气运")
    require(read("WB01A.12@1")["time"]["phase"]=="onset" and read("WB01A.12@2")["time"] is None
            and BIND["WB01A.12@1"]==BIND["WB01A.12@2"]==("channel","手","太阴"),"上焦第四条初起范围")
    require(all(data["items"][k]["layer"]=="引文" for k in ("WB02A.4@2","WB01A.13@2","WB01A.13@3")),
            "转引不能改作正文")
    require(read("WB01C.41@5")["object"][1]=="降火败毒" and
            data["variants"]["original"][1]=="升火败毒" and read("WB06A.9@38")["strength"]=="possible","异读和或有")
    tests=data["tests"]
    require([a["issued"] for a in tests["guizhi"]]==[[True,True]]+[[False,True]]*3,"太阴误合")
    require([(a["wb_yangming"],a["sh_yangming_supported"],a["if_names_identified"]) for a in tests["yangming"]]
            ==[(True,False,True),(False,False,False),(True,True,True),(False,True,True)],"两书阳明")
    require(all(len(a["same_subject"])==1 and len(a["if_bitter_only"])==5 for a in tests["taste"]),
            "苦味与用药误合")
    routes=data["flavours"]["destinations"]
    require(routes["入"]==routes["先入"]==["心"] and set(routes["走"])=={"骨","血"},"保留入与走的分别")
    require(read("WB01C.41@3")["object"][1]=="苦微辛" and read("WB01C.41@4")["object"][1]=="寒滑无毒"
            and read("WB03G.3@29")["object"][1]=="辛咸性燥" and
            BIND["WB01C.41@6"]!=BIND["WB03G.3@33"],"水仙花和皂荚不能由辛味互代")
