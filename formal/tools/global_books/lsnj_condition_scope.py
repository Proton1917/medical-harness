"""分开观察的对象，不给未明所指的痛、寒或热增定解剖位置。"""
from global_ledger import require


# 每一组保留正文语境。受事取可共享的对象名，不使用分项编号。
# 同一谓词没有按对象另建，已有部位词及已分明否的耳痛等不在此重写。
_ROWS=(
    ("LS47.26","13","痛","condition","痛痹","緊則為痛痹","紧痛承上文痛痹，不把人迎当作痛处。"),
    ("LS13.11","16","痛甚","sinew","手太阴之筋","其病當所過者支轉筋，痛甚成息賁","痛甚承本筋所过。"),
    ("NJ57.17","4","痛甚","site","心","其痛甚，但在心，手足青者","限本次心痛，仍另需但在心、手足青。"),
    ("LS19.40","15","日作","condition","头痛","頭痛不可刺者，大痹為惡，日作者","日作承此次头痛，仍需大痹为恶。"),
    ("LS26.3","7 8","间日作 日作","condition","疟","瘧不渴，間日而作，取足陽明。渴而日作","疟发频次不可改作头痛频次。"),
    ("LS01.10","23 24","在内 在外","condition","疾高","疾高而內者","内外承疾高。"),
    ("LS13.6","17 18 24","在内 在外","sinew","足少阴之筋","在外者，不能俛，在內者，不能仰","内外承本筋之病，内候及下文治法共用。"),
    ("NJ42.15","11","在内","condition","热病","熱病在內","在内所指是热病。"),
    ("LS13.4","32 33","急 热","sinew","足阳明之筋","急者，目不合，熱則筋縱，目不開","目候承本筋病，保留其病前提。"),
    ("LS13.4","34 35","寒 热","sinew","颊筋","頰筋有寒，則急引頰移口，有熱則筋弛","颊筋寒热分支相承。"),
    ("LS13.15","18 19","寒 热","condition","经筋病","經筋之病，寒則反折筋急，熱則筋弛縱","泛言经筋病，未指定哪一经。"),
    ("LS19.38","2 3","寒 热","condition","气满胸中喘息","氣滿胸中喘息","寒热承当条所辨病候，非任一部位寒热。"),
    ("LS19.12","6 7 8 9 10","气盛","condition","邪在小肠","邪在小腸者","本段五项均承小肠邪气。"),
    ("LS19.9","2 3","盛 虚","condition","肠中不便","腸中不便，取三里，盛寫之，虛補之","据《类经》，邪盛、正虚均就本证而言。"),
    ("LS19.26","8 9","盛 虚","pulse","上齿龋所候脉","方病之時，其脈盛，盛則寫之，虛則補之","据《类经》承方病之时所察之脉，不另断经名。"),
    ("LS19.33","13 14","盛 不盛","pulse","狂始发所察血脉","視之盛者，皆取之，不盛，釋之也","马莳释为本次所察血脉。未察不作不盛。"),
    ("LS71.11","38 39 40","盛 虚 不盛不虚","axis","阴阳邪正","視其邪正，安容儀，審有餘不足","所审为阴阳邪正，原合词不拆。"),
    ("LS01.16","34 35","实 虚","collateral","三焦之别","入絡膀胱，約下焦，實則閉癃，虛則遺溺","承三焦之别络。"),
    ("LS10.41","1 2","实 虚","collateral","十五络","凡此十五絡者，實則必見，虛則必下","十五络总说，不倒推某一络已有虚实。"),
    ("LS08.6","3 4","虚 实","condition","肝气","肝氣虛則恐，實則怒","虚实承肝气。"),
    ("LS08.6","7 8 9","虚 实","condition","脾气","脾氣虛則四肢不用，五藏不安，實則腹脹","脾气虚兼列两项。"),
    ("LS08.6","12 13","虚 实","condition","心气","心氣虛則悲，實則笑不休","虚实承心气。"),
    ("LS08.6","16 17","虚 实","condition","肺气","肺氣虛則鼻塞不利少氣，實則喘喝胸盈仰息","虚实承肺气。"),
    ("LS08.6","20 21","虚 实","condition","肾气","腎氣虛則厥，實則脹，五藏不安","虚实承肾气。"),
    ("LS13.18","5 6","过 不满","measure","缺盆下至𩩲𩨗","缺盆以下至𩩲𩨗，長九寸","比较本段九寸。"),
    ("LS13.18","8 9","过 不及","measure","𩩲𩨗下至天枢","𩩲𩨗以下至天樞，長八寸","比较本段八寸。"),
    ("LS13.18","11 12","过 不满","measure","天枢下至横骨","天樞以下至橫骨，長六寸半","比较本段六寸半。"),
    ("LS13.22","2 3","浮 坚 明 大 细而沉","site","经脉","視其經脈之在於身也","所见属于经脉。浮坚、明大仍各成一对，不作切脉或痈形。"),
    ("LS81.3","32 40","赤 坚 不溃","lesion","腋下痈","發於腋下赤堅者","两句均以腋下痈为观察对象。"),
    ("LS74.24","13 14","邪留 有热 无热","lesion","肉中结聚","有所結，中於肉，宗氣歸之，邪留而不去，有熱則化而為膿，無熱則為肉疽","有热与无热同指本处结聚。"),
    ("LS01.13","29 30","有过 无过","site","间使","行於間使，間使之道","有过与无过回指本处，不取癫疾发作时他处所见。"),
    ("LS19.31","3","有过","site","癫疾发作所察处","察其所當取之處，病至視之有過者","保留病至时所察处，未指定具体部位。"),
    ("LS08.8","35","不已","condition","阴阳俱不足","不已者，因而寫之","不已承本证，仍须复泻。"),
    ("LS19.33","30","不已","condition","新发狂","有頃已，不已，以法取之","不已承本次初治后有顷。"),
    ("LS26.3","15 16","不已 再不已","condition","衃血","衃血，取手太陽，不已，刺宛骨下，不已","连续两次不已保留各自前一步。"),
    ("LS26.5","2","不已","condition","心痛引背","心痛引背，不得息，刺足少陰，不已","保留不得息，不已承同例前次处置。"),
    ("LS08.19","25","甚","condition","厥阴终","甚則舌卷","甚承厥阴终。"),
    ("LS26.2","10","甚","condition","厥胸满面肿","厥胸滿面腫，脣漯漯，然暴言難，甚則不能言","程度指本段厥病。"),
    ("LS19.34","22","甚","condition","内闭不得溲","內閉不得溲","甚承本段，不从另一病的甚推得。"),
    ("LS66.3","8","留而不去","process","虚邪在皮肤","留而不去，則傳舍於絡脈","此步承虚邪在皮肤，不以别处留滞代替。"),
    ("LS74.23","16","留而不去","process","虚邪在皮肤","搏於皮膚之間","留承本次虚邪在皮肤，仍须本项搏于皮肤的主体。"),
    ("LS33.10","2","脉涩","pulse","寸口","脈之應於寸口，如何而脹","大、坚、涩同取寸口。"),
    ("LS47.32","17 18 19 20","代 长","pulse","examined","其脈滑大以代而長者","代、长与同次滑大相配，未指具体脉位。"),
)
# 未治的对象有明确病名，不能由另一病未治补足。保留旧读及原时间条件。
_LESIONS={5:("猛疽","猛疽不治"),46:("井疽","名曰井疽"),83:("锐疽","名曰銳疽"),
          86:("两股俱病之赤施","在兩股之內，不治"),102:("兔啮","名曰兔齧"),119:("厉痈","名曰厲癰")}
_ROWS+=tuple(("LS81.3",str(n),"不治","lesion",who,phrase,"限本条所说病灶未治，仍依原读法判后果。")
             for n,(who,phrase) in _LESIONS.items())

# 用已有脉候义项。与人迎、寸口等明确位置不通用。
_PULSE_ROWS=(
    ("LS47.31",(15,),"examined",{"脉沉":"deep","大":"large"},"病之在藏，沉而大者"),
    ("LS47.31",(16,),"examined",{"脉小":"small"},"沉而大者，易已，小為逆"),
    ("LS47.32",(17,18,19,20),"examined",{"脉滑":"slippery","大":"large"},"其脈滑大以代而長者"),
    ("LS33.10",(2,),"寸口",{"脉大":"large","脉坚":"firm"},"其脈大堅以濇者"),
)
PULSE={f"{base}@{n}":{w:("pulse_feature",site,feature) for w,feature in words.items()}
       for base,ns,site,words,_ in _PULSE_ROWS for n in ns}
_RULES={f"{base}@{n}":(words.split(),kind,who,quote,why)
        for base,ns,words,kind,who,quote,why in _ROWS for n in ns.split()}
_NEG={"LS19.33@14":{"不盛":"盛"},"LS74.24@14":{"无热":"有热"},"LS01.13@30":{"无过":"有过"}}
_TIMES={
    "LS19.26@8":dict(op="phase",phase="方病",scope="course"),
    "LS19.26@9":dict(op="phase",phase="方病",scope="course"),
    "LS19.33@30":dict(op="after",reference="新发狂初治有顷"),
    "LS26.3@15":dict(op="after",reference="取手太阳"),
    "LS26.3@16":dict(op="after",reference="刺宛骨下"),
    "LS26.5@2":dict(op="after",reference="刺足少阴"),
}


_SITES=("鱼际","大渊","大都","大白")
_AFTER={"LS19.37@73":"已泻","LS19.37@74":"已补"}
_FACE=("五色治","平博广大")
_FACE_ROWS={"LS37.2@19":("病","施刺"),"LS37.2@20":(),"LS37.2@21":(),
            "LS37.2@22":("血气有余","肌肉坚致")}
_PHYSIQUE={f"LS37.6@{n}" for n in (12,13,14)}
_CONTEXT=set(_AFTER)|set(_FACE_ROWS)|_PHYSIQUE|{"LS37.2@17","LS37.3@21"}


def _context(loc,it,out):
    k=it["id"]
    args=out["bind"]
    if k in _AFTER:
        action=_AFTER[k]
        require("取之魚際大淵大都大白，寫之則熱去，補之則汗出" in loc["text"] and
                tuple(args["sites"])==_SITES and out["guard"][-1]==action+"所列四穴",k)
        # 保留分支和马注的竞争读法，两读均须本次四处实作，不能拿建议充数。
        terms=[action+s for s in _SITES]
        out["guard"]=[*out["guard"][:-1],*terms]
        args["competing_guard"]=[*args["competing_guard"][:-1],*terms]
        args.update(scope="episode",same_episode=True,required_action=action,
                    outcome_after=action+"、".join(_SITES))
        args.setdefault("observation_bearers",{}).update({action+s:["site",s] for s in _SITES})
        args.setdefault("observation_features",{}).update({w:action for w in terms})
        out["basis"]+=" 马莳明说泻此四穴、补此四穴。按底本大渊、大白逐处核实，未改为注本用字。"
    elif k=="LS37.2@17":
        require("明堂廣大，蕃蔽見外，方壁高基，引垂居外，五色乃治" in loc["text"],k)
        args["scope"]="episode"
    elif k in _FACE_ROWS:
        require("五色乃治，平博廣大，壽中百歲。見此者，刺之必已，如是之人者" in loc["text"],k)
        # “形色皆佳”近承两项，寿数和血气特点不是先决证据。
        out.update(subject="病者",guard=["and",*_FACE,*_FACE_ROWS[k]],
                   basis="据《类经》形色皆佳，取五色治、平博广大为给足的一读。马莳另着重见此五色。"
                         "刺之必已另以本次已有病且已施刺为前提，所举体质本身不预设有病。")
        for slot in ("entity","antecedent","bearer"):
            if args.get(slot)=="此形者":args[slot]="$patient"
        args.update(same_episode=True,antecedent_ref=["LS37.2@17","LS37.2@18"])
        if k=="LS37.2@19":args["competing_guard"]=["and","五色治",*_FACE_ROWS[k]]
        if k!="LS37.2@22":args["scope"]="episode"
    elif k=="LS37.3@21":
        prev=loc["items"][19]
        require(prev["id"]=="LS37.3@20" and "如是者，雖平常殆，況加病哉" in loc["text"],k)
        out.update(guard=["and",*prev["conditions"],"加病"],
                   basis="承上项所列形候作为一组给足的例子。加病另论，不要求此时仍平常，未定部分符合的门槛。")
        args.update(antecedent_ref=prev["id"],same_course=True)
    else:
        require("廣肩，腋項肉薄，皮厚而黑色，脣臨臨然" in loc["text"] and
                it["subject"]=="黑色厚皮者",k)
        group=loc["items"][8:11]
        require(all(x["subject"]==it["subject"] and x["conditions"]==group[0]["conditions"] for x in group),k)
        out.update(guard=["and",*group[0]["conditions"]],
                   basis="按底本广肩、腋项肉薄的句读，沿用前述黑色厚皮者的三项外候。"
                         "马注作广肩腋、项肉薄。血气与取与另属所述特点，不充作每项必需条件。")
        args.update(antecedent_ref=[x["id"] for x in group],same_episode=True)
    return out


def bind(loc,it,out):
    k=it["id"]
    if k in _CONTEXT:return _context(loc,it,out)
    if k not in _RULES:return out
    words,kind,who,phrase,why=_RULES[k]
    require(phrase in loc["text"],(k,phrase))
    from global_math import normal_forms
    terms={w for b in normal_forms(out.get("guard",["and",*out.get("conditions",it["conditions"])])) for w,_ in b}
    names=set(words)&terms
    a=out.setdefault("bind",{})
    dest=a.setdefault("observation_bearers",{})
    require(names and not names&dest.keys() and not a.get("observation_bearer"),k)
    dest.update({w:[kind,who] for w in sorted(names)})
    if k in _NEG:a.setdefault("observation_negatives",{}).update(_NEG[k])
    if k in _TIMES:
        require(not out.get("time") and not it["time"],k)
        out.update(time=dict(_TIMES[k]),time_role="guard")
    out["basis"]=" ".join(filter(None,(out.get("basis"),why)))
    return out


def evidence():
    """回查本地原字，位置是存档文本的行号。"""
    from outline import FORMAL
    root=FORMAL/".lake"/"tmp"/"library"
    urls=dict(s.split("\t") for s in (root/"sources.tsv").read_text(encoding="utf-8").splitlines() if s)
    books={}
    data={}
    def cite(base,positions,book,section,line,text,basis):
        if book not in books:books[book]=(root/(book+".txt")).read_text(encoding="utf-8").splitlines()
        require(text in books[book][line-1],(book,line,text))
        for n in positions:
            data.setdefault(f"{base}@{n}",[]).append(dict(book=book,section=section,line=line,quote=text,
                                                           url=urls[book],basis=basis))
    ma="黃帝內經靈樞註證發微"
    cite("LS47.26",[13],"類經","禁服相关注",1386,"緊則為痛痹，故當取分肉。","痛痹承人迎紧，不给痛另定解剖处。")
    cite("LS19.26",[8,9],"類經","上齿龋相关注",1485,"但當於方病之時，察其盛衰而補瀉之。","同一病时察上齿龋所候脉。")
    cite("LS19.9",[2,3],"類經","四时气相关注",1526,"邪氣盛則瀉之，正氣虛則補之。","本段邪盛与正虚不是同一特征的肯否。")
    cite("LS19.33",[13,14],ma,"癫狂第二十二",914,"又必視其血脈盛者皆取之，如不盛，則釋之而不取也。","同处察盛与明言不盛。")
    cite("LS19.33",[30],ma,"癫狂第二十二",922,"有頃病當自已。如不已，則灸骨骶二十壯。","后支须已到观察初治结果的时点。")
    cite("LS19.40",[15],ma,"厥病第二十四",1000,"亦能令人頭痛，若此痛日發者","日作指头痛发作频率。")
    cite("LS26.3",[15,16],"類經","杂病相关引文",1500,"衃血，取手太陽，不已，刺宛骨下，不已，刺膕中出血。","两处不已分属前后两步。")
    cite("LS26.5",[2],ma,"杂病第二十六",1044,"當取足少陰腎經以刺之；如不已，又取手少陽三焦經以刺之。","不已承前一步。")
    cite("LS37.2",[19,20,21,22],"類經","五阅五使相关注",374,
         "形色皆佳，乃為壽具，故中百歲。治，不亂也。","取前段形色，寿数不是施刺前提。")
    cite("LS37.2",[19,20,21,22],"靈樞識","五阅五使第三十七引张氏",1579,
         "若此之人。是為血氣充實。形色堅固。故刺之則病已。","所见、体质和施刺后判断分别保留。")
    cite("LS37.2",[19],ma,"五阅五使第三十七",1170,"設有病時，見此五色則刺之、而病必已。","另读偏重五色，施刺后结果限已有病者。")
    cite("LS37.3",[21],ma,"五阅五使第三十七",1176,"如是者，雖無病而平常尚有殆者，況加之以有病哉！","加病为另一步，不要求同时无病。")
    cite("LS37.6",[12,13,14],ma,"逆顺肥瘦第三十八",1183,"廣肩腋，項肉薄，厚皮而黑色","异读另分肩、腋和项，正文仍依本项目句读。")
    cite("LS19.37",[73,74],ma,"热病第二十三",974,"瀉此四穴則熱自去，補此四穴則汗自出。","明确四穴，注本太渊、太白与底本字形分存。")
    return data


def verify(g,research):
    """从出处和原有条件分别预期受事，回到实际约束检查符号、时段、合取或析取。"""
    from global_math import freeze
    p=g["program"]
    locs={r["key"]:r for r in research["locations"] if r["book"] in ("灵枢","难经")}
    def cited(k):
        ref=g["citations"][k]
        f=g["formulae"][ref["formula"]]
        l,n=k.split("@")
        loc=locs[l]
        it=loc["items"][int(n)-1]
        require(it["id"]==k and loc["text"][it["start"]:it["end"]]==it["quote"],k)
        actual=[]
        for j in ref["laws"]:
            xs,_,role,src=p["laws"][j]
            require(role=="direct" and src[k]==15,(k,j))
            actual.append({(freeze(p["atoms"][abs(x)]),x>0) for x in xs})
        require(len(actual)==(2 if k=="LS13.22@2" else 1),k)
        return loc,it,f,actual
    for k,(words,kind,who,quote,_) in _RULES.items():
        loc,it,f,bodies=cited(k)
        require(quote in loc["text"],(k,quote))
        expected=[("浮","坚"),("明","大")] if k=="LS13.22@2" else [set(words)&set(it["conditions"])]
        args=f["args"]
        for branch,body in zip(expected,bodies):
            require(branch,k)
            for word in branch:
                sign=word not in _NEG.get(k,{})
                term=_NEG.get(k,{}).get(word,word)
                atom=("observed_on",(kind,who),term)
                require(args["observation_bearers"][word]==[kind,who] and (atom,sign) in body
                        and (atom,not sign) not in body and
                        all(v not in (("observed",word),("observed",term)) for v,_ in body),(k,word))
            when=_TIMES.get(k)
            if k=="LS19.31@3":when=dict(op="phase",phase="病至",scope="course")
            if when:
                require(f["time"]==when and f["time_role"]=="guard" and
                        (("time",freeze(when)),True) in body,(k,"时点"))
        if k in _NEG:require(args["observation_negatives"]==_NEG[k],k)
    for base,ns,site,features,quote in _PULSE_ROWS:
        for n in ns:
            k=f"{base}@{n}"
            loc,it,f,(body,)=cited(k)
            require(quote in loc["text"] and set(features)<=set(it["conditions"]),k)
            for word,name in features.items():
                require((("pulse_feature",site,name),True) in body and
                        (("observed",word),True) not in body,(k,site,name))
    # 三个原有的同名正反对照，不由缺记作否定。耳痛沿用旧式。
    for n,positive in ((11,False),(12,True)):
        _,_,_,(body,)=cited(f"LS26.3@{n}")
        require((("observed","耳痛"),positive) in body,("聋与耳痛",n))
    for n,days in ((46,7),(83,30),(86,10),(119,100)):
        k=f"LS81.3@{n}"
        _,_,f,_=cited(k)
        require(f["time_role"]=="result" and f["time"]["count"]==days,(k,"病日"))
    _verify_context(g,locs)


def _verify_context(g,locs):
    from global_math import freeze
    p=g["program"]
    def check(k,frame,*expected):
        ref=g["citations"][k]
        f=g["formulae"][ref["formula"]]
        actual=[]
        for j in ref["laws"]:
            xs,_,role,src=p["laws"][j]
            require(role=="direct" and src[k]==15 and all(x!=0 for x in xs),k)
            actual.append({freeze(p["atoms"][i]) if i>0 else ("not",freeze(p["atoms"][-i])) for i in xs})
        require(actual==list(expected) and f["frame"]==frame,(k,"取证范围"))
        return f
    def facts(*names):return {("observed",s) for s in names}
    require("見此者，刺之必已，如是之人者" in locs["LS37.2"]["text"] and
            "雖平常殆，況加病哉" in locs["LS37.3"]["text"] and
            "廣肩，腋項肉薄，皮厚而黑色，脣臨臨然" in locs["LS37.6"]["text"],"形候原文")
    check("LS37.2@17","episode",{("scope","五色")}|facts("明堂广大","蕃蔽见外","方壁高基","引垂居外"))
    for k,more in _FACE_ROWS.items():
        f=check(k,"decision" if k=="LS37.2@22" else "episode",{("scope","patient")}|facts(*_FACE,*more))
        if k=="LS37.2@19":
            require(f["strength"]=="necessary" and f["args"]["competing_guard"]==["and","五色治","病","施刺"],k)
    plain={("scope","五官形候"),("not",("observed","五官已辨")),("not",("observed","阙庭张"))}
    plain|=facts("明堂小","蕃蔽不见","墙低无基","垂角去外")
    check("LS37.3@20","course",plain|{("time",freeze(dict(op="phase",phase="虽平常",scope="course")))})
    check("LS37.3@21","episode",plain|facts("加病"))
    for k in _PHYSIQUE:check(k,"decision",{("scope","黑色厚皮者")}|facts("广肩","腋项肉薄","唇临临然"))
    require("魚際大淵大都大白，寫之則熱去，補之則汗出" in locs["LS19.37"]["text"],"四穴原文")
    for k,action in _AFTER.items():
        applied={("scope","heat_disease")}|{("observed_on",("site",s),action) for s in _SITES}
        f=check(k,"episode",applied|facts("汗将出"),applied|facts("脉顺","可汗"))
        require(tuple(f["args"]["sites"])==_SITES and f["args"]["required_action"]==action and
                f["args"]["competing_guard"]==["and","汗未甚出","脉顺","可汗",*(action+s for s in _SITES)],k)
