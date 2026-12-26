"""一次受诊、当前有病、已得脉和脉应如何是不同的判断。跨书同人同次只在所列试验中启用。"""

from itertools import product

from global_ledger import require

_WITNESSES=(
    ("黃帝內經太素","任脉","是故聖人視其真色，黃赤者多熱氣，青白者少熱氣，黑色者多血少氣。"),
    ("黃帝內經太素","任脉平按","真色《靈樞》作顏色。"),
    ("黃帝內經靈樞註證發微","五音五味","此帝贊伯能通萬物之精，故能驗顏色而明經絡也。"),
    ("黃帝內經靈樞集註","五音五味","赤主夏而黃主長夏。故黃赤者多熱氣。熱氣者。陽氣也。青主春而白主秋。故青白者少熱氣也。"),
    ("註解傷寒論","厥阴病〔339〕","數日之後，小便色白，裡熱去，欲得食，為胃氣已和，其病為愈。"),
    ("傷寒論輯義","阳明病〔206〕引柯氏","熱不得越。故復發熱。而赤轉為黃也。"),
    ("黃帝內經太素","五脏刺","陽氣，即足陽明也。陰氣，即足太陰也。"),
    ("類經","五邪相关注","陽邪入腑，病在陽明，故為熱中善飢。陽不足則陰有餘，陰邪入臟，病在太陰，故為寒中腸鳴腹痛。"),
    ("難經本義","七十六难","然人之病，虛實不一；補瀉之道，亦非一也。"),
    ("難經經釋","七十六难","衛為陽，營為陰，衛虛而營實，則補陽瀉陰；營虛而衛實，則補陰瀉陽，而其補瀉之法，則又有先後也。"),
    ("難經集註","七十六难虞氏","虞曰。假令膽不足。肝有餘。先補足少陽。而後瀉足厥陰也。"),
    ("難經本義","十七难","此篇所問者三，答云：可盡知也。而止答病之死證，余無所見，當有闕漏。"),
    ("難經經釋","十七难","診病若閉目不欲見人者，（此肝病現證，肝與膽合，肝病則膽虛，故閉目不欲見人。）"),
    ("類經","终始相关注","春夏人迎微大，秋冬寸口微大，應四時也。"),
    ("類經","禁服相关注","然人迎主陽，故必於春夏微大，寸口主陰，故必於秋冬微大，乃謂之平人也。"),
    ("類經","诊尺论疾","若寸口人迎大小浮沉相等者，非偏於陰則偏於陽，此病之所以難已。"),
    ("黃帝內經靈樞註證發微","五色","人迎與寸口，其脈氣或小或大相等者，則外感、內傷俱未盡減，其病為難已也。"),
    ("難經疏證","八难引吕氏","寸口脈平而死者。非應四時脈。其脈狀若平和也。"),
    ("難經經釋","八难","言內之生氣已絕，則雖其外之脈甚平，而終不免於死也。"),
    ("難經經釋","十四难","適得病，即上文離經之義，言僅為有病之脈也。"),
    ("難經經釋","十六难","如無此病證，則雖見肝脈，而受病實不在肝也。"),
    ("難經本義","五十八难","熱病之脈，陰陽俱浮，浮之而滑，沉之散澀。溫病之脈，行在諸經"),
    ("註解傷寒論","平脉法第二","《針經》曰：陽引而上，陰引而下，陰陽相引，故欠。陰陽不相引，則病；陰陽相引則和。是欠者，無病也。"),
)
_SICK="本次有病"
_WELL="本次不病"
_PULSE="本次实得脉候"
_NONE="本次所诊处脉绝不至"
_GENERAL="受诊者"
_CASES=("中风","伤寒分称","湿温","热病","温病")
_HYPOTHESES=("汗出愈","下之死","汗出死","下之愈")


def _readers(research,read):
    locs={l["key"]:l for l in research["locations"]}
    sources={}
    def get(k):
        key,seq=k.split("@")
        loc=locs[key]
        i=loc["items"][int(seq)-1]
        f=read(k)
        require(i["id"]==k and i["quote"]==loc["text"][i["start"]:i["end"]]
                and i["mode"]==f["mode"] and f["unless"]==["or"],k)
        sources[k]=dict(line=loc["line"],book=loc["book"],chapter=loc["chapter"],
                        clause=loc["clause"],quote=i["quote"],mode=f["mode"],strength=f["strength"])
        return f
    return get,sources


def _setup(get):
    facts=[]
    def rule(k,body,head,role):
        require(body and head not in body and len(set(body))==len(body),k)
        facts.append(dict(source=k,requires=body,result=head,role=role))
    def terms(k,subject,target):
        f=get(k)
        require(f["subject"][1]==subject and f["object"][1]==target and f["when"][0]=="and" and
                all(isinstance(x,str) for x in f["when"][1:]),k)
        return f["when"][1:]

    require(get("LS08.8@21")["mode"]=="否定" and not terms("LS08.8@21","平人","病"),"平人不病")
    rule("LS08.8@21",["终始平人"],_WELL,"明否")
    require(terms("LS08.8@27","不病者","平人")==[],"终始称谓")
    rule("LS08.8@27",[_WELL],"终始平人","称谓")
    for n in range(22,27):
        k=f"LS08.8@{n}"
        f=get(k)
        require(f["subject"][1]=="不病者",k)
        rule(k,[_WELL],f["object"][1],"平人所述")
    rule("LS08.8@22",["脉口人迎应四时"],"有生理脉动","脉动存在不等于已记录其本次读数")
    for j,site,months in ((6,"人迎","春夏"),(7,"寸口","秋冬")):
        k=f"LS47.25@{j}"
        f=get(k)
        require(f["subject"][1]==site and f["time"]["allowed"]==list(months) and
                f["strength"]=="typical",k)
        for season in months:
            rule(k,[season,site+"微大"],"微大合时","实给季节和相应脉位")
    regular=terms("LS47.25@8","具上述脉象者","平人")
    require(regular==["两脉相应","往来齐等","微大合时"],"禁服")
    rule("LS47.25@8",regular,"禁服平人","按本段称谓")
    rule("LS47.25@8",["禁服平人","两篇平人同义"],"终始平人","跨篇同义另给")
    rule("LS47.25@8",["禁服平人"],_PULSE,"已见两部脉")
    for j in (3,4,5):
        require(get(f"LS47.25@{j}")["strength"]=="typical",j)
    require(get("LS47.13@14")["mode"]=="否定" and terms("LS47.13@14","人","病")==["五脏皆坚"],"五脏皆坚")
    rule("LS47.13@14",["五脏皆坚"],_WELL,"全部五脏，不能由一脏代之")
    # 平脉法此处“病人”指正在接受诊察的人。这两句只按师持脉时所举表现试验。
    for j,term,head in ((1,"欠",_WELL),(2,"呻",_SICK)):
        k=f"SH02.7@{j}"
        f=get(k)
        require(term in f["when"] and f["object"][1]==("无病" if j==1 else "病"),k)
        rule(k,[_GENERAL,"师持脉",term],head,"限平脉法当次所诊")
    require(get("LS26.14@12")["object"][1]=="数欠","欠与数欠")
    # 平脉只是脉候层的判断。本次取脉的存在不能自动提供病、或不病。
    require(terms("NJ14.9@1","脉","平")==["一呼一吸各二至","不大不小"],"十四难平脉")
    rule("NJ14.9@1",["一呼一吸各二至","不大不小"],"十四难脉平","仅评所见脉")
    rule("NJ14.9@1",["十四难脉平"],_PULSE,"已给至数")
    counted=terms("NJ14.9@2","各三至","适得病")
    require(counted==["一呼三至","一吸三至"],"十四难三至")
    rule("NJ14.9@2",counted,_PULSE,"同次呼吸")
    rule("NJ14.9@2",counted,_SICK,"按适得病读")
    for j,season,quality in ((23,"春","弦"),(25,"夏","钩"),(27,"秋","毛"),(29,"冬","石")):
        for pos,outcome in ((8,"平"),(9,"病")):
            k=f"NJ14.{j}@{pos}"
            need=terms(k,season+"脉",outcome)
            require(need==(["微"+quality] if pos==8 else [quality+"多","胃气少"]),k)
            rule(k,[season,*need],_PULSE,"本季实见脉")
            rule(k,[season,*need],season+"脉平" if pos==8 else _SICK,"分开平脉与病断")
    require(get("NJ08.20@7")["subject"][1]=="不相应" and get("NJ08.20@7")["object"][1]=="病" and
            [get(f"NJ08.20@{j}")["object"][1] for j in (5,6)]==["寸口","尺内"],"不相应所指")
    rule("NJ08.20@7",["声色臭味与寸口尺内不相应"],_SICK,"已有本次不相应判断")
    for j in (2,3,10,11):
        require(get(f"NJ01.10@{j}")["strength"]=="expected","三难当见")
    for j in (9,10):
        require(get(f"NJ19.3@{j}")["strength"]=="typical","十九难常态")
    require(get("NJ08.3@11")["object"][1]=="生气独绝于内" and
            get("NJ08.3@11")["subject"][1]=="寸口所见似平而死","八难外观")
    rule("NJ08.3@11",["寸口所见似平"],_PULSE,"寸口外观")
    rule("NJ08.3@11",["寸口所见似平","已死"],"生气独绝于内","原问所举，不倒推死亡")
    require(get("LS56.17@17")["when"]==["and","脉绝不至"],"脉绝")
    rule("LS56.17@17",["积气病已定","脉绝不至"],_NONE,"限该次所诊处")
    rule("LS56.17@17",["积气病已定"],_SICK,"已给本次所患")
    return facts,terms


def _shared(get,terms):
    rules=[]
    def add(k,body,head,role):
        rules.append(dict(source=k,requires=body,result=head,role=role))
    # 分称出现为当次病类时才能推五十八难总称。保持“当见”“反得”和已观察脉分开。
    for n,label in enumerate(_CASES,2):
        k=f"NJ57.6@{n}"
        f=get(k)
        require(f["args"]["direction"]=="member_to_collection" and
                f["args"]["child"]==label and f["args"]["parent"]=="伤寒总称",k)
        add(k,["五十八难本次患"+label],"伤寒总称","本次分称归总称")
    require(get("NJ57.6@7")["object"][1]=="各不同","各有所苦")
    add("NJ57.6@7",["伤寒总称"],_SICK,"确为此次所患，限五十八难")
    require(get("NJ57.7@7")["args"]["disease"]=="热病" and
            get("NJ57.7@7")["args"]["findings"]==["浮"],"热病之脉")
    add("NJ57.7@7",["五十八难本次患热病"],"热病所载阴阳俱浮","病名指向所载脉候，未补实测")
    for j in range(1,5):
        k=f"NJ57.8@{j}"
        require(get(k)["mode"]=="设例" and get(k)["args"]["case_domain"]=="hypothetical",k)
        require(get(k)["object"][1]==_HYPOTHESES[j-1] and get(k)["subject"][1]=="伤寒",k)
        add(k,["已进入假令","问举伤寒"+get(k)["object"][1]],"伤寒总称","仅在本问所举伤寒者之内，汗下相反诸例分开")
    require(get("NJ48.9@1")["mode"]=="设问" and get("NJ48.10@1")["strength"]=="expected","心病假令")
    add("NJ48.9@1",["已进入假令","假令心病"],_SICK,"只在该假令内")
    require(get("NJ08.18@5")["strength"]=="expected" and get("NJ08.18@5")["mode"]=="设例","应见脉")
    add("NJ08.18@5",["已进入假令","色青"],"当弦急","所期不是实际取脉")
    # 病者范围以外，所有原条件均须另给。
    for j in range(1,5):
        k=f"NJ57.9@{j}"
        f=get(k)
        guards=terms(k,"$patient",f["object"][1])
        require("伤寒总称" in guards and f["args"]["axis"]=="表里",k)
        add(k,[_SICK,*guards],"汗下所断"+f["object"][1],"汗下须另给表里及实际处置")
    for n,positions in ((12,(2,3)),(13,(1,2)),(14,(1,2)),(15,(1,2,3)),(16,(1,2))):
        for j in positions:
            k=f"NJ16.{n}@{j}"
            f=get(k)
            guards=terms(k,"$patient",f["object"][1])
            require(f["strength"]=="expected" and guards,k)
            add(k,[_SICK,*guards],"所期"+f["object"][1],"诊病的应脉、反脉举例")
    for k,s in (("LS74.5@1","$patient"),("LS47.31@14","病")):
        guards=terms(k,s,"难已")
        require(len(guards)==2 and "大小" in " ".join(guards) and "浮沉" in " ".join(guards),k)
        add(k,[_SICK,*guards],"难已","本次患病且两部脉大小、浮沉皆等")
    return rules


def _close(rules,inputs):
    facts=set(inputs)
    hits=set()
    while True:
        n=len(facts)
        for rule in rules:
            if set(rule["requires"])<=facts:
                facts.add(rule["result"])
                hits.add(rule["source"])
        if len(facts)==n:
            return facts,sorted(hits)


def _trial(rules,given):
    facts,hits=_close(rules,given)
    # 只考察同一取脉窗口与同一所指部位。二值补全检验相容性，未定不等于给出了阴性证据。
    models=[]
    for ill,pulse in product((False,True),repeat=2):
        if not pulse and _PULSE in facts:
            continue
        candidate=facts|{_SICK if ill else _WELL}
        if pulse:
            candidate.add(_PULSE)
        closed,_=_close(rules,candidate)
        if {_SICK,_WELL}<=closed or {_PULSE,_NONE}<=closed or ((_PULSE in closed)!=pulse):
            continue
        models.append(dict(ill=ill,observed_pulse=pulse,consequences=sorted(closed-candidate)))
    return dict(given=sorted(given),derived=sorted(facts-set(given)),applies=hits,extensions=models)


def _experiments(rules):
    cases={}
    def run(name,given,ill=(False,True),pulse=(False,True),include=(),exclude=()):
        case=_trial(rules,given)
        outcomes={(x["ill"],x["observed_pulse"]) for x in case["extensions"]}
        require(outcomes==set(product(ill,pulse)),(name,case))
        require(set(include)<=set(case["applies"]) and not set(exclude)&set(case["applies"]),(name,case))
        cases[name]=case

    equality=["寸口与人迎大小相等","浮沉相等"]
    # 脉已观察，疾病状态仍可两解；若明确为病者，两处读数必须同时具备。
    run("只给受诊者",[_GENERAL])
    run("实见脉而未判病",[_GENERAL,_PULSE],pulse=(True,))
    run("终始平人",["终始平人"],ill=(False,),include=["LS08.8@22"])
    normal=["两脉相应","往来齐等","春","人迎微大"]
    run("禁服平人未跨篇",normal,pulse=(True,),include=["LS47.25@8"],exclude=["LS08.8@21"])
    run("合时平人",[*normal,"两篇平人同义"],ill=(False,),pulse=(True,),include=["LS08.8@21"])
    run("春误给寸口微大",["春","寸口微大","两脉相应","往来齐等","两篇平人同义",_PULSE],pulse=(True,),exclude=["LS47.25@8"])
    run("人病两部相等",[_SICK,_PULSE,*equality],ill=(True,),pulse=(True,),include=["LS74.5@1"])
    run("未给人病",[_GENERAL,_PULSE,*equality],pulse=(True,),exclude=["LS74.5@1"])
    run("缺浮沉",[_SICK,_PULSE,equality[0]],ill=(True,),pulse=(True,),exclude=["LS74.5@1"])
    run("同次强给平人有病",["终始平人",_SICK],ill=())
    run("师持脉时欠",[_GENERAL,"师持脉","欠"],ill=(False,),include=["SH02.7@1"])
    run("师持脉时呻",[_GENERAL,"师持脉","呻"],ill=(True,),include=["SH02.7@2"])
    run("只给欠",["欠"])
    run("只见寸口似平",["寸口所见似平"],pulse=(True,))
    require("生气独绝于内" not in cases["只见寸口似平"]["derived"],"寸口平不能倒推死亡")
    run("十四难平脉",["一呼一吸各二至","不大不小"],pulse=(True,))
    run("只给一呼三至",["一呼三至",_PULSE],pulse=(True,),exclude=["NJ14.9@2"])
    run("呼吸各三至",["一呼三至","一吸三至"],ill=(True,),pulse=(True,),include=["NJ14.9@2"])
    run("积气同处脉绝",["积气病已定","脉绝不至"],ill=(True,),pulse=(False,))
    run("未明所指不相应",["不相应"],exclude=["NJ08.20@7"])
    run("十三难不相应",["声色臭味与寸口尺内不相应"],ill=(True,),include=["NJ08.20@7"])
    run("五十八难脉形",["阴阳俱浮",_PULSE],pulse=(True,),exclude=["NJ57.6@5"])
    run("当弦急",["已进入假令","色青"],include=["NJ08.18@5"])
    run("只给假令心病字样",["假令心病"],exclude=["NJ48.9@1"])
    run("进入心病假例",["已进入假令","假令心病","谵言妄语"],ill=(True,),include=["NJ16.15@2"])
    for j,(season,q) in enumerate(zip("春夏秋冬","弦钩毛石")):
        rule=f"NJ14.{23+2*j}@9"
        run(season+"微"+q,[season,"微"+q],pulse=(True,),exclude=[rule])
        run(season+q+"多",[season,q+"多",_PULSE],pulse=(True,),exclude=[rule])
        run(season+q+"多胃气少",[season,q+"多","胃气少"],ill=(True,),pulse=(True,),include=[rule])
    for label in _CASES:
        premise=["五十八难本次患"+label,"谵言妄语"]
        run(label+"同诊",premise,ill=(True,),include=["NJ16.15@1","NJ16.15@2"],exclude=["NJ16.15@3"])
        run(label+"同诊兼反候",[*premise,"手足厥逆","脉沉细微",_PULSE],
            ill=(True,),pulse=(True,),include=["NJ16.15@3"])
    for j,label in enumerate(_HYPOTHESES,1):
        run("未入问例"+label,["问举伤寒"+label],exclude=[f"NJ57.8@{j}"])
        run("进入问例"+label,["已进入假令","问举伤寒"+label],ill=(True,),
            include=[f"NJ57.8@{j}"],exclude=[f"NJ57.9@{n}" for n in range(1,5)])
    known=["五十八难本次患热病","阳盛","阴虚","汗出"]
    run("自汗不能代施汗",known,ill=(True,),exclude=["NJ57.9@3"])
    run("施汗与汗出均给",[*known,"已发汗"],ill=(True,),include=["NJ57.9@3"])
    run("症状与反候无患病前提",["谵言妄语","手足厥逆","脉沉细微",_PULSE],
        pulse=(True,),exclude=["NJ16.15@3"])
    run("同一病者无热病类证据",[_SICK,"谵言妄语"],ill=(True,),include=["NJ16.15@2"],exclude=["NJ57.7@7"])
    return cases


def _countermodels(cases):
    tests=[]
    for name,premise,goal in (
        ("师持脉时欠",_GENERAL,_SICK),("合时平人",_PULSE,_SICK),
        ("终始平人","有生理脉动",_SICK),("十四难平脉","十四难脉平",_WELL),
        ("春微弦","春脉平",_WELL),("积气同处脉绝",_SICK,_PULSE),
        ("热病同诊","热病所载阴阳俱浮",_PULSE),("当弦急","当弦急",_PULSE)):
        record=cases[name]
        require(premise in record["given"]+record["derived"],name)
        examples=[]
        for extension in record["extensions"]:
            entailed={_SICK:extension["ill"],_WELL:not extension["ill"],_PULSE:extension["observed_pulse"]}
            if not entailed[goal]:
                examples.append(extension)
        require(examples,(premise,goal))
        tests.append(dict(premise=premise,not_implied=goal,case=name,witness=examples[0]))
    return tests


def generate(research,read,overrides):
    get,sources=_readers(research,read)
    rules,terms=_setup(get)
    rules.extend(_shared(get,terms))
    cases=_experiments(rules)
    # 每一行单独闭包，不能把设例中有病或既往患病传给本次受诊者。
    separate=[]
    for changed in (("乙",1,1,"实诊"),("甲",2,1,"实诊"),("甲",1,2,"实诊"),("甲",1,1,"假令")):
        first=("甲",1,1,"实诊")
        inputs={first:{"谵言妄语"},changed:{"五十八难本次患中风"}}
        a,_=_close(rules,inputs[first])
        b,_=_close(rules,inputs[changed])
        _,joint=_close(rules,inputs[first]|inputs[changed])
        require(_SICK not in a and _SICK in b and "所期脉洪大" not in a|b and
                "NJ16.15@2" in joint,"分诊不能互补")
        separate.append(dict(first=list(first),other=list(changed),separate=False,pooled=True,
                             judgement="所期脉洪大"))
    return dict(sources=sources,rules=rules,cases=cases,separation=separate,countermodels=_countermodels(cases),
                current=_current(get,research),
                witnesses=[dict(book=b,section=s,quote=q,url=f"https://jicheng.tw/tcm/book/{b}/index.html")
                           for b,s,q in _WITNESSES],
                scope="本次分书试验。受诊、实际取到该处脉、已有病断与当见脉分别登记。只在同人、同病程、同诊次、同一实诊或假令内传递。",
                interpretation="extensions 列出有病、同次有脉读数两项的可相容补全。未得读数不自行填脉绝。判断已作出不代表预测事件已经发生。",
                limitation="疾病标签须指本次实际患病或明确进入的假设情境。平脉与平人、大小齐等与微大合时、少病与不病均不自动等同。")


def verify(research,read,overrides,data):
    require(data==generate(research,read,overrides),"病者与受诊者范围重放")
    require(len(data["separation"])==4 and len(data["cases"])==58,"病者试例数")
    require("有生理脉动" in data["cases"]["终始平人"]["derived"] and
            _PULSE not in data["cases"]["当弦急"]["derived"] and
            _SICK not in data["cases"]["只给受诊者"]["derived"],"脉候范围")


def _current(get,research):
    from global_program import TOPIC, circumstances
    lines={l["key"]:l["text"] for l in research["locations"]}
    # 十七难的“可尽知也”是对所问的回答，不列作具体病例。十六难另有假令范围。
    rows=[]
    for n,word,first,last in ((12,"診病若閉目不欲見人者",2,3),(13,"病若開目而渴，心下牢者",1,2),
                              (14,"病若吐血，復鼽衄血者",1,2),(15,"病若譫言妄語",1,3),
                              (16,"病若大腹而泄者",1,2)):
        rows.append((word,[f"NJ16.{n}@{j}" for j in range(first,last+1)],
                     "十七难问病之死生，应见和反得都承本例现病。应见不能补作所测。"))
    rows.extend([
        ("人病其寸口之脈與人迎之脈小大等",["LS74.5@1"],"论疾诊尺此句开头已言人病，同句两部大小与浮沉相等才谈病难已。不统辖后文女子妊子。"),
        ("病之益甚與其方衰，如何",["LS47.31@14"],"五色本问论既病者病势。不得从人迎寸口相等倒推此人已经患病。")])
    require(get("NJ16.11@1")["mode"]=="陈述" and get("NJ16.12@1")["relation"]=="可知","十七难问答")
    require(not get("LS74.5@2")["args"].get("requires_current_illness"),"妊子不承人病")
    out={}
    for anchor,keys,reason in rows:
        for k in keys:
            f=get(k)
            require(f["args"].get("requires_current_illness") is True and f["when"]!=["and"],k)
            require(anchor in lines[k.split("@")[0]],k)
            preconditions=[set(b) for b in circumstances(k,f)]
            required={(TOPIC,True),(("observed","病"),True)}
            require(all(required<=branch for branch in preconditions),k)
            for branch in preconditions:
                for atom in required:
                    require(not any(b<=branch-{atom} for b in preconditions),(k,atom))
            out[k]=dict(anchor=anchor,basis=reason,conditions=f["when"],target=f["object"][1],
                        requires=["受诊","现病"])
    return out


def gains(research,read,overrides):
    """只核本次受诊背景增加后触发的六项。逐处保留来源，不能由目标反推处置已实施。"""
    from global_books.ls_binding import AXIS
    from global_program import TOPIC, circumstances, sign
    locs={l["key"]:l for l in research["locations"]}
    result={}
    def applies(k,f,values):
        return any(set(c)<=values|{(TOPIC,True)} for c in circumstances(k,f))
    for n,colors,conclusion,groups in (
        (2,"黄赤","多热气",(
            ("SH08B.21@2","发热色黄在阳明病段。柯氏解为赤转黄，不合并两个时点，须另证当前面黄。"),
            ("SW17.18@1 SW17.18@3","胃脾脉段以其色同诊。若其色确指本次面色可接，不能凭所期病补色。"),
            ("SW08.56@1 SW08.56@2 SW08.57@7 SW08.57@8","五藏生成的色脉合看须辨所见部位。只给心痹或厥疝名不补面色。"),
            ("SW21.34@6 SW21.34@16","心色赤、脾色黄在食味条属脏色对应，不能直接作为患者面色。"))),
        (3,"青白","少热气",(
            ("SH12A.18@1 SH12A.18@2 SH12A.18@3 SH12A.18@4 SH12A.18@5 SH12A.18@6 SH12A.18@7",
             "厥阴篇数日小便利、色白，依成无己为小便色白。即使同次就诊也不能代面白。"),
            ("SW08.56@5 SW08.56@6 SW08.56@7 SW08.56@8 SW08.57@1","肺痹寒热、肝痹段白青与脉同论，须另外确认是本次面色。"),
            ("SW21.34@1 SW21.34@11","肝色青、肺色白属脏色配味，不能由所列脏名推患者面青或面白。")))):
        k=f"LS64.23@{n}"
        f=read(k)
        loc=locs["LS64.23"]
        required=["面"+x for x in colors]
        require("聖人視其顏色" in loc["text"] and f["subject"][1]=="$patient" and
                f["args"]["observation_site"]=="面" and f["when"]==["and",["or",*required]] and
                f["object"][1]==conclusion and f["unless"]==["or"] and
                not f["args"].get("requires_current_illness"),k)
        tests=[dict(input=x,applies=applies(k,f,{sign(x)})) for x in required+["色"+colors[0],"目"+colors[1]]]
        tests.extend(dict(input=who+word,applies=applies(k,f,{(("observed_on",who,word),True)}))
                     for who,word in (("小便","色白"),("人身","色黄")))
        require([t["applies"] for t in tests]==[True,True,False,False,False,False],k)
        result[k]=dict(book=loc["book"],chapter=loc["chapter"],line=loc["line"],quote=loc["text"].split("美眉")[0],
            when=f["when"],target=conclusion,source_scope=[dict(items=keys.split(),basis=reason) for keys,reason in groups],
            basis="望其颜面，取同一人的当次所见。多、少热气是本段判断，不直接诊作发热或某病。正文未要求先患病。",
            alternative="太素作真色，若另取真色条件，未辨真色时保留未定。",
            tests=tests)
    for j in range(3,7):
        k=f"NJ75.6@{j}"
        f=read(k)
        loc=locs["NJ75.6"]
        yin,excess=("阳","阴") if j<5 else ("阴","阳")
        prior="LS19.20@3" if j<5 else "LS19.20@2"
        src=read(prior)
        require(set(f["when"][1:])=={yin+"不足",excess+"有余"}==set(src["when"][1:]) and
                src["args"]["observation_bearer"]=="脾胃" and f["subject"][1]=="$patient" and
                f["mode"]=="宜" and f["time_role"]=="result" and
                f["time"]["first"]=="补"+yin and f["time"]["second"]=="泻"+excess and
                f["relation"]+f["object"][1]==("补"+yin if j%2 else "泻"+excess),k)
        trial=[]
        source,=circumstances(prior,src)
        for aligned in (False,True):
            evidence={(("observed_on",AXIS,atom[2]) if aligned and atom[:2]==("observed_on","脾胃") else atom,p)
                      for atom,p in source}
            eligible=applies(k,f,evidence)
            require(eligible==aligned,k)
            if aligned:
                for sign_name in f["when"][1:]:
                    require(not applies(k,f,evidence-{(("observed_on",AXIS,sign_name),True)}),k)
            trial.append(dict(same_axis=aligned,shared=eligible))
        result[k]=dict(book=loc["book"],chapter=loc["chapter"],line=loc["line"],quote=loc["items"][j-1]["quote"],
            question="NJ75.5",when=f["when"],target=[f["relation"],f["object"][1]],order=f["time"],
            parallel=["LS08.11@1","LS08.11@2"] if j<5 else ["LS08.11@3","LS08.11@4"],
            source_scope=dict(item=prior,organ_pair=["脾","胃"],channel_pair=["足太阴","足阳明"]),
            basis="依《难经经释》取同次营卫虚实。脾胃两项仅在另试同轴时才转用。先补不足、后泻有余为本次所议，未预设已实施。",
            readings=["本义就人病虚实说。","经释以阳为卫、阴为营，不能用脾胃同名直接代入。",
                      "集注虞氏举胆不足肝有余，说明另可按表里脏腑经读。不是每例必有胆肝条件。"],
            tests=trial)
    return result
