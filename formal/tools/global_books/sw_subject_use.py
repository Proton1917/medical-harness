"""《素问》同一所见和论述范围。按分项接用已有原子，未由规则后件反定前件。"""
from global_ledger import require

BIND={}
BASIS={}
CONDITIONS={}
_EXTRA={}


def _seen(k,term,basis,context=()):
    BIND[k]=term
    BASIS[k]=basis
    if context:
        _EXTRA[k]=list(context)
        CONDITIONS[k]=[context[0]]


def _scope(group,numbers,term,basis):
    for n in numbers:
        k=f"SW{group}@{n}"
        require(k not in BASIS,("重复指定对象",k))
        CONDITIONS[k]=[term]
        BASIS[k]=basis


# 未明诊处的脉与同次未定位的脉相接。尺肤、指定脉位及单字滑涩不据此相接。
_seen("SW12.48@10","脉短","《玉版论要》“脈短，氣絕，死。”只共用脉短，未给气绝则本项无从断死。")
for _n,_name,_quote in [(5,"脉急","脈急者曰疝瘕、少腹痛"),(6,"脉滑","脈滑曰風"),(7,"脉涩","脈濇曰痹")]:
    _seen(f"SW17.47@{_n}",_name,f"《平人气象论》“{_quote}”。同次只取明言脉的{_name}，不以尺肤、单字或别次脉候代入。")
_seen("SW25.64@2","尺虚","《通评虚实论》“尺虛者，行步恇然。”承前“脈氣上虛，尺虛是謂重虛”。限同次尺虚，重虚还须脉气上虚。")
_seen("SW25.64@3","脉虚","《通评虚实论》“脈虛者，不象陰也。”明言脉虚，与前列尺虚、气虚分开。")
_seen("SW29.26@4","不欲食","《阳明脉解》“不欲食故妄走也。”本次不欲食另须足阳明脉病，不以不能食或食少充之。")
_seen("SW31.34@9","不能食","《评热病论》“不能食者，精無俾也。”承原问温病汗出辄复热，不能食仍限本例。",
      ("温病","汗出辄热"))
_seen("SW31.34@14","狂言","《评热病论》“狂言者，是失志”。承原问温病汗出辄复热与脉躁疾不为汗衰，狂言不得离本例。",
      ("温病","汗出辄热","脉躁疾不为汗衰"))
_seen("SW35.10@6","腠理开","《疟论》“每至於風府則腠理開，腠理開則邪氣入”。与《灵枢》同句共用所见，仍须本次至风府，不从暑热衣厚出汗断疟。",
      ("至风府",))
for _key,_term,_text in [("SW21.5@2","惊而夺精","驚而奪精，汗出於心"),
                          ("SW21.5@4","疾走恐惧","疾走恐懼，汗出於肝"),("SW73.19@36","疾走恐惧","疾走恐懼，汗出於肝")]:
    _seen(_key,_term,f"《经脉别论》与《本病论》同言“{_text}”。只认本次所遇的完整事件，未由单独惊、走或汗出推出失守。")

_scope("70B.31",range(1,8),"气反","《五常政大论》“氣反者，病在上取之下”统领本段。题域与条件同指气反，病位或治寒热温清另给。")
for _name,_group,_end,_quote in [
    ("东方",49,52,"東方生風"),("南方",53,55,"南方生熱"),("中央",56,58,"中央生濕"),
    ("西方",59,61,"西方生燥"),("北方",62,64,"北方生寒")]:
    _why=f"《五运行大论》“{_quote}”以本方统摄生、伤、胜各句。沿用本方配属范围，不另要求人体见一方位。"
    _scope(f"66.{_group}",range(1,7),_name,_why)
    _start=2 if _group==49 else 3
    _scope(f"66.{_end}",range(_start,_start+6),_name,_why)
for _index,_name in enumerate(("厥阴","少阴","太阴","少阳","阳明","太阳")):
    _scope("66.32",(_index*3+1,_index*3+2),_name+"在上",
           "《五运行大论》“厥陰在上，則少陽在下”以下六组。上见之气同本组在下判断所据，面南与下位另给，面北不代面南。")

for _group,_names in [("70B.18",("厥阴","少阴","太阴")),("70B.19",("少阳","阳明","太阳"))]:
    for _index,_name in enumerate(_names):
        _start=6+6*_index if _group=="70B.18" else 1+6*_index
        _stop=23 if _group=="70B.18" else 17
        _mid=_start+2 if _name=="太阳" else _start+3
        for _suffix,_ns in [("司天",range(_start,_mid)),("在泉",range(_mid,min(_start+6,_stop)))]:
            _scope(_group,_ns,_name+_suffix,"《五常政大论》“六氣五類有相勝制也。”六气司天、在泉分别承本段所主，毛羽介倮鳞各物类不互代。")
for _n,_name in enumerate(("少阴在泉","厥阴在泉","太阴在泉","少阴司天","厥阴司天","太阴司天"),1):
    _scope("74A.41",[_n],_name,"《至真要大论》“北政之歲，少陰在泉”“南政之歲，少陰司天”。只同取所主岁气，南北政和左右寸应否分别保留。")
for _index,_name in enumerate(("太过同地化","不及同地化","太过同天化","不及同天化")):
    _scope("71B.14",range(7*_index+1,7*_index+7),_name,
           "《六元正纪大论》四组各承“如是者三”。本组下加或上临的岁例与组数共用分类，不以组名推出某年。")
for _group,_indices,_host in [
    ("74C.16",set(range(1,47))-set(range(38,43)),{4,5,18,19,20,23,24,34,35,36,37,46}),
    ("74C.17",set(range(1,45))-{34},{4,5,*range(11,19),25,26,27,30,31,32,33,*range(37,45)})]:
    for _term,_ns in [("主胜",_host),("客胜",_indices-_host)]:
        _scope(_group,sorted(_ns),_term,"《至真要大论》“主勝逆，客勝從”。承问客主胜复，只共用主胜或客胜，所主之气、程度及内余等条件各取原支。")
_scope("73.11",[20],"少阴不迁正","《本病论》“少陰不遷正”承至“木氣雖有餘，位不過於君火也。”木气有余另给，不作不退位。")
_scope("68.20",range(1,6),"岁会","《六微旨大论》“所謂歲會氣之平也。”前列五运各临本支，岁会是同段分类。")
for _group,_ns,_name in [("56.54",(2,3,4),"督脉"),("56.55",(1,),"督脉"),
                        ("56.56",range(2,7),"任脉"),("56.57",range(2,6),"任脉"),("56.58",(2,3),"冲脉")]:
    _scope(_group,_ns,_name,"《气府论》分列督脉、任脉、冲脉气所发。分部、间距及总穴数所据同一脉名，各部位仍分列。")
_scope("25.91",[5],"痈疽","《通评虚实论》“非癰疽之謂也。癰疽不得頃時回。”同一痈疽在前条是排除证据，后条为适用对象。")
_scope("31.50",[3],"肾风","《评热病论》承“有病腎風者”“其至何如”。同用肾风题域，阴虚和气至另验，不从五日预期补气至。")
_scope("46.45",[6,7],"脾瘅","《奇病论》“名曰脾癉”后“此人必數食甘美而多肥也。”同一脾瘅，饮食前情不能省略。")
_scope("62.10",[7],"神之微","《调经论》“未入於經絡也。故命曰：『神之微。』”同段分述命名所据，未倒读命名规则。")
_scope("75.23",[10,11,12],"雷公问例","《示从容论》“一人之氣，病在一藏也”。怯然少气、咳嗽烦冤均承所问一例，不外移给任一患者。")
_scope("03.3",[3],"顺天","《生气通天论》“順之則陽氣固”与“雖有賊邪，弗能害也”同取顺天，阳气固另给。")
_scope("03.5",[1],"烦劳","《生气通天论》“煩勞則張，精絕，辟積於夏”同一烦劳所致，积于夏等并不倒作当前观察。")
_scope("03.8",[3],"清静","《生气通天论》“清靜則肉腠閉拒”承至下句，肉腠闭拒另证。")
_scope("35.55",[7,8],"感寒","《欬论》“感於寒則受病”下分微甚、四时，感寒同指此处所感。主时和轻重另给。")

# 同字尚不足共用的主要情形。检索说明不生成规则。
SEPARATE={
    "脉迟、脉疾、乍疏乍数":"《三部九候论》明确察经络上下逆从、切循其脉，不径作不定位的脉候。四时脉与五脏常病脉另须核时位。",
    "病重、实、有余、微、甚、盛":"治法轻重、脉之虚实、运气胜复、剂次和病势所衡量的对象各异。",
    "发热与寒热、厥逆、风温、阴阳交":"病名、针灸所治、身受寒热和岁气同化不可只凭同名互换。两感于寒保留病类和病程范围。",
    "气至、邪入、血虚、阳气有余、阴虚阳盛":"刺后得气、肾风病气至与岁气迟速分别有据。背俞局部、疟病中邪、脉候阴阳不自动外推。",
    "口苦、善怒、喘咳、狂、足寒、少气":"《奇病论》命名问答、《脉解》所释经候、《示从容论》脉浮大虚一段各有所指，不能仅由他条单一观察启动。",
    "病、咳、逆气、腠理开":"总论、比拟不是任何一次诊断。《皮部论》承皮毛中邪；“邪中”另见别书，不合并为风府或一般腠理开。",
    "司天失守、上羽、上征、夏伤暑":"遗编中天数不及另气接间、运气名与五音人名、同名时令诱因而未明同程者分别保留。",
}


def bind(loc,it,out):
    k=it["id"]
    if k in _EXTRA:
        require(not out.get("conditions",it["conditions"]) and "guard" not in out,k)
        out["conditions"]=list(_EXTRA[k])
        out["basis"]=out.get("basis","")+BASIS[k]
    return out


def verify(g,research):
    """由正式导出逐支核实。名义相同的题域和条件共用一个位置，另需条件、明否及五味签名不变。"""
    from global_math import freeze,SENSES
    p=g["program"]
    cites=g["citations"]
    def form(k):return g["formulae"][cites[k]["formula"]]
    def norm(word):return SENSES.get(word,word)
    rows={item["id"]:(loc,item) for loc in research["locations"] if loc["book"]=="素问"
          for item in loc["items"] if item["id"] in BASIS}
    require(rows.keys()==BASIS.keys()==set(BIND)|set(CONDITIONS),"素问题域覆盖")
    repeated=set()
    for k,(loc,item) in rows.items():
        f=form(k)
        s=f["subject"][1]
        require(item["quote"]==loc["text"][item["start"]:item["end"]] and
                f["when"][0]=="and" and f["unless"]==(["or","痈疽"] if k=="SW25.91@5" else ["or"]),k)
        if k in _EXTRA:require(f["when"]==["and",*_EXTRA[k]],k)
        if k in BIND:
            require(BIND[k]==s and s not in CONDITIONS.get(k,[]),k)
            point=("observed",norm(s))
        elif s in ("甘","苦","酸","辛","咸"):
            point=("taste",s)
        else:
            point=("scope",norm(s))
        targets=set(CONDITIONS.get(k,()))
        require(targets<=set(f["when"][1:]+f["unless"][1:]),k)
        expected={(("observed","能食"),False)} if k=="SW31.34@9" else {(point,True)}
        for field,positive in [("when",True),("unless",False)]:
            for w in f[field][1:]:
                target=("scope" if w in targets else "observed",norm(w))
                if target==point:repeated.add(k)
                expected.add((target,positive))
        if f["time"]:
            require(k in ("SW35.55@7","SW35.55@8") and f["time_role"]=="guard",k)
            expected.add((("time",freeze(f["time"])),True))
        j,=[n for n in cites[k]["laws"] if p["laws"][n][2]=="direct"]
        needs,head,_,refs=p["laws"][j]
        actual={(freeze(p["atoms"][abs(n)]),n>0) for n in needs}
        require(refs[k]==15 and len(needs)==len(expected) and actual==expected and
                (head>0)==(f["mode"]!="否定"),(k,actual,expected))
    require(repeated=={f"SW70B.31@{j}" for j in range(1,8)}|
            {f"SW66.{j}@1" for j in (49,53,56,59,62)},"气反与五方同支只取一次")
    require(form("SW31.32@1")["when"]==["and","汗出辄热","脉躁疾不为汗衰","狂言","不能食"]
            and form("SW31.32@1")["subject"][1]=="温病","评热病论原问")
    require(form("SW35.10@5")["subject"][1]=="至风府" and
            form("SW35.10@5")["object"][1]=="腠理开","疟论至风府")
