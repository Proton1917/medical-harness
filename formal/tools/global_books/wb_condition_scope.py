"""《温病条辨》病程前件与痛处。保留引述层次、原切片及未定的对读轴。"""
from global_ledger import require

# 只移明限辨证前件的时段。转归的所指时间、病案事实及明列先后次序另存。
_GUARDS = {}


def _guard(line, numbers, when, quote, basis):
    for n in numbers:
        _GUARDS[f"WB{line}@{n}"] = (when, quote, basis)


_guard("00B.18", (9,10,11,14), "七八日", "熱病七日八日",
       "原病篇第八条所引七八日限诊时。汗且自出、一日半死、一日死及后三日中有汗各依后句。")
_guard("00B.18", (13,), "得汗后", "熱病已得汗出而脈尚躁", "喘甚承已得汗后的脉候。")
_guard("00B.20", (2,3,15), "得汗后", "得汗", "所引得汗后辨脉躁盛或静，不能只据脉静就断生。")
_guard("00B.29", (1,), "得汗后", "熱病已得汗", "得汗后仍脉躁而喘，方有复热之断。")
_guard("00B.31", (2,), "得汗后", "熱病已得汗而脈尚躁盛", "得汗后仍躁盛才据此辨死征，后文仍有得法可生之说。")
_guard("00C.17", (9,11), "少愈", "病熱少愈，食肉則復，多食則遺",
       "所引食肉、多食都承少愈。中焦第八十六条注明言热病禁食在少愈之际。")
_guard("01C.1", (2,3), "发汗后", "發汗而汗不出者，必發斑疹，汗出過多者，必神昏譫語",
       "上焦第十六条注分误发而不能蒸汗与一发而汗出不止，故两支都先有发汗。")
_guard("02B.13", (5,6), "下后", "下後作戰汗", "误用承气第二、三弊各有下后的限定，保留可能与断言之别。")
_guard("02B.32", (1,), "下后", "溫病下後，邪氣已淨", "下后再辨邪净与否，不以温病、邪净二项径推脉静身凉。")
_guard("02D.10", (2,), "下后热退", "下後熱退，不可即食，食者必復",
       "中焦第三十二条食者承下后热退而即食。吴注说必为断然之词，限于符合前件的任一病者。")
_guard("02D.13", (3,), "十至二十日", "但與復陰，自能便也",
       "十数日乃至二十日说下后未便已历之久，沿用前两项的时段。自便是与复阴后的预期，未指定自便之日。")
_guard("02F.3", (10,), "久", "本身陽氣久而生熱也", "此处承人身湿郁已久，不给久字定日数。")
_guard("02H.35", (2,), "久", "久則釀熱", "久则酿热承秽湿着里日久，前述舌黄脘闷、气机不宣仍属本条证候。")
_guard("02K.7", (9,), "初起", "初起腹痛脹者易治", "初起限所见。依后句不痛并不胀对举，腹痛与腹胀并取。")
_guard("02K.7", (10,), "日久", "日久不痛並不脹者難治", "日久限所见。痛、胀两项承上句腹字，各需明否。")
_guard("06C.9", (46,), "日久", "脾不能運，久而生蟲", "日久承脾不能运，未定日数。")
_guard("06D.8", (28,), "七日后", "七日以後，本身氣血用事", "承七日以后脏真之火炼毒成浆，与七日以前外感用事分开。")

# 限定词原文保留。正反两处共用有据的部位，不据方名反推其主治已全。
_SITES = {
    "WB01F.12@1": ({"咽痛":("咽","痛"),"喉阻":("喉","阻")}, {},
                    "上焦第四十五条分别明言喉阻、咽痛。"),
    "WB01F.16@3": ({"阻甚":("喉","阻甚")}, {"不痛":("咽","痛")},
                    "银翘马勃散方后承本条喉阻咽痛，加药支取咽不痛、喉阻甚。CM069 同。"),
    "WB01I.13@1": ({}, {"不痛":("$pain_site","痛")},
                    "CM069 伤燥条亦作不痛。部位用待定变量，未与注文头痛、身痛对齐。"),
    "WB02K.7@9": ({"腹痛":("腹","痛"),"腹胀":("腹","胀")}, {}, "CM069 第八十六条同举腹痛胀与不痛并不胀。"),
    "WB02K.7@10": ({}, {"不痛":("腹","痛"),"不胀":("腹","胀")}, "不由缺记腹痛、腹胀推得两项明否。"),
    "WB03H.13@4": ({}, {"腹中不痛":("腹","痛")}, "下焦第六十六条腹中不痛与同条注文腹不痛同指。"),
    "WB03H.14@2": ({}, {"腹不痛":("腹","痛")}, "本注承上条久痢腹中不痛。"),
    "WB03E.27@5": ({"痛甚":("胁","痛甚")}, {}, "下焦第四十一条香附旋覆花汤方后的痛甚承正文胁痛，腹满另有加法。"),
}
_BI = {f"WB02I.17@{n}" for n in range(10,14)}
_START = {"WB04B.11@12","WB04B.11@13"}
_EXTRA = {
    "WB02B.32@2": (dict(op="after",event="下",scope="course"),"承上文温病下后，数日后复聚只在可能后果中，不要求已见复聚。"),
    **{k:(dict(op="phase",phase="onset",scope="episode"),"初起限外感的论述范围，卫营与阴阳的先后仍为所论次序。") for k in _START},
    **{k:(dict(op="phase",phase="下后热退",scope="course"),
          "中焦第三十二条及注。全段承阳明温病下后热退。")
       for k in ("WB02D.10@3","WB02D.10@4","WB02D.10@5","WB02D.11@3","WB02D.11@4")}
}


def bind(loc,it,out):
    k=it["id"]
    out=_resolve(loc,it,out)
    if k not in _GUARDS and k not in _SITES and k not in _BI and k not in _EXTRA:
        return out
    a=out.setdefault("bind",{})
    notes=[out.get("basis","")]
    if k in _GUARDS:
        when,quote,basis=_GUARDS[k]
        require(it["time"]==when and quote in loc["text"] and out.get("time"),k)
        out["time_role"]=a["time_role"]="guard"
        notes.append(basis)
    if k in _EXTRA:
        marker,basis=_EXTRA[k]
        if k!="WB02D.10@5":
            require(marker not in a.get("required_times",()),k)
            a["required_times"]=[*a.get("required_times",()),marker]
        notes.append(basis)
    if k=="WB02D.10@2":
        require(it["object"]=="即食必复" and out["strength"]=="necessary",k)
        out.update(guard=["and","即食"],object="复",quantifier="forall")
    if k=="WB02D.10@4":
        require("勿令飽" in it["quote"] and it["object"]=="过饱",k)
        out.update(object="饱")
        notes.append("勿令饱与下句饱则必复同指，不加超过饱的程度。")
    if k=="WB02D.10@5":
        require("勿令飽，飽則必復，復必重也" in loc["text"] and out["strength"]=="necessary",k)
        out.update(time=_EXTRA[k][0],time_role="guard",
                   subject="阳明温病",guard=["and","饱"],quantifier="forall")
        a["time_role"]="guard"
        a["conjunction"]=["复","复必重"]
        notes.append("依吴注下后暴食之禁及 WB02D.paths，饱则必复限本证下后热退。另可就近承周十二时后，未据此排除先前食饱。复必重限本句所说之复。")
    if k=="WB02D.11@3":
        out.update(subject="阳明温病")
        a["subject"]="阳明温病"
    if k=="WB02D.11@4":
        require("一日後，稍可食清而又清之物，若稍重濁，猶必復也" in loc["text"] and
                a["forecast_strength"]=="necessary",k)
        out.update(time=dict(op="after",event="一日",scope="course"),time_role="guard",
                   subject="阳明温病",guard=["and",it["subject"]],quantifier="forall")
        a["time_role"]="guard"
        notes.append("一日后仍须择食，若稍重浊承上句。吴注明释必为断然之词，非单案。")
    if k=="WB02D.13@3":
        require(it["conditions"]==["津液伤"],k)
        out["guard"]=["and","津液伤","已与复阴"]
    if k=="WB02K.7@9":
        require(it["conditions"]==["腹痛胀"],k)
        out["guard"]=["and","腹痛","腹胀"]
    if k in _SITES or k in _BI:
        if k in _BI:
            require("寒勝則痛，痛者加" in loc["text"],k)
            pos,neg={},{}
            bearers={"痛":["condition","暑湿痹"]}
            notes.append("中焦第六十八条以暑湿痹立方，注中寒胜则痛承本痹证，未指定某一关节。")
        else:
            pos,neg,basis=_SITES[k]
            bearers={word:["site",site] for word,(site,_) in {**pos,**neg}.items()}
            notes.append(basis)
        guard=out.get("guard",["and",*out.get("conditions",it["conditions"])])
        require(set(bearers)<=set(w for w in guard[1:] if isinstance(w,str)),k)
        for name,delta in (("observation_bearers",bearers),
                           ("observation_features",{w:v for w,(_,v) in pos.items() if w!=v}),
                           ("observation_negatives",{w:v for w,(_,v) in neg.items()})):
            if delta:
                require(not a.get(name,{}).keys()&delta.keys(),k)
                a[name]={**a.get(name,{}),**delta}
    out["basis"]="".join(notes)
    return out


def verify(g):
    """逐支核时间与肯否的实际前件。引文、推测只核释义，不激活。"""
    from global_math import freeze
    from global_program import phase
    program=g["program"]
    refs=g["citations"]

    def read(k):
        return g["formulae"][refs[k]["formula"]]

    def bodies(k):
        return [{(freeze(program["atoms"][abs(i)]),i>0) for i in body}
                for j in refs[k].get("laws",())
                for body,_,kind,sources in [program["laws"][j]]
                if kind=="direct" and k in sources]

    for k in sorted(_GUARDS.keys() | _EXTRA.keys()):
        f=read(k)
        required=[]
        if k in _GUARDS or k.startswith("WB02D."):
            require(f["time_role"]==f["args"]["time_role"]=="guard" and f["time"],k)
            required.append(f["time"])
        else:
            require(f["time_role"]=="result",k)
        if k in _EXTRA and k!="WB02D.10@5":
            marker=_EXTRA[k][0]
            require(marker in f["args"]["required_times"],k)
            required.append(marker)
        layers=bodies(k)
        if refs[k]["use"] in ("quotation","conjecture"):
            require(not layers,k)
            continue
        require(layers and all((("time",phase(t)),True) in layer for layer in layers for t in required),k)
    for k,word in (("WB02D.10@2","即食"),("WB02D.10@5","饱"),("WB02D.11@4","食稍重浊"),
                   ("WB02D.13@3","已与复阴")):
        require(all((("observed",word),True) in b for b in bodies(k)),k)
        if k!="WB02D.13@3":
            f=read(k)
            require(f["quantifier"]=="forall" and f["subject"][1]=="阳明温病" and
                    (f["strength"]=="necessary" or f["args"].get("forecast_strength")=="necessary"),k)
    require(read("WB02D.10@2")["time"]==read("WB02D.10@5")["time"] and
            read("WB02D.10@4")["object"][1]=="饱","阳明温病下后食禁")

    concrete={
        "WB01F.12@1": [(("observed","咽痛"),True),(("observed_on",("site","喉"),"阻"),True)],
        "WB01F.16@3": [(("observed","咽痛"),False),(("observed_on",("site","喉"),"阻甚"),True)],
        "WB01I.13@1": [(("observed_on",("site","$pain_site"),"痛"),False)],
        "WB02K.7@9": [(("observed","腹痛"),True),(("observed","腹胀"),True)],
        "WB02K.7@10": [(("observed","腹痛"),False),(("observed","腹胀"),False)],
        "WB03H.13@4": [(("observed","腹痛"),False)],
        "WB03H.14@2": [(("observed","腹痛"),False)],
        "WB03E.27@5": [(("observed_on",("site","胁"),"痛甚"),True)],
        **{k:[(("observed_on",("condition","暑湿痹"),"痛"),True)] for k in _BI}
    }
    for k,expected in concrete.items():
        layers=bodies(k)
        require(layers and all(set(expected)<=b and not any(
            a in (("observed","痛"),("observed","不痛"),("observed","不胀")) for a,_ in b)
            for b in layers),k)
    for j,stage in ((9,"onset"),(10,"日久")):
        require(read(f"WB02K.7@{j}")["time"]["phase"]==stage,"滞下初久")
    arg=read("WB01I.13@1")["args"]
    case=g["open_readings"]["WBA.395.a"]
    require(arg["pain_site"] is None and arg["alignment_axes"]==case["domain"]==["person","site","time"]
            and len({tuple(sorted(r["active"])) for r in case["results"]})==8
            and all(r["compatible"]==(len(r["active"])<3) for r in case["results"]),"伤燥痛处未决")
    # 句末百日仍限定预断，不能因修复时间前件而普改预后时间。
    require(all(read(f"WB02D.12@{i}")["time_role"]=="result" for i in range(7,12)) and
            read("WB02D.12@11")["time"]==dict(op="day_number",value=100),"百日死")
    _check_references(g,read,bodies)


# 中焦八十九条加减。序位只区别所叙两次便与复痛，不补两次发作相隔多久。
_HISTORY=(("腹痛甚","欲便"),("便","腹痛减"),("再腹痛","再便"))
_AFTER=dict(op="after",event="便",occurrence=0,scope="episode")
_ORDER=dict(op="sequence",scope="episode",
            events=[["腹痛甚欲便",0],["便",0],["腹痛减",0],["腹痛",1],["便",1]])
_PARTS=[f"WB02K.25@{i}" for i in range(2,5)]
_MODS=[f"WB02K.25@{i}" for i in range(5,9)]
_DOSE="WB02B.43@4"
_FIRST=dict(op="after",event="服一杯",after_dose=1,prescription="新加黄龙汤",scope="episode")


def _course(loc,it,out):
    k=it["id"]
    a=out.setdefault("bind",{})
    a.update(shared_course=True,shared_episode=True)
    if k==_DOSE:
        require("先用一杯" in loc["text"] and "頓服之，如腹中有響聲，或轉矢氣者" in loc["text"],k)
        out.update(time=_FIRST,time_role="guard")
        a.update(time_role="guard",prior_dose=1,dose_event_required=True,antecedents=["WB02B.43@3"])
        out["basis"]=out.get("basis","")+"承同次新加黄龙汤首杯顿服之后。CM069 作轉失氣，底本作轉矢氣。腹响或转矢气各可辨欲便，未必已便。"
        return out
    require("腹痛甚欲便，便後痛減，再痛再便者，白滯加附子" in loc["text"] and "紅滯加肉桂" in loc["text"],k)
    out["basis"]=out.get("basis","")+"中焦第八十九条方后，三段同属本次病程的一次发作，白滞、红滞分别承接。CM069 同。再字表示复见，不限定总共只有两次。"
    if k in _PARTS:
        n=_PARTS.index(k)
        out.update(subject="病者",role="premise",joint=[k,*_MODS])
        a.update(premise=["and",*_HISTORY[n]],prescription="加减芩芍汤")
        if n<2:a.update(theme="$patient",bearer="$patient")
        if n:
            out.update(time=_AFTER if n==1 else _ORDER,time_role="guard")
            a["time_role"]="guard"
        return out
    color="白滞" if k in _MODS[:2] else "红滞"
    require(it["conditions"]==["上述腹痛便次变化",color],k)
    terms=[w for pair in _HISTORY for w in pair]
    out.update(guard=["and",*terms,color],time=_ORDER,time_role="guard",
               joint=[*_PARTS,*out["joint"]])
    a.update(time_role="guard",antecedents=_PARTS,
             required_times=[*a.get("required_times",()),_AFTER],
             observation_bearers={**a.get("observation_bearers",{}),
                                  **{w:["episode","本次发作"] for w in terms}})
    return out


# 释义仍按各行的原说话人及语气读。引文不因此转成本书断言。
_REFS={}
def _link(block,nums,refs,why,*guards):
    for n in nums:
        _REFS[f"WB{block}@{n}"]=([f"WB{block}@{i}" for i in refs],why,["and",*guards])


_link("03D.20",[9],range(5,9),"邵新甫所举第二条，误认阳明实证是所虑之事，不要求已有误诊。",
      "伤寒发热","经水适来","昼明夜剧","谵语见鬼")
_link("03D.20",[17],range(10,17),"第三条承七八日脉迟身凉诸候。无表证是邵氏所辨，不能把上一条的伤寒发热移来。",
      "中风寒热","经水适来","脉迟","身凉","胸胁满如结胸","谵语")
_link("03F.48",[34,35],range(30,34),"引文两方共承四候。吴氏随后分别解释通补，未说合用。",
      "心中痞","留气结胸","胸满","胁下逆抢心")
_link("05B.2",[6],range(1,6),"张石顽引文。取产后元亏、恶露上攻为背景，眼花头眩与两或分支列举。另可读作眼花头眩兼后列候。急限定行法。",
      "元气亏损","恶露乘虚上攻",["or","眼花头眩",["and","心下满闷","神昏口噤"],"痰涎壅盛"])
_link("05C.6",[13],[12],"所述多获效限吴氏自述屡用加味大定风珠，未给分母，不判个案必效。",
      "产后","惊悸","脉芤","已用加味大定风珠")
_LOWER=["下焦阴阳两伤","八脉告损","急不能复","胃气尚健"]
_link("05C.19",[4],[1,2],"无湿热证是本方首支所需的条件，未据余项反推患者确无湿热。",*_LOWER)
_link("05C.19",[8],[1,5,6,7],"以上数条取开头两伤支及男子肾虚诸证。近指男子三证也可读。三证分举，并非每人全有。",
      ["or",["and",*_LOWER],["and","属肾虚",["or","男子遗精滑泄","男子精寒无子","男子腰膝酸痛"]]],"有湿热")
_link("05C.19",[13],range(9,13),"老年体瘦痱中为本支。头晕耳鸣、左肢麻痹、缓纵不收依本段并举，保留读成同一组兼候的可能。",
      "老年体瘦痱中")
_HOT=["or","风温致痉","风热致痉","风暑致痉","燥火致痉"]
_link("06A.17",[9],[8],"按语此字收前列四种热痉，不含前面的风寒、风湿。",_HOT)
_link("06A.17",[10],[8,9],"后世统称限所举四类瘛证，保留吴氏痉瘛之别，不作双向同义。",_HOT)
_link("06B.3",[6],[3,4,5],"寒痉有汗辨柔痉，同一支说风多寒少。所云之类是举例，WB06B.paths 另试太阳证体强与脉沉迟俱有的例子。","有汗")
_link("06B.3",[9],[3,4,8],"寒痉无汗辨刚痉，同一支释其归属，非由一切刚痉倒推寒痉。","无汗")
_link("06B.17",[14,15],[6],"湿痉篇举上焦第四十七条太阴湿温喘促所用加法。与银翘马勃散并列，不以见痉为先决。","太阴湿温","喘促")
_COUGH=["连咳数十声不能回转","半日方回如鸡声","近世用大黄"]
_link("06E.2",[19],[18],"近世用大黄者承小儿连咳本证。未说先服上方。",*_COUGH)
_link("06E.2",[28],[18,19,25,26,27],"徒伤承该证误用大黄。药性之说用于解释，不由药名直接断定已发生损伤。",*_COUGH)
_link("04A.11",[28],range(22,28),"吴氏归因于不知有经的积弊。仲景引语列举其状，未立四项全具的诊断条件。","不知有经")
_YANG=["面目俱赤","语声重浊","呼吸俱粗","大便闭","小便涩","苔老黄","但恶热","不恶寒","日晡加重"]
_OUT=["暑温","湿温","温疟"]
_link("02A.4",[31],[27,28,29,30],"中焦首条注先言证同而脉异，再举浮洪躁甚、邪气近表，故字接白虎支。依正文及 CM069 第 396、397 行，共承九候与三项排除。甚则苔黑有芒刺不列为必具。另可就脉浮一句宽读为出表之理，也可把脉浮单列为首条例内的脉候；均不据此改动前文脉浮不可下的读法。",
      *_YANG,"脉浮洪躁甚")
_link("02J.26",[6],range(1,5),"本条太阴脾疟兼烦躁甚可另服。未要求已服黄连白芍汤。",
      "太阴脾疟","寒起四末","不渴多呕","热聚心胸","烦躁甚")
_link("03A.5",[7],range(1,5),"下焦第二条注若伤之太甚承温病误表津液被劫，汗自出、中无所主为救逆支。另可连读前一句心中震震、舌强神昏。",
      "津液被劫","汗自出","中无所主")
_link("03C.8",[8],range(1,7),"甚承所列蓄血证候，非任一症状甚。未要求已用桃仁承气汤。",
      "少腹坚满","小便自利","夜热昼凉","大便闭","脉沉实","蓄血甚")
_link("03D.1",[8],range(1,5),"甚至承本条妇女温病原证，十数日不解才有邪陷发痉支，不补确切病日。",
      "妇女温病","经水适来","脉数耳聋","干呕烦渴","十数日不解","邪陷发痉")


def _resolve(loc,it,out):
    k=it["id"]
    if k==_DOSE or k in _PARTS or k in _MODS:return _course(loc,it,out)
    if k not in _REFS:return out
    refs,why,guard=_REFS[k]
    a=out.setdefault("bind",{})
    out.update(guard=guard,basis=out.get("basis","")+why)
    a.update(antecedents=list(refs))
    if k=="WB02A.4@31":
        require("證同而脈異也，浮洪躁甚，邪氣近表" in loc["text"] and
                "脈浮則出表為順，故以白虎之金飆以退煩熱" in it["quote"],k)
        out.update(subject="阳明温病",exceptions=_OUT)
        a.update(patient_class="阳明温病",shared_presentation=_YANG,
                 alternative_guard=["and",*_YANG,"脉浮"])
        a["antecedents"].extend(f"WB02A.3@{n}" for n in (1,2,4,6,7,8))
    if k=="WB03D.20@17":
        out.update(time=dict(op="day_in",days=[7,8]),time_role="guard")
    if k=="WB05B.2@6":
        out["time_role"]="result"
        a.update(time_role="result",alternative_guard=["and","元气亏损","恶露乘虚上攻","眼花头眩",
                                                      ["or",["and","心下满闷","神昏口噤"],"痰涎壅盛"]])
    if k=="WB05C.6@13":
        out.update(quantifier="instance")
        a.update(speaker="吴瑭",frequency="多",denominator=None,individual_result=False)
    if k=="WB05C.19@13":
        a.update(examples=["头晕耳鸣","左肢麻痹","缓纵不收"])
    if k=="WB06A.17@9":
        out.update(subject="痉",quantifier="unspecified")
    if k=="WB06A.17@10":
        a.update(expression="瘛证",speaker="后世",terminology_only=True)
    if k in ("WB06B.3@6","WB06B.3@9"):
        a.update(context_subject="寒痉",scope="episode",examples=["太阳证体强𠘧𠘧然","脉沉迟"])
    if k in ("WB06B.17@14","WB06B.17@15"):
        a["antecedents"].append("WB01F.22@1")
        a.update(method_listed=True,scope="episode")
    if k=="WB06E.2@28":
        out["subject"]="小儿连咳"
        a.update(intervention="大黄",bearer="小儿连咳")
    if k=="WB04A.11@28":
        out.update(subject="吴瑭",predicate="reported_view",relation="自述",quantifier="forall")
        a.update(topic="医道",content="常不明不行",attributed_to="吴瑭",
                 examples=["各承家技","顺旧","问病务口给","相对斯须便处药"])
    return out


def _check_references(g,read,bodies):
    from global_math import freeze
    from global_instantiation import signature,specialize
    refs=g["citations"]
    p=g["program"]
    for k in _REFS:
        f=read(k)
        require(f["when"]==_REFS[k][2] and f["args"]["antecedents"] and
                all(z in refs for z in f["args"]["antecedents"]),k)
        if k.startswith(("WB03D.20@","WB03F.48@","WB05B.2@")):
            require(refs[k]["use"]=="quotation" and not bodies(k),k)
        else:require(bodies(k),k)
    for k in ("WB06A.17@9","WB06A.17@10"):
        require(len(bodies(k))==4,k)
    require(read("WB05C.6@13")["args"]["individual_result"] is False,"获效为吴氏自述")
    _white_tiger(read,bodies)

    def primary(k):
        return {j for j in refs[k]["laws"] if p["laws"][j][2]=="direct" and p["laws"][j][3][k]&4}
    links={j for k in _MODS for j in primary(k)}
    for k in _PARTS:
        require(refs[k]["role"]=="premise" and refs[k]["use"]=="parameter" and
                primary(k)==links and set(refs[k]["laws"])==links,k)
    for k in [*_MODS,_DOSE]:
        f=read(k)
        slots=signature(f)["slots"]
        require({"person","course","episode"}<=set(slots) and "recipe" in f,k)
        env={slot:f["args"].get(slot,0) for slot in slots}
        bound=(("formulation",f["recipe"]),True)
        if k==_DOSE:
            require("dose_event" in slots and f["object"][1]=="欲便" and f["time"]==_FIRST,k)
            expected=[{bound,(("time",freeze(_FIRST)),True),(("observed",word),True)}
                      for word in ("腹响","转矢气")]
            require(all(row in bodies(k) for row in expected) and len(bodies(k))==2,k)
        else:
            color="白滞" if k in _MODS[:2] else "红滞"
            expected={bound,(("time",freeze(_AFTER)),True),(("time",freeze(_ORDER)),True),
                      (("observed",color),True)}
            expected.update((("observed_on",("episode","本次发作"),w),True) for pair in _HISTORY for w in pair)
            require(bodies(k)==[expected],k)
            require(read(_PARTS[1])["time"]==_AFTER and read(_PARTS[2])["time"]==f["time"]==_ORDER,k)
        # 用真实规则换入另一人的一次便、另一次发作或其他杯次，不能填满本次前件。
        for j in primary(k):
            law=p["laws"][j]
            needs,_=specialize(f,law,env)
            require(len(set(needs))==len(needs),k)
            for slot in ("person","course","episode")+(("dose_event",) if k==_DOSE else ()):
                other,_=specialize(f,law,{**env,slot:1})
                for n in range(len(needs)):
                    mixed=needs[:n]+[other[n]]+needs[n+1:]
                    require(not set(needs)<=set(mixed),(k,slot,n))
    for i,yes in ((5,True),(8,False)):
        left,right=(f"WB06B.3@{j}" for j in (i,i+1))
        require(bodies(right)==bodies(left)==[{(("scope","寒痉"),True),(("observed","perspiration"),yes)}],right)


def _white_tiger(read,bodies):
    from global_books.wb_limits import _case_valid,_refuted
    k="WB02A.4@31"
    f=read(k)
    law,=bodies(k)
    require(bodies("WB02A.3@4")==[law] and len(law)==14 and
            all((("class","WB",d),False) in law for d in _OUT) and
            f["unless"]==["or",*_OUT] and f["subject"][1]=="阳明温病",k)
    # 固定阳明温病。只给脉浮、只缺一个排除、脉支换读分别试。
    for yes,no,want in ((["脉浮"],[],(False,False)),([*_YANG,"脉浮洪躁甚"],_OUT[:-1],(False,False)),
                        ([*_YANG,"脉浮"],_OUT,(False,True)),([*_YANG,"脉浮洪躁甚"],_OUT,(True,False))):
        hits=tuple(_case_valid(w,set(yes),set(no)) and _refuted(f["unless"],set(yes),set(no))
                   for w in (f["when"],f["args"]["alternative_guard"]))
        require(hits==want,(k,yes,no))
