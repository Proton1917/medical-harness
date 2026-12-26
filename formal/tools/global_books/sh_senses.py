"""伤寒与中风的用法和范围。临床身份、论说对象、所中之寒及前后病程分别记录。
同一人可以有多重分类，原表和强制互换试验分开，任何分支都不以书名隔离患者。"""
from itertools import product
from global_ledger import require
from outline import FORMAL

SPLIT="SH06C.30@12"
COLD=("class","SH","伤寒")
WIND=("class","SH","中风")
WU=("class","WB","伤寒")
# 第96条仅把原有析取中的“中风”这一支接回临床病类。不是整个用方条件的主语替换。
BIND={"SH00.5@25":("topic","伤寒"),"SH03.3@9":("cause","寒毒"),SPLIT:WIND}
ROUTE="SH09.4@1"
BAN="SH09.4@2"
ADVICE="WB01D.17@2"
LIMITED="WB04A.3@22"

# 按原文行给出单称的词义根据。诊治条未指明总称或分称时只保留本条范围。
_GROUPS="""
8 序文 校定序论百病缓急。此处不是一名正在受诊的患者。
117 病因 以伤寒为毒承冬时严寒、触冒和寒毒说。此后另以中而即病命名，不能倒推所有触寒者已经发病。
125,133 通论 论伤寒之病的治序、常见病因，不能由常见风寒升为凡例都具第3条全候。
127 受寒 句首凡伤于寒，并同两感于寒作对照。未以太阳病第3条分称约束一切受寒者。
43,63 脉诊 分别论三日欲解与咳逆上气脉散，各保原诊候。首处还有问者设问，非新病案断言。
177,179 受病 起病与传否，紧邻太阳伤寒的命名，未明此日必重给命名条全部征候。
257,308,413,781,1000,1356 反例 伤寒原名与自汗、汗出、浮缓或形象中风并见；即使原来属狭义伤寒，仍不能由此保证当次无汗、脉紧。
347,719,777,1405 寒证 脉紧、无汗或转属前的发热等与特定伤寒候有交集。不在本条内补齐未出现的候。
310,316,349,490,492,499,523,525,571,731,749,754,815,936,952,954,959 方证 见各条水气、胸腹、病位、脉证或发黄的具体条件，不以方名反定太阳伤寒，未断定一切同名者兼有此证。
351,389,435,442,471,506,511,518,531,639,646,685,715,837,849,1222,1277 处置病程 原病类与当下状态分时。已汗、已下、误治、欲治或反推旧治各依原句，不能用早先的分类代替当前取证。
602,604,634,644,717,736 兼候 伤寒与结胸、往来寒热、外证、阳微结、风湿等同段。不能仅因兼候不同便断为矛盾，也不能反定其仍属初起太阳。
779,783,978,980,982 经次 明列阳明、少阳或三阴三阳受病转属，伤寒可作病程称呼，未保证各期仍在太阳。
970 少阳 与上句少阳中风对举，也可按伤寒之邪传来读。明判少阳仍需脉弦细、头痛、发热，不从吴氏起于足太阳直接转入。
1161,1163,1165,1167,1169,1171,1175,1180,1184,1188,1190,1192,1194,1196,1200,1202,1220,1227,1279 厥利病程 时序和症候依各条。原词在厥热、下利、哕等多种状态出现，不能用第3条初候或吴氏正条强填当前所见。
1289 复核 本是霍乱今是伤寒，前病与今病分述，阳明与否又分辨属和后续复核。
1344,1385 中风 两篇重见阳气反微、中风汗出而反躁烦。脉位和虚实仍受上下文限制，不扩为凡中风都汗出躁烦。
"""
_COMPOUNDS={
    "伤寒论 校定伤寒论 伤寒杂病论 伤寒热病证候":"书名、校定、篇内论题或编排范围，不是患者归类。",
    "冬伤寒":"冬受寒和后来的发病分时，不直接作为本次伤寒分称。",
    "表中风寒 阳微卫中风":"表中风寒或卫中风有受邪者与所受之邪，未按字面拆出病名。",
    "伤寒所致太阳 形作伤寒":"所致或形似都不是同义关系，痓湿暍另论。",
    "太阳伤寒 太阳中风":"有经名限定。保留各自局部病名，不把分称倒推成在诊时一定有全部初候。",
    "伤寒五六日或中风 伤寒或中风":"沿第96、101条选择语境。五六日的作用域与方证是否齐备另核。",
    "妇人中风 妇人伤寒":"保留妇人及经水时序，不由裸病名赋经水状态。",
    "伤寒中风":"第158条另有反下后的脉证。金鉴以毋论两者解释，不将两症并列强作同一发病。",
    "伤寒痞利 伤寒吐下后 伤寒发热 本条伤寒发热者":"分别有痞利、吐下病史、发热等限定，不能只取伤寒。",
    "阳明中风 少阳中风 太阴中风 少阴中风 厥阴中风":"中风有经别，不能抹去经名或一律转作太阳中风。"
}
_ARCHIVE={
    "方":("SH","傷寒論條辨"),"成":("library","註解傷寒論"),
    "鉴":("library","醫宗金鑑·訂正仲景全書傷寒論註"),
    "柯":("resumeWBB","傷寒來蘇集"),"辑":("library","傷寒論輯義"),
    "玉":("library","金匱玉函經"),
}
_QUOTES="""
481 玉222 中風，五六日，傷寒，往來寒熱 传本语序不同，未改底本断句。
481 方197 言傷寒與中風當五六日之時。皆有此往來寒熱已下之證也。五六日。大約言也。 方有执将约略的日次分配给两种语境。
481 成759 中風者，或傷寒至五六日也。 旧分项的日数随伤寒。
481 成759 或中風，或傷寒，非是傷寒再中風，中風復傷寒也。 并列语境不要求先后重感。
497 成759 謂或中風、或傷寒也。 成注连及不必悉具一条。
680 鉴612 毋論傷寒中風，表未解總不當下。 金鉴连读为两种可能。
308 柯970 傷寒脈當緊，然亦有脈緩者 柯氏明言有缓脉例。
785 柯974 且陽明中風，有脈浮緊者，又有脈浮大者 中风不必全与太阳篇缓脉同列。
783 柯1782 概言傷寒，不是專指太陽矣。 只取此转属处的明释，不向全书扩张。
970 玉398 傷寒，脈弦細，頭痛發熱者，屬少陽， 传本不附无汗条件。
970 成1282 脈細者，邪漸傳裡，雖頭痛、發熱，為表未解。 所知表未解不等于可发汗。
970 方770 此以寒言。寒主血。故禁汗。對舉以示教也。 与第264条风寒对举。
970 鉴1215 不曰少陽傷寒，而曰傷寒，略言之也。謂此少陽病是從傷寒之邪傳來也。 从伤寒传来与当前所归分开。
970 鉴1215 頭痛發熱無汗，傷寒之證也，又兼見口苦、咽乾、目眩少陽之證，故曰屬少陽也。 追加四项另试，不倒填底本。
970 鉴1216 以其脈弦細，故知邪入少陽之界也。 王肯堂以弦细辨。
970 柯2491 但見頭痛發熱，而不見太陽脈證 柯氏另给明否，不能由沉默推出。
970 柯2492 則弦細之脈，斷屬少陽，而不可作太陽治之矣 柯氏按当前脉证辨，不由起病部位断治。
"""


def _quotes():
    out=[]
    cache={}
    for row in _QUOTES.strip().splitlines():
        target,ref,q,note=row.split(" ",3)
        folder,title=_ARCHIVE[ref[0]]
        if title not in cache:
            cache[title]=(FORMAL/".lake"/"tmp"/folder/(title+".txt")).read_text(encoding="utf-8").splitlines()
        n=int(ref[1:])
        line=cache[title][n-1]
        require(q in line,(ref,q))
        out.append(dict(line=int(target),archive=title,archive_line=n,start=line.index(q),quote=q,note=note))
    return out


def _inventory(research,read):
    notes={}
    for row in _GROUPS.strip().splitlines():
        numbers,category,note=row.split(" ",2)
        for n in map(int,numbers.split(",")):
            require(n not in notes,n)
            notes[n]=(category,note)
    extra={t:v for group,v in _COMPOUNDS.items() for t in group.split()}
    entries={}
    used=set()
    for loc in research["locations"]:
        if not loc["batch"].startswith("SH"):continue
        for it in loc["items"]:
            k=it["id"]
            s=read(k)["subject"][1]
            if "伤寒" not in s and "中风" not in s:continue
            require(loc["text"][it["start"]:it["end"]]==it["quote"],k)
            if s in ("伤寒","中风"):
                tag,note=notes[loc["line"]]
                used.add(loc["line"])
            else:
                tag,note="相关词组",extra[s]
            entries[k]=dict(line=loc["line"],subject=s,category=tag,reason=note,
                            mode=it["mode"],speaker=it["speaker"],layer=it["layer"])
    require(set(notes)==used and all(k in entries for k in BIND),"伤寒和中风单称范围")
    return entries


def _paths(read):
    from global_math import normal_forms
    from .sh_limits import _hit
    f=read(SPLIT)
    require(f["subject"][1]=="伤寒五六日或中风" and f["object"][1]=="小柴胡汤" and
            f["when"][:4]==["and","往来寒热","胸胁苦满","默默不欲饮食"],"96")
    trials=[]
    for b,terms in enumerate(normal_forms(f["when"])):
        # 明否仍据原输入词，不将缺失的证据反作另一面。
        given=[w for w,v in terms if v]
        require(len(given)==len(terms) and _hit(f,given) and
                all(not _hit(f,[x for x in given if x!=w]) for w in given),b)
        trials.append(dict(branch=b,required=given,withdrawals=len(terms)))
    scope=[]
    for sh,wind,day,near in product((False,True),repeat=4):
        # 给定五六日可满足约五六日，反向不一定；不补约略日数的临界值。
        if day and not near:continue
        scope.append(dict(cold=sh,wind=wind,day_five_or_six=day,near=near,
            selected=(sh and day) or wind,fang=(sh or wind) and near,combined=sh and day and wind))
    return dict(source=SPLIT,alternatives=[["scope","伤寒五六日"],list(WIND)],clauses=trials,scope=scope,
        reading="SH.481.1 取两种选择语境。成注五六日随伤寒；方氏两者均约五六日；又试两类须兼具的加强条件，兼具不证明先后重感。病类资格另须合上任一完整方证。")


def _joint(read):
    """按实际公共式编译第265条两步与吴氏治法，分别试原读、两个单向及强统一。
    观察不随标签重命名。仅检查这一条归属和所列规范，不以体系名称另定患者。"""
    from global_class_keys import PROJECTIONS,SAME_NAME
    from global_program import Table,content,circumstances,sign
    from global_closure import consequences
    p=read(ROUTE)
    require(p["when"]==["and","弦细","头痛","发热"] and p["unless"]==["or"] and
            PROJECTIONS[ROUTE]==("class","SH","少阳"),"265")
    require(any(a==WU and b==COLD and ROUTE in ks for a,b,ks in SAME_NAME),"强统一分支")
    hit=read(BAN)
    require(content(BAN,hit)==("forbidden","act","induced_sweating") and
            content(ADVICE,read(ADVICE))==("advised","act","induced_sweating"),"同次发汗")
    t=Table()
    for k in (ROUTE,BAN,ADVICE):t.declaration(k,read(k),15,"rule")
    def law(k):
        j,=[x for x in t.routes[k] if t.rules[x][2]=="direct"]
        return j
    route,ban,prefer=map(law,(ROUTE,BAN,ADVICE))
    cold,wu=t.code(COLD),t.code(WU)
    sy=t.code(PROJECTIONS[ROUTE])
    signs=[t.code(*sign(x)) for x in p["when"][1:]]
    require(set(t.rules[route][0])=={cold,*signs} and t.rules[ban][0]==[sy] and
            t.rules[prefer][0]==[wu],"主体与脉证")
    t.add([t.rules[route][1]],sy,"link/state."+ROUTE,15,"bridge")
    t.principles()
    original=list(range(len(t.rules)))
    to_wu=t.add([cold],wu,"另试伤寒论到吴氏",8,"bridge")
    to_sh=t.add([wu],cold,"另试吴氏到伤寒论",8,"bridge")
    rules=[[*v,t.sources[j]] for j,v in enumerate(t.rules)]
    rows=[]
    # 先给彼此独立的病名，另给脉、头痛和发热。未给某病类只表示缺证。
    givens=list(product((False,True),repeat=5))
    inputs=[[a for a,x in zip((cold,wu,*signs),bits) if x] for bits in givens]
    for forward,reverse in product((False,True),repeat=2):
        active=original+([to_wu] if forward else [])+([to_sh] if reverse else [])
        _,hits,errors=consequences(rules,active,inputs)
        records=[]
        for j,flags in enumerate(givens):
            sh,wb,*values=flags
            expected_sy=(sh or (wb and reverse)) and all(values)
            expected_advance=wb or (sh and forward)
            require(expected_sy==(j in hits[route])==(j in hits[ban]) and
                    expected_advance==(j in hits[prefer]) and
                    (j in errors)==(expected_sy and expected_advance),"少阳转用方向")
            records.append([*flags,j in hits[route],j in hits[prefer],j in errors])
        rows.append(dict(sh_to_wb=forward,wb_to_sh=reverse,trials=records))
    return dict(sources=[ROUTE,BAN,ADVICE],columns=["原给伤寒论伤寒","原给吴氏伤寒","弦细","头痛","发热",
        "属少阳并触发禁汗","吴氏宜发汗","当次相斥"],directions=rows,
        boundary="两端伤寒按独立归属或有向转用给出。原读同时给足两个病名亦可相冲。若最喜发汗不作当次最终建议，则仅有原文两种说法，不据本组推出同次冲突。")


def _counterparts(read):
    """在同一组临床证据上另试三种第265条辨属和吴氏治法所指；不逆推前提。"""
    from .sh_limits import _hit
    base=read(ROUTE)
    requirement=read(LIMITED)
    more=["无汗","口苦","咽干","目眩"]
    require([read(f"SH09.2@{i}")["object"][1] for i in (1,2,3)]==more[1:] and
            requirement["when"]==["and","阴精有余","阳气不足","寒邪相搏","汗不能自出"],"两种额外限定")
    gold=dict(base,when=[*base["when"],*more])
    # 另给“不见太阳脉证”作为本地释义输入，不从未标太阳病推出。
    ke=dict(base,when=[*base["when"],"不见太阳脉证"])
    data=[]
    for add,absent,wu_signs in product((False,True),repeat=3):
        evidence=base["when"][1:]+(more if add else [])+(["不见太阳脉证"] if absent else [])
        evidence+=requirement["when"][1:] if wu_signs else []
        support=[_hit(q,evidence) for q in (base,gold,ke)]
        advice=[_hit(read(ADVICE),evidence),_hit(requirement,evidence)]
        data.append(dict(given=evidence,assignment=support,advice=advice,
                         conflict_if_final=[[s and a for a in advice] for s in support]))
    return dict(trials=data,classifications=["第265条本文","金鉴兼无汗及少阳三候","柯琴不见太阳脉证"],
        treatments=["暑温第25条注文","卷四另列四项均需"],
        scope="固定同一人同一诊次，独立给齐两书伤寒及弦细、头痛、发热。卷四另句不用于改写卷一正文。无汗与汗不能自出在本表未设双向同义。")


def _names(read):
    from .sh_limits import _hit
    cold,wind=read("SH05A.4@1"),read("SH05A.3@1")
    require(cold["subject"][1]==wind["subject"][1]=="太阳病" and
            cold["object"][1]=="伤寒" and wind["object"][1]=="中风","太阳病命名")
    cases=[]
    for heat in (None,"已发热","未发热"):
        y=["恶寒","体痛","呕逆","脉阴阳俱紧"]+([heat] if heat else [])
        cases.append(dict(fever=heat,receives_name=_hit(cold,y)))
    require(_hit(wind,["发热","汗出","恶风","脉缓"]) and not _hit(wind,["脉缓"]),"中风")
    # 只给五十八难所属关系，不能反向由总名得到某个分称。
    classes=[]
    for j in range(2,7):
        f=read(f"NJ57.6@{j}")
        require(f["args"]["parent"]=="伤寒总称",j)
        classes.append(f["args"]["child"])
    require("伤寒分称" in classes and "中风" in classes,"五十八难")
    return dict(terms=classes,classification_examples=cases,wind_guard=wind["when"],
        counterexamples=[dict(present=[c],parent="伤寒总称",requires_narrow=(c=="伤寒分称")) for c in classes],
        scope="五十八难明列总称和分称。只据其中一条子类关系，另一个分称可不成立。第2、3条命名都先给太阳病，不从所获名称反推全部观察。")


def generate(research,read,overrides):
    loc={l["key"]:l for l in research["locations"]}
    evidence=_quotes()
    catalog=_inventory(research,read)
    require(all(k not in overrides for k in (SPLIT,ROUTE,BAN,ADVICE,LIMITED)),"本批另有变体")
    ids=["SH03.3","SH03.5","SH05A.3","SH05A.4","SH05B.48","SH06A.22","SH06A.26",
         "SH06C.30","SH06C.41","SH07B.22","SH08B.3","SH09.2","SH09.3","SH09.4","SH09.5",
         "WB01A.8","WB01A.11","WB01D.3","WB01D.17","WB04A.3","WB06C.6","NJ57.6","NJ57.7"]
    passages={k:{w:loc[k][w] for w in ("line","chapter","book","clause")} for k in ids}
    require("已發熱或未發熱之文" in loc["WB01D.3"]["text"] and
            "不緩，則非太陽中風矣；不緊，則非太陽傷寒矣" in loc["WB01A.11"]["text"],"吴氏明引范围")
    reading=next(c for c in research["readings"] if c["id"]=="SH.481.1")
    require(reading["preferred"]=="伤寒与中风为选择语境","第96条校读")
    return dict(bindings={k:list(v) for k,v in BIND.items()},subjects=catalog,passages=passages,
        evidence=evidence,alternatives=_paths(read),joint=_joint(read),interpretations=_counterparts(read),
        names=_names(read),limits="单称不以一种病名统摄所有场合。文本所称、题内分称及仍须辨义的位置分开。主表保留本书临床键，跨书强合另试，不能据本表推成诊疗结论。")


def verify(research,read,overrides,data):
    require(generate(research,read,overrides)==data,"伤寒与中风词义及转用核验")
    area=data["alternatives"]
    require(len(area["clauses"])==8 and len(area["scope"])==12,"选择语境")
    require([x["receives_name"] for x in data["names"]["classification_examples"]]==[False,True,True],"发热未记")
    for row in data["joint"]["directions"]:
        require(sum(t[-1] for t in row["trials"])==1+row["sh_to_wb"]+row["wb_to_sh"],"伤寒强合")
    for row in data["interpretations"]["trials"]:
        require(row["assignment"]==[True,"无汗" in row["given"],"不见太阳脉证" in row["given"]]
                and row["advice"]==[True,"寒邪相搏" in row["given"]],"注家限读")
