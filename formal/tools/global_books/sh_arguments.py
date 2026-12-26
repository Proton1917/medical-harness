"""伤寒论既有关系的实参。时间、部位、剂次和论说层次作为参数保留，不据此新增诊断。"""
from itertools import product
from global_ledger import require
from outline import FORMAL
from .sh import number
from .sh_limits import _hit
from .sh_pulse import ARCHIVE,_parts

# 一项可以在同句中另有预后、依据或处方。只展开下列分项已经表达的判断。
_RANGES="""01.4:4,6 03.16:39 05A.12:1-4 05B.48:4,6 05B.61:18 06A.48:2 06B.15:1
06C.28:1,3 06C.41:3,4 06D.5:5,7,10,12 06D.10:5 06D.30:2 06D.43:3 07B.35:1
07B.40:3,5 08C.11:12 08E.6:2 08E.25:5,6,8 08E.33:3 12A.19:1 13.5:7,8 13.14:2 17.10:2"""
KEYS=tuple(f"SH{base}@{j}" for chunk in _RANGES.split()
           for base,indices in [chunk.split(":")] for j in _parts(indices))
STEPS={
    "SH06A.48@2":("发汗","时发热自汗"),
    "SH06C.28@1":("振栗","汗出而解"),
    "SH06C.28@3":("汗出","解"),
    "SH06C.41@4":("蒸蒸而振","复发热"),
    "SH06D.10@5":("解外","攻"),
    "SH07B.40@3":("解表","攻痞"),
}
NEXT={"SH06C.28@1":"SH06C.28@2","SH06C.28@3":"SH06C.28@4",
      "SH06C.41@4":"SH06C.41@5","SH06D.10@5":"SH06D.10@6","SH07B.40@3":"SH07B.40@4"}


def describe(key,f):
    if key not in KEYS:return None
    rel,v=f["relation"],f["object"][1]
    item=dict(patient=f["subject"][1],strength=f["strength"])
    if rel in ("当剧","愈期"):
        day=number(v.removesuffix("日"))
        require(day in (13,14,17),key)
        item.update(type="prognosis",outcome="加剧" if rel=="当剧" else "愈",
                    time=dict(op="day_number",value=day,scope="course"),time_role="result")
        if rel=="当剧":item.update(condition="阳结" if key.endswith("@4") else "阴结")
    elif rel in ("热所在","寒所在"):
        item.update(type="site",feature=rel[0],site=v,direction="signs_to_site")
    elif key in STEPS:
        first,second=STEPS[key]
        item.update(type="order",order=dict(op="before",first=first,second=second,scope="episode"),
                    role="plan" if f["mode"]=="宜" else "course")
        if key=="SH06C.41@4":item.update(after="复与柴胡汤",then="汗出而解")
    elif rel in ("再与","少与","继用","先与","后用","解表方","小和方","续服"):
        item.update(type="prescription",prescription=v,action="给方")
        if key=="SH05B.48@4":
            item.update(stage="after",after="复阳",preceding_prescription="甘草干姜汤")
        elif rel=="少与":
            item.update(quantity=dict(scale="qualitative",term="少"))
        elif rel=="继用":
            item.update(stage="subsequent",role="reported_course",action="饮")
        elif rel=="再与":
            item.update(action="再与",after="发汗" if key=="SH06B.15@1" else "下")
        elif rel in ("先与","后用"):
            item.update(role="plan",stage=1 if rel=="先与" else 2,
                        order=dict(op="before",first="小柴胡汤",second="柴胡加芒硝汤",scope="course"))
            if rel=="先与":item.update(purpose="解外")
        elif rel=="续服":
            item.update(prescription="大承气汤",action="停止",target="后服",after="一服利",dose_number=1)
        elif rel=="解表方":item.update(purpose="解表",stage=1)
        elif rel=="小和方":item.update(purpose="和解其外",degree="小和")
    elif rel=="灸处":
        item.update(type="intervention",action="灸",site="核上",site_reference="针处核起而赤",
                    quantity=dict(value=1,unit="壮",distribution="each",comparison="eq"))
    elif rel in ("下血后","吐后","攻后"):
        item.update(type="outcome",after=f["time"]["event"],time_role="history",outcome=v)
        if rel=="攻后":item.update(bearer="大便")
    elif rel in ("初便","后便","便况"):
        item.update(type="sign",bearer="大便",feature=v,
                    phase={"初便":"initial","后便":"later","便况":"unspecified"}[rel])
        if rel=="后便":item.update(previous="硬")
    elif rel=="自述":
        item.update(type="reported_observation",speaker="病人",claim=v,positive=f["mode"]!="否定",
                    diagnostic_assertion=False)
    elif rel=="本证":
        item.update(type="assessment",stage="prior",indication=v)
    elif rel=="反利归因":
        item.update(type="inference",evidence="反利",action="下",means="丸药",actor="医者",stage="prior")
    elif rel=="原则":
        item.update(type="treatment",action="治",reference="旧坏证病",target="再感异气所变之病")
    elif rel=="辨求":
        item.update(type="assessment",action="辨求",target=v,indication="身目黄")
    else:raise ValueError(key)
    return item


def _orders(apps,read):
    rows=[]
    for k,(first,second) in STEPS.items():
        seq=apps[k]["order"]
        if k in NEXT:require(read(NEXT[k])["object"][1]==second,k)
        require((seq["first"],seq["second"])==(first,second),k)
        rows.append(dict(item=k,tests=[[list(x),x.index(seq["first"])<x.index(seq["second"])]
                             for x in ((first,second),(second,first))]))
    a,b=apps["SH06D.5@10"],apps["SH06D.5@12"]
    require(a["order"]==b["order"] and a["prescription"]==a["order"]["first"]
            and b["prescription"]==b["order"]["second"],"先服后用")
    return rows


def _post(read,apps):
    tests=[]
    for k in ("SH06D.43@3","SH17.10@2","SH08E.25@8"):
        f=read(k)
        prior={"SH06D.43@3":"下血","SH17.10@2":"已行吐法","SH08E.25@8":"已攻"}[k]
        require(f["time_role"]=="history" and f["time"]["op"]=="after"
                and apps[k]["after"]==f["time"]["event"] and prior in f["when"],k)
        rest=[x for x in f["when"][1:] if x!=prior]
        tests.append(dict(item=k,prior=prior,missing=_hit(f,rest),given=_hit(f,rest+[prior])))
    return tests


def _sites(read,apps):
    keys=[f"SH05A.12@{n}" for n in range(1,5)]
    result=[]
    for k in keys[::2]:
        obs=read(k)["when"][1:]
        hits=[j for j in keys if _hit(read(j),obs)]
        sites={apps[j]["feature"]:apps[j]["site"] for j in hits}
        require(len(hits)==2 and set(sites)=={"热","寒"} and
                set(sites.values())=={"皮肤","骨髓"},k)
        result.append(dict(observations=obs,placements=sites))
    return result


# 各字的单位及药列范围按原方定位。不改药名锚点，不将前一味另列的用量扩及整方。
_EACH="""
05B.29 5,7,10 各一兩
05B.42 2,5,7 各十八銖
05B.46 10 各三兩
05B.53 2 各四兩
06A.29 2,5,7,9,11 各三兩
06B.33 7 各二兩
06B.37 2 各三兩
06C.14 2,4 各三兩
06C.32 11 各三兩
06D.16 4,6,8,11,13,15 各一兩半
06D.45 2 各三十個
07A.48 5,7,9 各三兩
08D.5 2,5,7,9 各一兩
11B.54 2,4 各三兩
12B.20 2,4,6 各三兩
13.12 2,4,6 各三兩
14.13 2,5,7,10,13,16 各等分
22.17 5,7,10 各一兩
22.41 2,5 各一兩半
22.44 4 各一兩
"""
CORRECTIONS={}
SUPPLEMENT={f"SH{base}@{j}":(q,"药名仍在原位，用量由本组末味的各字分配。")
            for base,positions,q in (r.split() for r in _EACH.strip().splitlines())
            for j in _parts(positions)}
SUPPLEMENT.update({
    "SH05B.10@3":("其氣上衝者，可與桂枝湯","不得与之承前桂枝汤，禁支要求不上冲。"),
    "SH05B.11@7":("桂枝本為解肌","不可与之的桂枝承本句所论，未补写汤字。"),
    "SH06A.22@2":("大青龍湯主之","不可服之指前句大青龙汤。"),
    "SH06D.42@2":("先此時自極吐下者，與調胃承氣湯","禁方承前段极吐下的对举，不能以后文独列方名代替。"),
    "SH08C.1@10":("大承氣湯主之","本句只写承气汤，采用承前方名读法，原读未补大字。"),
    "SH08C.8@2":("大便微鞕者，可與大承氣湯","不硬者不可与之所指为前句大承气汤。"),
    "SH08E.25@3":("以小承氣湯少少與","采用读按承前小承气，原句仅称承气汤，非后段大承气汤。"),
})
_KEPT={
    "SH01.23@3":"须发其汗与处置发汗同义，后句不须发汗是别一诊次。",
    "SH03.16@45":"温疫一本作疟的异文，不能移到前段重感于寒的温疟。",
    "SH07B.40@1":"表未解带明否，后文表解是后续时点。",
    "SH08B.12@2":"头不痛否定头痛，不能取前支必苦头痛。",
    "SH10.8@2":"当发身黄是预期，不能发黄有小便自利条件。",
    "SH12A.12@4":"本段以热五日说明自愈，首段热亦五日为前情。",
    "SH12B.15@9":"知母原作十八株，保留原读与铢字校读，不取萎蕤的十八铢。",
    "SH12B.15@11":"黄芩原作十八株，保留原读与铢字校读，不取萎蕤的十八铢。",
    "SH12B.37@1":"先温其里已说明先行，后文是所用方。",
    "SH12B.37@2":"乃攻其表已说明后行，后文是所用方。",
}


def _anchors(by):
    result={}
    for k in [*SUPPLEMENT,*_KEPT]:
        l,i=by[k]
        require(l["text"][i["start"]:i["end"]]==i["quote"],k)
        if k in SUPPLEMENT:
            q,why=SUPPLEMENT[k]
            require(l["text"].count(q)==1 and q not in i["quote"],k)
            if q.startswith("各"):
                require(i["relation"]=="用量" and l["text"].index(q)>=i["end"] and
                        q[1:].translate(str.maketrans("兩銖個","两铢个"))==i["object"],k)
            result[k]=dict(line=l["line"],supplement=q,reason=why)
        else:result[k]=dict(line=l["line"],kept=_KEPT[k])
    return result


# 语料中并列字的原位核查和少数可供替换的读法。每个前件都按同一病者、同一病程读取。
_SOURCES="""
26 成20 名曰陽結也。期十七日當劇。 加剧时日非已见事实。
26 成20 名曰陰結也。期十四日當劇。 两个日期分属各自的命名分支。
121 成293 從春分以後，至秋分節前，天有暴寒者，皆為時行寒疫也。 皆字只及这段时间的暴寒。
257 成520 先作甘草乾薑湯，復其陽氣，得厥愈足溫，乃與芍藥甘草湯 此处更作是改用后方，不是复用同一方。
345 成617 所謂先其時者，先其發熱汗出之時，發汗則愈。 相对于所举时发热自汗，不补固定时辰。
353 鉴764 若發汗、若吐、若下、若亡血、若亡津液，陰陽自和者，必自愈。 金鉴在亡津液前也有若字。
420 成701 飲水多喘者，飲冷傷肺也；以冷水灌洗而喘者，形寒傷肺也。 两条足以各别援用。
626 鉴1967 而曰或、曰時如者，謂兩陽歸併未定之病狀也。 或现解释与头项强痛、眩冒择支读法并列。
1125 鉴1556 即使利止，而脈仍前，欲絕不出 兼据方后利止与脉不出同列。
1130 鉴1622 今但四逆而無諸寒熱證 另有据四逆兼辨寒热的读法，不能据此删掉底本各个或支。
1216 成1561 大汗，若大下利，內外雖殊，其亡津液、損陽氣則一也。 成注把厥逆的原因合论，不据此省略厥冷。
1305 成1633 邪在中焦，則既吐且利。 与吐而不利、利而不吐两例区分。
"""


def _evidence():
    cache={}
    rows=[]
    for text in _SOURCES.strip().splitlines():
        n,ref,q,why=text.split(" ",3)
        book=ARCHIVE[ref[0]]
        if book not in cache:
            cache[book]=(FORMAL/".lake"/"tmp"/"library"/(book+".txt")).read_text(encoding="utf-8").splitlines()
        index=int(ref[1:])
        line=cache[book][index-1]
        require(q in line,ref)
        rows.append(dict(source=int(n),archive=book,line=index,start=line.index(q),quote=q,note=why))
    return rows


# 分出原句列举与后人分析出的析取；析取并非互斥。
_GUARD_REASONS={
    138:"若喘若哕承饮后腹满、小便不利两项。",175:"已发热、未发热均明列，不得将未记录当作未发热。",
    177:"颇欲吐或躁烦承太阳受之，旧读保留数急；玉函去若字，断句可另议。",
    207:"已汗与吐、下、温针按已有处置分支读；仍不解共需。",
    252:"桂枝汤或下之是既往两种情况。",353:"亡津液是否独立为第五支，另验金鉴。",
    389:"若吐若下后，后字通及二者。",399:"汗下分列，病仍不解、烦躁同需。",
    420:"汗后饮多与灌水是两条明文，非一事的两种说法。",
    433:"所论为既有汗下经历，不把当前烦热当作已经发汗。",
    481:"变证分列，心下悸兼小便不利、不渴兼身微热各在一支内。",
    617:"反用冷水的行为有潠和灌两种。",626:"眩冒是另支还是可能兼见，另列试验。",
    692:"汗、吐、下同承伤寒，共用解后。",711:"亡血者与虚家各在禁令范围，未要求二者同人。",
    715:"吐或下后七八日不解，同保留其余热候。",742:"虚弱家及产妇为两类减服对象，不以两者兼具为限。",
    769:"三种既往处置各举，未定彼此排他。",833:"旧读直视、谵语共同，喘满及下利分支。",
    835:"汗多和重复施汗有别。",837:"伤寒若吐若下后，重与轻另分。",
    882:"自汗与施汗不是同一动作。",932:"若吐若下若发汗的后字通及三种处置。",
    942:"减不足言也是极少减，不能引入明显时减。",
    968:"吐下是两种治法，此处旧读取任何一法的后果，非自发吐利。",
    974:"已吐、下、汗、温针按已行分支取，所犯何逆另辨。",
    1010:"设当行大黄、芍药是拟用药物范围，不据减量反推已服。",
    1040:"血出通及两支，口鼻与目按原组保留。",1125:"兼候可见，末支又有两项合取。",
    1130:"兼症可见，处方分项取至少一支。金鉴有另论寒热的解释，不能由四逆自动推五候。",
    1216:"大汗与大下利分支，厥冷共需。",1355:"若失小便另列；与小便利合读另见主体对读。",
}


def _guards(by,read):
    from global_math import normal_forms
    groups={}
    for k,(l,i) in by.items():
        for term in i["conditions"]+i["exceptions"]:
            if not ("或" in term or "且" in term):continue
            index=(l["key"],term)
            groups.setdefault(index,dict(location=l["key"],source_term=term,items=[],reading=_GUARD_REASONS[l["line"]]))["items"].append(k)
    # 四种或然兼候的最后一支并列两件。不能由利止或脉不出任一单项补齐。
    f=read("SH11B.56@11")
    last=["and","利止","脉不出"]
    require(f["when"][-1]==["or","腹痛","干呕","咽痛",last] and
            "利止、脈不出者" in by["SH11B.59@15"][0]["text"],"317")
    fixed=f["when"][1:-1]
    t=[]
    for a,b in product((False,True),repeat=2):
        z=[w for p,w in ((a,"利止"),(b,"脉不出")) if p]
        t.append([a,b,_hit(f,fixed+z),_hit(f,fixed+z+["咽痛"])])
    require(len(normal_forms(f["when"]))==4,"或支内不能拆为两支")
    # 金鉴本第58条有第五个若。此处比较证据集合，不凭句读决定何者必为原文。
    x=read("SH06B.4@1")
    causes=["发汗","吐","下","亡血","亡津液"]
    variant=dict(x,when=["and",["or",*causes],"阴阳自和"])
    course=[]
    for a,b in product((False,True),repeat=2):
        given=["阴阳自和"]+(["发汗"] if a else [])+(["亡津液"] if b else [])
        course.append([given,_hit(x,given),_hit(variant,given)])
    # 头项强痛与眩冒：另读为先有头项强痛，眩冒可以出现，后半两候照旧。
    y=read("SH07A.33@4")
    require(y["when"]==["and",["or","头项强痛","眩冒"],"时如结胸","心下痞硬"],"142")
    possible=dict(y,when=["and","头项强痛",*y["when"][2:]])
    joint=[]
    for a,b in product((False,True),repeat=2):
        given=["时如结胸","心下痞硬"]+(["头项强痛"] if a else [])+(["眩冒"] if b else [])
        joint.append([a,b,_hit(y,given),_hit(possible,given)])
    z=read("SH13.16@1")
    require(z["when"][1:3]==["吐","利"],"既吐且利")
    both=[]
    for a,b in product((False,True),repeat=2):
        given=z["when"][3:]+(["吐"] if a else [])+(["利"] if b else [])
        both.append([a,b,_hit(z,given)])
    texts={136:"且解其表",314:"且蕘花不治利",1305:"既吐且利",1344:"厥而且寒",1385:"厥而且寒"}
    require({l["line"] for l,i in by.values() if "且" in l["text"]}==set(texts),"且字范围")
    # 四逆散条的兼候在原分项是可能，另行给证后才可援用方支。
    symptoms=[read(f"SH11B.60@{i}") for i in range(1,6)]
    require(all(f["strength"]=="possible" for f in symptoms),"第318条不能把或见作实况")
    step=read("SH11B.60@6")
    held=[_hit(step,["四逆"]+([v["object"][1]] if v else [])) for v in [None,*symptoms]]
    require(all(q in l["text"] for n,q in texts.items() for l,i in by.values() if l["line"]==n),"且字引文")
    return dict(case_318=held,guards=list(groups.values()),paired=[[n,q] for n,q in texts.items()],
        case_317=t,case_58=course,case_142=joint,case_389=both,
        scope="第317条固定首段和面赤，比较利止、脉不出及另有咽痛。第58条固定阴阳自和，比较旧分项及金鉴第五若。第142条比较原析取及或为可见，均另需如结胸、痞硬。第389条其余前件固定，只换吐利。")


def generate(research,read,overrides):
    by={i["id"]:(l,i) for l in research["locations"] if l["batch"].startswith("SH") for i in l["items"]}
    apps={k:describe(k,read(k)) for k in KEYS}
    return dict(applications=apps,anchors=_anchors(by),evidence=_evidence(),guards=_guards(by,read),
        positions=_sites(read,apps),orders=_orders(apps,read),outcomes=_post(read,apps),
        limits="实参只解本项文字，原量词、语气及前件仍有效。预测时日不是已经发生的结局，先后计划不证明已实施。")


def verify(research,read,overrides,data):
    require(generate(research,read,overrides)==data,"伤寒实参重放")
    apps=data["applications"]
    require(len(apps)==37 and all(v["patient"]=="$patient" for v in apps.values()),"患者实参")
    require([apps[k]["time"]["value"] for k in ("SH01.4@4","SH01.4@6","SH13.5@8")]==[17,14,13],"三个时日")
    require(apps["SH06D.30@2"]["quantity"]==dict(value=1,unit="壮",distribution="each",comparison="eq")
            and not apps["SH12A.19@1"]["positive"] and not apps["SH12A.19@1"]["diagnostic_assertion"],"部位与自述")
    require(data["positions"][0]["placements"]=={"热":"皮肤","寒":"骨髓"}
            and data["positions"][1]["placements"]=={"寒":"皮肤","热":"骨髓"},"冷热定位")
    require(all([x[1] for x in u["tests"]]==[True,False] for u in data["orders"]) and
            all(not x["missing"] and x["given"] for x in data["outcomes"]),"先后与必要病史")
    d=data["guards"]
    require(d["case_318"]==[False]+[True]*5,"或见与方证不同")
    require(all(c==(a and b) and e for a,b,c,e in d["case_317"]) and
            all(c==(a or b) and e==a for a,b,c,e in d["case_142"]) and
            all(c==(a and b) for a,b,c in d["case_389"]) and
            [x[1:] for x in d["case_58"]]==[[False,False],[False,True],[False,True],[True,True]],"条件分支")
