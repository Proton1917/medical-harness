"""《温病条辨》后件能否交给同一诊次的下一判断。医案与转引均留在其原有范围。"""
from global_ledger import require
from global_books.wb_limits import _case_valid,_refuted

# 主体、已判之词、原文锚点、接收分项、原处条件和解释。只投射已判的一项。
_ROWS={
    "WB06B.3@5":("寒痉","柔痉","有汗為柔痙","WB06B.3@7",["有汗"],
        "寒痉举例中，有汗则判柔痉，下一句仍需本段寒痉与同次有汗方用桂枝汤加法。未据柔痉之名倒推汗，更未把桂枝汤加法与原方直接等同。"),
    "WB06B.3@8":("寒痉","刚痉","無汗為剛痙","WB06B.3@10",["无汗"],
        "同段寒痉须有无汗的明证，方判刚痉并可取葛根汤。没写有汗不足以进入这一支。判刚痉是肯定后件，无汗是否定前件。"),
    "WB02G.2@13":("霍乱","寒多","以不飲水之故，知其為寒多","WB02G.1@3",["不饮水"],
        "霍乱第五十一条自注诊为寒多，与正文寒多同指。不饮水是行为，不欲饮水另问意愿。本次转用寒多仍不足以单独推出正文的理中汤支。"),
    "WB02F.19@3":("湿渍脾","自利","濕漬脾而脾氣下溜，故自利","WB02F.18@1",["脾气下溜"],
        "自注以湿渍脾、脾气下溜解释本条此时自利。不是药后预测。用入第四十六条仍需足太阴寒湿、四肢乍冷、目黄及其余证。不从一切足太阴寒湿倒推出自利。"),
}
BIND={k:(row[1],True) for k,row in _ROWS.items()}

# 容易误接的对照。指出尚缺什么，不能因此断言病人没有此证。
_HELD={
    "WB02C.29@1":("WB02C.29@2","必发黄是预期。给齐不甚渴至心中懊憹仍可尚未发黄，须另给已经发黄的证据。"),
    "WB03C.28@4":("WB03C.32@2","亦复不少只说常见。温病少阴可以一人咽痛、一人不咽痛；前者才可接下条，不按诊断名补咽痛。"),
    "WB02A.22@3":("WB05B.4@43","前一条胸腹满坚甚，拒按的部位还要与产后腹痛处对齐。即使是同一人，胸前拒按不保证腹部拒按。"),
    "WB02G.18@4":("WB02G.18@6","本条甚则转筋，原分项只保留甚。须落实到前文卒中寒湿、内挟秽浊、吐利不得等证的加重，不能由泛称甚推出已转筋。"),
    "WB06C.4@39":("WB06B.3@7","兼风则有有汗之柔痉是分类举例。不能凭柔痉与兼风推回全部寒痉例皆有汗。"),
    "WB00C.7@8":("WB01B.19@5","心热病热争无汗系转引刺热篇。限热争当时，不能移到丙丁大汗之时。此处分书保留转引，另从素问原条核用。"),
    "WB05C.2@8":("WB01D.17@16","死胎不下案诊时大汗不止明确。服一杯而汗敛，不能把初诊症状移至服药后。另条要求暑温与发汗之后，医案未交代。"),
    "WB06B.26@11":("WB01B.19@5","吴氏之子初九戌时痉止后所见无汗，十四日得战汗。仅前一诊有汗出的明确否定，两次合并将造成假冲突。病案未说明属白虎禁例所限太阴温病。"),
}


def _source(v,x):
    require(v["text"][x["start"]:x["end"]]==x["quote"] and x["quote"],x["id"])
    return dict(chapter=v["chapter"],clause=v["clause"],line=v["line"],quote=x["quote"],
                speaker=x["speaker"],layer=x["layer"])


def _trial(read,k):
    _,term,_,to,_,_=_ROWS[k]
    f,g=read(k),read(to)
    # 固定本条与所接条的主体、时点，逐个撤去来源证据。只让当前这一条转接生效。
    from global_books.wb_limits import _paths
    def holds(obj,yes,no):
        return _case_valid(obj["when"],yes,no) and _refuted(obj["unless"],yes,no)
    tests=[]
    for path in _paths(g):
        required=set(path["present"])
        require(term in required,k)
        given=(required-{term})|set(f["when"][1:])
        no=set(path["absent"])
        require(not given&no and not holds(g,given,no) and holds(f,given,no),k)
        require(holds(g,given|{term},no),to)
        missing=[]
        for t in f["when"][1:]:
            reduced=given-{t}
            require(not holds(f,reduced,no) and not holds(g,reduced,no),k)
            missing.append(t)
        tests.append(dict(positive=sorted(given),negative=sorted(no),withheld=missing,
                          accepts_before=False,accepts_after=True))
    return tests


def generate(research,read,overrides):
    ids=set(_ROWS)|set(_HELD)|{a[3] for a in _ROWS.values()}|{a[0] for a in _HELD.values()}
    ids.update(["WB05C.2@16","WB05C.2@19","WB05C.4@17","WB05C.4@21",
                "WB06B.26@2","WB06B.26@3","WB06B.26@8","WB06B.26@12","WB06B.26@21"])
    sources={x["id"]:_source(v,x) for v in research["locations"] if v["book"]=="温病条辨"
             for x in v["items"] if x["id"] in ids}
    require(sources.keys()==ids,"温病后件出处")
    rows={}
    for k,(s,t,anchor,to,guard,why) in _ROWS.items():
        f=read(k)
        require(anchor in sources[k]["quote"] and f["subject"][1]==s and f["object"][1]==t,k)
        require(f["when"]==["and",*guard] and f["unless"]==["or"] and f["time"] is None and
                f["mode"]=="陈述" and f["strength"]=="actual" and f["quantifier"]=="forall",k)
        rows[k]=dict(subject=s,target=to,guard=guard,reason=why,tests=_trial(read,k))
    return dict(bindings={k:list(row) for k,row in BIND.items()},items=rows,sources=sources,
                held={k:dict(target=v[0],reason=v[1]) for k,v in _HELD.items()},
                limit="每条试验固定同一人同一次诊察，另给承接条的主体与其余前件。通过只说明可提供此一判断，不能代替全套证据。",
                controls=dict(
                    throat=[dict(warm_shaoyin=True,sore_throat=b) for b in (True,False)],
                    heart_heat=[dict(phase="热争",sweat=False),dict(phase="丙丁",sweat=True)],
                    case_sweat=[dict(day=9,phase="痉止后",sweat=False),dict(day=14,phase="战汗",sweat=True)]))


def verify(research,read,overrides,data):
    from global_books.wb import math_binding
    require(generate(research,read,overrides)==data,"温病后件读回")
    require(not set(data["bindings"])&set(data["held"]),"不得把候选作实证")
    for k,row in data["items"].items():
        require(row["tests"] and all(t["withheld"] for t in row["tests"]),k)
    for j in (5,8):
        f=read(f"WB06B.3@{j}")
        require(f["predicate"]=="diagnosis" and f["when"][1] in ("有汗","无汗"),j)
    for yes in ({"不饮水"},{"不饮水","寒多"},{"不饮水","寒多","不欲饮水"}):
        require(_case_valid(read("WB02G.1@3")["when"],yes,set())==("不欲饮水" in yes),"不饮水与不欲饮水")
    require(read("WB02C.29@1")["strength"]=="necessary" and
            "已发黄" in read("WB02C.29@2")["when"],"预期与已经发黄")
    for row in data["controls"]["throat"]:
        given={"温病少阴"}|({"咽痛"} if row["sore_throat"] else set())
        require(_case_valid(read("WB03C.32@2")["when"],given,set())==row["sore_throat"],"少阴咽痛")
    loc=next(v for v in research["locations"] if v["key"]=="WB05C.2")
    for x in loc["items"][5:22]:
        k=x["id"]
        f=read(k)
        require(math_binding(loc,x)["attribution"]=="reported_observation" and f["quantifier"]=="instance"
                and f["args"]["case_subject"]=="死胎不下案妇人" and
                f["args"]["case_subject"]!=read("WB05C.4@17")["args"]["case_subject"],k)
    require(read("WB05C.2@6")["time"]["duration"]=="二日" and
            read("WB05C.2@8")["time"]["phase"]=="诊时未服救逆汤" and
            read("WB05C.2@16")["args"]["cups_taken"]==1 and
            read("WB05C.2@19")["args"]["third_cup_not_yet_taken"] and
            read("WB05C.4@21")["args"]["cup_index"]==3,"两则妇人案的第三杯")
    onset=read("WB06B.26@3")
    require(onset["time"]==dict(op="after",event="倚门落空",scope="course")
            and onset["args"]["duration_class"]=="brief" and not onset["args"]["exact_duration"],"少时发热")
    require([read(f"WB06B.26@{j}")["time"]["day"] for j in (8,12,21)]==[9,10,14] and
            all(read(f"WB06B.26@{j}")["args"]["observation_window"]=="初九戌时痉止后至次日早用方前"
                for j in (9,10,11)),"痉止后与战汗时")
