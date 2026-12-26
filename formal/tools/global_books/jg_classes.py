"""金匮病类的有向判据。共享症候解释，同一患者同一观察可有多个名称。
原文给出的外证、预期和命名句分表。跨书例仅比较明确绑定的证据。"""
from itertools import combinations,product
from global_ledger import require
from outline import FORMAL

LEAN="MedicalHarness.Global.Books.JG.Classes."
PREDICATES={
    "JG02B.1@6":("湿痹","此名濕痹"),
    "JG12A.3@2":("痰饮","謂之痰飲"),
    "JG12A.3@3":("悬饮","謂之懸飲"),
    "JG12A.3@4":("溢饮","謂之溢飲"),
    "JG12A.3@5":("支饮","謂之支飲"),
    "JG14A.3@13":("风水","此為風水"),
    "JG14A.3@17":("黄汗","此為黃汗"),
    "JG14A.4@4":("风水","面目腫大，有熱，名曰風水"),
    "JG14A.5@7":("风水","此為風水"),
    "JG14A.6@1":("皮水","此為皮水"),
}
# 仅在这一组明示的恶风、渴、痛、恶寒范围中对齐肯否；骨节疼痛不替换为关节疼痛。
NEG={"不渴":"渴","不恶寒":"恶寒","骨节反不痛":"骨节疼痛"}
DESCRIPTIONS={
  "风水":[6,7,8],"皮水":[9,10,11,12,13,14],"正水":[16,17],
  "石水":[18,19,20],"黄汗":[21,22,23,24],
}
MATCH={
    "SH08A.5@5":"阳明","WB02A.3@1":"中焦","WB02A.3@2":"阳明温病"
}
QUOTES=(
    ("JG02B.1",77,"此名中濕。亦名濕痹。","心典并列两个名称，底本仍把中湿留作玉函所云。"),
    ("JG12A.2",609,"有痰飲。有懸飲。有溢飲。有支飲。","并列未写两两排斥。"),
    ("JG12A.3",611,"其流於脅下者。則為懸飲。其歸於四肢者。則為溢飲。","流向有别，不删本地另列条件。"),
    ("JG14A.2",782,"風水其脈自浮。外證骨節疼痛惡風。","第14.1条的一般描述。"),
    ("JG14A.4",787,"風水其脈自浮。此云沉滑者。乃水脈。非風脈也。","先后变化是注释方案，底本不指明另一次取脉。"),
    ("JG14A.4",787,"其脈亦必變而為浮矣。","同一处不限定脉位的浮不可直接覆盖寸口沉滑。"),
    ("JG14A.5",789,"今得傷寒脈而骨節不疼。","伤寒脉不等于诊为伤寒。"),
    ("JG14A.5",790,"其流注關節者。則為骨節疼痛。其侵淫肌體者。則骨節不疼。","按病所分读，无据时不强定所在。"),
    ("JG14A.6",790,"前所云皮水不渴者。非言皮水本不渴也。","不渴仍作为前段皮水发汗条件，不能扩成全部皮水的定律。"),
)


def _evidence(loc):
    path=FORMAL/".lake"/"tmp"/"library"/"金匱要略心典.txt"
    rows=path.read_text(encoding="utf-8").splitlines()
    result=[]
    for k,n,q,scope in QUOTES:
        line=rows[n-1]
        require(k in loc and q in line,(k,q))
        result.append(dict(source=k,chapter=loc[k]["chapter"],archive="金匱要略心典",line=n,
                           quote=q,start=line.index(q),scope=scope,
                           url="https://jicheng.tw/tcm/book/金匱要略心典/index.html"))
    return result


def _criterion(key,label,read):
    f=read(key)
    require(f["object"][1]==label and f["mode"] in ("陈述","异文") and f["when"][0]=="and"
            and f["unless"][0]=="or",key)
    need=[]
    no=f["unless"][1:]
    subject=f["subject"][1]
    if key=="JG14A.3@17":
        require(subject=="不恶风者",key)
        no.append("恶风")
    elif subject!="$patient":
        need.append(subject)
    for w in f["when"][1:]:
        if w in NEG:no.append(NEG[w])
        else:need.append(w)
    if f["time"]:
        require(key=="JG12A.3@3" and f["time"]["event"]=="饮",key)
        need.append("饮后")
    if key=="JG14A.3@13":
        require("身肿" in need,key)
        need[need.index("身肿")]="身体洪肿"
    return dict(item=key,required=need,absent=no,name=label,book=key[:2])


def infer(criteria,yes,no):
    pos,neg=set(yes),set(no)
    require(pos.isdisjoint(neg),"同项输入明示肯否相冲")
    return [r["item"] for r in criteria if set(r["required"])<=pos and set(r["absent"])<=neg]


def _case(criteria,keys):
    rules=[r for r in criteria if r["item"] in keys]
    require(len(rules)==len(keys),keys)
    yes=sorted({x for r in rules for x in r["required"]})
    no=sorted({x for r in rules for x in r["absent"]})
    support=infer(criteria,yes,no)
    require(set(keys)<=set(support),keys)
    return dict(required=yes,absent=no,supported=support,
                classes=[[r["book"],r["name"]] for r in criteria if r["item"] in support])


def _bounded():
    # 同一观察中固定已给的两例。风水反不痛与皮水渴不作彼此同人的要求。
    wind=[]
    for universal,realize in product((False,True),repeat=2):
        vals=[dict(expected=True,pain=p,wind_water=True) for p in (False,True)
              if not p and (not universal or p) and (not realize or p)]
        wind.append(dict(extend_joint_pain=universal,realize=realize,models=vals))
    skin=[]
    for universal in (False,True):
        vals=[[thirst,False] for thirst in (False,True) if thirst and not (universal and thirst)]
        skin.append(dict(extend_no_thirst=universal,models=vals))
    pulse=[]
    for same,require_float,exclusive in product((False,True),repeat=3):
        vals=[[here,there] for here,there in product((False,True),repeat=2) if
              (not require_float or there) and (not same or here==there) and (not exclusive or not here)]
        pulse.append(dict(same_exam_site=same,always_float=require_float,exclusive=exclusive,models=vals))
    return dict(wind=dict(sources=["JG14A.2@7","JG14A.5@2","JG14A.5@3","JG14A.5@7"],trials=wind,
                    minimum=[["extend_joint_pain"],["realize"]],proof=LEAN+"wind_iff"),
                skin=dict(sources=["JG14A.2@14","JG14A.2@15","JG14A.6@1"],trials=skin,
                    minimum=[["extend_no_thirst"]],columns=["本次皮水渴","另一次所举皮水不渴例的渴值"],proof=LEAN+"skin_iff"),
                pulse=dict(sources=["JG14A.2@6","JG14A.4@4"],trials=pulse,
                    columns=["沉滑观察同时有浮","一般描述所指观察有浮"],
                    minimum=[["same_exam_site","always_float","exclusive"]],proof=LEAN+"pulse_iff"))


def generate(research,read,overrides):
    loc={l["key"]:l for l in research["locations"] if l["batch"].startswith("JG")}
    criteria=[]
    for k,(name,phrase) in PREDICATES.items():
        require(phrase in loc[k.split("@")[0]]["text"] and k not in overrides,k)
        criteria.append(_criterion(k,name,read))
    criteria.extend(_criterion(k,v,read) for k,v in MATCH.items())
    # 另据句法试读“……者，风水”和“此为黄汗”，每处都取全句，不从单个外候反推。
    joins=[]
    for site,start,end,phrase in (("JG14A.4",5,8,"陷而不起者，風水。"),
                                  ("JG14A.7",1,6,"暮躁不得眠，此為黃汗。")):
        parts=[f"{site}@{n}" for n in range(start,end+1)]
        label=read(parts[0])["subject"][1]
        require(phrase in loc[site]["text"] and all(read(k)["subject"][1]==label and
                read(k)["mode"]=="陈述" and read(k)["when"]==["and"] for k in parts),site)
        joins.append(dict(item=parts[-1],sources=parts,required=[read(k)["object"][1] for k in parts],
                          absent=[],name=label,book="JG",reading="按整句末尾命名，原外候项保留"))
    labels={}
    for j,(name,positions) in enumerate(DESCRIPTIONS.items(),1):
        key=f"JG14A.2@{j}"
        require(read(key)["object"][1]==name,key)
        items=[]
        for pos in positions:
            k=f"JG14A.2@{pos}"
            f=read(k)
            require(f["subject"][1]==name and f["mode"] in ("陈述","否定"),k)
            items.append(dict(item=k,feature=f["object"][1],positive=f["mode"]=="陈述"))
        labels[name]=dict(source=key,descriptions=items)
    drinks=[f"JG12A.3@{j}" for j in range(2,6)]
    require([read(f"JG12A.2@{j}")["object"][1] for j in range(2,6)]==
            [read(k)["object"][1] for k in drinks],"四饮分名")
    # 观察按有符号证据集合解释，检查删去任一前件后的当地命名。缺证只撤去这一来源。
    missing={}
    for r in criteria+joins:
        checked=[]
        for field in ("required","absent"):
            for term in r[field]:
                y,n=set(r["required"]),set(r["absent"])
                (y if field=="required" else n).remove(term)
                require(r["item"] not in infer(criteria+joins,y,n),r["item"])
                checked.append([field,term])
        missing[r["item"]]=checked
    dry=_criterion("JG02B.1@5","湿痹",read)
    narrow=criteria[0]
    require("脉缓" in dry["required"] and "脉细" in narrow["required"],"2.14")
    alternative=[dict(qualities=list(q),support=infer([narrow,dry],
                    ["太阳病","关节疼痛","烦","脉沉",*q],[]))
                 for q in ([],["脉细"],["脉缓"],["脉细","脉缓"])]
    combination=_case(criteria,["JG14A.6@1",*MATCH])
    # 两个例子分别投影到同一患者的太阳与金匮语境。提纲方向不倒转。
    taiyang=[read(f"SH05A.2@{j}")["object"][1] for j in (1,2,3)]
    # 正反证据同项时，只能拒绝同次输入，不据病名判排他。
    require(read("SH10.7@1")["when"]==["and","自利","不渴"],"太阴反例")
    contra=[]
    for keys,need,no,conflict in [
        (["SH10.7@1","JG14A.6@1"],["自利"],["渴"],"渴"),
        (["JG14A.3@13","JG14A.3@17"],[],[],"恶风")]:
        source=[r for r in criteria if r["item"] in keys]
        yes=set(need).union(*(r["required"] for r in source))
        neg=set(no).union(*(r["absent"] for r in source))
        require(yes & neg == {conflict},keys)
        contra.append(dict(items=keys,positive=sorted(yes),negative=sorted(neg),same_sign=conflict))
    return dict(criteria=criteria,additional_readings=joins,input_conflicts=contra,descriptions=labels,omissions=missing,
        wet_bi=dict(original="JG02B.1@6",variant="JG02B.1@5",variant_name="JG02B.1@7",
                    compare=alternative,proof=LEAN+"alternate_pulse"),
        combined=combination,extra_context=["太阳病与第14.4条风水按同一观察举例，未将湿痹、湿温自动对齐。",
            "三书同例需各自全部输入。明示不恶寒可共用，未将不更衣与大便闭、阳明与阳明温病先作同义。"],
        shared_taiyang=dict(signs=taiyang,source=[f"SH05A.2@{j}" for j in (1,2,3)],
            example=_case(criteria,["JG14A.5@7"]),requires_parallel_name=True),
        drink_pairs=[_case(criteria,keys) for keys in combinations(drinks,2)],
        comparisons=_bounded(),evidence=_evidence(loc),
        proofs=[LEAN+x for x in ("canonical","exact","missing_negative","overlap")],
        limits="只取命名句的有向支持，明否作独立证据。共同输入未自动满足所有一般外证，强制外证与时点等假设另验。")


def verify(research,read,overrides,data):
    require(data==generate(research,read,overrides),"金匮分类分项或试验变更")
    cases=data["comparisons"]
    require([sum(bool(r["models"]) for r in cases[k]["trials"]) for k in ("wind","skin","pulse")]==[1,1,7],
            "风水皮水和脉象补全")
    require([len(x["support"]) for x in data["wet_bi"]["compare"]]==[0,1,1,2],"沉细与沉缓")
    require(read("JG14A.2@14")["mode"]=="否定" and "不渴" in read("JG14A.2@15")["when"]
            and "渴" in read("JG14A.6@1")["when"] and
            read("JG14A.5@2")["strength"]=="expected" and read("JG14A.5@3")["mode"]=="否定","外证和实况")
    for r in data["additional_readings"]:
        require(infer([r],r["required"],[])==[r["item"]],r["item"])
    for r in data["input_conflicts"]:
        try:infer(data["criteria"],r["positive"],r["negative"])
        except ValueError:pass
        else:raise ValueError("同次明示正反输入未拒绝")
    example=data["combined"]
    require(set(example["absent"])=={"恶寒","暑温","湿温","温疟"} and len(example["classes"])==4,
            "跨书完整例")
    require(all(len(x["classes"])==2 for x in data["drink_pairs"]) and
            len(data["drink_pairs"])==6,"四饮并见输入")
