"""仅限定有明确回指的摄入对象，保留《热论》一般食量与食肉之别。"""
from global_ledger import require
from outline import ROOT


BIND={"SW63.22@22":{"不能饮":("preparation","燔发合美酒")}}


_PHASES={
    **{f"SW08.62@{j}":("水谷入口" if j<16 else "食下","五藏别论分述入口与食下两时的胃肠虚实。")
       for j in (14,15,16,17)},
    "SW25.40@4":("方来","方其来也限定按止而后取的时机，与同句无逢其冲而泻之共用。"),
    "SW31.15@1":("少愈","病热少愈才说食肉则复，少愈不是复发结果。"),
    "SW31.15@2":("少愈","承前病热少愈。直解分毋食肉、毋多食，后者不补成多食肉。"),
    **{f"SW35.21@{j}":("未发","夫疟之未发也统领阴阳未并而调之的两项结果。") for j in (11,12)},
    "SW35.39@7":("呕已","呕已乃衰，呕止为先决时点。"),
    "SW35.39@8":("呕已","即取之承呕已乃衰，类经亦以呕已病衰为时。"),
    "SW35.43@2":("方热","疟发身方热，立寒承本次实际刺治，不能仅由所宜断已施行。"),
    "SW39.60@2":("汗干","汗干才说欲饮，饮已方说欲走。欲饮不表示已饮。"),
    "SW74D.25@8":("五味久用","久而增气承五味入胃，久为用味的时间条件，未定年日。"),
    "SW74D.25@9":("气增而久","气增而久乃论夭之由，不能由一时增气断久。"),
}


def bind(loc,it,out):
    k=it["id"]
    if k in _PHASES:
        phase,basis=_PHASES[k]
        out.update(time=dict(op="phase",phase=phase,scope="course"),time_role="guard",basis=basis)
        if k=="SW35.39@8":
            out["conditions"]=["病衰"]
        if k=="SW35.43@2":
            out["conditions"]=["已刺跗上动脉开空出血"]
        if k=="SW39.60@2":
            require("汗乾令人欲飲，飲已欲走。" in loc["text"],k)
            out["object"]="欲饮"
            out.setdefault("bind",{}).update(consequent="欲饮",feature="欲饮",clauses=[
                dict(subject=["condition","会阴腰痛"],object=["outcome","欲走"],predicate="result",
                     relation="结果",mode="陈述",strength="actual",when=["and","已饮"])])
    if k=="SW46.61@12":
        out.update(conditions=["身热"],time_role="result",
                   basis="承前肠澼身热，热见七日按直解作所断死期，不由肠澼一项推出。")
    return out


def verify(g):
    from global_math import freeze
    lines=(ROOT/"corpus"/"黄帝内经.txt").read_text(encoding="utf-8").splitlines()
    require("不已，以竹管吹其兩耳，鬄其左角之髮，方一寸，燔治，飲以美酒一杯，不能飲者灌之，立已。" in
            lines[1295],"《缪刺论》不已后法")
    require("病熱少愈，食肉則復，多食則遺，此其禁也。" in lines[671],"《热论》食肉与多食")
    require("三日則少陽與厥陰俱病，則耳聾、囊縮而厥、水漿不入、不知人，六日死。" in lines[673],
            "《热论》两感日次")
    p=g["program"]
    forms={k:g["formulae"][v["formula"]] for k,v in g["citations"].items() if k.startswith("SW")}

    def direct(k):
        j,=[n for n in g["citations"][k]["laws"] if p["laws"][n][2]=="direct"]
        body,head,_,origins=p["laws"][j]
        require(origins[k]==15 and head>0 and all(n>0 for n in body),k)
        return {freeze(p["atoms"][n]) for n in body},freeze(p["atoms"][head])

    require({k for k,f in forms.items() if "不能饮" in f["when"]}==set(BIND),"不能饮回指")
    k="SW63.22@22"
    f=forms[k]
    bearer=("preparation","燔发合美酒")
    require(BIND[k]=={"不能饮":bearer} and f["subject"][1]=="尸厥" and
            f["when"][0]=="and" and set(f["when"][1:])=={"不已","不能饮"} and
            f["object"][1]=="灌之" and f["mode"]=="宜",k)
    previous,_=direct("SW63.22@21")
    body,head=direct(k)
    require(previous=={("scope","尸厥"),("observed_on",("procedure","尸厥前法"),"不已")} and
            body==previous|{("observed_on",bearer,"不能饮")} and head==("advised","act","灌之"),k)
    for j,condition in ((1,"食肉"),(2,"多食")):
        k=f"SW31.15@{j}"
        body,_=direct(k)
        require(forms[k]["when"]==["and",condition] and ("observed",condition) in body
                and forms[k]["time"]["phase"]=="少愈" and forms[k]["time_role"]=="guard"
                and not any(a[0]=="observed_on" for a in body),k)

    # 先在同一第三日取得两项表现，外给这两项也不能代替日次。六日只落在预期结果。
    third=("time",freeze(dict(op="course_day",day=3)))
    common={("scope","两感"),third}
    for n,sign in [(14,"水浆不入"),(15,"不知人")]:
        k=f"SW31.17@{n}"
        body,head=direct(k)
        require(body==common and head==("actual","表现","两感",sign,third[1]),k)
    k="SW31.17@16"
    body,head=direct(k)
    require(body==common|{("observed","水浆不入"),("observed","不知人")} and
            forms[k]["time_role"]=="result" and forms[k]["args"]["prior_day"]==3 and
            head==("expected","expectation","预期","两感","死",freeze(dict(op="course_day",day=6))),k)
    for k,(phase,_) in _PHASES.items():
        f=forms[k]
        if k=="SW25.40@4":
            require(f["time_role"]=="guard" and f["time"]["phase"]==phase and
                    not g["citations"][k].get("laws"),"故曰引文未用作医嘱")
            continue
        body,_=direct(k)
        require(f["time_role"]=="guard" and f["time"]["phase"]==phase and
                ("time",freeze(f["time"])) in body,k)
    for k,term in [("SW35.39@8","病衰"),("SW35.43@2","已刺跗上动脉开空出血"),("SW46.61@12","body_heat")]:
        require(("observed",term) in direct(k)[0],k)
    k="SW39.60@2"
    j,=[n for n in g["citations"][k]["laws"] if p["laws"][n][2]=="subclaim"]
    body,head,_,_=p["laws"][j]
    needs,goal=direct(k)
    require({freeze(p["atoms"][n]) for n in body}==needs|{("observed","已饮")} and
            "欲饮" in goal and "欲走" in p["atoms"][head],k)
