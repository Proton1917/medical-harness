"""《灵枢》《难经》语境审查。分母为原分项；词形只用于确定复读范围，不自动据之改命题。"""
from collections import Counter

from global_ledger import require

_CASES = {
    "LS50.3": ("余見其然也",range(2,14),"四种勇怯与忍痛见例，不能据勇一项决定是否忍痛。"),
    "LS50.4": ("當是之時，固比於勇士，氣衰則悔",(5,6,7,8,9),"酒入胃后气衰的悔不能移到未饮酒者。"),
    "LS60.16": ("今有其卒然遇邪氣",(1,2,3),"问辞所举营卫失常一例与环行通说分开。"),
    "LS78.14": ("余嘗上於清冷之臺",[*range(1,15),*range(51,57)],"清冷台与东苑分两次叙事。所见不改作一切观者的规则。"),
    "LS78.10": ("不能日作，故次日乃畜積而作焉",[*range(12,16),*range(20,32),*range(34,38)],
                "日次和发作频率为所述病程。复问中转述的判断与答辞分开。"),
    "LS78.11": ("余聞四時八風之中人也",range(1,14),"问中所闻寒暑开闭与答中贼风深入、浅留分开。"),
    "LS56.14": ("其有熱則汗出，汗出則受風",(8,9,10,11,12),"按有热出汗的前后两句承接，受风不作所有汗出的必然后果。"),
    "LS19.42": ("先取手，後取足",(4,5,6,9,13,20,21,22,23,24),"处置顺序不作既往史。风痹淫泺一段承病不可已，久字限目眩。"),
    "NJ01.10": ("脈當見九分而浮",(2,3,4,5,10,11,12,13),"九分与一寸各属一处常候，实测可过或不及。"),
    "NJ04.9": ("時一沉也",(1,16,17,20,21),"主述与时一共用诊察，不假设同一刻并见。"),
    "NJ16.27": ("時一止，無常數",(1,2),"结脉偶停，不能补成固定周期。"),
    "NJ14.9": ("其人當困",range(12,17),"困为预期，轻重和可治等另依脉况。"),
    "NJ14.10": ("無魂者當死也",(2,4,5),"虽能行与当着床并存，当死与已经死亡分开。"),
    "NJ14.11": ("其人當吐，不吐者死",range(1,8),"当吐取预期吐证，不吐须明否。吐法另说只在注文对读。"),
    "NJ78.12": ("假令肝實而肺虛",range(3,10),"两次假令各有前件，金木当平非实见，后例此者承不补肝反重实肺。"),
}
_ORDER = {
    "LS19.30@17":("反僵","脊痛"),"LS19.42@5":("取手","取足"),"LS19.42@9":("取手","取足"),
    "LS78.20@8":("明形志苦乐","取治"),"NJ22.3@9":("是动","所生病"),"NJ69.3@3":("补","泻"),
    "NJ75.6@3":("补阳","泻阴"),"NJ75.6@4":("补阳","泻阴"),
    "NJ75.6@5":("补阴","泻阳"),"NJ75.6@6":("补阴","泻阳"),
    "NJ77.3@2":("实其脾气","预期及脾"),
}
_REFERENCES=(
    ("難經本義","难经本义","三难","脈見九分而浮，九陽數，寸之位浮，陽脈是其常也。"),
    ("難經經釋","难经经释","十四难","若不吐而無脈，則脈為真無，而非氣逆之故矣，故曰死。"),
    ("難經本義","难经本义","十四难引纪氏","若無吐證，為上無邪而下氣竭，故云當死。"),
    ("難經本義","难经本义","十四难引东垣李氏","木鬱則達之，謂吐之是也。"),
    ("黃帝內經靈樞註證發微","黄帝内经灵枢注证发微","岁露论","至有不於每日發之，而次日發者，謂之間日而發也。"),
    ("黃帝內經靈樞集註","黄帝内经灵枢集注","岁露论","故不能日作而間日乃發也。"),
)


def _audit(research,read):
    index={}
    counts={}
    for loc in research["locations"]:
        code=loc["batch"][:2]
        if code not in ("LS","NJ"):
            continue
        index[loc["key"]]=loc
        c=counts.setdefault(code,Counter())
        for i in loc["items"]:
            k=i["id"]
            f=read(k)
            require(f["mode"]==i["mode"] and i["quote"]==loc["text"][i["start"]:i["end"]],k)
            c["items"]+=1
            if i["mode"]=="设例":
                require(f["quantifier"]=="instance" and f["args"]["case_domain"]=="hypothetical",k)
                c["examples"]+=1
            if i["mode"]=="设问":
                require(f["quantifier"]=="query",k)
                c["questions"]+=1
            if f["time"]:
                require(f["time_role"] in ("guard","history","result"),k)
                c["time_"+f["time_role"]]+=1
            if "當" in i["quote"]:
                c["with_dang"]+=1
            if "假令" in i["quote"]:
                c["with_suppose"]+=1
            if "時一" in i["quote"]:
                c["with_occasional"]+=1
            if f["strength"] in ("expected","forecast"):
                c["expectation"]+=1
    require([counts[c]["items"] for c in ("LS","NJ")]==[9709,1907],"语境分母")
    return index,{k:dict(v) for k,v in counts.items()}


def _vomiting(read):
    # 直接按所编前件匹配证据。不吐与未给吐证有别，另一侧的下部有脉也不可混入。
    from global_math import normal_forms
    rows=[]
    for upper,lower in ((True,False),(True,None),(False,True),(None,False)):
        for actual in (None,False,True):
            facts={"上部有脉":upper,"下部有脉":lower,"吐":actual}
            hits=[]
            for j in (1,2,3):
                k=f"NJ14.11@{j}"
                f=read(k)
                if any(all(facts[q] is sign for q,sign in branch) for branch in normal_forms(f["when"])):
                    hits.append(j)
            rows.append(dict(upper=upper,lower=lower,observed_vomiting=actual,hits=hits))
    return dict(source="NJ14.11",expected=1,negative_branch=2,reverse=3,inputs=rows,
                readings=[dict(scope="吐证",modality="expected",adopted=True),
                          dict(scope="吐法",modality="advised",adopted=False)],
                boundary="两个读法都不推出实际吐。若把当吐当实吐，则会把答辞另列的不吐者排除。")


def _disease_days(research,read):
    parallel=next(l for l in research["locations"] if l["key"]=="SW35.10")
    require("二十五日下至骶骨，二十六日入於脊內" in parallel["text"] and "故間日乃作也" in parallel["text"],
            "素问疟论")
    ls=[read(f"LS78.10@{j}") for j in (13,14)]
    sw=[parallel["items"][n-1] for n in (9,10)]
    require([x["time"] for x in sw]==["二十五日","二十六日"],"疟论日数")
    days=[x["time"]["count"] for x in ls]
    require(days==[21,22] and all(x["time_role"]=="result" for x in ls),"岁露论日次")
    recurrence=read("LS78.10@26")
    require(recurrence["time_role"]=="result" and recurrence["args"]["source_time"]=="次日"
            and recurrence["time"]["interval"]==2 and recurrence["when"]==["and","道远","气深","行迟"],
            "次日乃畜积而作")
    return dict(original="次日",adopted=recurrence["time"],daily=False,
                lingshu=dict(items=["LS78.10@13","LS78.10@14"],days=days,agent=ls[1]["subject"][1]),
                suwen=dict(items=[x["id"] for x in sw],days=[25,26],agent=sw[1]["subject"]),
                differences=[25-days[0],26-days[1]],
                scope="两段各相隔一日。卫气与邪、尾底与骶骨及两处起算点不自动合并。只有强加同一过程、同一起点与同一入脊事件才须同日。")


def _roles(index,read):
    from . import ls, nj
    reported=[]
    quoted=[]
    hypothetical=[]
    for key,loc in index.items():
        for i in loc["items"]:
            k=i["id"]
            row=read(k)
            if row["args"].get("case_domain")=="hypothetical":
                hypothetical.append(k)
            if key not in _CASES:
                continue
            b=(ls if k.startswith("LS") else nj).math_binding(loc,i)
            if b.get("attribution")=="quoted":
                quoted.append(k)
            if b.get("attribution")=="reported_observation":
                reported.append(k)
    return dict(reported=reported,quoted=quoted,hypothetical=hypothetical)


def _contrasts(read):
    # 固定原分项条件，分别检验独立断句、承前读法缺证与补证。
    for k,required in (("LS50.4@9","酒入胃"),("LS56.14@11","有热"),("LS19.42@21","病不可已")):
        require(read(k)["when"]==["and",required],k)
    return [
        dict(item="LS50.4@9",fixed=["怯士","气衰时"],extra="酒入胃",
             unrestricted=True,contextual=False,when_added=True,
             basis="问题限怯士得酒。时刻相同而没有先前得酒证据，不以本段断悔。"),
        dict(item="LS56.14@11",fixed=["汗出"],extra="有热",
             unrestricted=True,contextual=False,when_added=True,
             basis="汗出则受风若独立断句可不再要求热。采用同段其有热则汗出承接，不外推别因出汗。"),
        dict(item="LS19.42@21",fixed=["风痹淫泺"],extra="病不可已",
             unrestricted=True,contextual=False,when_added=True,
             basis="悲以喜恐承本段所列病不可已者，久字只在目眩一项明示。")]


def generate(research,read,overrides):
    index,counts=_audit(research,read)
    reviewed={}
    for key,(anchor,nums,reason) in _CASES.items():
        require(anchor in index[key]["text"],key)
        reviewed[key]=dict(anchor=anchor,items=[f"{key}@{j}" for j in nums],basis=reason)
    bravery=[]
    for start in (2,4,6,8):
        k=f"LS50.3@{start}"
        row=read(k)
        args=row["args"]
        bravery.append(dict(brave=args["brave"],tolerates=args["tolerates_pain"],
                            subject=row["subject"][1],items=[f"LS50.3@{j}" for j in
                              (range(start,start+2) if start!=8 else range(8,13))]))
    expected=[]
    for number,qualifier in ((2,3),(10,11)):
        one,two=[read(f"NJ01.10@{j}") for j in (number,qualifier)]
        length=one["args"]["quantity"]
        require(length["unit"]=="fen" and length["dimension"]=="length" and length["denominator"]==1,
                "关前后常度")
        expected.append(dict(site=one["subject"][1],standard_fen=length["numerator"],
                             quality=two["object"][1],assessments=[
            dict(measured_fen=n,result=read(f"NJ01.10@{number+2 if d>0 else number+3}")["object"][1]
                 if d else "合常度") for d in (-1,0,1) for n in [length["numerator"]+d]]))
    return dict(counts=counts,reviewed=reviewed,bravery=bravery,expected=expected,
                roles=_roles(index,read),contrasts=_contrasts(read),
                order=[dict(item=k,first=a,second=b,role=read(k)["time_role"]) for k,(a,b) in _ORDER.items()],
                vomiting=_vomiting(read),malaria=_disease_days(research,read),
                occasional=[dict(id=k,pattern=read(k)["subject"][1],time=read(k)["time"]) for k in
                              ("NJ04.9@17","NJ04.9@21","NJ16.27@1")],
                scope="逐项检查语气、引文定位、设问、设例与时序角色。含当、时一和假令的字面计数只作复读入口；实质裁决限列出的各组。",
                witnesses=[dict(book=name,section=section,quote=quote,url=f"https://jicheng.tw/tcm/book/{slug}/index.html")
                           for slug,name,section,quote in _REFERENCES])


def verify(research,read,overrides,data):
    require(data==generate(research,read,overrides),"灵枢、难经语境检查")
    require(len(data["roles"]["reported"])==27 and len(data["roles"]["quoted"])==10,
            "黄帝所见、所闻与问者复述")
    for k in data["roles"]["reported"]:
        require(read(k)["quantifier"]=="instance",k)
    for row in data["contrasts"]:
        terms=read(row["item"])["when"][1:]
        fixed=set(row["fixed"])
        require(not set(terms)<=fixed and set(terms)<=fixed|{row["extra"]},row["item"])
    require({(x["brave"],x["tolerates"]) for x in data["bravery"]}==
            {(False,False),(False,True),(True,False),(True,True)},"勇怯忍痛四例")
    for case in data["bravery"]:
        for k in case["items"]:
            f=read(k)
            require(f["quantifier"]=="instance" and f["args"]["case_domain"]=="reported",k)
    require([r["standard_fen"] for r in data["expected"]]==[9,10] and
            [r["quality"] for r in data["expected"]]==["浮","沉"],"三难应见")
    for row in data["expected"]:
        require([a["result"] for a in row["assessments"]]==["不及","合常度","太过"],"常候与实测")
    for k in ("NJ01.10@2","NJ01.10@3","NJ01.10@10","NJ01.10@11","NJ14.9@12","NJ14.10@2",
              "NJ14.10@5","NJ14.11@1","NJ14.11@2"):
        require(read(k)["strength"]=="expected",k)
    for x in data["vomiting"]["inputs"]:
        if x["upper"] is True and x["lower"] is False:
            expected=[1,2] if x["observed_vomiting"] is False else [1]
        else:
            expected=[3] if x["upper"] is False and x["lower"] is True else []
        require(x["hits"]==expected,x)
    for k,(a,b) in _ORDER.items():
        f=read(k)
        require(f["time_role"]=="result" and f["time"]["op"]=="before" and
                (f["time"]["first"],f["time"]["second"])==(a,b),k)
    for e in data["occasional"]:
        require(e["time"]["op"]=="occasional" and e["time"]["period"] is None and
                read(e["id"])["time_role"]=="result",e["id"])
    require(read("NJ78.12@5")["when"]==["and","肝实","肺虚"] and
            read("NJ78.12@5")["args"]["case_domain"]=="hypothetical","八十一难")
    require(read("LS50.4@9")["when"]==["and","酒入胃"] and
            read("LS56.14@11")["when"]==["and","有热"],"上句承接")
    require(data["malaria"]["differences"]==[4,4] and
            data["malaria"]["lingshu"]["agent"]!=data["malaria"]["suwen"]["agent"],"疟病传文")
