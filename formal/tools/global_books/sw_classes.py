"""《热论》与《伤寒论》按同一次观察对读。日次、受病、发病和病类各自保留。"""
from itertools import product
from global_ledger import require
from . import sh_classes as sh

LEAN="MedicalHarness.Global.Books.SW.Classes."
# 顺次受病首项和症候首项，伤寒例脉候首项，两处病衰段首项。
_ROWS=[
    ("巨阳","尺寸俱浮",1,2,1,15,21),
    ("阳明","尺寸俱长",4,7,6,17,23),
    ("少阳","尺寸俱弦",11,14,13,19,25),
    ("太阴","尺寸俱沉细",1,3,1,21,27),
    ("少阴","尺寸俱沉",5,7,6,23,30),
    ("厥阴","尺寸俱微缓",10,12,12,26,33),
]
_DUAL=[(1,4,1,5),(5,9,6,10),(10,15,13,16)]
_JOINT={"SH06A.7":"太阳阳明合病","SH06A.8":"太阳阳明合病","SH06A.20":"太阳阳明合病",
        "SH07C.4":"太阳少阳合病","SH08E.30":"阳明少阳合病",
        "SH08C.18":"三阳合病","SH09.7":"三阳合病"}


def entries():
    for q,basis in [
        ("巨陽，足太陽也，為三陽之表，而脈連風府，故凡病傷寒者多從太陽始。","首日巨阳与太阳在本段对读。"),
        ("或有傳至二三經而止者；或有終始只在一經者；","日传一经另有变例。"),
        ("曰合病者，兩經或三經齊病不傳者為合病；並病者，一經先病未盡，又過一經之傳者為並病。","齐病不传与先后传变分读。"),
        ("三陽若與三陰合病，即是兩感，所以三陰無合併例也。","另试从阳阴合病到两感，不倒读。")]:
        yield dict(scope="sw_classes",archive="類經",title="类经",section="三十九、伤寒",
                   url="https://jicheng.tw/tcm/book/類經/index.html",quote=q,reading=basis)


def _keys(base,a,b):
    return [f"{base}@{i}" for i in range(a,b+1)]


def _fifth(read):
    key="SH07A.45@9"
    f=read(key)
    needs=f["when"][1:]
    require(f["mode"]=="否定" and f["subject"][1]=="伤寒" and f["object"][1]=="少阴病"
            and f["time"]==dict(op="day_in",days=[5,6]) and f["time_role"]=="guard" and
            needs==["头汗","微恶寒","手足冷","心下满","不欲食","便硬","脉细","虽见沉紧"],key)
    # 共同观察只含热论原候与第148条输入。尺寸俱沉属伤寒例另一组条件，未强塞入本例。
    cases=[]
    axes=["同人","同病程","同发作","同刻"]
    for omit in [None,*axes,"同日起点","同义","受病即判属","顺次受病","日次",*needs,"同为第六日"]:
        event=[1,1,1,1]
        other=[2 if omit==axis else 1 for axis in axes]
        d=None if omit=="日次" else 6 if omit=="同为第六日" else 5
        given=[x for x in needs if x!=omit]
        ordered=omit!="顺次受病"
        received=ordered and d==read("SW31.7@5")["time"]["day"]
        aligned=omit not in ("同日起点","同义")
        positive=received and aligned and omit!="受病即判属"
        negative=d in f["time"]["days"] and set(needs)<=set(given)
        models=[[a,b] for a,b in product((False,True),repeat=2)
                if (not positive or a) and (not negative or not b) and (event!=other or a==b)]
        signs=_keys("SW31.7",7,9) if received else _keys("SW31.7",12,13) if ordered and d==6 else []
        cases.append(dict(change=omit,day=d,events=[event,other],sw_signs=signs,sh_inputs=given,
                          positive=positive,negative=negative,models=models))
    return dict(sw="SW31.7@5",sh=key,basis="SH07A.45@1",event_fields=axes,trials=cases,
                scope="两列分别是两次所指观察的少阴病归属。同一观察须同值。试合两条的输入，未证诸候临床可并见。")


def generate(research,read,overrides):
    loc={p["key"]:p for p in research["locations"] if p["batch"].startswith(("SW31","SH"))}
    def values(keys):
        return [read(k)["object"][1] for k in keys]

    def details(keys):
        out=[]
        for k in keys:
            f=read(k)
            out.append(dict(item=k,subject=f["subject"][1],relation=f["relation"],value=f["object"][1],
                            when=f["when"],unless=f["unless"],time=f["time"],role=f["time_role"],
                            mode=f["mode"],strength=f["strength"],forecast=f["args"].get("forecast_strength")))
        return out

    def all_items(base):
        return details([it["id"] for it in loc[base]["items"]])

    six=[]
    names=list(sh.HEADINGS)
    for d,(sw,pulse,a,s,b,i,j) in enumerate(_ROWS,1):
        name=names[d-1]
        left,right=("SW31.6","SH03.14") if d<=3 else ("SW31.7","SH03.15")
        k,p,t=f"{left}@{a}",f"{right}@{b}",f"{right}@{b+1}"
        end,stop=(_ROWS[d][2],_ROWS[d][4]) if d not in (3,6) else (16,18) if d==3 else (14,17)
        xs,ys=_keys(left,s,end-1),_keys(right,b+3,stop-1)
        base,heading=sh.HEADINGS[name]
        seen=values(xs)
        onset=read(t)["args"]["onset"]
        require(read(k)["object"][1]==sw and read(k)["time"]==dict(op="course_day",day=d)
                and read(p)["object"][1]==name+"受病" and read(p)["subject"][1]==read(t)["subject"][1]
                and pulse in ("尺寸"+read(p)["subject"][1],read(p)["subject"][1])
                and loc[right]["items"][b-1]["quote"].startswith("尺寸俱")
                and seen==values(ys) and values(_keys(base,1,len(heading)))==heading,(k,p,t))
        nxt,tail=_ROWS[d][5:] if d<6 else (31,38)
        decay=details(_keys("SW31.7",i,nxt-1))
        later=details(_keys("SH03.16",j,tail-1))
        tests=[]
        for omit in [None,*later[0]["when"][1:]]:
            given=[x for x in later[0]["when"][1:] if x!=omit]
            tests.append(dict(omit=omit,sw="非两感" in given,sh=set(later[0]["when"][1:])<=set(given)))
        six.append(dict(day=d,sw=sw,sh=name,received=k,sw_signs=xs,features=seen,
                        pulse=pulse,pulse_rule=p,onset=t,window=onset,sh_signs=ys,
                        heading=all_items(base),unlisted=[h for h in heading if h not in seen],
                        completions=[dict(features=list(dict.fromkeys(seen+heading)),member=m) for m in (True,False)],
                        decline=dict(day=d+6,sw=decay,sh=later,tests=tests)))
    dual=[]
    for d,(a,b,i,j) in enumerate(_DUAL,1):
        sw=details(_keys("SW31.17",a,b))
        other=details(_keys("SH03.16",i,j))
        dual.append(dict(day=d,sw=sw,sh=other,pair=read(other[0]["item"])["args"]["affected"]))
    joint=[]
    for base,term in _JOINT.items():
        classes=names[:3] if term=="三阳合病" else [x for x in names if x in term]
        models=sh.possible(classes,[])
        joint.append(dict(term=term,classes=classes,items=all_items(base),minimal=models[0],extended=models[-1]))
    return dict(six=six,overlap=[[x["sh"] for x in six if d in x["window"]["days"]] for d in range(1,8)],
                dual=dual,death=details(["SW31.17@16","SH03.16@17"]),
                transmission=all_items("SH05A.5")+all_items("SH05A.6"),
                boundary=details(["SW31.6@16","SH03.14@18","SH03.15@17","SW31.7@14"]),
                joint=joint,successive=[all_items("SH06A.42"),all_items("SH08C.19")],
                commentary=[dict(adopt=adopt,mixed_joint=m,dual=d) for adopt,m,d in product((False,True),repeat=3)
                            if not (adopt and m and not d)],
                fifth=_fifth(read),sources=list(entries()),prior="SW31.course",
                scope=["顺次受病另给路径。发病窗口只比较同一起日的日次，另给尺寸脉才用伤寒例受病项。",
                       "提纲取单向，补全只验本次观察的无条件部分。未列不作否定，条件后件另存。",
                       "两感俱病不自动判作合病。合病只列病类归属的补全，并病保留前后，不替换方治。"],
                proofs=[LEAN+x for x in ("day_open","two_windows","headings_open","joint_reading","fifth_iff","fifth_models")])


def verify(research,read,overrides,data):
    require(data==generate(research,read,overrides),"热论与伤寒论对读读回")
    names=list(sh.HEADINGS)
    def at(z,d,sw):
        t=dict(op="course_day",day=d) if sw else dict(op="day_number",value=d)
        return z["time"]==t and z["role"]=="guard" and z["unless"]==["or"]

    for d,x in enumerate(data["six"],1):
        k,p,t=x["received"],x["pulse_rule"],x["onset"]
        sw,name=x["sw"],x["sh"]
        require(sw==("巨阳" if d==1 else name) and read(k)["subject"][1]=="伤寒"
                and read(k)["relation"]=="受病" and read(k)["time_role"]=="guard"
                and read(p)["relation"]=="归属" and read(t)["predicate"]=="onset_day"
                and read(t)["strength"]=="possible" and read(t)["mode"]=="推测"
                and x["window"]==dict(op="day_in",days=[d,d+1]),k)
        for key in (k,p,t,*x["sw_signs"],*x["sh_signs"]):
            f=read(key)
            both=x["pulse"].removeprefix("尺寸俱")
            guard=["and","寸"+both,"尺"+both] if key in (p,t) else ["and"]
            require(key not in overrides and f["when"]==guard and f["unless"]==["or"],key)
            if key in (p,t):
                require(f["args"]["pulse_sites"]==[["寸",both],["尺",both]] and
                        f["args"]["same_observation"] and f["subject"][1]==x["pulse"] and
                        f["frame"]=="episode" and f["quantifier"]=="unspecified",key)
            if key in (k,p,t): continue
            first=key.startswith("SW") and d==1
            if key.startswith("SW") and not first:
                require(f["args"]["required_times"]==[dict(op="course_day",day=d)],("顺次受病的日次",key))
            require(f["predicate"]=="observed_sign" and f["mode"]=="陈述"
                    and f["subject"][1]==("伤寒" if first else name+"受病")
                    and f["time"]==(read(k)["time"] if first else None),key)
        h=sh.HEADINGS[name][1]
        require([z["value"] for z in x["heading"] if z["when"]==["and"]]==h and x["unlisted"]
                and all(z["subject"]==name+"病" for z in x["heading"][:len(h)]),name)
        pair=x["completions"]
        require({z["member"] for z in pair}=={True,False} and pair[0]["features"]==pair[1]["features"]
                and all(set(x["features"])<=set(z["features"]) and
                        (not z["member"] or set(h)<=set(z["features"])) for z in pair),name)
        a=x["decline"]
        require(all(at(z,d+6,True) and z["subject"]==sw and z["when"]==["and","不两感"] for z in a["sw"])
                and all(at(z,d+6,False) and z["when"]==["and","非两感","不传","不加异气"] for z in a["sh"])
                and a["sw"][0]["value"]=="病衰" and a["sh"][0]["value"]==name+"病衰"
                and [(z["sw"],z["sh"]) for z in a["tests"]]==[(1,1),(0,0),(1,0),(1,0)],name)
    require(data["overlap"]==[names[max(0,d-2):d] for d in range(1,8)],"两日范围")
    pairs=[["太阳","少阴"],["阳明","太阴"],["少阳","厥阴"]]
    for d,x in enumerate(data["dual"],1):
        a,b=x["sw"],x["sh"]
        require(x["pair"]==pairs[d-1] and a[0]["value"]=="".join(x["pair"]).replace("太阳","巨阳")
                and b[0]["value"]=="与".join(x["pair"]) and b[0]["relation"]=="俱病"
                and all(at(z,d,True) and z["subject"]=="两感" for z in a)
                and all(at(z,d,False) and z["subject"]=="两感于寒" for z in b),x["pair"])
    require(data["dual"][0]["sh"][-1]["value"]=="渴" and data["dual"][0]["sw"][-1]["value"]=="烦满"
            and [z["value"] for z in data["dual"][2]["sw"][-2:]]==["水浆不入","不知人"]
            and data["dual"][2]["sh"][-1]["value"]=="厥","两感症候")
    for z in data["death"]:
        require(z["when"]==["and","水浆不入","不知人"] and z["role"]=="result" and z["value"]=="死"
                and z["time"] in (dict(op="course_day",day=6),dict(op="day_number",value=6)),z["item"])
    require(data["transmission"][-1]["when"]==["and","不见阳明证","不见少阳证"]
            and data["transmission"][-1]["time"]==dict(op="day_in",days=[2,3])
            and data["transmission"][-1]["mode"]=="否定","不传")
    require([x["when"][-1] for x in data["boundary"]]==["未入脏","未入府","已入府","五脏不通"],"藏府")
    for j in data["joint"]:
        require(j["items"][0]["subject"]==j["term"] and j["minimal"]==j["classes"]!=j["extended"]
                and set(j["classes"])<=set(names[:3]) and j["classes"] not in pairs,j["term"])
    require(data["joint"][0]["items"][0]["forecast"]=="necessary"
            and data["joint"][1]["items"][0]["when"]==["and","不下利","但呕"]
            and data["successive"][0][0]["when"]==["and","太阳初得","发汗不彻"]
            and "太阳证罢" in data["successive"][1][0]["when"],"合病并病")
    require(len(data["commentary"])==7 and any(x["adopt"] and x["dual"] and not x["mixed_joint"]
            for x in data["commentary"]),"类经单向读法")
    cases=data["fifth"]["trials"]
    require(len(cases)==19 and "SH07A.45@9" not in overrides,"第148条")
    for x in cases:
        same=x["events"][0]==x["events"][1]
        require(bool(x["models"])==(x["change"] is not None) and
                all((not same or a==b) and (not x["positive"] or a) and (not x["negative"] or not b)
                    for a,b in x["models"]),x["change"])
