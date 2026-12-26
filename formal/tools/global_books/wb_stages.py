"""三焦病程的有向规则和见证。观察序号只表示先后，所有状态保持同一病例与病程。"""
from copy import deepcopy
from global_ledger import require
from global_books import wb_classes

LEAN="MedicalHarness.Global.Books.WB.Stages."
PROOFS=[LEAN+n for n in ("sequential","compatible","no_single_region","stages_live",
                         "two_starts","nonexclusive","no_reverse")]
START={"温病":{"region":["上焦",["WB01A.7@1"]],"channel":["手太阴",["WB01A.7@2","WB01A.8@25"]]},
       "四时温病":{"channel":["手太阴",["WB04B.11@3"]]},
       "伤寒":{"channel":["足太阳",["WB01A.8@3","WB04B.11@2"]]}}
MOVES={"WB02A.5@23":("肺病","逆传","心包"),"WB02A.5@24":("上焦病","不治","中焦胃脾"),
       "WB02A.5@25":("中焦病","不治","下焦肝肾")}
EXTRA="""WB01A.8@1 WB01A.8@2 WB01A.8@22 WB01A.8@23 WB01A.11@8 WB01A.11@10
WB01A.11@24 WB01A.11@25 WB02A.5@6 WB02A.5@7 WB02A.5@19 WB02A.5@27 WB02A.5@28
WB04B.11@1 WB04B.11@16 WB04B.11@21 WB04B.11@22 WB04B.11@24 WB04B.11@25
WB02B.1@1 WB02B.2@1 WB02B.2@4 WB02I.34@1 WB02I.34@2 WB01D.35@1 WB01D.36@2 WB01D.36@4""".split()


def _source(research,read,overrides):
    locs={v["key"]:v for v in research["locations"] if v["book"]=="温病条辨"}
    keys=EXTRA+list(MOVES)+[k for v in START.values() for _,ids in v.values() for k in ids]
    src={}
    for k in keys:
        code,n=k.split("@")
        l=locs[code]
        it=l["items"][int(n)-1]
        require(it["id"]==k and it["quote"]==l["text"][it["start"]:it["end"]] and
                it["mode"]==read(k)["mode"],k)
        src[k]=dict(quote=it["quote"],line=l["line"],chapter=l["chapter"],clause=l["clause"],
                    layer=it["layer"],speaker=it["speaker"])
    for group,v in START.items():
        for role,(label,ids) in v.items():
            for k in ids:
                f=read(k)
                require(f["subject"][1]==group and f["object"][1]==label and
                        f["time"]["phase"]=="始病" and f["time_role"]=="result" and
                        f["args"]["location_kind"]==role,k)
    for k,(s,c,target) in MOVES.items():
        f=read(k)
        require(f["subject"][1]==s and f["when"]==["and",c] and f["object"][1]==target
                and f["time_role"]=="result" and f["time"]["op"]=="before",k)
    require("上焦未清，已入中焦陽明" in src["WB02B.2@1"]["quote"] and
            read("WB02B.2@1")["args"]["simultaneous_sites"]==["上焦","中焦阳明"],"两处同现")
    require(src["WB02A.5@6"]["layer"]=="引文" and read("WB02A.5@7")["object"][1]=="误",
            "引说不是作者结论")
    require(read("WB02I.34@1")["when"]==["and","脉沉","中痞恶心","便结溺赤"] and
            read("WB02I.34@1")["object"][1]=="三焦里证","疸病三焦里证")
    require(read("WB01D.36@4")["object"][1]=="暑温兼水饮","兼夹")
    return src


def _models():
    # 同一个表允许多处在同一时点同现；没有给出的点在这组相容见证中取假。
    course=dict(classes=["温病"],starts=["手太阴"],regions=[["上焦"],["上焦","中焦"],["下焦"],["心包"]],
                untreated=[[0,"上焦"],[1,"中焦"]],urgent=[1],reverse=[0])
    overlap=deepcopy(course)
    overlap.update(classes=["温病","伤寒"],starts=["手太阴","足太阳"])
    later=dict(classes=["伤寒"],starts=["足太阳"],regions=[[],[],["下焦"],[]],untreated=[],urgent=[],reverse=[])
    stationary=dict(classes=["温病"],starts=["手太阴"],regions=[["上焦"],[],[],[]],
                    untreated=[],urgent=[],reverse=[])
    return dict(course=course,overlap=overlap,later_only=later,no_progression=stationary)


def _compatible(h):
    loc=h["regions"]
    for c in h["classes"]:
        for role,(value,_) in START[c].items():
            if value not in (h["starts"] if role=="channel" else loc[0]):
                return False
    for t,a in h["untreated"]:
        if a not in loc[t]:
            return False
        b={"上焦":"中焦","中焦":"下焦"}[a]
        if not any(b in state for state in loc[t+1:]):
            return False
    return (all({"上焦","中焦"}<=set(loc[t]) for t in h["urgent"]) and
            all(any("心包" in state for state in loc[t+1:]) for t in h["reverse"]))


def _switches():
    # 冲突以前件已给为背景。各自撤项时不删除其他规则或改变全局词义。
    return [
      dict(trial="强求当前病位唯一",input="三焦俱急",source="WB02B.2@1",
           ordinary="上焦未清与已入中焦同见",status="附加唯一性不相容"),
      dict(trial="两病同一病程且强求起始经唯一",input="温病与伤寒同给",source="WB04B.11@2",
           ordinary="两种起始经同可记录，未见原文明定可否合诊",status="同例与唯一性合取不相容"),
    ]


def generate(research,read,overrides):
    base=wb_classes.generate(research,read,overrides)
    return dict(sources=_source(research,read,overrides),proofs=list(PROOFS),
        starts=deepcopy(START),transitions={k:dict(from_state=s,if_given=c,destination=b,strictly_later=True)
                         for k,(s,c,b) in MOVES.items()},
        ordering=base["ordering"],classification=[x["source"] for x in base["rules"]],
        paths=_models(),strong=_switches(),
        comparisons=[
          dict(items=["WB01A.11@8","WB01A.11@24","WB01A.11@25"],
               shared=["头痛","恶风寒","身热","自汗"],mechanisms=["风疏卫","皮毛开"],
               limit="太阳、太阴可共享表面观察。自汗不能选定自汗的解释，也不能由此反推起始经。"),
          dict(items=["WB01A.8@1","WB01A.8@2","WB01A.8@22","WB01A.8@23"],
               entrance=["毛窍","口鼻"],direction=["自下而上","自上而下"],
               limit="入路方向只指吴氏此段所作比较；不能把上下同一为手足，或认定每条病程依次到达所有部位。"),
          dict(items=["WB01D.35@1","WB01D.36@2","WB01D.36@4"],
               observations=read("WB01D.36@4")["when"],assessments=["兼足太阴湿土","暑温兼水饮"],
               limit="两太阴暑温只在本条咳且嗽等条件合见时讨论，未据一个咳字增诊。"),
          dict(items=["WB02I.34@1","WB02I.34@2"],observations=read("WB02I.34@1")["when"],
               subject="黄疸",classification="三焦里证",
               limit="三焦里证是本条整体判断，不能据名把三焦俱急或每一焦的全部方证一并补入。")],
        limit="病程模型限定采用读法的起点、条件传变和同时多位。序位不换算为日数，只有题设取不治才沿两次传变续推。底本首尾倒序保留在 WBC.sequence，未当作已经发生的时间边。")


def verify(research,read,overrides,data):
    require(generate(research,read,overrides)==data,"三焦病程读回")
    h=data["paths"]
    require(all(_compatible(x) for x in h.values()),"传后无见证")
    for name in ("course","later_only"):
        require("下焦" in h[name]["regions"][2],name)
    require("手太阴" in h["course"]["starts"] and "手太阴" not in h["later_only"]["starts"],"下焦逆推")
    require(set(h["overlap"]["starts"])=={"手太阴","足太阳"} and
            set(h["course"]["regions"][1])=={"上焦","中焦"},"同一时点兼位")
    require(all("中焦" not in r for r in h["no_progression"]["regions"]),"不治不由沉默补入")
    for removed in ("上焦","中焦","下焦","心包"):
        x=deepcopy(h["course"])
        x["regions"]=[[v for v in r if v!=removed] for r in x["regions"]]
        require(not _compatible(x),removed)
    # 不得以“已在下焦”充当中焦不治之后到下焦的见证。
    x=deepcopy(h["course"])
    x["regions"][2]=[]
    x["regions"][1].append("下焦")
    require(not _compatible(x),"传后误作同刻")
