"""同人、同病程、同日和同次观察分层。所有时间编号均是模型中假设的相对坐标。"""
from itertools import product
from global_ledger import require
from . import sw_observations

# 前件给齐，取来源所断之名，限同一次所指的目标主语。两条脉色按《类经》分读两个荣字。
ENDPOINTS={
    "SW31.28@1":("SW31.28@2","SW31.28@3"),
    "SW31.29@1":("SW31.29@2","SW31.29@3"),
    "SW31.32@1":("SW31.32@2",),
    "SW31.36@3":("SW31.40@1","SW31.40@2"),
}
# 热争各承当段病者。粗读只给一次不分脏的热争，另在局部模型对照。
HEAT={f"SW31.{n}@{j}":organ for n,organ,lo,hi in
      [(20,"肝",5,8),(21,"心",3,8),(22,"脾",7,9),(23,"肺",6,10),(24,"肾",6,9)]
      for j in range(lo,hi+1)}

_BOOKS={"類經":"类经","重廣補注黃帝內經素問":"重广补注黄帝内经素问","黃帝素問直解":"黄帝素问直解",
        "黃帝內經太素":"黄帝内经太素","針灸甲乙經":"针灸甲乙经"}
_QUOTES=[
    ("黃帝內經太素","五脏热病","传本","頭痛面赤無汗，"),
    ("黃帝內經太素","五脏热病","传本","頭痛不甚，汗出而寒，"),
    ("針灸甲乙經","卷七第一","传本","頭痛面赤，無汗。壬癸甚，丙丁大汗，"),
    ("針灸甲乙經","卷七第一","传本","頭痛不甚（《素》作堪），汗出而寒。"),
    ("類經","疾病四十四·五脏热病刺法","注文","熱與心氣分爭，故卒然心痛而煩悶。"),
    ("類經","疾病四十四·五脏热病刺法","注文","熱爭於肺，其變動則為喘為咳。"),
    ("類經","疾病四十四·五脏热病刺法","注文","汗為心液，心熱則液亡，故無汗。"),
    ("類經","疾病四十四·五脏热病刺法","注文","熱邪在肺，則皮毛不斂，故汗出而寒。"),
    ("類經","疾病四十四·五脏热病刺法","注文","但前篇分傷寒之六經，此篇詳傷寒之五臟，正彼此相為發明耳。"),
    ("重廣補注黃帝內經素問","热论·王注","注文","巨陽與少陰為表裏，陽明與太陰為表裏，少陽與厥陰為表裏，故兩感寒氣同受其邪。"),
    ("類經","脉色二十四·大奇论","注文","然心肝二臟，木火同氣，故同病者為順而可治。"),
    ("類經","示从容论","注文","凡此皆一人之氣，病在腎之一臟耳。"),
    ("重廣補注黃帝內經素問","刺热篇·王注","注文","言色雖明盛，但陰陽之氣不交錯者，"),
    ("類經","疾病四十四·五脏热病刺法","注文","榮未交者，謂邪猶在衛，未交於榮，其氣不深，故曰今且得汗，可待時而已也。"),
    ("黃帝素問直解","刺热篇","注文","其病但在於脈，未榮顴骨之時，則榮未交，"),
    ("類經","评热病论","注文","風厥之義不一，如本篇者，言太陽少陰病也。"),
]


def entries():
    for src,part,layer,q in _QUOTES:
        yield dict(scope="sw_episodes",title=_BOOKS[src],section=part,evidence=layer,
                   archive=src,quote=q,url="https://jicheng.tw/tcm/book/"+src+"/index.html")


def _sweat():
    # 人身汗出按患者、历日、日内时点、观察范围、义项索引。病程编号不使同一人的同刻多出一具身体。
    def event(person=1,course=1,start=0,day=2,instant=1,area="同一范围",sense="汗出"):
        return dict(person=person,course=course,start=start,day=day,calendar=start+day-1,
                    instant=instant,area=area,sense=sense)
    a=event()
    def trial(name,b,inputs):
        heart,hfight,lung,lfight=inputs
        same=all(a[k]==b[k] for k in ("person","calendar","instant","area","sense"))
        models=[[x,y] for x,y in product((False,True),repeat=2)
                if (not same or x==y) and (not (heart and hfight) or not x)
                and (not (lung and lfight) or y)]
        return dict(change=name,lung_event=b,inputs=list(inputs),shared_observation=same,models=models)
    full=[True]*4
    fields=["心热病","心热争","肺热病","肺热争"]
    trials=[trial(None,a,full)]
    for j,name in enumerate(fields):
        trials.append(trial(name,a,[i!=j for i in range(4)]))
    for name,b in [("同人",event(person=2)),("同历日",event(day=3)),("同一瞬时",event(instant=2)),
                   ("同一观察范围",event(area="另一范围")),("同一汗义",event(sense="另一义项"))]:
        trials.append(trial(name,b,full))
    clocks=[trial(name,b,full) for name,b in [
        ("同人另病程同病日异历日",event(course=2,start=1)),
        ("同人另病程异病日同刻",event(course=2,start=1,day=1)),
        ("同人同病程同日异刻",event(instant=2)),
        ("同人同病程异日",event(day=3)),
        ("同日同刻异人",event(person=2))]]
    return dict(heart_event=a,fields=fields,trials=trials,clocks=clocks,
                scope="两列为心、肺两条所指时点的汗出真值。日从一计，日内时点只区分先后。撤去某项同一性时给一个不同取值的见证，"
                      "不据此解释经文必有不同部位或不同汗义。只换病程编号而实际仍是同一人的同一刻，不能消除相反谓断。")


def _states():
    # 仅枚举所列热争分支是否给齐，每支以病名和所属热争为完整输入。
    organs=list(dict.fromkeys(HEAT.values()))
    rows=[]
    for flags in product((False,True),repeat=len(organs)):
        active=[name for name,v in zip(organs,flags) if v]
        values=[s for s in (False,True) if ("心" not in active or not s) and ("肺" not in active or s)]
        rows.append(dict(given=active,sweat=values))
    # 固定心、肺两种病名都在，比较分脏给热争和强行共用一项的后果。
    variants=[]
    for h,l in product((False,True),repeat=2):
        typed=[s for s in (False,True) if (not h or not s) and (not l or s)]
        pooled=[s for s in (False,True) if (not (h or l) or not s) and (not (h or l) or s)]
        variants.append(dict(heart_heat=h,lung_heat=l,typed=typed,pooled=pooled))
    return dict(states=rows,with_both_names=variants,
                scope="只投影热争时有没有汗。未给某支的输入保留未知，不把未经记载的其余三脏当作无汗。"
                      "有模型只表明这一项无冲突，不作全证相容或临床可并见的证据。")


def _links(cite):
    rows=[]
    for src,dests in ENDPOINTS.items():
        a=cite(src)
        for dst in dests:
            b=cite(dst)
            require(a["target"]==b["subject"] and a["mode"]=="陈述" and a["strength"]=="actual"
                    and a["predicate"] in ("called","diagnosis") and
                    not a["time"] and not b["time"] and a["unless"]==b["unless"]==["or"],(src,dst))
            needs=[a["subject"],*a["when"][1:],*b["when"][1:]]
            if src=="SW31.36@3":needs.append("同一次汗出")
            trials=[]
            for omit in [None,*needs,"同诊"]:
                given=[s for s in needs if s!=omit]
                source=all(x in given for x in [a["subject"],*a["when"][1:]])
                if src=="SW31.36@3":source=source and "同一次汗出" in given
                final=source and omit!="同诊" and set(b["when"][1:])<=set(given)
                trials.append(dict(omit=omit,source=source,via_link=final))
            rows.append(dict(source=a,target=b,slot="subject",requires=needs,trials=trials))
    return rows


def generate(research,read,overrides):
    loc={l["key"]:l for l in research["locations"] if l["book"]=="素问"}
    def cite(k):
        base,j=k.split("@")
        l=loc[base]
        i=l["items"][int(j)-1]
        f=read(k)
        require(i["id"]==k and i["quote"]==l["text"][i["start"]:i["end"]],k)
        return dict(item=k,chapter=l["chapter"],line=l["line"],book=l["book"],quote=i["quote"],
                    layer=i["layer"],speaker=i["speaker"],predicate=f["predicate"],subject=f["subject"][1],
                    target=f["object"][1],mode=f["mode"],strength=f["strength"],when=f["when"],
                    unless=f["unless"],time=f["time"],time_role=f["time_role"])
    heat={k:dict(source=cite(k),organ=organ) for k,organ in HEAT.items()}
    paired=[]
    for day,(n,left,right) in enumerate([(1,"巨阳","少阴"),(5,"阳明","太阴"),(10,"少阳","厥阴")],1):
        source=cite(f"SW31.17@{n}")
        paired.append(dict(source=source,day=day,coaffected=[left,right]))
    return dict(heat=heat,sweat=_sweat(),possibilities=_states(),links=_links(cite),
        paired=paired,calendar=[cite(k) for k in ["SW31.21@9","SW31.21@10","SW31.23@11","SW31.23@12"]],
        evidence={k:cite(k) for k in ("SW31.6@16","SW31.7@14","SW31.28@4","SW31.29@4","SW31.31@1",
            "SW31.35@1","SW31.36@1","SW31.36@2","SW46.61@8","SW46.61@9","SW75.23@13","SW75.23@14")},
        context={k:dict(line=loc[k]["line"],chapter=loc[k]["chapter"],text=loc[k]["text"])
                 for k in ("SW31.21","SW31.23","SW31.31","SW31.35","SW31.39","SW75.22")},
        directions=["俱病是两感当日同病的正例。三阳皆受、三阴三阳五脏六腑皆受说到多经，未定各经起止在同一瞬时。"
                    "都不能把经名改作心肺两脏正在热争，也不接伤寒论病名。",
                    "大奇论心肝澼下接二脏同病；示从容论一藏承雷公问例。前者不推出心肺热争，后者不足以推出全书一人只许一脏。",
                    "肝心脾肺肾的热争分脏承接。太素、甲乙经肺条头痛程度有异，两书仍各见心无汗、肺汗出而寒。"
                    "心丙丁大汗和肺丙丁甚可以同在日表，未言丙丁心肺必须同时热争。",
                    "风厥取本问四项并用，要求同一次汗出及汗后烦满未解。阴阳交承本温病例四项。命名仅供紧接答辞的主语，未反向补证。"],
        color_readings=[
           dict(reading="类经",meaning="色荣与邪未交营分读",together=True),
           dict(reading="王注",meaning="色已明盛与阴阳之气未交错可并读",together=True),
           dict(reading="直解",meaning="未荣颧骨若与已荣颧骨指同处同刻，前件不能同给；分时可以并存",
                together=False)],
        scope="脉色两支只接本段热病，待时与且得汗仍须荣未交。太阳与厥阴、少阳与少阴的脉争见另判。"
              "传递的是病名，未把预期当作实见，也未用热病这一总名补上某脏热争。",sources=list(entries()))


def verify(research,read,overrides,data):
    require(data==generate(research,read,overrides),"素问同次诊察读回")
    for k,z in data["heat"].items():
        f=z["source"]
        require(f["subject"]==z["organ"]+"热病" and f["when"]==["and","热争"] and
                f["time"] is None and f["mode"]=="陈述" and f["strength"]=="actual" and
                f["unless"]==["or"] and "熱爭則" in f["quote"],k)
    require(sw_observations.BIND["SW31.21@8"]==("汗出",False) and
            sw_observations.BIND["SW31.23@10"]==("汗出",True) and
            "無汗" in data["heat"]["SW31.21@8"]["source"]["quote"] and
            "汗出而寒" in data["heat"]["SW31.23@10"]["source"]["quote"],"热争汗候")
    for x in data["paired"]:
        f=x["source"]
        require(f["subject"]=="两感" and f["target"]=="".join(x["coaffected"])
                and "俱病" in f["quote"] and f["time"]==dict(op="course_day",day=x["day"]),f["item"])
    require([z["time"]["stems"] for z in data["calendar"]]==[["壬","癸"],["丙","丁"],["丙","丁"],["庚","辛"]]
            and [z["strength"] for z in data["calendar"]]==["actual","expected"]*2,"干日")
    require(data["evidence"]["SW75.23@13"]["subject"]=="雷公问例" and
            data["evidence"]["SW46.61@9"]["subject"]=="二脏同病","一脏与二脏")
    require(read("SW31.36@3")["args"]["same_event"]=="汗出" and
            read("SW31.36@3")["when"]==["and","汗出","身热","烦满","烦满不为汗解"] and
            read("SW31.32@1")["when"]==["and","汗出辄热","脉躁疾不为汗衰","狂言","不能食"],"同诊命名")
    for link in data["links"]:
        a,b=link["source"],link["target"]
        if a["target"]=="热病":
            require(a["when"]==["and","荣颧骨" if a["item"]=="SW31.28@1" else "荣颊前"]
                    and b["when"]==["and","荣未交"],a["item"])
        require([x["via_link"] for x in link["trials"]]==[True]+[False]*(len(link["requires"])+1)
                and link["trials"][-1]["source"],b["item"])
    require([x["together"] for x in data["color_readings"]]==[True,True,False],"荣未交异读")
    require(len(data["sweat"]["trials"])==10 and
            all(bool(x["models"])==(x["change"] is not None) for x in data["sweat"]["trials"]),"逐项撤回")
    require([bool(x["models"]) for x in data["sweat"]["clocks"]]==[True,False,True,True,True],"同刻与同日")
    states=data["possibilities"]["states"]
    require(len(states)==32 and all(bool(x["sweat"])==not_both(x["given"]) for x in states),"五脏热争组合")
    require([x["typed"] for x in data["possibilities"]["with_both_names"]]==
            [[False,True],[True],[False],[]],"分脏作用域")


def not_both(active):
    return not {"心","肺"}<=set(active)
