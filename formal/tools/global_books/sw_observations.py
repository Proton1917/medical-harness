"""《素问》原句在限定时点确断的所见。仅从分项后件投射，不从病名、处置或预后倒推。"""
from itertools import product
from global_ledger import require
from . import sw_roles


# 各行明列起点、谓断和取用处。复合表述只取明载的一项，余项不作否定。
_ROWS={
 "SW31.17@11":("两感","耳聋","耳聾","SW63.20@3","两感第三日的耳聋，未给刺手阳明不已，不能径用耳聋后续取法。"),
 "SW31.17@14":("两感","水浆不入","水漿不入","SW31.17@16","第三日这两项所见合用，所述第六日结果仍为预期。"),
 "SW31.17@15":("两感","不知人","不知人","SW31.17@16","不知人保留原词，不能去掉不字另作对人的识别判断。"),
 "SW31.20@7":("肝热病","手足躁","手足躁","SW31.26@6","限本次热争。胁满痛未给先胸胁痛的部位和次序，取法还须另证。"),
 "SW31.21@6":("心热病","头痛","頭痛","SH06A.16@1","同次头痛可共用。太阳病及余候不能由心热病推入。"),
 "SW31.21@7":("心热病","面赤","面赤","SW08.58@9","当下热争时见面赤。眼色另察，未见目白不能推出面赤目白的判断。"),
 "SW31.21@8":("心热病","无汗","無汗","SH06A.16@1","明言无汗。另述丙丁大汗是另有日次的预期，不能作本刻有汗的反证。"),
 "SW31.22@7":("脾热病","腰痛不可俯仰","腰痛不可用俛仰","SW39.65@11","仅取同一人热争时的腰痛。另条还需少腹满，本条腹满泄未限定少腹。"),
 "SW31.23@10":("肺热病","汗出寒","汗出而寒","SW31.36@3","仅取热争时汗出。汗出而寒不等于身热、烦满不为汗解，也未说明是否发汗。"),
 "SW31.48@3":("肾风","汗出","汗出","SW31.36@3","答其至何如，须本次气至。前文后五日气必至是预期，不能凭日数代入。"),
 "SW31.52@10":("水病","惊","臥則驚","SW31.52@11","同段卧则惊、惊则咳甚，限同一次水病卧时之惊。"),
 "SW39.31@1":("伏梁","裹大脓血","裹大膿血","SW39.31@4","只就少腹盛、上下左右有根的伏梁。另有部位、切按才及该预期，未作已切按。"),
 "SW42.13@3":("漏风","汗出","食則汗出","SW03.6@6","食时汗出，未断平时必多汗。汗出见湿还须同次见湿。"),
 "SW60.21@3":("积水","胕肿","故為胕腫","SW60.21@4","本段上下溢于皮肤才说胕肿。后句聚水是归因，不能由此补出其他水病症候。"),
}
BIND={k:(term,True) for k,(_,term,*_) in _ROWS.items()}
BIND.update({"SW31.21@8":("汗出",False),"SW31.22@7":("腰痛",True),"SW31.23@10":("汗出",True)})
_MORE={
    "SW31.20@7":["SW31.26@7"],"SW31.21@7":["SW08.58@12"],
    "SW31.23@10":["SW60.4@13"],"SW31.48@3":["SW60.4@13"],
}
_LIMITS={
 "SW31.21@10":("SW31.36@3","丙丁大汗另有日次，未明说当前汗出。"),
 "SW31.24@1":("SW39.65@1","先腰痛与后来热争须分期，未证当下仍痛。"),
 "SW35.41@1":("SW39.65@11","足厥阴疟所举腰痛，须定位本条所述具体病例。"),
 "SW35.41@2":("SW39.65@11","同例另举少腹满。若两项实见可同取，不能由病类推人人、时时皆见。"),
 "SW39.56@1":("SW39.56@4","痛引肩出自第一组解脉腰痛。两组同名，不能仅以同一病名同时赋两组表现。"),
 "SW39.56@6":("SW39.56@9","如引带出自另一组。即使另给如引带也不能据此补足结络如黍米。"),
 "SW46.36@2":("SW39.25@1","此不妨于食是息积问例明否。当能认定本例且同一进食所指，才可排除血枯分项的妨食前件。"),
 "SW60.23@5":("SW31.36@3","勇而劳甚所言肾汗出，尚需核肾汗与另一条汗出同义及所见阶段。"),
 "SW63.12@1":("SW63.12@2","耳聋时不闻音有时尚闻，本段另有全不闻禁刺一支。未由耳聋总名选定第一支。"),
 "SW71A.46@27":("SW39.65@11","少阴司天民病腰痛是岁候所举，不能按所在年份给每个人加腰痛。"),
}


def _models():
    # 同一观察内试合“无汗”和“汗出”。撤去同刻或改察另一人均允许不同值。
    sweat=[]
    for one in (True,False):
        for given in (True,False):
            models=[[a,b] for a,b in product((False,True),repeat=2)
                    if not a and (not given or b) and (not one or a==b)]
            sweat.append(dict(same_observation=one,lung_content_given=given,models=models))
    # 同一病名下所举的两种形状。只取分支所给的现象，不加入分支互斥。
    pain=[]
    for shoulder,belt in product((False,True),repeat=2):
        models=[[a,b] for a,b in product((False,True),repeat=2)
                if (not shoulder or a) and (not belt or b)]
        pain.append(dict(shoulder_case=shoulder,belt_case=belt,models=models))
    return dict(sweat=sweat,back_pain=pain,
        sweat_sources=["SW31.21@8","SW31.23@10","SW31.21@10"],
        pain_sources=["SW39.56@1","SW39.56@6"],
        interpretation="汗出两列依次是心热病热争、肺热病热争所指当次有汗与否。两边均给热争且同次同义，才有相反谓断。"
        "撤去第二组输入不补否定。腰痛两列依次为痛引肩、如引带。给第一例允许后者不成立，两者也可同见。")


def generate(research,read,overrides):
    rows={l["key"]:l for l in research["locations"]}
    def cite(k):
        block,pos=k.split("@")
        l=rows[block]
        i=l["items"][int(pos)-1]
        f=read(k)
        require(i["id"]==k and l["text"][i["start"]:i["end"]]==i["quote"],k)
        return dict(item=k,book=l["book"],chapter=l["chapter"],line=l["line"],clause=l["clause"],
                    layer=i["layer"],quote=i["quote"],subject=f["subject"][1],mode=f["mode"],
                    strength=f["strength"],predicate=f["predicate"],relation=f["relation"],target=f["object"][1],
                    when=f["when"],unless=f["unless"],time=f["time"],role=f["time_role"])
    items={}
    for k,(subject,term,quote,target,note) in _ROWS.items():
        a=cite(k)
        require(k not in overrides and a["subject"]==subject and a["target"]==term and quote in a["quote"]
                and a["layer"]=="正文" and a["mode"]=="陈述" and a["strength"]=="actual" and
                a["predicate"] in ("observed_sign","result") and a["unless"]==["or"]
                and not read(k)["args"].get("observations"),k)
        uses=[]
        name,pos=BIND[k]
        for key in [target,*_MORE.get(k,[])]:
            b=cite(key)
            shared=name if pos else "无汗"
            via_subject=sw_roles.BIND.get(key)==shared
            needs=[b["subject"],*b["when"][1:]]
            require((via_subject or shared in b["when"][1:]) and needs.count(shared)==1,(k,key))
            uses.append(dict(input=b,slot="subject" if via_subject else "condition",
                             additional=[t for t in needs if t not in (shared,"$patient")]))
        items[k]=dict(source=a,uses=uses,scope=note)
    return dict(bindings={k:list(v) for k,v in BIND.items()},items=items,
        candidates={k:dict(source=cite(k),input=cite(to),reason=note) for k,(to,note) in _LIMITS.items()},
        models=_models(),scope="只在所引条件都成立的那一次病情中取明载所见。同一病者可能有多种归属，"
        "不能据此预设各病类前提齐备。取用处保留自己的其余条件、时间、例外和语气；可用一项输入不表示全条成立。")


def verify(research,read,overrides,data):
    require(data==generate(research,read,overrides),"素问观察后件读回")
    require(set(BIND)==set(_ROWS) and not set(BIND)&set(_LIMITS),"转用范围")
    for k,x in data["items"].items():
        s=x["source"]
        if k.startswith("SW31.17@"):
            require(s["time"]==dict(op="course_day",day=3) and s["role"]=="guard" and s["when"]==["and"],k)
        else:
            other={"SW31.48@3":["气至"],"SW31.52@10":["卧"],"SW39.31@1":["少腹盛","上下左右有根"],
                   "SW42.13@3":["食"],"SW60.21@3":["上下溢于皮肤"]}
            require(s["time"] is None and s["when"]==["and",*other.get(k,["热争"])],k)
    require(read("SW31.17@16")["time_role"]=="result" and read("SW31.17@16")["time"]["day"]==6 and
            read("SW31.17@16")["args"]["prior_day"]==3 and
            read("SW31.17@16")["when"]==["and","水浆不入","不知人"] and
            read("SW31.17@16")["strength"]=="expected","两感日次")
    require(read("SW31.21@10")["strength"]=="expected" and
            read("SW31.21@10")["time"]==dict(op="day_stem",stems=["丙","丁"]),"大汗预期")
    require(data["bindings"]["SW31.21@8"]==["汗出",False] and
            data["bindings"]["SW31.17@15"]==["不知人",True],"明否和原词")
    for key,extra in {"SW31.17@11":["刺手阳明不已"],"SW31.20@7":["热病","先胸胁痛"],
                      "SW31.21@7":["目白"],"SW31.22@7":["少腹满"],"SW39.31@1":["伏梁","居肠胃外","切按"],
                      "SW31.21@8":["太阳病","头痛","发热","身疼","腰痛","骨节疼","恶风","喘"],
                      "SW31.48@3":["身热","烦满","烦满不为汗解"]}.items():
        require(data["items"][key]["uses"][0]["additional"]==extra,key)
    require([len(x["models"]) for x in data["models"]["sweat"]]==[0,1,1,2],"汗出正反")
    require([len(x["models"]) for x in data["models"]["back_pain"]]==[4,2,2,1] and
            [True,False] in data["models"]["back_pain"][2]["models"],"两种解脉腰痛")
