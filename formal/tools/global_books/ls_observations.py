"""两书同次诊察的后件转用。只把命题已给出的具体谓断提供给另一判断。"""

from global_books import ls_roles
from global_ledger import require

# 来源主体、实给条件、原式宾语、观察名、可用的目标及释义。资格限本项判断已成立。
_ROWS={
    "LS04.6@9":("涩脉",(),"皮肤涩","尺肤涩","LS74.2@14",
               "尺候明说尺之皮肤，所给谓断限该处。脉涩是出发点，不能把两者作对称替换。"),
    "NJ08.19@4":("尺肤",("脉涩",),"涩","尺肤涩","LS74.2@14",
               "十三难明说尺之皮肤亦涩。须患者、尺部和诊次相同，勿将尺肤所见改成任意涩脉。"),
    "LS04.10@28":("三焦病",("窘急溢",),"水留","水留","LS04.10@29",
                 "本段窘急溢则水留，即为胀。仅在该三焦病例中给出水留，不从三焦病单独推出。"),
    "LS33.15@34":("胃中",("中热",),"消谷","消谷","LS33.15@35",
                 "中热则胃中消谷，下句仍承同一胃中消谷。不能由消谷推回中热或实见虫动。"),
    "LS37.2@17":("五色",("明堂广大","蕃蔽见外","方壁高基","引垂居外"),"治","五色治","LS37.2@19-22",
                "五色乃治可用于本次形色判断，不倒推每一项外形。"),
    "LS37.2@20":("$patient",("五色治","平博广大"),"血气有余","血气有余","LS37.2@22",
                "如是之人者近承五色治与平博广大。血气有余和肌肉坚致各自提供一项。"),
    "LS37.2@21":("$patient",("五色治","平博广大"),"肌肉坚致","肌肉坚致","LS37.2@22",
                "须与血气有余同人同次，不能以另一人的外形配对。"),
    "LS37.6@35":("壮士真骨者",("其人重",),"气涩","气涩","LS37.6@37-39 LS37.7@5",
                "重则气涩血浊。所述为气之涩，不能代脉涩或皮肤涩。"),
    "LS37.6@36":("壮士真骨者",("其人重",),"血浊","血浊","LS37.6@37-39 LS37.7@5",
                "重支与气涩同给。下一问另说疾泻，未给施行不能推结果。"),
    "LS37.6@40":("壮士真骨者",("其人劲",),"气滑","气滑","LS37.6@42-43 LS37.7@2",
                "劲支明言气滑。下一问只有采用太素气滑读时才接此项，底本气浊另验。"),
    "LS37.6@41":("壮士真骨者",("其人劲",),"血清","血清","LS37.6@42-43 LS37.7@2",
                "血清与血浊对举，同取劲支。不是现代检验标本名，不能据此推出已行疾泻。"),
    "LS47.5@10":("肝",("肝下",),"胁下空","胁下空","LS47.5@11",
                "本藏肝下则胁下空，紧接胁下空则易受邪。易受不作已受。"),
}
BIND={k:(row[3],True) for k,row in _ROWS.items()}

# 不能无条件转用的真实对照。后项只作检验该读法的入口。
_OPEN={
    "NJ08.19@5":("LS74.2@9","尺肤滑还须淖泽。另一支滑而泽脂也有附加条件，单滑不足。"),
    "NJ30.11@6":("LS47.31@8","木得水而浮是物性，脉口浮滑的浮是脉候，主体不同。"),
    "NJ16.23@1":("NJ16.25@1","诊在右胁有积气而得肺脉结是本答的一支。下问不得肺脉，故不从右胁积气直接给肺脉结。"),
    "NJ48.25@6":("NJ48.25@1","病欲得寒且欲见人才用于辨腑。若把阳病一词先变成两项已见症状，会丢失这次诊察的证据要求。"),
    "NJ53.15@5":("NJ16.8@9","息贲久不已而喘咳，不代表本次假令得肺脉时已经有喘咳。须另证同段时点及全部内外证。"),
    "LS19.37@74":("LS19.37@96","补则汗出是处置后的分支，不能直接移作决定是否可刺之前的所见。"),
    "LS37.6@21":("LS37.6@42","瘦人的列举描述不使其成为本段壮士真骨之劲支。"),
    "LS47.27@25":("LS47.27@26","血寒承寸口陷下、脉血络于中，不把病机释义当作各书通用的已见症状。"),
    "LS74.4@5":("LS74.4@8","黄疸辨据不能由黄疸一名先给出色微黄，再据此反证该名。"),
    "LS74.5@5":("LS74.5@6","脉小者手足寒难已可读手足寒为另需兼证。是否由脉小直接给出手足寒尚待定。"),
    "LS81.3@29":("LS81.3@73","肩臑疵痈与胁部败疵的处置和病灶不同。汗出至足同词不足以互用。"),
}


def _source(lines,read,k):
    f=read(k)
    cite=ls_roles._cite(lines,k)
    return dict(cite,subject=f["subject"][1],result=f["object"][1],mode=f["mode"],
                strength=f["strength"],when=f["when"],unless=f["unless"],time=f["time"])


def _replay(read,overrides):
    # 只比较目标条件，不把后件当作另一条的主体。试给的动作须在本次独立指定。
    adopted=read("LS37.7@2")
    original=overrides["LS37.7@2"]["original"]
    require(adopted["when"]==["and","血清","气滑"] and original["when"]==["and","血清","气浊"]
            and original["subject"][1]==adopted["subject"][1]=="疾泻","气滑气浊")
    cases=[]
    for condition,action in ((None,False),("其人重",False),("其人劲",False),("其人劲",True)):
        facts={condition} if condition else set()
        for k,(subject,_,_,term,_,_) in _ROWS.items():
            if subject=="壮士真骨者" and set(read(k)["when"][1:])<=facts:
                facts.add(term)
        hits=[j for j in (37,38,39,42,43) if set(read(f"LS37.6@{j}")["when"][1:])<=facts]
        cases.append(dict(context="壮士真骨者",given=condition,action=action,observations=sorted(facts),
                          judgements=hits,adopted=action and set(adopted["when"][1:])<=facts,
                          original=action and set(original["when"][1:])<=facts))
    require([x["judgements"] for x in cases]==[[],[37,38,39],[42,43],[42,43]] and
            [x["adopted"] for x in cases]==[False,False,False,True] and
            not any(x["original"] for x in cases),"逆顺肥瘦")
    return cases


def generate(research,read,overrides):
    from global_math import normal_forms
    lines={l["key"]:l for l in research["locations"]}
    items={}
    targets={}
    for k,(s,need,result,term,consumers,reason) in _ROWS.items():
        f=read(k)
        require(f["subject"][1]==s and f["object"][1]==result and f["mode"]=="陈述" and
                f["strength"]=="actual" and f["when"]==["and",*need] and f["time"] is None and
                f["unless"]==["or"] and not overrides.get(k),k)
        used=[]
        for key in ls_roles._expand(consumers):
            target=read(key)
            if key=="LS74.2@14":
                require(ls_roles.BIND[key]==term==target["subject"][1] and target["object"][1]=="风痹",key)
            else:
                require(any((term,True) in clause for clause in normal_forms(target["when"])),(k,key))
            targets[key]=_source(lines,read,key)
            used.append(key)
        items[k]=dict(source=_source(lines,read,k),consumers=used,observation=term,reason=reason)
    return dict(bindings={k:list(v) for k,v in BIND.items()},items=items,targets=targets,
                candidates={k:dict(source=_source(lines,read,k),compare=_source(lines,read,j),reason=basis)
                            for k,(j,basis) in _OPEN.items()},readings=_replay(read,overrides),
                scope="分项本身的主体、所给条件全具才可将该判断用于同人同次同处的观察项。既不逆向确诊，也不将治疗建议变成实施记录。")


def verify(research,read,overrides,data):
    require(data==generate(research,read,overrides),"灵枢难经观察后件重放")
    require(set(BIND).isdisjoint(_OPEN) and all(x["consumers"] for x in data["items"].values()),"观察转用")
