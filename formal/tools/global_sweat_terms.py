"""汗类前件、例外与观察窗口的逐词审定。仅 PROJECT 中同次肯定的已见状态可直接取汗出。
没有给齐正面证据、不同诊次或局部汗量不构成转用依据。本模块不修改公共规则。
"""
from collections import Counter,defaultdict
from itertools import product

from global_ledger import require

# 保留实际原字，供按篇条复核。并列的其他症候、量、持续性和自发性均不逆推。
_EVIDENCE={
    "有汗":("有汗","同次所见有汗，取汗出这一项。兼风、伤燥、伏暑及方证另验。"),
    "自汗出":("自汗出","自出的是汗，保留自发性。不由汗出反推自汗或已施汗法。"),
    "汗自出":("汗自出","同一发作已自出。无论此前是否误表，都只对当前所见投射。"),
    "反汗出":("反汗出","反字说明出乎预期，汗出仍为本支肯定所见。"),
    "汗出多":("汗出多","明言汗出且量多。只取同次肯定项，明确排除多汗不等于无汗。"),
    "汗不止":("汗不止","汗仍在出。上焦暑温条容许此前已发汗或未发汗两种病史。"),
    "汗出不止":("汗出不止","不止限定已发生的汗出，限持续期间。"),
    "脉数有汗":("脈數有汗","有汗和脉数并列，汗出本身不能给出脉数。"),
    "自汗脉数":("自汗脈數","注文同列自汗与脉数。保留该次自汗和脉候的区别。"),
    "发热汗出":("發熱汗出","同一段并举发热与汗出，复恶寒的先后仍须另给。"),
    "汗出不恶寒":("汗出不惡寒","不字仅否定恶寒，汗出为肯定项。"),
    "吐利汗出":("吐利汗出","吐、利与汗出同列，不由汗出补齐吐利。"),
    "呕而汗出":("嘔而汗出","既有下利、呕与汗出。所预期的频数更衣不作既见状态。"),
    "汗出寒热":("汗出且寒且熱","同句并列所见，保留寒热与后续刺期。"),
    "汗出而闷":("汗出而悶","方文所列适用症候含汗出，不能由此判已服该方。"),
    "汗出溺短":("汗出溺短","条文并举汗出与溺短，二者不反向蕴含。"),
    "汗出脉缓":("汗出脈緩","方证对读以汗出和脉缓为并有，不转出治疗许可。"),
    "汗出甚":("汗出甚","取阳后所见汗出过甚，仅在该次反应中取汗出。"),
    "汗出太甚":("汗出太甚","汗出太甚为止汗处理的前件，止汗结果另验。"),
    "寒汗出":("寒汗出","只取已见汗出，寒字的归属不由投射裁定。"),
    "续自汗出":("續自汗出","同一风水分支续见自汗，不补此前已出汗。"),
    "冷汗自出":("冷汗自出","温病解后的本次冷汗，不能回填解前。"),
    "汗甚":("汗甚","方论把汗甚作为收表疏之汗的依据，所见与收汗分开。"),
    "汗出如流珠":("汗出如流珠","如流珠形容已出的汗，不由一般汗出推得此状。"),
    "汗出如浴":("汗出如浴","酒风问答共用所述患者，答句承问句给出的汗出。"),
    "汗多自利":("汗多自利","汗多与自利为两种所见，自利不指汗自行。"),
    "大汗不止":("大汗不止","发汗后仍见大汗不止，原先发汗本身不能推出这个结果。"),
    "汗出过多":("汗出過多","限发汗后确有汗出过多的分支，与发汗后汗不出分开。"),
    "大汗出":("大汗出","明确写出汗出。若在服后反应中，只取该反应当时的汗出。"),
}
# 汗出脉缓在当前表仅作引述，另留对照。不能由该引述激活一条公共律。
PROJECT={word:why for word,(_,why) in _EVIDENCE.items() if word!="汗出脉缓"}

# 下列词的观察时点或作用对象不能一概而论。先按分项审查，不作全词替换。
SCOPED={
    "自汗":"有本自汗出的病史，也有复诊时的自汗。先对齐本次所见。",
    "汗多":"有汗出量多、既往汗多及发汗多等语境。不得由施行次数推断汗量。",
    "多汗":"可能指频度、素常表现或病程中反复发生，不自动等于当下仍出汗。",
    "大汗":"须区别病程中所见、服后反应、施法和省略，另见按干日所作的预期。",
    "微汗":"辨实际微汗、服后反应及所欲达到的微汗，不据程度字单独判断。",
    "汗少":"有明确汗出少，也有仅言身重汗少的分支，少与未出须区别。",
    "汗":"单字可指汗液、汗出、发汗或所期结果，需原句定向。",
    "不汗":"各次均需判别身体范围、服后时点及所否定的是汗出还是汗法。",
    "不得汗":"可限此前处理效果或病程时段，不一律指当前全身无汗。",
}


def _terms(location,positions):
    return [f"{location}@{i}" for i in positions]


LOCAL={
    "自汗":{
        "SH05B.48@1":"第29条本证自汗，限误与桂枝前所见。",
        **dict.fromkeys(_terms("SH06D.19",range(2,6)),"第109条自汗与小便利同见，欲解仍为预期。"),
        **dict.fromkeys(_terms("SH08D.16",range(1,6)),"第233条仅自汗这一支，不能由并列的发汗触发。"),
        "WB01A.10@1":"身热、自汗各为本诊一项，限太阴温病命名条件。",
        **dict.fromkeys(_terms("WB03B.28",range(8,11)),"限大定风珠加味时已见自汗，不由原药列产生自汗。"),
        "WB06C.6@48":"本次兼风而自汗，禁汗另为规范。"},
    "汗多":{
        **dict.fromkeys(_terms("SH08C.1",[9,10]),"第208条汗多、微热、恶寒支，不与手足濈然汗出支相混。"),
        **dict.fromkeys(_terms("SH08D.24",[1,2,3]),"第234条汗出多，后续可发汗不改变此前症候。"),
        **dict.fromkeys(_terms("SH08E.27",[1,2]),"第253条发热汗多，本诊的量。"),
        "WB01D.18@5":"汗多脉散大支，限同一静态观察。",
        "WB01E.13@2":"渴甚汗多与脉洪大同见。",
        "WB01E.15@1":"本条伏暑所列舌赤、口渴与汗多。",
        "WB02A.18@1":"限阳明温病汗多谵语的同例。",
        "WB06B.14@17":"汗多则用白虎，仅取用方条件。",
        **dict.fromkeys(_terms("WB06B.25",range(26,29)),"客忤痉汗多神不宁支，不使或有或无汗的一般叙述变成有汗。")}
}
EXCEPTIONS={
    "自汗":{
        **dict.fromkeys(_terms("SH08B.18",[5,6]),"第203条本自汗出，在更重发汗、病已差之前。"),
        **dict.fromkeys(_terms("SH06A.48",[1,2,3,4]),"第54条时发热自汗。可限该次发作，不能移到先其时的处置时点。")},
    "汗多":{
        **dict.fromkeys(_terms("SH08C.10",[3,4]),"第211条发汗多、若重发汗。方法与次数未定，不能补成现在汗量。"),
        "JG12B.9@12":"服后用温粉的时点，不能回投服前。",
        "WB06B.29@6":"每日出汗，汗多亡血是前述病史。",
        "WB06C.8@35":"卫气馁故多汗，论反复出汗与营血渐虚，非给定某次所见。"},
    "大汗":{
        **dict.fromkeys(_terms("SH05B.32",[1,2]),"第25条服桂枝汤以后大汗出，限此服后。"),
        **dict.fromkeys(_terms("SH06B.44",[1,2]),"第71条发汗后大汗出，施法与反应有先后。"),
        "SH12B.9@1":"第353条原文明确大汗出。只能按此次同证取汗出。",
        "SH12B.10@1":"第354条仅写大汗，另有大下利支，不由词形判定是施法还是所见。",
        "SH13.16@1":"第389条小便利而大汗出，限该病程的所见。",
        "WB01B.9@1":"上焦第七条大汗与面赤恶热并列，次行注为热逼津液。只取这个病例。",
        "WB03F.27@20":"大汗出减干姜是本段的方论条件，畏其致汗是用药理由。"}
}

# 明列词组服从本条所指，不靠某个汉字的出现来触发规则。
_GROUPS={
    "positive":("汗出", "原条件即汗出，仍以本项部位、时间和对象为限。"),
    "negative":("无汗 汗不出 不汗出","原程序的明确排除，依本次所问范围。未提汗出不自动满足。"),
    "existing":("汗大出","原有第五禁刺对读已给汗大出到汗出的单向关系。原引与校读分开。"),
    "site":("下无汗 但头微汗 但头汗 但头汗出 头无汗 头有汗 头汗 手足汗出 手足濈然汗出 汗不至足 汗出不至足 汗出于心 汗出于肝 汗出至足 腰以上汗出 身无汗 身汗 身汗出 阳明病下血谵语但头汗出 额上汗出 额微汗 额汗 又遇脾例所述汗出",
            "部位、范围或所从之脏有别，不能由局部所见推出全身皆有或皆无。"),
    "method":("发汗 大发汗 不发汗 不经发汗 医发汗 反发汗 复发汗 更发汗 再发汗 火劫发汗 解肌发汗 误汗 复与水发汗 疮家发汗 重发汗 重汗 太阳重汗 汗之 误认伤寒发汗 温病误汗 初病发汗 先汗 本当先汗 先其时发汗 本次限取汗下两法 发汗太多 发汗过多",
              "处置、次序或施法强度不保证实际汗出。已经实施和本次建议另外判定。"),
    "mixed":("反汗","《伤寒论》先下反汗指误施汗法。辨不可下病篇极寒反汗出指当时实际出汗，按分项分别取义。"),
    "history":("下后汗出 亡血复汗 伤寒汗 伤寒汗出解后 伤寒汗后 先发汗不解 先无汗 再发汗伤心液 再发汗致痉 发汗不彻 发汗不愈 发汗不解 发汗动经 发汗后 发汗后烧针令汗 发汗已 发汗已解 复极汗 夏暑汗出遇水寒 大汗后 已发汗 已得汗 已汗 已汗复下 已自汗后再发 曾发汗 未曾汗 本自汗 本自汗更发汗 汗下后 汗出中风 汗出入水中 汗出入水中浴 汗出已反发热 汗出热解复热 汗后 汗后身轻 汗吐下后 熨背大汗 熨背大汗后 重汗后病差",
               "已发生、曾用或条件序列中的一个时段，不能无据延续到所问时点。"),
    "post":("一服汗出 初服不汗 初服得微汗 又不汗 复服汗出 有微汗 汗出不彻 汗出不解 汗出复烦 微得汗 汗如水流",
           "服后或试后所见，须对齐方、服次和观察窗口。"),
    "ability":("不为汗衰 不得汗泄 不能蒸汗 当汗出而不汗出 汗不得出 汗不能自出 汗不自出 熏灼汗不出 里通欲汗未能 虽能战汗 脉躁疾不为汗衰",
               "能力、预期或限定情境下的不出，不由此推所有时点与所有方法均无汗。"),
    "objective":("汗将出 出及脉顺可汗 可汗 存阴得液蒸汗 微似欲汗 微微似欲汗出 服后温取微汗 烧针令汗 脉浮另有汗解支 遍身微似有汗 遍身微似汗 有汗去麻辛",
                "可能、许可、治疗目标、近似描述或方论条件，不提升为本次汗出事实。"),
    "course":("三日不汗 其后三日不汗 反无汗 热退无汗 无汗脉紧烦躁 脉紧无汗 温热发表二三日汗不出 汗止",
             "原句为时段、复合阴性条件或终止，不转成一般无汗。"),
    "outcome":("得汗 得汗脉静 得汗静 战而得汗 汗出则解 汗出而解 汗出辄复热 汗出辄热 汗出邪泄 汗解渴饮 烦满不为汗解 烦热汗出解 身重汗出辄轻",
              "所述过程的汗出与解除、复热等结果分开。不能由一项补出另一项。"),
    "limited":("发则白汗出 后反濈濈汗出 常微汗出 常暮盗汗 微盗汗 忽大汗出 汗出不烦 汗出有时 汗濈濈自出 濈然汗出 食已汗出 多汗出 虚损多汗",
              "有特定发作、反复、先后或观察期限定，若要取汗出须另行对齐。"),
    "wording":("柔汗发黄 汗出腠理开 汗注烦心 汗烦 疲劳汗出 绝汗 绝汗出 魄汗不尽 魄汗未藏 黄汗 黄汗出 汗如油",
              "留原词或复合判断，未在此处确立与普通汗出的无条件转用。")}


def _parts(node,positive):
    """保留否定所在位置，不把例外的名词出现在表内解释成已有该症候。"""
    if isinstance(node,str):
        yield node,positive
        return
    head,*children=node
    require(head in ("and","or","not"),node)
    for x in children:
        yield from _parts(x,not positive if head=="not" else positive)


def _inventory(research,read,overrides):
    from global_program import subclaims
    locations={row["key"]:row for row in research["locations"]}
    found=defaultdict(lambda:defaultdict(int))
    raw={}
    contexts=defaultdict(set)
    for loc in locations.values():
        for old in loc["items"]:
            k=old["id"]
            main=read(k)
            alternate=overrides.get(k,{})
            previous=[x for x in old["conditions"]+old["exceptions"] if "汗" in x]
            if previous:raw[k]=previous
            for branch,mask in (("original",1),("selected",14)):
                f=alternate.get(branch,main)
                for index,x in enumerate((f,*subclaims(f))):
                    for role in ("when","unless","observations"):
                        basis=x[role] if role!="observations" else ["and",*x["args"].get(role,())]
                        for word,polarity in _parts(basis,role!="unless"):
                            if "汗" in word:
                                found[word][k,index,role,polarity]|=mask
                    # 时间标记和话题单独登记，不能据“汗出后”或“汗家”自动取得本次汗出。
                    if "汗" in x["subject"][1]:contexts["subject"].add(k)
                    if "汗" in str(x["time"]):contexts["time"].add(k)
                    if "汗" in x["object"][1]:contexts["object"].add(k)
    return locations,found,raw,{key:sorted(v) for key,v in contexts.items()}


def _snippet(locations,k,anchor):
    line=k.split("@")[0]
    item=locations[line]["items"][int(k.split("@")[1])-1]
    require(item["id"]==k and locations[line]["text"][item["start"]:item["end"]]==item["quote"],k)
    # 酒风的症候在问句，答句只命名。不能把承接的问句当作答句原文。
    if k=="SW46.24@1" and anchor=="汗出如浴":line="SW46.23"
    if k in ("WB02G.2@31","WB02G.2@33") and anchor=="吐利汗出":
        require(locations[line]["clause"]==locations["WB02G.1"]["clause"]=="51" and
                "吐利則脾胃之陽虛，汗出則太陽之陽亦虛" in locations[line]["text"],k)
        line="WB02G.1"
    text=locations[line]["text"]
    # 同一行多次出现时保留所有命中，不以最近一次替代指代判读。
    hits=[i for i in range(len(text)) if text.startswith(anchor,i)]
    require(hits,("原文定位",k,anchor))
    return [k,line,hits]


def _terms_by_scope(found):
    groups={w:(tag,basis) for tag,(words,basis) in _GROUPS.items() for w in words.split()}
    result={}
    for w,records in sorted(found.items()):
        if w in PROJECT:category,basis="projection",PROJECT[w]
        elif w in SCOPED:category,basis="scoped",SCOPED[w]
        elif w in _EVIDENCE:category,basis="quotation",_EVIDENCE[w][1]
        else:
            category,basis=groups.get(w,("open","本次未确认词义、时点及身体范围，保留原词和上下文。"))
        result[w]=dict(category=category,basis=basis,
                       occurrences=[[k,i,role,p,mask] for (k,i,role,p),mask in sorted(records.items())])
    return result


def _projection(word,records,locations):
    yes=sorted({k for k,_,_,positive in records if positive})
    no=sorted({k for k,_,_,positive in records if not positive})
    require(yes and set(yes).isdisjoint(no),("同一范围的条件方向待辨",word))
    anchor,basis=_EVIDENCE[word]
    return dict(sources=yes,negative=no,anchor=anchor,basis=basis,
                contexts=[_snippet(locations,k,anchor) for k in yes])


def _limited(found,read,overrides):
    from global_math import normal_forms
    result={}
    for w,restricted in EXCEPTIONS.items():
        allowed=LOCAL.get(w,{})
        ids={k for k,index,role,positive in found[w]}
        require(not set(allowed)&set(restricted),("局部授权与限制重叠",w))
        # 部分旧条件在重建时已改作独立的病史键，按仍见原字的分项保留读法。
        unresolved=ids-set(allowed)-set(restricted)
        branches=[]
        for k in sorted(set(allowed)&ids):
            for branch,mask in (("original",1),("selected",14)):
                f=overrides.get(k,{}).get(branch,read(k))
                paths=normal_forms(f["when"])
                hits=[j for j,path in enumerate(paths) if (w,True) in path]
                if hits:
                    require(all(not any((x,True) in paths[j] for x in ("发汗","重发汗","重汗"))
                                for j in hits),("自发与施法前件未分支",w,k))
                    branches.append(dict(item=k,mask=mask,indices=hits,branches=len(paths)))
        result[w]=dict(positive={k:v for k,v in allowed.items() if k in ids},positive_branches=branches,
            limited={k:v for k,v in restricted.items() if k in ids},unclassified=sorted(unresolved))
    return result


def _cases(read,locations):
    checks={
        "WB01A.10@1":"身熱自汗","WB01B.9@1":"渴甚，大汗，面赤",
        "WB04A.3@22":"汗不能自出","WB01C.1@2":"發汗而汗不出者",
        "WB01C.1@3":"汗出過多者","WB01D.17@7":"溫病亦喜汗解，最忌發汗",
        "SH08B.18@5":"本自汗出，醫更重發汗","SH08C.10@3":"發汗多，若重發汗者",
        "SH08D.16@1":"自汗出，若發汗","SH08D.3@1":"渴欲飲水",
        "SH08D.7@1":"汗出多而渴者","SH08E.1@3":"但頭汗出，身無汗",
        "WB02C.35@1":"無汗，或但頭汗出，身無汗","JG14B.31@13":"腰以上必汗出，下無汗",
        "JG05.40@6":"一服小汗，二服大汗","SW31.20@10":"甲乙大汗",
    }
    anchors={k:dict(quote=word,coordinates=_snippet(locations,k,word)) for k,word in checks.items()}
    def words(k):return {word for word,p in _parts(read(k)["when"],True) if p}
    require({"身热","自汗"}<=words("WB01A.10@1"),"身热不能代自汗")
    require("汗不能自出" in words("WB04A.3@22"),"自发能力限定")
    require("汗不出" in words("WB01C.1@2") and "汗出过多" in words("WB01C.1@3"),
            "施行之后无汗或出汗过多")
    require("但头汗" in words("SH08E.1@3") and read("SH08E.1@3")["unless"]==["or","身汗出"],
            "头汗和身无汗")
    require({"但头汗出","身无汗"}<=words("WB02C.35@3") and "无汗" in words("WB02C.35@1"),
            "仅头汗与无汗不分")
    require(read("SH08D.3@1")["unless"]==["and","汗出多","渴"],"排除合取的限定变化")
    require(read("SW31.20@10")["strength"]=="expected","干日大汗只记预期")
    require(read("JG05.40@6")["time"]["phase"]=="二服","大汗的服次遗漏")
    # 以下只在指定布尔解释中给见证，不对未见症状作默认补全。
    implication=[]
    for same,positive,sweating in product((False,True),repeat=3):
        implication.append([same,positive,sweating,not(same and positive) or sweating])
    def models(n,ok):
        return [list(state) for state in product((False,True),repeat=n) if ok(*state)]
    return dict(anchors=anchors,implication=implication,
        header=["同人同观察时段同范围","特定汗证成立","汗出成立","相容"],
        contrasts=[
            dict(items=["WB01A.10@1","SH08B.18@5"],test="身热自汗与本自汗分时",
                 models=models(3,lambda old,now,sweat:old and (not now or sweat)),fields=["先前自汗","现时自汗","现时汗出"]),
            dict(items=["SH08E.1@3","WB02C.35@3","JG14B.31@13"],test="局部见汗而另处无汗",
                 models=models(2,lambda upper,trunk:upper and not trunk),fields=["头或腰上","身或腰下"]),
            dict(items=["WB01C.1@2","WB01C.1@3","WB04A.3@22"],test="施法未必出汗，不能自出不排除施法后的汗",
                 models=models(3,lambda applied,natural,later:applied and not natural),fields=["施行发汗","原先自汗","施法后汗出"]),
            dict(items=["WB01D.17@7","WB01D.17@8"],test="喜汗解与禁发汗可以并存",
                 models=models(3,lambda expected,ban,done:expected and ban),fields=["喜汗解","禁发汗","实际施行"]),
            dict(items=["SH08D.3@1","SH08D.7@1"],test="明否汗多不能推出无汗",
                 models=models(2,lambda profuse,seen:not profuse and (not profuse or seen)),fields=["汗出多","汗出"])])


def generate(research,read,overrides):
    locations,found,raw,context=_inventory(research,read,overrides)
    terms=_terms_by_scope(found)
    links={w:_projection(w,found[w],locations) for w in PROJECT}
    limited=_limited(found,read,overrides)
    counts=Counter({loc["batch"][:2]:0 for loc in locations.values()})
    for word,data in terms.items():
        for k,_,_,_,_ in data["occurrences"]:counts[k[:2]]+=1
    return dict(terms=terms,links=links,restricted=limited,raw=raw,context=context,
        groups=dict(Counter(x["category"] for x in terms.values())),books=dict(counts),
        fields=["分项","主命题零或子命题次序","条件位置","所需肯定","配置掩码"],
        trials=_cases(read,locations),
        scope="前件、显式排除和设例中的观察逐处列明。时间、主语和后件只作回查。"
              "同人、同一观察窗口、同一范围下，肯定证据才按标明方向投至汗出。"
              "引用仅凭原释读条件不能成为正式患者事实。局部候选不可推广到该词的其他位置。")


def verify(research,read,overrides,data):
    current=generate(research,read,overrides)
    require(data==current,"汗证范围、语气或同指对照改变")
    locs={p["key"]:p for p in research["locations"]}
    for w,x in data["links"].items():
        rows=data["terms"][w]["occurrences"]
        require({k for k,_,_,positive,_ in rows if positive}==set(x["sources"]) and
                all(k not in x["sources"] for k in x["negative"]),("肯否越界",w))
        for k,line,starts in x["contexts"]:
            require(k in x["sources"] and starts and all(
                locs[line]["text"][i:i+len(x["anchor"])]==x["anchor"] for i in starts),
                ("汗证回指错位",w,k))
    require(data["links"]["汗出多"]["negative"]==["SH08D.3@1"],"排除多汗误作肯定")
    for word,scope in data["restricted"].items():
        require(not scope["unclassified"] and not set(scope["positive"])&set(scope["limited"]),
                ("局部汗证缺少适用范围",word))
    examples=data["trials"]["contrasts"]
    require(all({r[-1] for r in examples[j]["models"]}=={False,True} for j in (0,2,3,4)),
            "未记状态被强制补值")
    require(examples[1]["models"]==[[True,False]],"部位作用域被改写")
    sample=[x for x in data["restricted"]["自汗"]["positive_branches"] if x["item"]=="SH08D.16@1"]
    require(sample and all(len(x["indices"])==1 and x["branches"]==2 for x in sample),
            "第233条自汗与发汗两支误并")
    require(all(w not in data["links"] for w in
            ("发汗","汗后","汗不能自出","汗不自出","但头汗出","无汗","汗将出","汗解","大汗")),
            "未定部位或方法误作汗出")
    require([v[:3] for v in data["trials"]["implication"] if not v[3]]==[[True,True,False]],
            "同次单向含义被改为双向")
    return True
