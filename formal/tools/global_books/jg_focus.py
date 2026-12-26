"""金匮 3.13、18.4。病灶、脉位、阶段、方句承接和下法语义分别可变。"""
from itertools import product
from global_ledger import require

_B=(False,True)
_PULSE=("脉迟紧","脉洪数")
_STAGE=("脓未成","脓已成")
_GROUP=("少腹肿痞","按痛如淋","小便自调","时时发热","自汗出","复恶寒")
_SOURCES=[
    ("金匱要略心典","金匮要略心典","百合狐惑阴阳毒病","而肝既成癰。胃即以其熱並之於肝。故曰若能食者。知膿已成也。",
     "尤怡释为肝痈。第3.13条正文未定脓处，不能径称肝痈或肠痈。"),
    ("金匱要略心典","金匮要略心典","疮痈肠痈浸淫病","云不可下者。謂雖下之而亦不能消之也。大黃牡丹湯。腸癰已成未成。皆得主之。",
     "通承两支。尤怡解释的是成脓后不能消散。"),
    ("金匱要略淺註","金匮要略浅注","疮痈肠痈浸淫病","（雖下之。亦不能消。故）不可下也。（若）大黃牡丹湯（不論癰之已成未成。皆可）主之。",
     "陈念祖通承已成未成，不能消不等于明说准许一切下法。"),
    ("金匱玉函要略輯義","金匮玉函要略辑义","疮痈肠痈浸淫病","大黃牡丹湯。在當有血句下。以古人為文法所拘。故綴於條末。",
     "所引程注按倒装承接未成支，不移动本地原句。"),
    ("金匱要略廣註","金匮要略广注","疮痈肠痈浸淫病","脈遲緊者，膿未成，以熱毒尚結而未化，故用大黃牡丹湯下其血。脈洪數者，膿已成，但宜排膿養血，清熱解毒，而不宜下也。",
     "李彣区分未成用本方、已成另治。"),
    ("高註金匱要略","高注金匮要略","疮痈肠痈浸淫病","玩有膿當下四字。知膿未成而可下者。非此湯矣。",
     "高学山据方后有脓当下，否定把本方只放在未成支。"),
    ("高註金匱要略","高注金匮要略","疮痈肠痈浸淫病","故曰不可下。猶言此不得以尋常之例下之耳。",
     "高注限定寻常下法，不能将其同大黄牡丹汤的作用直接等同。"),
    ("金匱玉函要略輯義","金匮玉函要略辑义","疮痈肠痈浸淫病","有膿當下。如無膿當下血。",
     "方后分有脓、无脓两种预期。它们不表明已经用方或已经见效。"),
    ("脈經","脉经","卷一脉形状指下秘诀第一","遲脈，呼吸三至，去來極遲。","限取同一呼吸计数口径。"),
    ("脈經","脉经","卷一脉形状指下秘诀第一","數脈，去來促急。（一曰一息六七至。一曰數者進之名）",
     "一息六七至是其中一说，不直接作为金匮所有数脉的定义。"),
]


def entries():
    return [dict(scope="jg_focus",archive=a,title=t,section=s,quote=q,reading=why,
                 url="https://jicheng.tw/tcm/book/"+a+"/index.html") for a,t,s,q,why in _SOURCES]


# 首列控制方名覆盖，末列只决定如何理解洪数支的不可下。
# both 指已判出任一脉支；whole 另允许六候齐而脉未定。这是两种不同强度。
_PROFILES=[
    ("采用分支","whole","ban",[1,2,7]),
    ("两支并列的收窄试读","both","ban",[1,2,7]),
    ("程注、李彣","early","ban",[3,4]),
    ("就近承接已成的字面试读","late","ban",[]),
    ("尤怡、陈念祖","both","cannot_dissolve",[1,2]),
    ("高学山","late","ordinary_ban",[5,6]),
]


def interpret(scope,sense,known):
    known=set(known)
    if not {"肠痈",*_GROUP}<=known:
        return []
    early,late=(p in known for p in _PULSE)
    if early and late:
        return ["同一灶同刻的脓成判断冲突"]
    result=[]
    if early:
        result.extend(["脓未成","可下"])
        if "已下" in known:
            result.append("预期有血")
    if late:
        result.extend(["脓已成",{"ban":"禁下","ordinary_ban":"禁寻常下法",
                             "cannot_dissolve":"虽下不能消"}[sense]])
    if scope=="whole" or (early and scope in ("early","both")) or (late and scope in ("late","both")):
        result.append("大黄牡丹汤主之")
    return result


def _profile(name,scope,sense,refs):
    base=["肠痈",*_GROUP]
    cases=[]
    for extra in ([],[_PULSE[0]],[_PULSE[1]],[_PULSE[0],"已下"],list(_PULSE)):
        hits=interpret(scope,sense,base+extra)
        require(all(not interpret(scope,sense,(set(base)-{term})|set(extra)) for term in base),name)
        cases.append(dict(extra=extra,results=hits))
    return dict(label=name,attachment=scope,meaning=sense,entries=refs,base=base,cases=cases)


def _region(name,variables,domain,groups):
    """固定问题列出每个选择的全部赋值；给出最小无解组合及逐项删除见证。"""
    labels=list(groups)
    assignments=list(product(domain,repeat=len(variables)))
    rows={}
    for switches in product(_B,repeat=len(labels)):
        active=tuple(k for k,b in zip(labels,switches) if b)
        rows[active]=[list(a) for a in assignments if all(groups[k](*a) for k in active)]
    bad=[]
    for active,models in rows.items():
        if models:continue
        reduced={k:rows[tuple(x for x in active if x!=k)] for k in active}
        if all(reduced.values()):
            bad.append(dict(groups=list(active),delete={k:v[0] for k,v in reduced.items()}))
    require(rows[()] and bad and all(v or any(set(x["groups"])<=set(k) for x in bad)
                                    for k,v in rows.items()),name)
    return dict(scope=name,variables=variables,choices=[dict(active=list(k),models=v)
                for k,v in rows.items()],minimal=bad)


def _tests():
    # 同灶同刻须共用一个脓成肯否。对齐脉位与对齐病灶没有相互蕴含关系。
    same=dict(zip(["甲证判已成","乙证判未成","同病灶同阶段"],[
        lambda x,y:x, lambda x,y:not y,lambda x,y:x==y]))
    result=[
        _region("3.13目候与18.4迟紧分支",["目候所诊灶已成","肠痈已成"],_B,same),
        _region("18.4内两脉支",["洪数支已成","迟紧支已成"],_B,same),
        _region("取脉经一息计数说，其他值合并为一类",["迟支至数","数支至数"],
                [3,6,7,"其他"],{"迟一息三至":lambda x,y:x==3,
                "数一息六七至":lambda x,y:y in (6,7),"同位同层同一计数窗":lambda x,y:x==y}),
        _region("洪数脓成，另把主之解作准许同一下法",["本方主之","准许所禁下法"],_B,{
                "方句及已成":lambda named,allowed:named,
                "禁下":lambda named,allowed:not allowed,
                "主之必许可该下法":lambda named,allowed:not named or allowed}),
    ]
    return result


def generate(research,read,overrides):
    locs={l["key"]:l for l in research["locations"]}
    key="JG18.8"
    states={str(i):read(f"{key}@{i}") for i in (7,8,9,10,11,12)}
    for i in (7,8,9,10,11,12):
        f=states[str(i)]
        require(f["subject"][1]=="肠痈" and set(_GROUP)<=set(f["when"][1:]),i)
    require(states["12"]["when"]==["and",*_GROUP] and states["12"]["object"][1]=="大黄牡丹汤",key)
    require(states["7"]["when"]==["and",*_GROUP,_PULSE[0]] and
            states["10"]["when"]==["and",*_GROUP,_PULSE[1]],key)
    require(states["8"]["mode"]=="可" and states["11"]["mode"]=="禁" and
            states["9"]["strength"]=="expected" and "已下" in states["9"]["when"],key)
    eye=read("JG03.45@9")
    require(eye["args"]["lesion"]!=states["10"]["args"]["lesion"] and
            eye["object"][1]==states["10"]["object"][1]=="脓已成","病灶分别绑定")
    require("寸口脈沉而遲，關上小緊數" in locs["JG09.4"]["text"],"两处脉位")
    post=[]
    for j in (8,10):
        k=f"JG18.11@{j}"
        f=read(k)
        require(f["strength"]=="expected",k)
        post.append(dict(item=k,requires=f["when"][1:],expected=f["object"][1]))
    return dict(sources=[i["id"] for s in ("JG03.45","JG18.8","JG18.11","JG09.4") for i in locs[s]["items"]],
                collation=["JGA3.1686.1","JG.2763.reading"],literature=entries(),
                focus=dict(eye=eye["args"]["lesion"],abdominal=states["10"]["args"]["lesion"],
                           basis="第3.13条未指明肠痈。目候两段和能食据以判脓成，不作眼部成脓或肝痈已获经文明言。"),
                branch=[_profile(*p) for p in _PROFILES],post=post,tests=_tests(),
                pulse="第9.3条寸口与关上分别述迟、数，足见同诊不等于同位。按一息至数说同位同层同窗不兼迟数，不能凭紧、洪二字排斥。第18.4条未明言分位或先后。",
                verdict="保留方句通承与两支原文许可、禁令。方后两种预期支持通承，不足以唯一决定方句位置。尤、陈所释不能消与一般禁令分支另算，高注只禁寻常例下。把主之解释为许可同一动作才另有规范冲突。")


def verify(research,read,overrides,data):
    require(generate(research,read,overrides)==data,"金匮病灶或方句试验")
    require(data["post"]==[dict(item="JG18.11@8",requires=["有脓"],expected="下脓"),
                          dict(item="JG18.11@10",requires=["无脓"],expected="下血")],"方后预期")
    for p in data["branch"]:
        term="大黄牡丹汤主之"
        bits=[term in x["results"] for x in p["cases"]]
        require(bits=={"whole":[1,1,1,1,0],"both":[0,1,1,1,0],
                       "early":[0,1,0,1,0],"late":[0,0,1,0,0]}[p["attachment"]],p["label"])
        require("预期有血" not in p["cases"][1]["results"] and
                "预期有血" in p["cases"][3]["results"],"已下与可下")
    for region in data["tests"]:
        rows={tuple(x["active"]):x["models"] for x in region["choices"]}
        require(len(rows)==8 and sum(bool(x) for x in rows.values())==7 and
                len(region["minimal"])==1,region["scope"])
        bad=region["minimal"][0]
        require(not rows[tuple(bad["groups"])] and all(
                bad["delete"][g] in rows[tuple(k for k in bad["groups"] if k!=g)]
                for g in bad["groups"]),region["scope"])
