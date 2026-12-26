"""《金匮》病人、条件、动作及《本草》药材、承受者的应用参数。原句与既有命题保持独立。"""
from collections import Counter
from global_ledger import require

_JG=("JG01B.6@6","JG01B.6@7","JG05.26@17","JG07.5@19","JG12A.23@3",
     "JG12B.53@7","JG12B.53@10","JG12B.65@3")
# 同一用药过程的目的、通常选择、本次决定与反事实须分开。
_PAIR=("JG12B.65@1","JG12B.65@2","JG12B.65@3","JG12B.65@4")


def _patient(key,f):
    value=f["object"][1]
    if key in ("JG01B.6@6","JG01B.6@7"):
        return dict(operator="observation",bearer="patient",phase="吸气",feature=value,
                    locator=f["when"][1].removeprefix("病在"),direction="site_to_feature",
                    measure="qualitative")
    if key=="JG05.26@17":
        return dict(operator="hypothesis",bearer="patient",feature=value,
                    context="断泄",extension="additional_sign",asserts_observation=False,
                    background=["身体羸瘦","独足肿大","黄汗出","胫冷"])
    if key=="JG07.5@19":
        return dict(operator="observation",bearer="patient",feature=value,
                    positive=False,context="风舍于肺",concurrent=dict(site="咽",feature="燥"))
    if key=="JG12A.23@3":
        return dict(operator="observation",bearer="patient",feature="快",expectation="contrary",
                    event="自利",domain="感受",same_course_followup="利后心下续坚满")
    if key in ("JG12B.53@7","JG12B.53@10"):
        up=key.endswith("@7")
        route=dict(operator="movement",bearer="patient",moving="气",scope="course",
                   direction="up" if up else "down",destination="胸咽" if up else "阴股",
                   after=f["time"]["event"],order=1 if up else 2)
        if up:
            route.update(origin="小腹",via_unspecified=True)
        else:
            route.update(origin_unspecified=True)
        return route
    if key in _PAIR:
        state={"JG12B.65@1":"chosen","JG12B.65@2":"normally_expected",
               "JG12B.65@3":"not_chosen","JG12B.65@4":"counterfactual"}
        return dict(operator="modification",scope="same_course",recipient="patient",
                    procedure="加药",material="麻黄" if key.endswith("@4") else value,
                    status=state[key],persistent_sign="手足痹" if key.endswith(("@3","@4")) else None,
                    consequence=value if key.endswith("@4") else None)
    return None


def describe(key,f):
    """只增加未表达的论元，未给本例的条件不作普遍属性。"""
    if key.startswith("JG"):
        return _patient(key,f)
    if not key.startswith("BC"):
        return None
    s,r,v=f["subject"][1],f["relation"],f["object"][1]
    a=f["args"]
    if key.startswith("BC000."):
        if r=="所主":
            return dict(operator="purpose",subject="grade",grade=a["grade"],verb=v[0],
                        target=v[1:],distributive=False)
        if r=="配伍角色" and "grade" in a:
            return dict(operator="assignment",subject="grade",grade=a["grade"],
                        roles=v.split("、"),scope="preface",specific_formula=False)
        if r=="取用" and v=="斟酌其宜":
            return dict(operator="selection",grade=2,criterion="所宜",individual=True,
                        identified_material=False)
        if r=="要求":
            return dict(operator="method",distribution="each",scope="辨别与采治",
                        dimensions=["阴干","曝干","采治时月","生熟","产地","真伪","陈新"])
        if r=="依据":
            return dict(operator="selection",select="制法",criterion=v,scope="same_material")
        if r in ("用途","范围") and s=="大病之主":
            return dict(operator="enumeration",domain="病候",exhaustive=False,
                        role="opening" if r=="用途" else "limit")
        if r=="目录范围":
            return dict(operator="enumeration",domain="药条",grade=s[:2],section=s[2:],direction="preceding")
        return None
    if f["predicate"]=="textual_reading":
        return None
    if key=="BC161.14@14":
        return dict(operator="reaction",material=s,bearer="patient",observation=v,
                    purpose="unspecified",requires_overeating=False)
    if key in ("BC281.40@10","BC281.38@8"):
        return dict(operator="procedure",material=s,recipient="猪",target="疮",
                    steps=["捣","敷"] if v.startswith("捣") else ["敷"])
    if key in ("BC281.38@9","BC281.40@11"):
        return dict(operator="procedure",material=s,recipient="猪",steps=["饲"])
    if key in ("BC111.10@35","BC305.2@18"):
        return dict(operator="reading",material=s,selected=r,theme="血闭" if key=="BC111.10@35" else "血瘕",
                    alternative="主治整词" if r=="功效" else "下作动词",interchangeable=False)
    if key in ("BC064.14@16","BC090.16@9","BC181.26@9","BC011.20@10"):
        return dict(operator="effect",material=s,bearer="patient",effect=v,
                    target=a.get("target",v),inherited_by_formula=False)
    if key in ("BC161.20@11","BC161.20@12","BC121.41@9","BC121.7@13"):
        return dict(operator="indication",material=s,bearer="patient",condition=v,
                    asserts_observation=False,inherited_by_formula=False)
    return None


def _route(first,second):
    """同病例上冲后再下流，不能推定下流必从胸咽起。"""
    return first["scope"]==second["scope"]=="course" and first["direction"]=="up" and (
        first["origin"],first["destination"],second["direction"],second["destination"],
        second["after"])==("小腹","胸咽","down","阴股","上冲")


def _trial(added,known):
    terms=set(known)
    return {added[k]["application"]["status"]:k for k in _PAIR if set(added[k]["requires"])<=terms}


def generate(research,read,overrides):
    params={}
    changed={}
    primary={}
    for l in research["locations"]:
        if l["batch"][:2] not in ("JG","BC"):
            continue
        for i in l["items"]:
            k=i["id"]
            f=read(k)
            app=describe(k,f)
            if app:
                params[k]=app
                if "original" in overrides.get(k,{}):
                    other=describe(k,overrides[k]["original"])
                    if app!=other:
                        changed[k]=other
            if k.startswith("BC") and "主" in i["quote"]:
                primary[k]=dict(role=i["relation"],bearer=f["subject"][1],value=f["object"][1])
    recipe=read("JG12B.67@13")["args"]["prescription"]
    amendments={}
    for k in _PAIR:
        f=read(k)
        requires=f["when"][1:]
        if k.endswith("@2"):
            requires=[f["subject"][1],*requires]
        amendments[k]=dict(requires=requires,application=params[k])
    patient=["水去","呕止","形肿"]
    trials=[]
    for evidence in (patient,patient+["遂痹"],patient+["遂痹","逆而内麻黄"],["水去","呕止"],["形肿"]):
        trials.append(dict(evidence=evidence,branches=_trial(amendments,evidence)))
    return dict(applications=params,originalChanges=changed,primary=primary,
                roles=dict(Counter(x["role"] for x in primary.values())),amendments=amendments,
                courses=trials,prescription=recipe,terms=["JG12B.53@8","JG12B.65@3","JG12B.67@13"],
                direction="上冲与下流限本例同一病程。通常拟加和本次没有加入不同，逆加分支是另试。主治是药条对病候的陈述，不能推断具体患者已有此症。")


def verify(research,read,overrides,data):
    require(data==generate(research,read,overrides),"本草和金匮应用实参变化")
    p=data["applications"]
    require(set(_JG)<=p.keys(),"八个金匮实参")
    require(p[_JG[0]]["feature"]=="促" and p[_JG[0]]["locator"]=="上焦"
            and p[_JG[1]]["feature"]=="远" and p[_JG[1]]["locator"]=="下焦","吸气的条件方向")
    require(read(_JG[2])["mode"]=="设例" and not p[_JG[2]]["asserts_observation"] and
            read(_JG[3])["mode"]=="否定" and not p[_JG[3]]["positive"] and
            p[_JG[4]]["domain"]=="感受" and read(_JG[4])["when"]==["and","脉伏","欲自利","自利"],
            "设例、明否、感受")
    first,second=p[_JG[5]],p[_JG[6]]
    require(_route(first,second) and not _route(second,first) and
            first["after"]=="服小青龙汤" and
            data["originalChanges"][_JG[5]]["after"]=="青龙汤下已","气行与时序")
    require(read(_JG[-1])["mode"]=="否定" and read("JG12B.53@8")["object"][1]=="手足痹"
            and [set(c["branches"].values()) for c in data["courses"]]==[
                set(_PAIR[:2]),set(_PAIR[:3]),set(_PAIR),set(),set()],"杏仁与麻黄")
    require(data["courses"][1]["branches"]["not_chosen"]==_JG[-1] and
            data["courses"][2]["branches"]["counterfactual"]==_PAIR[-1],"反事实非实际加药")
    names=[read(f"JG12B.67@{j}")["args"]["material"] for j in range(1,14,2)]
    require("麻黄" not in names and names[-1]=="杏仁","方中药列")
    require(data["roles"]=={"所主":3,"用途":1,"主治":7,"功效":59,"所述反应":1,
                            "制法与用法":1,"别名":1},"本草主字含义")
    for k,x in data["primary"].items():
        f=read(k)
        if x["role"]=="主治":
            require(f["predicate"]=="indication" and "action" not in f["args"],k)
        if x["role"]=="功效":
            require(f["predicate"]=="effect" and
                    (f["args"].get("action") or f["args"].get("components")),k)
    require(p["BC281.40@10"]["recipient"]=="猪" and
            p["BC161.14@14"]["bearer"]=="patient" and
            data["primary"]["BC241.35@2"]["role"]=="别名","主字对象")
    locs={l["key"]:l for l in research["locations"]}
    for k,(quote,reason) in SUPPLEMENT.items():
        row=locs[k.split("@")[0]]
        require(reason and row["text"].count(quote)==1,k)
    for loc,positions,quote in _SHARED:
        for pos in positions:
            it=locs[loc]["items"][pos-1]
            require(it["relation"]=="用量" and it["object"].replace("两","兩") in quote,it["id"])


# 同一行末味所附量词的适用范围见旧方表，补引只说明用量，不传播邻药的炮制。
_SHARED=(
    ("JG13.32",[2,5,7,9],"澤瀉（各一兩）"),
    ("JG14B.33",[10],"黃耆（各二兩）"),
    ("JG15.22",[2],"礬石（燒等分）"),
    ("JG15.39",[2,4],"硝石（各四兩）"),
    ("JG16.19",[2],"麻黃（等分）"),
    ("JG16.23",[2],"乾薑（各三兩）"),
    ("JG16.27",[2,4,6,8,11],"黃芩（各三兩）"),
    ("JG16.32",[4],"黃芩（各一兩）"),
    ("JG17A.27",[2,4],"白朮各等分"),
    ("JG17A.55",[2],"乾薑（等分）"),
    ("JG20.5",[2,4,6,9],"桃仁（去皮尖熬各等分）"),
    ("JG20.15",[2],"人參（各一兩）"),
    ("JG20.27",[2,4,6],"芎藭（各一斤）"),
    ("JG21.9",[2],"芍藥（等分）"),
    ("JG23.6",[2,5],"厚朴（各三兩）"),
    ("JG23.12",[2,4,6,8,11,13,15,17],"鬼臼（各十分）"),
    ("JG23.12",[24,26],"桂枝（去皮各四分）"),
)
CORRECTIONS={}
SUPPLEMENT={
    **{f"{loc}@{i}":(raw,"同一组末味所附量词回指本味，只据共量分配，不连带末味制法。")
       for loc,indices,raw in _SHARED for i in indices},
    "JG00.3@27":("依舊名曰《金匱方論》。","今又校成此书，书名见同段后文。"),
    "JG02B.1@5":("脈沉而細（一作緩）者，此名濕痹","一作缓只替换细，脉沉以及所诊湿痹仍见上下文。"),
    "JG03.2@18":("百合病者，百脈一宗，悉致其病也。","诸药不能治承本条所举百合病。"),
    "JG06.2@4":("血痹病從何得之？","遂得之回指前问血痹。"),
    "JG12A.10@2":("一作轉甚。","转甚是本处一作的采用读法，辄已仍由旧切片留存。"),
    "JG12B.65@3":("其證應內麻黃","故不内之的之回指麻黄，不能拿应内当实际加入。"),
    "JG25.66@4":("鉤吻與芹菜相似","误食之承前文钩吻，不能用括注未决的比拟对象代换。"),
    **{f"BC000.8@{j}":("若有毒宜製，可用相畏、相殺者","不尔回指有毒宜制及对应两种配合关系。")
       for j in range(30,34)},
}
