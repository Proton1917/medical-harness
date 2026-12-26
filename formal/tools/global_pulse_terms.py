"""脉名、单项特征与先前脉分列。地点及观察绑定是医学参数，不把条号用作参数。
复合能否分解、特征能否逆合由解释前提决定。条件出现时才在指定层使用。
"""
from global_ledger import require
from global_books import ls_observed_on
from global_books import lsnj_condition_scope

FEATURES={"浮":"floating","数":"rapid","紧":"tight","细":"fine","沉":"deep","迟":"slow",
          "小":"small","大":"large","盛":"abundant","坚":"firm","滑":"slippery"}
FEATURE=lambda v:("pulse_feature","examined",FEATURES[v])
F,N,T,THIN=map(FEATURE,("浮","数","紧","细"))
A=("observed","floating_pulse")
B=("observed","浮数")
C=("observed","浮紧")
PAST=("pulse_history","before_purgation","浮数")
CHI=("pulse_feature","尺中","slow")
P=("permitted","act","induced_sweating")
I=("indication","act","induced_sweating")
BAN=("forbidden","act","induced_sweating")
PERMIT=("SH06A.45@2","SH06A.46@1")
SITE_GROUPS=(
    ((4,5),"脉口",("脉口滑","小","紧","沉")),
    ((6,7),"人迎",("人迎气大","紧","浮")),
    ((8,),"脉口",("脉口浮","滑")),
    ((9,),"人迎",("人迎沉","滑")),
    ((10,11),"脉口",("脉口滑","沉")),
    ((12,13),"人迎",("人迎滑","盛","浮")),
    ((18,),"人迎",("人迎盛","坚")),
    ((19,),"气口",("气口盛","坚")))
SITES={f"LS47.31@{n}":(site,words) for positions,site,words in SITE_GROUPS for n in positions}
SITES.update(ls_observed_on.SITES)
PULSE_KEYS={"SH06A.43","SH06A.44","SH06A.45","SH06A.46","SH08B.16","SH08D.1",
            "SH06A.21","SH08D.15","SH08E.31","SH20.13","SH01.28","SH07A.3","SH07A.4"}

# 原表有时省去“脉”字作输入。逐句核实单称、显式合取、同位和按诊位置。
# “浮而数”与“浮数”不能仅凭字形相近而在所有场合互换。
SINGLE_FLOAT = {f"{line}@{i}" for line,indices in (
    ("SH06D.28",range(2,6)),("SH08D.3",[1]),("SH08D.10",[1]),("SH08D.25",[1,2])) for i in indices}
EXAM_GROUPS = (
    ("SH01.4",(2,3),"浮数"),("SH01.4",(5,),"沉迟"),("SH01.15",(1,),"紧"),
    ("SH01.18",(1,2,3),"浮数"),("SH04.5",(1,),"沉细"),
    ("SH08E.17",(1,2,3,4),"浮芤"),("SH11A.6",(1,2),"细沉数"),
    ("SH20.37",(1,),"迟"),("SH20.37",(2,3,4),"大紧"),("JG05.2",(5,),"数"))
EXAM_PARTS={f"{line}@{j}":terms for line,ns,terms in EXAM_GROUPS for j in ns}
LOCATED={**{f"SH01.26@{j}":("少阴","弦浮") for j in (8,9)},
         **{f"SH02.27@{j}":("寸口","迟") for j in range(6,10)},
         "LS08.9@7":("人迎","大数"),"LS08.9@15":("脉口","大数")}
NEGATIVE_FLOAT={"SH12A.3@2","WB02H.52@1","WB02H.52@2","WB02B.24@1"}
FEATURES.update({"弦":"wiry","芤":"hollow"})

# 伤寒例两段明言“尺寸俱”。沉细、微缓各保留合名，只分开明文要求的两个部位。
PAIRED_SITES={f"SH03.{line}@{n+i}":(name,raw) for line,n,name,raw in (
    (14,1,"浮","浮"),(14,6,"长","長"),(14,13,"弦","弦"),
    (15,1,"沉细","沈細"),(15,6,"沉","沈"),(15,12,"微缓","微緩")) for i in (0,1)}


def refine(loc,it,b):
    k=it["id"]
    if k in ("SW17.35@1","SW17.35@2","SW17.35@3","SW17.39@8","SW17.39@9","SW17.39@10"):
        negative=k in ("SW17.35@1","SW17.35@2")
        term="不躁" if negative else "躁"
        require(term in it["conditions"],("躁或不躁的所指",k))
        a=b["bind"]
        a.setdefault("observation_bearers",{})[term]=["pulse","本次所诊"]
        if negative:a.setdefault("observation_negatives",{})[term]="躁"
        if k.startswith("SW17.35"):
            b.update(basis="《脉要精微论》依王注与《素问识》引张氏取同次所诊之脉躁。原文不躁与《太素》躁读分验，不取病人烦躁替代。")
        else:b.update(basis="《平人气象论》承本次一呼一吸脉动而躁，呼吸、尺候与滑涩各按本支取证。")
    if k=="WB02A.4@29":
        require("脈浮者不可下" in it["quote"],k)
        b.update(basis="按原句直读取同诊明给的脉浮。限于中焦第一条共同证、脉浮洪躁甚及例外已排的读法另验。")
        b["bind"].update(pulse_label="脉浮",pulse_site=None,comparison="WB02A.3@4")
    if k in PAIRED_SITES:
        word,raw=PAIRED_SITES[k]
        require("尺寸俱"+raw+"者" in it["quote"] and
                it["subject"] in ("俱"+word,"尺寸俱"+word),("尺寸两候错接",k))
        b.update(subject="尺寸俱"+word,guard=["and","寸"+word,"尺"+word],quantifier="unspecified",
                 basis="《伤寒例》明言尺寸俱见，须同诊两处均有原候。发病日为另项预期，不将预期改作已见日数。")
        b["bind"].update(scope="episode",pulse_sites=[["寸",word],["尺",word]],pulse_label=word,same_observation=True)
    if k in SINGLE_FLOAT:
        require("脈浮" in loc["text"],k)
        b["bind"].update(pulse_label="脉浮",same_observation=True)
    if k.startswith("SH01.18@") and k in EXAM_PARTS:
        require("脈浮而數" in loc["text"] and it["conditions"][0]=="浮数",k)
        b.update(guard=["and","浮","数",*it["conditions"][1:]],
            basis="辨脉法‘若脈浮而數’依明文合取，仍另取按之不芤。合名读法留在判据对照。")
    if k in ("SH01.19@2","SH01.19@3"):
        require("脈大而浮數" in loc["text"],k)
        b.update(guard=["and","浮数"],basis="大脉另有浮数，保留兼称。将浮数拆为两项须另采分解关系。")
        b["bind"].update(pulse_label="浮数",alternative_guard=["and","浮","数"])
    if k in EXAM_PARTS:b["bind"].update(pulse_components=list(EXAM_PARTS[k]),same_observation=True)
    if k=="SH01.15@1":
        b["bind"].update(pulse_components=["浮","紧"],subject_component="浮")
        b["basis"]="‘脈浮而緊者’取同一次的浮、紧两项，弦为本句所命之名，不反推其余条的脉名。"
    if k in LOCATED:
        site,parts=LOCATED[k]
        b["bind"].update(pulse_site=site,pulse_components=list(parts),same_observation=True)
    if k in NEGATIVE_FLOAT:
        b["bind"].update(excludes=["浮"],pulse_time="examined",same_observation=True)
    if k in ("JG10.10@1","LS47.31@17"):
        b["bind"].update(pulse_components=["浮","数" if k.startswith("JG") else "大"],same_observation=True)

def annotate(loc,it,b):
    k=it["id"]
    refine(loc,it,b)
    prefix=loc["key"]
    if prefix not in PULSE_KEYS and k not in SITES:return
    a=b["bind"]
    pos=int(k.split("@")[1])
    def set_guard(guard,basis):
        b.update(guard=guard,basis=basis)
    if k in SITES:
        site,words=SITES[k]
        other=["人迎较寸口四倍"] if k=="LS47.26@19" else []
        require(it["conditions"]==[*other,*words],k)
        a.update(pulse_site=site,pulse_components=[w[-1] for w in words],same_observation=True)
    elif prefix=="SH06A.43":
        previous=pos>1
        source=["浮数",*it["conditions"][1:]]
        if previous:require(it["conditions"][0]=="浮数",k)
        set_guard(["and",*source],"第49条先述浮数，再言若下之。后续支不预断复诊时脉仍浮数或已不浮数。")
        a.update(pulse_label="浮数",pulse_time="before_purgation" if previous else "examined",
                 persistence=None,comparison_flat=["脉浮","数",*source[1:]])
    elif prefix=="SH06A.44" and pos!=4:
        source=["浮紧",*it["conditions"][1:]]
        set_guard(["and",*source],"第50条保留浮紧原称。假令尺中迟是同诊另给的位置读数，寸关之释另验。")
        a.update(pulse_label="浮紧",pulse_site=None,chi_site="尺中" if pos>=2 else None,
                 comparison_flat=["脉浮","紧",*source[1:]])
    elif prefix=="SH06A.45":
        a.update(pulse_label="脉浮",pulse_site=None,excludes=[],comparison_flat=["脉浮"])
        if k in PERMIT:a["modal_readings"]=["explicit_permission","general_indication"]
    elif prefix=="SH06A.46":
        require("脈浮而數" in loc["text"],k)
        set_guard(["and","浮","数"],"第52条原有而字，成注分释浮与数。只限同次、同部、同取法，并保留合名试验。")
        a.update(pulse_components=["浮","数"],same_observation=True,comparison_flat=["脉浮","数"])
        if k in PERMIT:a["modal_readings"]=["explicit_permission","general_indication"]
    elif prefix=="SH08B.16":
        if pos<=2:
            set_guard(["and","浮","紧"],"第201条先说浮而紧。随后的发作有时仍是这支所述潮热的限定。")
            a.update(pulse_components=["浮","紧"],same_observation=True)
            if pos==2:a.update(event="潮热",periodic=True)
        else:
            set_guard(["and","浮",["not","紧"]],"第201条据成注和《医宗金鉴》本处对举排紧。数、细等未给，另试只排复合。")
            a.update(pulse_components=["浮"],excludes=["紧"],contrast="component",other="not_compound")
    elif k=="SH06A.21@3":
        set_guard(["and","十日已去","浮",["not","细"]],"第37条成注排除细。玉函无但字，另存不排细的异读。")
        a.update(pulse_components=["浮"],excludes=["细"],contrast="component",other="unqualified")
    elif k=="SH08D.15@1":
        a.update(pulse_components=["浮"],excludes=None,requires_other_signs_absent=True,
                 alternatives_in_commentary=[["not",["and","弦","大"]],["and",["not","弦"],["not","大"]]])
    elif prefix=="SH01.28" and pos in (6,7):
        a.update(pulse_site="趺阳",change=["数先微","反但浮"],exclude_candidate="数",
                 negates_tight=None,negates_fine=None)
    elif prefix=="SH20.13" and 5<=pos<=11:
        b.update(subject="本条病者")
        set_guard(["and","上浮","下数"],"本段明言浮反在上、数反在下。两处并见不构成同位浮数。")
        a.update(pulse_sites=[["上","浮"],["下","数"]],same_observation=False)
    elif prefix in ("SH07A.3","SH07A.4") and pos==2:
        a.update(pulse_sites=[["寸","浮"],["关","沉" if prefix=="SH07A.3" else "小细沉紧"]])
    elif prefix=="SH08D.1":
        signs=["浮","紧","咽燥","口苦","腹满","喘","发热","汗出","不恶寒","反恶热","身重"]
        a.update(pulse_components=["浮","紧"],same_observation=True)
        if pos<=9:
            # 症候属于本例。其他阳明病例不能只凭病名获得这一串判断。
            b.update(quantifier="instance",role="observation",joint=[prefix+"@"+str(i) for i in range(1,10)],
                     basis="第221条列本例观察，若发汗、若加温针、若下之三路均承接本例。")
            a.update(observations=signs)
        else:
            other={"浮紧","脉浮紧","恶热"}|set(signs)
            rest=[s for s in it["conditions"] if s not in other]
            set_guard(["and",*signs,*rest],"第221条三路承同例全部脉证，三项假定处置互不替代。")
    elif k=="SH08E.31@1":
        require("雖脈浮數者" in loc["text"],k)
        a.update(concession="浮数",antecedent_also_with=["浮数"])
        b["basis"]="第257条虽字保留浮数也可援用的情形，另有无表里证和发热七八日。"

def pulse_atom(k,word):
    """只在已经由部位、角色或原句核过的地方返回同一脉候原子。"""
    if word in lsnj_condition_scope.PULSE.get(k,{}):return lsnj_condition_scope.PULSE[k][word]
    if k in PAIRED_SITES:
        label=PAIRED_SITES[k][0]
        if word in ("寸"+label,"尺"+label):
            if label in ("沉细","微缓"):return ("pulse_pattern",word[0],label)
            return ("pulse_feature",word[0],"long" if label=="长" else FEATURES[label])
    if k in SITES:
        site,words=SITES[k]
        if word in words:return ("pulse_feature",site,FEATURES[word[-1]])
    if k in SINGLE_FLOAT and word=="浮":return A
    if k in EXAM_PARTS and len(word)==1 and word in EXAM_PARTS[k]:return FEATURE(word)
    if k in LOCATED and len(word)==1 and word in LOCATED[k][1]:
        return "pulse_feature",LOCATED[k][0],FEATURES[word]
    if k=="JG10.10@1" and word in ("脉浮","数"):return F if word=="脉浮" else N
    if k=="LS47.31@17" and word in ("脉浮","大"):return F if word=="脉浮" else FEATURE("大")
    if k=="WB02B.24@1" and word=="脉数":return N
    if k.startswith("SH08D.24@") and word=="迟":return "observed","脉迟"
    if k.startswith("SH12B.29@") and word=="数":return "observed","脉数"
    if k.startswith("SH06A.43@") and word=="浮数":
        return B if k=="SH06A.43@1" else PAST
    if k.startswith("SH06A.44@") and word=="尺中迟":return CHI
    if k.startswith(("SH06A.46@","SH08B.16@","SH08D.1@")) or k=="SH06A.21@3":
        if word in ("浮","数","紧","细"):return FEATURE(word)
    if k.startswith("SH20.13@") and word in ("上浮","下数"):
        return ("pulse_feature",word[0],FEATURES[word[1]])
    if k in ("SH07A.3@2","SH07A.4@2") and word in ("寸浮","关沉"):
        return ("pulse_feature",word[0],FEATURES[word[1]])
    if word in ("脉浮紧","脉浮数") and k[:2] in ("JG","SH"):
        return C if word=="脉浮紧" else B
    return None
