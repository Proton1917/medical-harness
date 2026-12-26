"""下后无汗而脉浮的同一诊次。分开检验第51条发汗许可、麻黄汤建议、银翘汤建议。"""
from itertools import product
from pathlib import Path

from global_ledger import require
from global_books.wb_limits import _case_valid,_refuted

BAN="WB01A.20@1"
SILVER="WB02B.19@1"
RETURN="WB02B.20@4"
PERMIT="SH06A.45@2"
MA="SH06A.45@3"
SOURCES="""
WB01A.17@2 WB01A.20@1 WB01A.20@4 WB01A.20@5 WB01A.20@13 WB01A.20@14
WB01D.17@7 WB01D.17@8 WB01D.17@9 WB01D.17@10 WB01D.17@11 WB01D.17@12
WB01D.54@9 WB01D.54@10 WB04A.3@12 WB04A.3@16 WB04A.3@17 WB04A.3@23 WB06C.6@2
WB02B.19@1 WB02B.19@2 WB02B.19@3 WB02B.20@1 WB02B.20@4 WB02B.20@5
WB02B.20@6 WB02B.20@7 WB02B.20@8 WB02B.20@10 WB02B.21@2
SH06A.16@1 SH06A.19@10 SH06A.43@2 SH06A.43@3 SH06A.43@4 SH06A.43@5
SH06A.44@2 SH06A.44@3 SH06A.45@1 SH06A.45@2 SH06A.45@3
""".split()
RECIPES={"银翘散":("WB01A.18",9),"银翘汤":("WB02B.22",6)}
SOURCES.extend(f"{line}@{2*n+1}" for line,count in RECIPES.values() for n in range(count))
# 以书内用词对应具体方法。各注家所增条件保持并列，不叠成一条原文。
_ARCHIVES={
    "温病条辨（CM069）":("library","溫病條辨_1"),
    "注解伤寒论":("library","註解傷寒論"),
    "伤寒论条辨":("SH","傷寒論條辨"),
    "医宗金鉴·订正仲景全书伤寒论注":("library","醫宗金鑑·訂正仲景全書傷寒論註"),
    "伤寒来苏集":("resumeWBB","傷寒來蘇集"),
    "曹氏伤寒金匮发微合刊":("mainResume","曹氏傷寒金匱發微合刊"),
    "温热论":("library","溫熱論"),
    "温热经纬":("library","溫熱經緯"),
}
_QUOTES=[
    ("温病条辨（CM069）",445,"中焦篇第十三条","下後無汗脈浮者，銀翹湯主之。","向下另有浮洪与洪而芤。不能删去下后与无汗。"),
    ("温病条辨（CM069）",446,"中焦篇第十三条注","下後裏氣得通，欲作汗而未能，以脈浮驗之，知不在裏而在表，","里气得通、欲汗未能与浮脉同诊；里通与里气不虚不是同一判断。"),
    ("温病条辨（CM069）",446,"中焦篇第十三条注","增液為作汗之具，仍以銀花連翹解毒，而輕宣表氣，蓋亦辛涼合甘寒輕劑法也。","与底本同言作汗之具。药法以增液与轻宣并用，句中没有已汗之断。"),
    ("注解伤寒论",611,"辨太阳病脉证并治中，第51条注","浮為輕手得之，以候皮膚之氣。","以浮候皮肤之气，支持同次浮脉对读；未专举温病下后。"),
    ("伤寒论条辨",228,"脉浮者病在表条，方有执注","表。太陽也。傷寒脈本緊。不緊而浮。則邪見還表而欲散可知矣。","方氏也说还表，但明指太阳，以伤寒脉本紧为背景。不由还表二字直接认定两处病机相同。"),
    ("伤寒论条辨",228,"同条","發。拓而出之也。麻黃湯者。乘其欲散而拓出之之謂也。","麻黄汤助其外出，取向可比，治法同一仍待证。"),
    ("医宗金鉴·订正仲景全书伤寒论注",359,"第51、52条合注","然視其病皆傷寒無汗之表實，則不妨略脈而從證，亦可用麻黃湯汗之。","检验伤寒、无汗、表实均有据的限读。只言邪在表不能代替表实。"),
    ("医宗金鉴·订正仲景全书伤寒论注",359,"同条","觀其不曰以麻黃湯發之、主之，而皆曰可發汗，則有商量斟酌之意焉。","支持有指征仍需斟酌的试读；斟酌也可与明确许可并存，并未裁定可字没有许可义。"),
    ("伤寒来苏集",710,"麻黄汤证，脉浮者病在表条","言浮而不言遲弱者，是浮而有力也，然必審其熱在表，","另核脉有力和热在表。脉浮没有明说有力。"),
    ("曹氏伤寒金匮发微合刊",211,"脉浮者病在表条","此節為裏氣不虛者言之，故一見「無汗，身疼痛」之證，無論脈浮及脈浮數者，皆可用麻黃湯以發之。","另试里气不虚、无汗和身疼。身体重与身疼痛不径作一证。"),
    ("温热论",15,"卫气营血治法","在衛汗之可也，","温病文献也用汗之。邪还表是否即在卫、卫分初病是否包括下后，均非此句裁定。"),
    ("温热经纬",377,"叶氏外感温热篇，王士雄按语引华岫云","華岫云注此條云：辛涼開肺，便是汗劑。","可把辛凉开肺列入广义汗剂。尚须另认轻宣表气就是此种开肺，更须另认吴氏所禁包括此类。"),
]


def entries():
    out=[]
    for title,line,section,quote,why in _QUOTES:
        _,book=_ARCHIVES[title]
        out.append(dict(scope="温病下后无汗脉浮",archive=book,title=title,section=section,
                        line=line,quote=quote,reading=why,
                        url="https://jicheng.tw/tcm/book/"+book.replace("·","/")+"/index.html"))
    return out


def _evidence(research):
    by_id={x["id"]:(v,x) for v in research["locations"] if v["book"] in ("伤寒论","温病条辨")
           for x in v["items"]}
    src={}
    for k in SOURCES:
        v,x=by_id[k]
        require(v["text"][x["start"]:x["end"]]==x["quote"] and x["quote"],k)
        src[k]=dict(book=v["book"],chapter=v["chapter"],clause=v["clause"],line=v["line"],
            layer=x["layer"],speaker=x["speaker"],quote=x["quote"])
    case=next(c for c in research["readings"] if c["id"]=="WBA.97.b")
    modern=[s for s in case["sources"] if s["evidence"]=="摘要"]
    return dict(sources=src,commentary=entries(),modern=modern,
        modern_limit="项目校读 WBA.97.b 保存的两篇摘要分别说温病初起恶寒的桂枝汤解肌及医案所见银翘散加减。这里只能支持区分条文与实际医案。摘要并未核定中焦第十三条的银翘汤属于哪类汗法。")


def _formulae(read):
    rows={}
    for name,(line,count) in RECIPES.items():
        drugs=[]
        for j in range(1,2*count,2):
            f=read(f"{line}@{j}")
            require(f["predicate"]=="ingredient" and f["args"]["prescription"]==name,line)
            drugs.append(f["args"]["material"])
        rows[name]=drugs
    common=set(rows["银翘汤"])&set(rows["银翘散"])
    return dict(drugs=rows,common=sorted(common),decoction_only=sorted(set(rows["银翘汤"])-common),
                limit="分别核卷一辛凉平剂银翘散及卷二辛凉合甘寒银翘汤。散方下方论首言温病忌汗，适用范围须独立解释，不能用两方名的相似来决定。")


BASE=("温病","下后","无汗","脉浮")
# 各列是另加的正面证据。注家释义与正文直读先分开，补足一列不等于补足另一列。
SCOPES={
    "正文":[],
    "方有执":["伤寒论伤寒","太阳表证","不紧"],
    "医宗金鉴":["伤寒论伤寒","无汗","表实"],
    "伤寒来苏集":["脉有力","热在表"],
    "曹氏":["里气不虚","无汗","身疼痛"],
}
METHODS=("同一发汗","另法可汗","仅作指征")


def _fires(read,facts,scope,patient=True,same_exam=True,timed=True,hand_only=False):
    def yes(key):
        f=read(key)
        return _case_valid(f["when"],facts,set()) and _refuted(f["unless"],facts,set())
    warm="温病" in facts
    shared=patient and same_exam
    transfer=shared and yes(PERMIT) and set(SCOPES[scope])<=facts
    return dict(warm_ban=warm and yes(BAN) and (not hand_only or "病在手经" in facts),
                prescription=warm and timed and yes(SILVER),
                wu_return=timed and "脉浮" in facts and yes(RETURN),
                sh_exterior=shared and yes("SH06A.45@1"),
                sh_can=transfer,ma_advice=transfer and yes(MA))


def _models(fired,reading,ma_link=False,silver_link=False):
    # 决策赋值的四项分别是吴氏所禁发汗法可取、另一汗法可取、麻黄汤可取、银翘汤可取。
    # 只把宜用方理解为该方可取。没有“选一方即排斥另一方”或“已服、已得汗”约束。
    models=[]
    for ban_target,other,ma,silver in product((False,True),repeat=4):
        if fired["warm_ban"] and ban_target:continue
        if fired["sh_can"] and reading=="同一发汗" and not ban_target:continue
        if fired["sh_can"] and reading=="另法可汗" and not other:continue
        if fired["ma_advice"] and not ma or fired["prescription"] and not silver:continue
        if not ban_target and (ma_link and ma or silver_link and silver):continue
        models.append([ban_target,other,ma,silver])
    return models


def _trial(fired,reading,ma_link,silver_link):
    models=_models(fired,reading,ma_link,silver_link)
    conflicts=[]
    if fired["warm_ban"]:
        if fired["sh_can"] and reading=="同一发汗":conflicts.append([BAN,PERMIT])
        if fired["ma_advice"] and ma_link:conflicts.append([BAN,MA])
        if fired["prescription"] and silver_link:conflicts.append([BAN,SILVER])
    return dict(reading=reading,ma_link=ma_link,silver_link=silver_link,
                indicative=fired["sh_can"] and reading=="仅作指征",conflicts=conflicts,
                count=len(models),witness=models[0] if models else None)


def _profiles(read):
    # 直接按温病、下后、无汗、复诊脉浮取证。注文多给的诊断依据另列，非该方触发的必要输入。
    index=set(BASE)
    profiles={}
    for scope,needs in SCOPES.items():
        cases=[]
        for name,extra in (("本文四项",[]),("另给注中里通",["里通欲汗未能"]),("另给本读条件",needs)):
            facts=index|set(extra)
            f=_fires(read,facts,scope)
            cases.append(dict(name=name,present=sorted(facts),fired=f,
                tests=[_trial(f,m,a,b) for m,a,b in product(METHODS,(False,True),(False,True))]))
        missing={t:_fires(read,(index|set(needs))-{t},scope) for t in needs}
        profiles[scope]=dict(requires=needs,cases=cases,withheld=missing)
    return profiles


def _controls(read):
    index=set(BASE)
    rows=[]
    for name,facts,kwargs in [
        ("同人同次",index,{}),("只分开两次诊脉",index,dict(same_exam=False)),
        ("未接一般病者",index,dict(patient=False)),("无下后时序证据",index,dict(timed=False)),
        ("上焦注限手经",index,dict(hand_only=True)),
        ("另证手经",index|{"病在手经"},dict(hand_only=True)),
        *((f"撤去{term}",index-{term},{}) for term in BASE),
    ]:
        fired=_fires(read,facts,"正文",**kwargs)
        rows.append(dict(name=name,facts=sorted(facts),changes=kwargs,fired=fired,
                         direct=_trial(fired,"同一发汗",False,False),
                         linked=_trial(fired,"仅作指征",False,True)))
    return rows


def _nearby(read):
    # 同为下后，不把先前浮数脉移作此次脉浮。第49、50条保留各自禁令。
    form=read("SH06A.43@2")
    chi=read("SH06A.44@3")
    optional=read("WB01D.17@8")
    examples=[]
    for plus,minus in (([],[]),(["浮数","身重","心悸"],[]),(["浮紧","尺中迟"],[]),
                       ([],["暑温","湿温"]),(["湿温"],["暑温"])):
        facts=set(BASE)|set(plus)
        examples.append(dict(given=plus,excluded=minus,
            after_49=_case_valid(form["when"],facts,set()),
            chi_50=_case_valid(chi["when"],facts,set()),
            usual_warm_ban=_refuted(optional["unless"],facts,set(minus))))
    return dict(tests=examples,context="浮数限下前脉，浮紧与尺中迟另给同次材料。卷一第二十五条的暑温、湿温例外不能移植到银翘散方论；仅试另排两例时本条又有禁汗依据。")


def generate(research,read,overrides):
    return dict(evidence=_evidence(research),formulae=_formulae(read),profiles=_profiles(read),
        controls=_controls(read),nearby=_nearby(read),
        interpretation=dict(
          inputs="温病归类、已经行下、下后诊时无汗与脉浮同给，另记诊次确在下后。用同一病者作第51条的一般病者，未另判太阳病、伤寒或表实。只比较本次同一处置。",
          scope="正文支以第51条明说脉浮为准。各注家条件分别附到许可与麻黄汤建议，保留病在表之断，以检验即便同认在表时，处置能否转用。温病和伤寒两种归类可另给同人，不预设互斥。手经限读只改变卷一银翘散方论的禁令范围。",
          readings="同一发汗把可字读成本次对同一发汗法的许可。另法可汗只许可另一种未落入吴氏禁令的汗法，另有其法是附加假设。仅作指征只取得考虑发汗的理由。三读都保留同条宜麻黄汤。",
          links="麻黄汤或银翘汤列为所禁发汗法，各自独立试设。前者有同条并举及方后覆取微似汗为据；后者须把增液轻宣、促成作汗解释为禁令所及。没有接合只表示尚未施加这一蕴含。",
          methods="若把第51条限为许可麻黄汤之汗法，又把温病所禁限为辛温发汗，并认定麻黄汤正属此法，两处仍然相冲。只把银翘汤排出禁令不能解决这个问题。反过来，若只认第51条有一种宣表法可考虑，则须说明宜麻黄汤的独立意见如何处置。麻黄汤方后也取微似汗，不能凭汗量小就断为另一种方法。",
          witness_order=["吴氏所禁发汗法可取","另一种汗法可取","麻黄汤可取","银翘汤可取"],
          witness_limit="赋值只证明此处列明的局部判断可同时满足。一个假值并非原书明禁。冲突对列出给定前件及方法解释下不能同取的两条意见，不是全工程的极小反证证书。",
          finding="若按一般病者同次使用第51条的明确许可，又令两处发汗同指，与卷一方论的禁令便相冲。银翘汤并非这一反证所需。即把可读成指征，另将宜麻黄汤解释为同一被禁汗法的最终建议，仍会另起冲突。",
          reading_basis="吴氏称增液为作汗之具、轻宣表气，与其辛凉解肌、自然得汗及反对徒发表互证。可说有意助汗，未能仅凭作汗二字断为所禁之法。若另将一切助汗都纳入禁令，则不借仲景许可，温病两条已会相冲。"))


def verify(research,read,overrides,data):
    require(generate(research,read,overrides)==data,"下后脉浮同一患者分支读回")
    root=Path(__file__).resolve().parents[2]/".lake"/"tmp"
    for row in data["evidence"]["commentary"]:
        folder,book=_ARCHIVES[row["title"]]
        index=(root/folder/"sources.tsv").read_text(encoding="utf-8")
        text=(root/folder/(book+".txt")).read_text(encoding="utf-8")
        require(row["url"] in index and row["quote"] in text.splitlines()[row["line"]-1],book)
    modern=data["evidence"]["modern"]
    require({m["url"].split("/")[-1] for m in modern}=={"W822362037","W832776684"},"初起医案研究摘要")
    for m in modern:
        work=m["url"].split("/")[-1]
        require(m["quote"] in (root/"resumeWBA"/(work+".txt")).read_text(encoding="utf-8"),work)
    require([len(data["formulae"]["drugs"][name]) for name in RECIPES]==[9,6] and
            set(data["formulae"]["decoction_only"])=={"麦冬","细生地"},"散方与汤方分列")
    for k,t in [(BAN,"溫病忌汗"),("WB01A.20@5","徒發其表亦無益"),(SILVER,"下後無汗脈浮者"),
                (RETURN,"欲作汗而未能"),("WB02B.20@6","增液為作汗之具"),
                ("WB02B.20@8","辛涼合甘寒輕劑法"),("WB01D.17@11","自然得汗"),
                ("SH06A.19@10","微似汗"),(PERMIT,"可發汗"),(MA,"宜麻黃湯")]:
        require(t in data["evidence"]["sources"][k]["quote"],k)
    for k,s,o,m in ((BAN,"温病","发汗","禁"),(SILVER,"温病","银翘汤","宜"),
                    (PERMIT,"$patient","发汗","可"),(MA,"$patient","麻黄汤","宜")):
        f=read(k)
        require([f["subject"][1],f["object"][1],f["mode"]]==[s,o,m] and f["unless"]==["or"],k)
    require(read(SILVER)["when"]==["and","下后","无汗","脉浮"] and
            read(SILVER)["time"]==read(RETURN)["time"]==dict(op="after",event="下",scope="course")
            and read(RETURN)["when"]==["and","里通欲汗未能"],"下后复诊与诊断要求")
    require(read(PERMIT)["when"]==read(MA)["when"]==["and","脉浮"] and read(BAN)["when"]==["and"],"同诊许可")
    for scope,profile in data["profiles"].items():
        for i,case in enumerate(profile["cases"]):
            eligible=i==2 or scope=="正文"
            f=case["fired"]
            require(f["warm_ban"] and f["prescription"] and f["sh_exterior"] and f["wu_return"]==(i==1)
                    and f["ma_advice"]==f["sh_can"]==eligible,scope)
            require(len(case["tests"])==12,scope)
            for test in case["tests"]:
                a,b=test["ma_link"],test["silver_link"]
                reading=test["reading"]
                # 禁令排除第一种动作，银翘汤仍须可取。独立按其余三者的自由取值计数。
                clash=b or (eligible and (a or reading=="同一发汗"))
                count=0 if clash else (1 if eligible or a else 2)*(1 if eligible and reading=="另法可汗" else 2)
                require(test["count"]==count and bool(test["conflicts"])==clash and
                        (test["witness"] is None)==clash,scope)
                if not clash:
                    target,other,ma,silver=test["witness"]
                    require(not target and silver and (not eligible or ma) and
                            not (ma and a) and (not eligible or reading!="另法可汗" or other),scope)
        require(all(not f["sh_can"] and not f["ma_advice"] for f in profile["withheld"].values()),scope)
    controls=data["controls"]
    require([bool(t["direct"]["conflicts"]) for t in controls]==
            [True,False,False,True,False,True,False,True,True,False],"局部反证逐项撤去")
    require([bool(t["linked"]["conflicts"]) for t in controls]==
            [True,True,True,False,False,True,False,False,False,False],"另设银翘汤即所禁法")
    require([[t["after_49"],t["chi_50"],t["usual_warm_ban"]] for t in data["nearby"]["tests"]]==[
        [False,False,False],[True,False,False],[False,True,False],[False,False,True],[False,False,False]],
        "下前浮数、尺中迟、暑湿例外各需明证")
