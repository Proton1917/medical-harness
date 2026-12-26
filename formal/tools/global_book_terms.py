"""本草、温病的条内主体、药量与条件。先取原表的结构，再按校读分项收窄作用域。"""
from collections import defaultdict
import re
from global_ledger import require
from global_books import wb, sh

MATERIA = {
    "主治":"indication", "功效":"effect", "味":"flavour", "性":"nature", "毒性":"toxicity",
    "部位或所取物":"part_of", "附载对象":"associated_material", "状态限定":"material_state",
    "产地与环境":"habitat", "原称":"primary_name", "别名":"alias", "制法与用法":"preparation",
    "所列药类":"select_class", "配伍角色":"role_in_formula", "使用":"pairing_use",
    "病候":"listed_example", "条件":"condition", "性状及其他":"appearance",
    "合称":"collective_name", "功用对读":"effect_comparison", "取材":"derived_from",
    "存在适宜的制法":"suitable_method", "所断预后":"prognosis", "停止条件":"stop_condition",
    "目录所属":"catalogue_member", "条号":"ordinal", "目录附名":"catalogue_name",
}
DIMENSION = {"钱":"mass","分":"mass","两":"mass","斤":"mass","铢":"mass","升":"capacity",
             "合":"capacity","杯":"capacity","匙":"capacity","茶匙":"capacity",
             "酒杯":"capacity","烧酒杯":"capacity","枚":"count","对":"count","片":"count",
             "条":"count","枝":"count","粒":"count","个":"count","茎":"count","丸":"count"}
UNIT = str.maketrans("錢兩對個條莖燒","钱两对个条茎烧")
PAIRED = ("WB01F.8@3","WB06A.11@4")
METHODS = {
    "入方":"member","组成":"member","丸衣":"coating","减味":"removed",
    "炮制":"preparation","制法":"preparation","用量":"quantity","剂量":"quantity",
}

def drug_claims(book, rows):
    """回指 BCCore 的基药、附药和部位。目录同名与真实同物分开。"""
    extra = {}
    for row in book:
        n = row["number"]
        loc = rows[row["line"] + 1]
        start = 0
        for part in [row["main"],*row["others"],*row["unassigned"]]:
            for old in part["claims"]:
                end = start + len(old["source"])
                require(loc["text"][start:end] == old["source"], loc["key"])
                for item in loc["items"]:
                    if item["start"] >= end or item["end"] <= start:
                        continue
                    ident, subj, rel, obj = (item[k] for k in ("id","subject","relation","object"))
                    args = dict(material=row["display"], grade=1 + (n>120) + (n>240),
                                bearer=subj, scope={"主药":"main","部位或所取物":"part",
                                "条内未细分归属":"unresolved"}.get(part["scope"],"associated"))
                    if "的" in subj and subj.startswith(row["display"]+"的"):
                        args.update(scope="part",part=subj[len(row["display"])+1:])
                    if subj == row["display"] and rel not in ("产地与环境","原称"):
                        args["scope"]="main"
                    if subj.endswith("条来源"):
                        args["scope"]="source_unspecified"
                    if rel=="功效":
                        action = old.get("display_action")
                        if action and obj.startswith(action) and len(obj)>len(action):
                            args.update(action=action,target=obj[len(action):])
                        else:
                            args.update(state=obj)
                    if rel=="主治":
                        args["indication"] = obj
                    if rel=="毒性":
                        args.update(positive=item["mode"]=="陈述",degree={"有大毒":"high","有小毒":"slight"}.get(obj))
                    if rel in ("部位或所取物","附载对象","状态限定"):
                        args.update(parent=row["display"],dependent=obj)
                    if rel in ("原称","别名"):
                        args.update(name=obj)
                    if rel=="产地与环境":
                        args.update(habitat=obj)
                    if ident in ("BC201.30@8","BC201.30@9"):
                        args.update(choice="BC.215.word1",roles=(["indication","effect","effect"] if
                            ident.endswith("@8") else ["indication","indication","effect"]),
                            target="血" if ident.endswith("@8") else "寒气", action="下")
                    if ident=="BC111.10@44":
                        args.update(choice="BC.115.site1",subjects=["诸鸡","鸡白蠹"],habitat="平泽")
                    entry = dict(predicate=MATERIA.get(rel,"material_attribute"),bind=args)
                    if ident in extra and entry != extra[ident]:
                        require(loc["readings"] or item["note"], ident)
                    extra[ident] = entry
                start = end
        require(start==len(loc["text"]),loc["key"])
    require(len(extra)==5290, "本草主药、附药及所取物")
    return extra


def preface(loc,item):
    r, v, s = (item[k] for k in ("relation","object","subject"))
    binding = {"predicate": MATERIA.get(r,"material_attribute")}
    args = {}
    if item["layer"]=="目录":
        args.update(entry=s, list_value=v)
        if r=="条号": args["ordinal"]=int(v)
    if s in ("上药","中药","下药"):
        args.update(grade={"上药":1,"中药":2,"下药":3}[s])
    if s=="中药" and r=="所含类别":
        binding.update(quantifier="exists",predicate="toxicity")
        args.update(positive=v=="有毒者")
    if s=="上药" and r=="毒性":
        binding.update(quantifier="forall")
    if s=="下药" and r=="毒性":
        binding.update(quantifier="count",predicate="majority")
        args.update(domain_size=125,comparison="gt",numerator=1,denominator=2,
                    target="toxicity",threshold=63)
    if s=="下药" and r=="服法": binding.update(quantifier="forall",predicate="administration")
    if r in ("种数","合计","君数","臣数","佐数","使数","佐使合计数"):
        number = sh.number(v.rstrip("种情"))
        if number is not None:
            args["cardinality"]=number
            binding.update(quantifier="count",predicate="cardinality")
        if s.startswith("合和第"):
            group=[x["id"] for x in loc["items"] if x["subject"]==s]
            args.update(roles=list(r.replace("合计","").removesuffix("数")),recipe=s)
            binding.update(joint=group,role="count")
    if r in ("所列药类","取用","使用"):
        args.update(selection=v)
    if r in ("存在适宜的制法","可兼宜多法") or s=="部分药物":
        binding.update(quantifier="exists")
        if r=="可兼宜多法":args.update(minimum=2)
    if s=="原文病者" and v=="必活":
        binding.update(strength="necessary")
        args.update(result="活",same_patient=True)
    if s=="序录所述程序":
        args.update(stop_on="病去",factor={"倍之":2,"十之":10}.get(v))
        if v=="十之":args["reference_choices"]=["initial","previous"]
    if s=="序录服药":
        if v.startswith("先"):
            a,b = v[1:].split("后")
            binding["time"]=dict(op="before",first=a,second=b,scope="episode")
        if v=="空腹":binding.update(guard=["or","病在四肢","病在血脉"],basis="序录原文并列四肢、血脉")
    if r=="病候":args["exhaustive"]=False
    if args:binding["bind"]=args
    return binding


def preparation(p):
    return {"op":"sum","terms":[dict(dimension=DIMENSION[a["unit"].translate(UNIT)],
             unit=a["unit"].translate(UNIT),numerator=a["numerator"],denominator=a["denominator"])
             for a in p["parts"]]} if p["parts"] else None


def ingredients(forms, rows):
    """以原列药位置和原字串对表，保留未定量、减味和丸衣。"""
    result, seen = {}, set()
    for form in forms:
        for pos,p in enumerate(form["entries"],1):
            loc=rows[p["line"]]
            members=[i for i in loc["items"] if i["relation"] in ("组成","入方","减味","丸衣")
                     and (i["quote"] in p["wording"] or p["wording"] in i["quote"])]
            if len(members)>1:
                members=[i for i in members if i["object"]==p["display"]]
            require(len(members)==1,(loc["key"],p["display"]))
            m=members[0]
            require(m["id"] not in seen, m["id"])
            seen.add(m["id"])
            # 多味共引“各若干”时，引文的起止位置相同，必须再按分项的受量主体绑定。
            distributed=sum(x["relation"] in ("组成","入方","减味","丸衣") and
                (x["start"],x["end"])==(m["start"],m["end"]) for x in loc["items"])>1
            aligned = [i for i in loc["items"] if i["relation"] in METHODS and
                (i==m or (m["start"]<=i["start"] and i["end"]<=m["end"] and
                 i["relation"] not in ("入方","组成","减味","丸衣") and
                 (not distributed or i["subject"]==m["subject"]+"中"+m["object"])))]
            if distributed:
                require(any(i["relation"]=="用量" for i in aligned),("分味用量",m["id"]))
            if not aligned:
                raise ValueError(m["id"])
            recipe=m["subject"]
            args = dict(prescription=recipe,material=p["display"],position=pos,
                        quantity=preparation(p),role=METHODS[m["relation"]],
                        prepared=[i["object"] for i in aligned if METHODS[i["relation"]]=="preparation"])
            for i in aligned:
                require(i["id"] not in result, ("药位重复认领",i["id"]))
                result[i["id"]]=dict(predicate="ingredient", bind=args, joint=[a["id"] for a in aligned],
                                      role=METHODS[i["relation"]])
    require(len(seen)==1206,"温病方文药列回指")
    return result


def supplement(research):
    studies = {f["id"]:f["data"] for g in research["studies"] for f in g["findings"]}
    by_book = {code:{row["line"]:row for row in research["locations"] if row["batch"].startswith(code)}
               for code in ("WB","BC")}
    drugs=[r for name,group in studies.items() if name.startswith("BC") and name.endswith(".table") for r in group]
    recipes=[r for name,group in studies.items() if name.startswith("WB") and name.endswith(".recipes") for r in group]
    return {**drug_claims(drugs,by_book["BC"]),**ingredients(recipes,by_book["WB"])}

# 或字承接的省略成分只在核过的条件中补足，保留同一观察中的其它并需项。
ALTERNATIVES = {
    "七八日脉不躁或躁不散数":["七八日脉不躁","七八日脉躁不散数"],
    "汗不出或出不至足":["汗不出","汗出不至足"],
    "邪在卫或胸中或营或血":["邪在卫","邪在胸中","邪在营","邪在血"],
    "邪郁二三日或三五日":["邪郁二三日","邪郁三五日"],
    "目常开不闭或喜闭不开":["目常开不闭","目喜闭不开"],
    "脉弦甚或紧":["脉弦甚","脉紧"],
    "脉沉数有力或甚时反小而实":["脉沉数有力","甚时脉反小而实"],
    "热不退或退不尽":["热不退","热退不尽"],
    "舌苔干黑或金黄":["舌苔干黑","舌苔金黄"],
    "脉不甚沉或沉无力":["脉不甚沉","脉沉无力"],
    "白滑或灰滑或淡黄滑苔":["白滑苔","灰滑苔","淡黄滑苔"],
    "斑疹、温痘、温疮或温毒":["斑疹","温痘","温疮","温毒"],
    "舌白滑或甚灰":["舌白滑","舌甚灰"],
    "脉实大或小弱":["脉实大","脉小弱"],
    "一二行或有或无":["一二行","无"],
    "舌白滑或无苔":["舌白滑","舌无苔"],
    "风寒或风湿致痉":["风寒致痉","风湿致痉"],
    "风温或风热或风暑或燥火致痉":["风温致痉","风热致痉","风暑致痉","燥火致痉"],
    "止后数日或数月复发":["止后数日复发","止后数月复发"],
    "风寒或风温正盛":["风寒正盛","风温正盛"],
    "病在四肢或血脉":["病在四肢","病在血脉"],
}
CASE_VARS = ("此证","此方","本条","上证","此法","前方","前法","余药")
MEASURES = ("用量","剂量","每服","分服","煎液","煮取","用水","煎取","数量","丸重","服量","杯数")
WARM_NAMES = {
    "类目":"listed_subclass", "所用方":"prescribed", "所列方":"prescribed",
    "辨为":"assessment", "禁忌":"intervention", "忌":"avoidance", "必需":"necessity",
    "必用":"necessity", "需":"requires", "发汗条件":"necessary_condition",
    "病因":"cause", "所因":"cause","时序":"sequence","病机":"mechanism",
    "归属":"classification","归于":"classification","兼":"cooccurs",
    "临证":"clinical_example","方题":"prescription_heading","入方":"ingredient",
    "功效":"effect","主治":"indication","脉象":"pulse","所见":"observed_sign",
    "预后":"prognosis","预期":"expectation","用法":"administration",
    "治法":"treatment","治则":"principle","说明":"explanation","比拟":"analogy",
    "舌象":"tongue","病候":"disease_sign","复服":"repeat_dose","用药":"treatment",
    "药性":"nature","产地":"habitat","病位":"disease_site","制法":"preparation",
    "方文参见":"refers_to","药物":"material","兼证":"concurrent_sign",
    "作用":"function","性质":"property","功能":"function","目的":"purpose",
    "结果":"result","原因":"cause","临床":"clinical_example","处理":"intervention",
    "转归":"outcome","用量":"dose","方义":"rationale","自述味数":"ingredient_count",
    "组成数":"ingredient_count","主列药物项数":"ingredient_count",
    "脉位":"pulse_site","部位":"site","评价":"appraisal","位于":"located",
}


def time_term(t):
    if not t:
        return None
    if t=="目前":
        return dict(op="phase",phase="present",scope="episode")
    fixed = sh.temporal(t)
    if fixed:
        return fixed
    if m:=re.fullmatch("先(.+?)后(.+)",t):
        return dict(op="before",first=m[1],second=m[2],scope="episode")
    if m:=re.fullmatch("([初二三四五终])之气",t):
        return dict(op="period",index=1+"初二三四五终".index(m[1]),cycle=6,scope="year")
    if m:=re.fullmatch("([一二三四五六七八九十百]+)至([一二三四五六七八九十百]+)日",t):
        return dict(op="interval",unit="day",start=sh.number(m[1]),end=sh.number(m[2]))
    if m:=re.fullmatch("([一二三四五六七八九十百]+)岁",t):
        return dict(op="age",years=sh.number(m[1]))
    if t=="久服" or t=="久服之" or t=="久食":
        return dict(op="sustained",event=t[1],duration="long",scope="course")
    if t in ("初","初起","病初起","始发","病初"):
        return dict(op="phase",phase="onset",scope="episode")
    if t in ("先","后","继","再","后继","先行","起始","首次","次"):
        return dict(op="relative",position=t,scope="sequence")
    if t in ("次日","次日早","明日"):
        return dict(op="day_gap",days=1,part="morning" if t.endswith("早") else None,scope="course")
    if t.endswith("不已"):
        return dict(op="persists",event=t[:-2],scope="episode")
    if len(t)>1 and t[-1] in "前后":
        return dict(op="before" if t[-1]=="前" else "after",event=t[:-1],scope="course")
    if len(t)>1 and t[-1]=="时":
        return dict(op="at",event=t[:-1],scope="episode")
    if t in ("全程","始终"):
        return dict(op="throughout",scope="course")
    return dict(op="phase",phase=t,scope="course")


def warm(loc,it):
    n,s,r,v,t = (it[k] for k in ("id","subject","relation","object","time"))
    out, args = {}, {}
    if name:=WARM_NAMES.get(r, sh.FORM_OPS.get(r,sh.CLINICAL.get(r))):
        out["predicate"]=name
    if t:
        out["time"]=time_term(t)
    if s in CASE_VARS:
        args.update(reference_type=("prescription" if "方" in s else "context"),
                    anaphora=s, antecedent_required=True)
    if s.endswith("者") and len(s)>1:
        args["restricted_to"]=s[:-1]
    if r in MEASURES:
        text=v.removeprefix("每服").removeprefix("加至")
        if q:=sh.measure(text):
            args["quantity"]=q
        elif m:=re.fullmatch(r"([一二三四五六七八九十半]+)(杯|碗|匙|盏|丸|茶匙|粒)",text):
            a=sh.number(m[1])
            if a is not None or m[1]=="半":
                args["quantity"]=dict(dimension=DIMENSION.get(m[2],"vessel"),unit=m[2],
                                      numerator=a if a is not None else 1,
                                      denominator=2 if m[1]=="半" else 1)
            elif len(m[1])==2:
                args["choices"]=[sh.number(c) for c in m[1]]
                args["unit"]=m[2]
        if "中" in s and r=="用量":
            args["prescription"],args["material"]=s.rsplit("中",1)
        if v.startswith("每服"): args["per_dose"]=True
    if r in ("加味","加药","减味","去药","代用","代替","加减","重加"):
        args.update(prescription=s,operation=r)
        if m:=re.fullmatch(r"(.+?)(各?)([半一二三四五六七八九十百]+[钱两分合升枚片]半?)",v):
            args.update(material=m[1],distributive=bool(m[2]),quantity=sh.measure(m[3]))
        else:
            args["material"]=v
        aligned=[x for x in loc["items"] if (x["start"],x["end"])==(it["start"],it["end"])
                 and x["relation"] in ("加味","加药","减味","去药","制法","用量")]
        if len(aligned)>1 and it in aligned:
            out.update(joint=[x["id"] for x in aligned],role="modification")
    if r in ("主列药物项数","自述味数","组成数","成数","生数","数量","数","功效数"):
        count=sh.number(v.rstrip("味用条种"))
        if count is not None:
            out["quantifier"]="count"
            args["cardinality"]=count
    if r in ("治法","处置","用药","治则","用法","所用方"):
        args.update(patient_class=s)
        args["prescription" if r=="所用方" else "action"]=v
    if r=="所用方" and "或" in v:
        args.update(alternatives=v.split("或"),operation="one_of")
    if r=="药性" or r=="性味":
        args.update(material=s,quality=v)
    if r in ("病机","传变","病因","成因","病候","预后","诊断","表现"):
        args.update(theme=s)
        args[{"病因":"cause","成因":"cause","传变":"destination",
              "病候":"sign","预后":"outcome","诊断":"diagnosis","表现":"sign"}.get(r,"mechanism")]=v
    if r in ("必需","必用","需"):
        args.update(necessity=True)
    if r=="结果" and v.startswith("必"):
        out["strength"]="necessary"
    if n.startswith("WB00B.2@"):
        years=it["conditions"][0][:2]
        args.update(year_branches=list(years),
            adopted_years=[j for j in range(60) if "子丑寅卯辰巳午未申酉戌亥"[j%12] in years])
        if years=="巳亥":args.update(base_years=[35],choice="WBA.26.a")
    if n in ("WB00B.4@4","WB00B.7@2","WB00B.8@11","WB00B.8@12"):
        out.update(time=dict(op="next_season",start="冬",end="春",scope="course"),
                   basis="原病篇冬伤与藏精分支对应紧随其后的春季，转引与吴氏解释分列")
        args.update(from_season="冬",to_season="春",event="病温")
        if n!="WB00B.8@12":
            out.update(subject="人",conditions=["冬藏精" if n=="WB00B.7@2" else "冬伤于寒"],
                       predicate="seasonal_prediction")
    if loc["key"]=="WB01A.3":
        out.update(predicate="listed_subclass",quantifier="definition",role="member",
                   joint=[x["id"] for x in loc["items"]])
        args.update(parent=s,child=v,direction="member_to_collection",cardinality=9,
                    disjointness="unspecified")
    if n in ("WB01A.12@1","WB01A.12@2"):
        args.update(channel="太阴",classes=["风温","温热","温疫","冬温"],selection="any",
                    exceptions_each=True)
    if loc["key"]=="WB00B.21" and it["conditions"]:
        args["branch"]=next(j for j,end in enumerate([3,5,7,9,12,14,16,18,20],1)
                            if int(n.split("@")[1])<=end)
        if args["branch"]==5:args.update(choice="WBA.45.a")
    if n in PAIRED:
        args.update(attribution="吴瑭转述仲景",choice="WBBEnd.wetSweat")
        out.update(basis="同一禁发汗主张有两处吴氏转述，另查兼寒条及同次处置假设")
    if n=="WB06C.6@8":
        args.update(requires="兼寒",antecedent="湿门发汗条",direction="only_if")
        out.update(quantifier="exists")
    if n in ("WB02H.4@2","WB02H.4@3"):
        out.update(predicate="sinking",basis="同一注文的内陷肯否，现虚、本虚、药伤分开。")
        args.update(target="内陷",scope="episode")
    if n in ("WB01D.12@1","WB01D.12@2","WB01D.12@6"):
        args.update(property="忌辛温",class_scope="ordinary" if n.endswith("@1") else "specific")
    if n=="WB01A.16@2":
        out.update(guard=["and","不依法"],subject="桂枝汤",basis="承上条煎服法，原文有不然、病必不除")
        args.update(consequences=["失方义","生他变","病不除"],necessary=["病不除"])
    if n in ("WB01D.6@20","WB02F.3@34","WB02G.13@11"):
        args.update(embedded_strength="necessary")
    if n in ("WB03E.24@9","WB03E.24@24"):
        args.update(modal_object="necessity",prescription="十枣汤",action="峻攻")
    if args:out["bind"]=args
    return out

# 注文中“此证、此法”的指代，限本段及所承条文。前提仅作为该解释的对象限定。
REFERENTS = {
    "WB01D.6": ("太阳中暍", "WB01D.5","发热恶寒 身重疼痛 脉弦细芤迟 洒然毛耸"),
    "WB01D.32": ("手太阴暑温","WB01D.31","但咳无痰 声清高"),
    "WB01D.36": ("两太阴暑温","WB01D.35","咳且嗽 声重浊 痰多 不甚渴 渴不多饮"),
    "WB01D.47": ("手厥阴暑温","WB01D.46","身热不恶寒 清神不了了 时时谵语"),
    "WB01D.54": ("小儿暑温","WB01D.53","身热 卒然痉厥"),
    "WB01E.8": ("冬月所见证","WB01E.7","头痛 微恶寒 面赤 烦渴 舌白 脉濡而数"),
    "WB02A.4": ("舌苔边白但见中微黄即加大黄","WB02A.4",""),
    "WB02B.25": ("温病","WB02B.24","下后 无汗 脉不浮而数"),
    "WB02B.40": ("宣白承气汤法","WB02B.39","肺气不降 里证实"),
    "WB02C.36": ("阳明温病","WB02C.35",""),
    "WB02H.12": ("三香汤","WB02H.9",""),
    "WB02H.36": ("秽湿着里","WB02H.35","舌黄脘闷 气机不宣"),
    "WB03D.16": ("热病","WB03D.15","经水适至 十余日不解 脉左沉右长 神气忽乱"),
    "WB03G.13": ("久留浊湿","WB03G.12","下注肛门 气闭肛门坠痛"),
    "WB05B.2": ("芎归汤加人参泽兰童便","WB05B.2",""),
}

def resolve(loc,it,out):
    if it["subject"] not in CASE_VARS:
        return out
    k=loc["key"]
    if k in REFERENTS:
        subject,authority,scope=REFERENTS[k]
        out["subject"]=subject
        out["conditions"]=list(dict.fromkeys(it["conditions"]+scope.split()))
        out["basis"]=f"注文的指代按{authority}所述情形限定，不向同名病种全体推广"
        out["bind"].update(antecedent_required=False, referent=subject)
        if "patient_class" in out["bind"]:out["bind"]["patient_class"]=subject
    elif it["subject"]=="余药":
        out["bind"].update(prescription="化癥回生丹", complement_of=["参","桂","椒","姜","白芍","熟地","益母膏","鳖甲胶"])
    elif it["subject"]=="本条":
        out["bind"].update(discussion=loc["chapter"],clause=loc["clause"])
    return out
