"""有类型实参到同一份有向规则表。正负证据分开，约束由同一赋值解释。
规则号和原子号是本次导出的数组索引，跨导出使用算子与有类型的参数元组。
"""
from collections import defaultdict, Counter
from itertools import product
from global_math import (CONFIGS, MODAL, SENSES, ALIASES, NEGATIVE, PAIRED, normal_forms,
                         freeze, BOOKS, QUERY)
from global_choices import use, variants, ACTIVE, ORIGINAL
from global_ledger import require
from global_bridges import schema,treatment_links
from global_chains import connect
from global_pulse_terms import pulse_atom, A, F, NEGATIVE_FLOAT, PAIRED_SITES
import global_class_keys as classes
import global_observations
import global_windows
import global_people
import global_polarity
import global_senses
from global_shared import align_measurements
from global_books import bc_food

# 与判断类型同名的术语未必是同义。这里只将核过的有向对应送入闭包。
CROSS_BANS = frozenset(("SH06C.18@1","JG02A.7@1","SH06C.17@1","JG13.14@1",
                        "SH06C.19@1","JG16.5@1"))
CLASS_NAMES = frozenset("风温 温热 温疫 温毒 暑温 湿温 秋燥 冬温 温疟".split())
APPLIED = {"forbidden","advised","permitted"}
STOPS = {"JG17B.17@18":"桂枝汤","JG17A.60@11":"生姜半夏汤"}
ORIENTED = {"JG12B.73@1","JG12B.73@2","JG12B.73@3","JG17A.3@1","JG17A.3@2","JG17A.3@3"}
ORDER = {"本当先汗":("prescribed_first",True),"本当先下":("prescribed_first",False),
         "先汗":("performed_first",True),"反汗":("performed_first",True),
         "先下":("performed_first",False),"反下":("performed_first",False)}
TOPIC = ("scope","patient")
TRUTH = {True:1,False:-1}


def norm(x):
    return SENSES.get(x,x)


# 与既有整体观察同指的明确组合。没有收在这里的部位、程度、按法仍是分开的参数。
KNOWN_OBSERVATIONS={
    (("site",site),"痛"):site+"痛" for site in ("身","心下","腹","咽","头","耳")
}
KNOWN_OBSERVATIONS.update({
    (("site","腹"),"胀"):"腹胀", (("site","身"),"重"):"身重",
    (("site","心下"),"硬"):"心下硬", (("site","腹"),"满"):"腹满",
    (("intervention","本次处置"),"下"):"下之", (("pulse","本次所诊"),"躁"):"脉躁"
})


def observation_on(args,bearer,text,positive):
    """只有给定受事和明示的局部读法才归并肯否。未见一项不产生它的反面。"""
    neg=args.get("observation_negatives",{})
    pos=args.get("observation_features",{})
    require(text not in neg or text not in pos,("同一观察兼作正反",text))
    feature=neg.get(text,pos.get(text,text))
    scope=freeze(bearer)
    shared=KNOWN_OBSERVATIONS.get((scope,feature))
    atom=("observed",norm(shared)) if shared else ("observed_on",scope,norm(feature))
    return atom,positive!=(text in neg)


def sign(literal, value=True, subject=None):
    """明确否定才给反向原子。不同关系中的不利、不下不可全书互换。"""
    if literal=="不下" and subject!="十枣汤" or literal=="不利":
        return ("observed",literal),value
    if literal in NEGATIVE:
        return ("observed",norm(NEGATIVE[literal])),not value
    return ("observed",norm(ALIASES.get(literal,literal))),value


def phase(t):
    if t and t["op"]=="season":
        return ("season",tuple(t["allowed"])) if "allowed" in t else freeze(t)
    if t and t["op"]=="season_in":
        return ("season",tuple(t["seasons"]))
    return freeze(t)


def content(k,f):
    """结论的论元不含出处或读者给齐的前件。药用部位、方法、时间及动作限定保留。"""
    op,s,v,p,a,m=f["predicate"],f["subject"][1],f["object"][1],f["relation"],f["args"],f["mode"]
    t=phase(f["time"])
    typ=f["strength"]
    application=a.get("application",{})
    if a.get("class_key"):
        require(a["class_key"]==["class",k[:2],s] and a["current_observation"] is False,k)
        return (typ,op,p,freeze(a["class_key"]),a["class_topic"],norm(v),t)
    parts=a.get("components")
    if parts and isinstance(parts[0],dict) and "material" in parts[0] and op!="ingredient":
        # 条件加减与合用量属于一份判断。不能把合量分配给每味，也不据此推出单味适用。
        require(all(isinstance(x,dict) and x.get("material") and x.get("operation")
                    for x in parts),("合用成分缺药名或动作",k))
        if op=="prescribed":return (typ,"prescribe",norm(v),("components",freeze(parts)),t)
        return (typ,op,p,norm(s),f.get("recipe"),freeze(parts),t)
    if application.get("endorsed") is False and op=="called":
        return ("reported_label",application["speaker"],norm(s),norm(v))
    if k in classes.DIAGNOSIS and op=="diagnosis":
        require(v==classes.DIAGNOSIS[k],k)
        return ("class","NJ16",v)
    if a.get("forecast_strength")=="necessary":
        return ("forecast","necessary",p,norm(s),norm(v),t)
    if a.get("negated_modality")=="necessary":
        return ("necessity",p,norm(s),norm(v),t)
    if a.get("appraisal_target"):
        return (typ,p,norm(s),norm(v),("of",a["appraisal_target"]))
    if a.get("observation_window") and op=="observed_sign":
        return (typ,p,norm(s),norm(v),("window",a["observation_window"]))
    if a.get("outcome_after") and op=="outcome":
        return (typ,p,norm(s),norm(v),("after",norm(a["outcome_after"])))
    if a.get("lesion") and op=="assessment":
        return (typ,op,p,norm(s),norm(v),("focus",a["lesion"]))
    if typ in APPLIED:
        if food:=bc_food.food_target(k,f):
            return (typ,"食用限制",food,"食用",t)
        if a.get("repeat_target"):
            return (typ,a["repeat_target"],norm(a["prescription"]),a["dose_stage"])
        if k in STOPS:
            return (typ,"repeat",norm(s),"after_first" if a.get("prior_dose")==1 else "after_dose")
        if v=="服用" and f["subject"][0]=="prescription":
            return (typ,"administer",norm(s),f.get("recipe"))
        if a.get("retained"):
            return (typ,"retain",a["retained"],tuple(a["sites"]),a["duration_term"])
        if op=="prescribed" and (a.get("added") or a.get("removed")):
            return (typ,"prescribe",norm(v),("remove",tuple(sorted(a.get("removed",[])))),
                    ("add",tuple(sorted(a.get("added",[])))))
        if op=="prescribed":return (typ,"prescribe",norm(v))
        if k in CROSS_BANS or k in PAIRED or k=="JG02B.7@2" or (
                v=="发汗" and p in ("处置","禁忌","治法")):
            return (typ,"act","induced_sweating")
        if (s=="热病" and v=="刺") or (s=="病传" and v in ("针刺","刺")):
            return (typ,"act","needle")
        if s=="配合" and p=="使用":return (typ,"pair",v)
        if op=="formula_parity":return (typ,"parity",v)
        if p in ("处置","用药","所用方","治法","禁忌","用法"):
            return (typ,"act",norm(v))
        return (typ,p,norm(s),norm(v),t)
    if k in ("SH06C.17@2","JG13.14@2"):return ("necessary","bleeding_urine","after_induction")
    if k=="JG12B.73@3":
        return ("stated_prescription",norm(v))
    if k in ORIENTED:
        return ("expected" if v=="欲解" else "assessment",norm(v))
    if op=="listed_subclass":
        return ("class",k[:2],a["parent"])
    if op=="channel_amounts":
        return ("channel",a["context"],a["channel"],a.get("blood_high"),a.get("qi_high"))
    if op=="ingredient" and "material" in a and "position" in a:
        entry=("ingredient",a["prescription"],a["position"],a["material"],a.get("role","member"),
               freeze(a.get("quantity")),freeze(a.get("prepared")),a.get("preparation"),p,v,
               a.get("harvest"))
        return entry+(("components",freeze(parts)),) if parts else entry
    if "quantity" in a and a["quantity"]:
        bearer=tuple((name,freeze(a[name])) for name in ("prescription","material","part","liquid","component","version")
                     if a.get(name) is not None)
        return (typ,"measure",op,p,norm(s),bearer,freeze(a["quantity"]),t)
    if op=="toxicity" and "material" in a:
        return ("toxicity",a["material"],a["scope"],a["bearer"])
    if op=="effect" and "material" in a:
        kind="possible_effect" if typ=="possible" or a.get("ability") else "effect"
        return (kind,a["material"],a["scope"],a["bearer"],a.get("action"),
                a.get("target") or a.get("state") or v,t)
    if op=="sinking":return ("actual","transition","内陷")
    if op=="seasonal_prediction":
        return ("seasonal_prediction",a.get("event","温病"),"next_spring")
    if k=="SW03.22@2":return ("seasonal_prediction","病温","next_spring")
    if k in ("JG01A.2@2","NJ77.3@1"):
        return ("anticipated","liver","spleen")
    if op=="majority":
        return ("count_above",s,"toxic",a["domain_size"],a["threshold"]-1)
    if op=="cardinality" and "cardinality" in a:
        return ("count",s,p,a["cardinality"])
    if p in ("结果","转归","病候","表现","预后","反见","归属","转变","评价","忌"):
        return (typ,p,norm(s),norm(v),t)
    # 只有实际含义相关的参数进入关系。出处、顺序号、证明和显示文字都不生成谓词。
    return (typ,op,p,norm(s),norm(v),t)


def selector(k,f):
    """主体是有类型的适用条件。无固定病者名时绑定同一患者变量。"""
    s=f["subject"][1]
    if k in global_polarity.SUBJECTS:return global_polarity.subject(k)[0]
    if tag:=f["args"].get("class_key"):return tuple(tag)
    if f["args"].get("cited_diagnosis") or (f["predicate"]=="diagnosis" and s=="$patient"):
        return TOPIC
    if context:=f["args"].get("reported_context"):return ("scope",context)
    if context:=f["args"].get("context_subject"):return ("scope",context)
    if k in PAIRED_SITES:return TOPIC
    if k in global_senses.BIND and k!="SH06C.30@12":
        return global_senses.BIND[k]
    if k=="SH15.21@6":return A
    if f["args"].get("subject_domain")=="three_divisions":
        return ("division",f["args"]["division"])
    if f["args"].get("requires_current_illness"):
        return TOPIC
    if k in classes.DIAGNOSIS and f["predicate"]=="diagnosis":
        return classes.NJ_CONTEXT
    if k in classes.OBSERVED_SUBJECT:
        require(s==classes.OBSERVED_SUBJECT[k] and sign(s)[1],("主语释义或极性改变",k,s))
        if k=="SH01.15@1":return F
        return sign(s)[0]
    if "recipe" in f:return ("formulation",f["recipe"])
    if k in ORIENTED or s=="$patient" or f["predicate"]=="ordered_treatment":
        return TOPIC
    if f["predicate"]=="listed_subclass":
        return ("class",k[:2],f["args"]["child"])
    if k in STOPS or k in ("SH07B.6@12","JG12B.5@13"):
        return ("selected_formula",norm(s))
    if k in ("SH06C.17@2","JG13.14@2") or k in CROSS_BANS:
        return ("patient_class",norm(s))
    if k in PAIRED or k in ("JG02B.7@1","JG02B.7@2","JG02B.7@3"):
        return ("patient_class",norm(s))
    if s=="热病" and f["object"][1]=="刺":return ("patient_class",norm(s))
    if k.startswith("NJ57.7@") and s in ("中风","热病","温病","湿温","伤寒分称"):
        return ("class","NJ",s)
    if label:=classes.classify_subject(k,s):return label
    if f["frame"]=="material":return ("material",f["args"].get("material",s))
    if f["frame"]=="recipe":return ("selected_formula",norm(f["args"].get("prescription",s)))
    return ("scope",norm(s))


def circumstances(k,f):
    """合取、析取及排除证据展开为若干最小输入，不把后件放回前件。"""
    subject=selector(k,f)
    base=[global_polarity.subject(k) if k in global_polarity.SUBJECTS else (subject,True)]
    if f["args"].get("requires_current_illness"):
        base.append((global_people.ILL,True))
    if f["args"].get("observations"):
        for term in f["args"]["observations"]:
            point=pulse_atom(k,term)
            base.append(global_polarity.resolve(k,term) or ((point,True) if point else sign(term)))
    # 只有作为输入的时序要求才限制本次援用；预后所指时间是结论的一部分。
    if k in ORIENTED or f["predicate"]=="ordered_treatment" and f["time"] and "second" in f["time"]:
        t=f["time"]
        base.append((("before",norm(t["first"]),norm(t["second"])),True))
    elif f["time"] and f["time_role"]!="result":
        t=f["time"]
        if t["op"]=="phase" and "state" in t:
            # 第164条的“表未解时”和“表未解”使用同一份明否证据。
            base.append(sign(t["state"],t["positive"]))
        elif t["op"]=="before" and "first" in t and "second" in t:
            base.append((("before",norm(t["first"]),norm(t["second"])),True))
        else:
            base.append((("time",phase(t)),True))
    if k=="SH11B.29@2":
        base.append((("treatment_window","甘草汤",tuple(f["args"]["first_days"])),True))
    if "prior_day" in f["args"]:
        result=f["time"]
        require(f["time_role"]=="result" and result["op"] in ("day_number","course_day"),k)
        index="day" if result["op"]=="course_day" else "value"
        base.append((("time",phase({**result,index:f["args"]["prior_day"]})),True))
    for marker in f["args"].get("required_times",()):
        base.append((("time",phase(marker)),True))
    variants=[base]
    if k in ("WB01A.12@1","WB01A.12@2"):
        variants=[base+[(("class","WB",c),True)] for c in f["args"]["classes"]]
    if k=="SH06C.30@12":
        variants=[[(("scope","伤寒五六日"),True)],[(global_senses.BIND[k],True)]]
    clauses=[]
    for branch,conditions,exceptions in product(variants,normal_forms(f["when"]),
                                                normal_forms(f["unless"],True)):
        terms=[]
        for text,val in conditions+exceptions:
            bearer=f["args"].get("observation_bearers",{}).get(text,f["args"].get("observation_bearer"))
            if signed:=global_polarity.resolve(k,text,val):
                terms.append(signed)
            elif f["args"].get("response_to")=="十枣汤" and text in ("不下","下后","病不除"):
                terms.append((("response","shizao","illness_persists" if text=="病不除" else "purged"),
                             val if text!="不下" else not val))
            elif window:=global_windows.particular(k,text,val):
                terms.append(window)
            elif text in f["args"].get("prior_context",[]):
                require(f["args"]["same_course"],k)
                terms.append((("history","same_course",text),val))
            elif k in NEGATIVE_FLOAT and text in ("脉不浮","不浮"):
                terms.append((F,not val))
            elif k in ("WB06B.3@5","WB06B.3@6","WB06B.3@7") and text=="有汗":
                terms.append((("observed","perspiration"),val))
            elif bearer:
                terms.append(observation_on(f["args"],bearer,text,val))
            elif f["args"].get("lesion") and text in ("脓已成","脓未成"):
                terms.append((("observed","脓已成",f["args"]["lesion"]),val==(text=="脓已成")))
            elif text=="热争" and k in global_observations.sw_episodes.HEAT:
                terms.append((("observed","热争",global_observations.sw_episodes.HEAT[k]),val))
            elif field:=classes.observation(k,text):
                terms.append((field,val))
            elif pulse:=pulse_atom(k,text):
                terms.append((pulse,val))
            elif k.startswith("SH06C.24@") and text in ORDER:
                relation,takes_first=ORDER[text]
                terms.append((("order",relation,"sweat_before_purge"),takes_first==val))
            elif k in ("SW65.13@2","SW65.13@3","LS42.3@53","LS42.3@54"):
                serial=text in ("如上以次相传","如上依次相传")
                terms.append((("route","successive"),serial==val))
                if not serial:terms.append((("route","skipped",text),val))
            elif k in ("WB01A.12@1","WB01A.12@2") and text in CLASS_NAMES:
                terms.append((("class","WB",text),val))
            elif k in ("SH06C.17@2","JG13.14@2","NJ57.9@1","NJ57.9@3") and text in ("发汗","已发汗"):
                terms.append((("happened","induced_sweating"),val))
            elif k.startswith("WB03C.") and text=="温病少阴":
                terms.append((subject,val))
            elif k=="WB03C.32@3" and text in ("不瘥","已与甘草汤"):
                terms.append((("observed",{"不瘥":"服后不差","已与甘草汤":"已服甘草汤"}[text]),val))
            elif k=="WB00B.8@11" and text=="藏精者":
                terms.append((("observed","冬藏精"),val))
            elif k in ("JG01A.2@3","JG01A.2@4") and text=="四季":
                months=f["args"]["season_months"]
                terms.append((("season_applicable","spleen_exception",freeze(months)),val))
            else:
                terms.append(sign(text,val,f["subject"][1]))
        clauses.append(list(dict.fromkeys([*branch,*terms])))
    require(clauses,k)
    return clauses


def ordered_codes(a):
    return tuple(sorted(set(a),key=lambda x:(abs(x),x)))

def subclaims(f):
    """同一引文内可以更换主体。原句的出处共用，主体和举出的条件分别代入。"""
    for term in f["args"].get("clauses",[]):
        require(all(k in term for k in ("subject","object","predicate","relation","mode","strength")),term)
        yield dict(f,subject=term["subject"],object=term["object"],predicate=term["predicate"],
            relation=term["relation"],mode=term["mode"],strength=term["strength"],
            when=term.get("when",f["when"]),unless=term.get("unless",f["unless"]),
            time=term.get("time",f["time"]),time_role=term.get("time_role",f["time_role"]),
            args=term.get("args",{}))


class Table:
    """同一规则的多个书证进入同一项。读法开关只控制其所属的引文。"""
    def __init__(self):
        self.names={}
        self.atoms=[None]
        self.rules=[]
        self.index={}
        self.sources=defaultdict(dict)
        self.routes=defaultdict(list)
        self.options=[]

    def code(self,atom,val=True):
        t=freeze(atom)
        if t not in self.names:
            self.names[t]=len(self.atoms)
            self.atoms.append(atom)
        return self.names[t]*TRUTH[val]

    def add(self,needs,gives,k,mask,role="direct"):
        key=ordered_codes(needs),gives,role
        if key not in self.index:
            self.index[key]=len(self.rules)
            self.rules.append([list(key[0]),gives,role])
        j=self.index[key]
        self.sources[j][k]=self.sources[j].get(k,0)|mask
        if j not in self.routes[k]:
            self.routes[k].append(j)
        return j

    def declaration(self,k,f,mask,purpose):
        polarity=f["mode"]!="否定"
        target=content(k,f)
        if purpose=="report":
            target=("reports",target)
        head=self.code(target,polarity)
        for branch in circumstances(k,f):
            needs = [self.code(x,val) for x,val in branch]
            role="record" if purpose=="record" else "direct"
            if f["args"].get("observations") or f["quantifier"]=="exists":
                role="existence"
            self.add(needs,head,k,mask,role)
            if f["args"].get("obligation")=="required":
                self.add(needs,self.code(("required",*target[1:])),k,mask,"detail")
            if f["time_role"]=="result" and f["time"]["op"]=="priority":
                self.add(needs,self.code(("priority",target)),k,mask,"detail")
            elif f["time_role"]=="result" and f["strength"] in APPLIED:
                self.add(needs,self.code(("timing",target,freeze(f["time"])),polarity),k,mask,"detail")
            for component in f["args"].get("conjunction",[]):
                # 否定整个合取不等于分别否定各项。
                if polarity:
                    self.add(needs,self.code(content(k,dict(f,object=[f["object"][0],component]))),
                             k,mask,"detail")
        nested=f["args"].get("embedded_implication")
        if nested:
            a,val=sign(nested["fact"])
            self.add([self.code(a,val)], self.code(("necessary","implication",nested["requires"])),
                     k,mask,"embedded")
        if choice:=f["args"].get("choice_op"):
            alternatives=f["args"]["alternatives"]
            require(len(alternatives)>=2 and all(isinstance(v,str) and v for v in alternatives),k)
            members=[]
            for v in alternatives:
                part=content(k,dict(f,object=[f["object"][0],v]))
                member=self.code(part,polarity)
                if choice=="any":
                    # 仅限制同一命题的明否，或同一动作的禁令。可选不推出实际选取。
                    ban=self.code(("forbidden",*part[1:])) if part[0] in ("advised","permitted") else -member
                else:
                    ban=None
                    self.add([head],member,k,mask,"detail")
                members.append([member,ban])
            denial=None
            if choice=="any":
                denial=self.add([head,*[a[1] for a in members]],0,"options/"+k,mask,"integrity")
            self.options.append(dict(source=k,mask=mask,trigger=head,operator=choice,
                                     members=members,denial=denial))
        if f["predicate"]=="toxicity" and f["args"].get("degree"):
            a=f["args"]
            self.add([head],self.code(("degree",a["material"],a["bearer"],a["degree"])),k,mask,"detail")
        for part in subclaims(f):
            value=content(k,part)
            target=self.code(("reports",value) if purpose=="report" else value,part["mode"]!="否定")
            for group in circumstances(k,part):
                self.add([self.code(x,b) for x,b in group],target,k,mask,"subclaim")

    def principles(self):
        # 同项实际肯否相反，反面是显式输入。禁止和宜、可的约束限同一已绑定处置。
        pairs=[]
        for j,a in enumerate(self.atoms[1:],1):
            if a[0]=="forbidden":
                for other in ("advised","permitted"):
                    peer=self.names.get((other,*a[1:]))
                    if peer:pairs.append((j,peer))
        for j,k in pairs:
            self.add([j,k],0,"norms",15,"integrity")
        for key,j in list(self.names.items()):
            if key[0]=="before" and (other:=self.names.get(("before",key[2],key[1]))):
                self.add([j,other],0,"strict_order",15,"integrity")

    def export(self):
        return dict(atoms=self.atoms,laws=[[*row,self.sources[j]] for j,row in enumerate(self.rules)],
                    sequences=self.sequences,shared=self.shared,options=self.options)


def build(formulae,cites,items,materials=None):
    table=Table()
    read=schema(formulae,cites)
    overrides={}
    for k,it in items.items():
        f=read(k)
        alt=variants(k,it,f,read)
        if explicit:=cites[k].pop("original_binding",None):
            alt["original"]=explicit
        if alt.get("original",{}).get("predicate")=="textual_reading":
            cites[k]["original_text_only"]=True
        modes=[use(k,it,cites[k],config) for config in CONFIGS]
        if alt:overrides[k]=alt
        cites[k]["use"]=modes[0] if len(set(modes))==1 else modes
        masks=defaultdict(int)
        for j,reason in enumerate(modes):
            if reason in ACTIVE and reason!="parameter":
                v="original" if j==0 and "original" in alt else (
                    "selected" if j and "selected" in alt else "main")
                masks[v,reason]|=1<<j
        for (v,reason),mask in masks.items():
            table.declaration(k,alt.get(v,f),mask,reason)
    links=bridges(table,read)
    if materials is not None:
        from global_material_links import install_materials
        links.extend(install_materials(table,read,materials))
    table.sequences=connect(table,items,read,selector)
    table.shared=align_measurements(table,read)
    table.principles()
    for k,cite in cites.items():
        if cite["use"]=="parameter":
            results=[z for z in cite["joint"] if cites[z]["role"]!="premise"]
            # 条件跟随其所属结论，不得使原读分支在采用配置中重新生效。
            masks=defaultdict(int)
            for z in results:
                for j in table.routes[z]:
                    if table.rules[j][2] in ("direct","record","existence"):
                        # 五温择一，某病类只支持含有本类的那一支。
                        if k.startswith("WB03A.3@") and read(k)["object"][1] in read(k)["args"].get("classes",[]):
                            member=table.names["class","WB",read(k)["object"][1]]
                            if member not in table.rules[j][0]:continue
                        masks[j]|=table.sources[j][z]
            linked=sorted(masks)
            require(linked,k)
            table.routes[k]=linked
            for j in linked:table.sources[j][k]=masks[j]
        if k in table.routes:
            cite["laws"]=table.routes[k]
    return table,overrides,links


def bridges(t,read):
    """跨书规则共用相同含义的目标。另向前推得的条件只在明列作用域生效。"""
    links=treatment_links(read)
    classes.register(t,read,links)
    global_observations.install(t,read,links)
    global_windows.bind(t,links)
    global_people.register(t,read,links)
    # 同一肝病观察中，“预见传脾”不联系实际脾病。
    def bridge(name,evidence,needs,head,why,mask=12):
        r=t.add([t.code(x) for x in needs],t.code(head),"link/"+name,mask,"bridge")
        links.append(dict(id=name,sources=evidence,law=r,scope=why,configs=mask))
    bridge("pulse.named",["SH06A.45@1","SH06A.45@2","SH06A.46@1"],[TOPIC,A],F,
           "同一诊察点的脉浮之称给出浮的特征。反向以及浮数、浮紧是否继承其处置另验。",15)
    bridge("yangming.hardness",["SH08C.8@1","SH08C.8@2"],[("observed","便微硬")],("observed","便硬"),
           "第209条据成注以微硬与不硬对举。限同次同一便质，微硬有硬的特征；反向、初头硬或其后复硬不在此列。",15)
    bridge("forecast.jin",["JG01A.2@2","JG01A.2@3"],[("anticipated","liver","spleen")],
           ("observed","知肝传脾"),"同一上工预见的内容。未断言实际受病。",15)
    bridge("forecast.nan",["NJ77.3@1","NJ77.3@2"],[("anticipated","liver","spleen")],
           ("observed","知将传脾"),"先实脾气的预见前件。",15)
    for a,b in [("见肝病","见肝之病"),("见肝之病","见肝病")]:
        bridge("liver."+a,["NJ77.3@1","JG01A.2@2"],[("observed",a)],("observed",b),
               "X01 只对齐已见的肝病，不把两个动作互换。")
    # 病灶按所诊对象绑定。目候条未指部位，不能据注文回填肝痈，也不能转到肠痈。
    bridge("eye.pus",["JG03.45@9","JG03.45@10"],[content("JG03.45@9",read("JG03.45@9"))],
           ("observed","脓已成","目候所诊病灶"),"3.13 目候按同一病程、能食依原条另验。",15)
    for i,text in [(3,"利反快"),(4,"利后心下续坚满")]:
        key=f"JG12A.23@{i}"
        bridge("retained."+str(i),[key,*[f"JG12A.23@{j}" for j in range(i+1,7)]],
              [content(key,read(key))],("observed",text),
              "第12.18条同一病者同次自利。欲自利与已自利分开，心下续坚满另需利后。",15)
    for k,marks,yes in (("JG18.8@7",[8,9],False),("JG18.8@10",[11],True)):
        label="intestinal."+("formed" if yes else "unformed")
        j=t.add([t.code(content(k,read(k)))],t.code(("observed","脓已成","肠痈"),yes),
                "link/"+label,15,"bridge")
        links.append(dict(id=label,law=j,sources=[k,*["JG18.8@"+str(i) for i in marks]],
             configs=15,scope="18.4 两支依各自举出的脉候，脓已成与未成只在同一肠痈、同刻互斥。"))
    bridge("tongue.pericardium",["WB01D.41@1","WB01D.41@2","WB01D.41@3","WB01D.42@13"],
           [content("WB01D.41@1",read("WB01D.41@1"))],("scope","手厥阴暑温"),
           "上焦第三十条同次‘暑入手厥阴’承接‘手厥阴暑温’，舌白滑须另验。",15)
    bridge("yin.blood",["JG16.12@5","JG16.12@6","JG16.12@7"],
           [content("JG16.12@5",read("JG16.12@5"))],("observed","阴伏"),
           "16.11 诊为阴伏，不能仅凭如热状。",15)
    bridge("yin.stasis",["JG16.12@5","JG16.12@6","JG16.12@7"],
           [content("JG16.12@6",read("JG16.12@6"))],("observed","瘀血"),
           "16.11 同一诊断的瘀血条件。",15)
    bridge("severity.history",["SH06D.42@4","SH06D.42@5"],
           [content("SH06D.42@4",read("SH06D.42@4"))],("observed","先极吐下"),
           "第123条故知极吐下。限同一病史，与明确未曾极吐下不能并给。",15)
    for i in range(1,5):
        src="SH08C.1@"+str(i)
        row=read(src)
        bridge("yangming.sign."+str(i),[src,"SH08C.1@5","SH08C.1@6"],
               [content(src,row)],("observed",row["object"][1]),
               "第208条同次判断。身重、短气、腹满、喘用于后续潮热及可攻里支。",15)
    # 第208条的“阳明病”和同条省称已在六经类标内共用一个值。
    # 原来的转用是该同一映射的一次具体化，复用这一支的真实规则作为证据。
    links.append(dict(id="yangming.208",sources=["SH08C.1@1","SH08C.1@5"],
        law=t.routes["SH08C.1@5"][0],configs=15,scope="同条六经病类的省称。原转用由同标识直接满足。"))
    bridge("order.fullness",["SW65.5@8","SW65.5@12","LS25.2@9"],
           [("before","热","中满")],("before","病","中满"),
           "X03 仅对先热后中满建立先病后中满的局部对应。")
    bridge("winter.cold",["SW03.14@6","SW05.10@24","WB00B.4@4","WB00B.8@11"],
           [("observed","冬伤寒")],("observed","冬伤于寒"),
           "X05 冬季伤寒前件在同一冬季的对读，结果词的强制统一另算。")
    bridge("winter.link",["SW05.10@24","SW03.22@2"],
           [("seasonal_prediction","温病","next_spring")],("seasonal_prediction","病温","next_spring"),
           "背景不动，另加同一病程同一冬季的结果词转用。",8)
    bridge("spasm.scope",["SW74D.3@2","WB06A.15@7"],
           [("observed","spasm")],("scope",norm("痉")),"仅在同一痉例，初起与湿因另需。")
    bridge("spasm.cause",["SW74D.3@2","WB06A.15@7"],
           [content("SW74D.3@2",read("SW74D.3@2"))],("observed","湿因"),
           "强读把痉兼项强的湿类归属当作湿因。",8)
    bridge("profuse.implies.sweat",["WB00B.21@11","LS19.37@92"],
           [("observed","profuse_perspiration")],("observed","perspiration"),
           "X16 只用汗大出蕴含汗出，不用逆向。",15)
    for code in ("SH","JG"):
        key="SH07B.6@12" if code=="SH" else "JG12B.5@13"
        bridge("shizao."+code,[key],
            [content(key,read(key))],("next_day",code,"increment","半钱"),
            "X20 只记录各自次日加半钱的条件，不代表实际服用。",15)
    for n in ("疮家","衄家","淋家"):
        bridge("act."+n,next(a["sources"] for a in links if a["id"]=="prohibition."+n),
               [("patient_class",norm(n))],TOPIC,"同一病者可以接受一般病者规则，未据邻条症候倒推归类。")
    bridge("class.heat",["NJ57.6@5","LS19.37@92","WB00B.21@12"],
           [("class","NJ","热病")],("patient_class",norm("热病")),
           "附加试设。只在强统一试验将《难经》热病等同于第五禁刺所指。",8)
    bridge("class.damp",["NJ57.6@4","WB01A.3@6"],
           [("class","NJ","湿温")],("class","WB","湿温"),"X04 仅试从难经湿温到后书湿温。",8)
    bridge("class.level",["NJ57.6@6"]+[f"WB01A.3@{j}" for j in range(1,10)],
           [("class","WB","温病")],("class","NJ","温病"),"X04 后书九类归入难经温病，另试。",8)
    j=t.add([t.code(("class","NJ",s)) for s in ("湿温","温病")],0,
            "link/class.exclude",8,"integrity")
    links.append(dict(id="class.exclude",law=j,sources=["NJ57.6@4","NJ57.6@6"],
                      configs=8,scope="试设并列互斥，原文没有排他命题。"))
    for link in links:
        if "law" not in link:
            left,right=link["sources"]
            common=set(t.routes[left])&set(t.routes[right])
            require(len(common)==1,link["id"])
            link.update(law=next(iter(common)),configs=12)
    return links
