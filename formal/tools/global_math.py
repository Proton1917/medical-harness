"""全书带类型的命题及分支。

一个 frame 表示人、病程、发作、观察、处置等变量的同一份绑定。表中的字串是有论域的
常元或关系参数。作用域、条件、肯否和模态由项的结构给出，不解析 scope 和 limit。
"""
import json
import re
from collections import Counter,defaultdict
from itertools import product
from global_books import sw,ls,nj,sh,jg,wb,bc
from global_books import jg_reports,bc_food,ls_food,sw_food,ls_observed_on,ls_binding
from global_books import sw_condition_scope,lsnj_condition_scope,shjg_condition_scope,wb_condition_scope
from global_books import material_components,wb_components
from global_books import wb_gains_extra,wb_forecast
from global_books import neijing_outcomes,shjg_forecast
from global_book_terms import ALTERNATIVES, PAIRED, supplement, preface, warm, resolve, time_term
from global_ledger import require
from global_context import qualify, recipes
from global_terms import complete_parameters
import global_arguments
import global_frames
import global_subjects
import global_polarity

BOOKS = {"SW":sw,"LS":ls,"NJ":nj,"SH":sh,"JG":jg,"WB":wb,"BC":bc}
CONDITION_SCOPE = dict(SW=sw_condition_scope,LS=lsnj_condition_scope,NJ=lsnj_condition_scope,
                       SH=shjg_condition_scope,JG=shjg_condition_scope,WB=wb_condition_scope)
CONFIGS = ("original","adopted","joint","strict")
CONFIG_TITLES = ("底本原读","采用读法","有据联合","强统一试验")
ASSERT = {"陈述","否定","禁","宜","可"}
MODE = {"陈述":"actual","否定":"actual","禁":"forbidden","宜":"advised","可":"permitted",
        "设问":"query","设例":"hypothesis","异文":"variant","语境":"context","待考":"unresolved","推测":"possible"}
DOMAINS = {"实例":"case","类属":"class","器官部位":"site","症候":"observation","病因":"cause",
           "传变":"course","治则":"intervention","方剂":"formula","药材":"material","制法":"procedure",
           "数量":"measure","时间":"time","文献":"source","其他":"entity"}
SIG = {
  "observed_sign":("episode","sign"),"disease_sign":("condition","sign"),
  "pulse":("episode","pulse"),"tongue":("episode","tongue"),"sign":("episode","sign"),
  "prescribed":("condition","prescription"),"intervention":("condition","action"),
  "treatment":("condition","action"),"requires":("condition","necessity"),
  "seasonal_prediction":("course","disease"),"outcome":("course","outcome"),
  "consequence":("event","outcome"),"result":("condition","outcome"),
  "prognosis":("course","outcome"),"assessment":("episode","judgment"),
  "diagnosis":("episode","disease"),"attribution":("condition","class"),
  "classification":("entity","class"),"listed_subclass":("class","class"),
  "called":("entity","name"),"named_as":("entity","name"),"primary_name":("material","name"),
  "alias":("material","name"),"cause":("condition","cause"),"mechanism":("condition","mechanism"),
  "located":("entity","site"),"transmission":("origin","destination"),"trajectory":("path","segment"),
  "ordered_treatment":("episode","action"),"indication":("remedy","condition"),
  "effect":("remedy","effect"),"toxicity":("material","toxicity"),
  "part_of":("material","part"),"associated_material":("material","material"),
  "material_state":("material","state"),"nature":("material","quality"),"flavour":("material","taste"),
  "habitat":("material","habitat"),"ingredient":("prescription","material"),
  "repeat_dose":("prescription","administration"),"ingredient_count":("prescription","count"),
  "water_input":("prescription","volume"),"yield_volume":("prescription","volume"),
  "dose":("preparation","measure"),"preparation":("material_or_formula","procedure"),
  "administration":("prescription","procedure"),"pairing_use":("combination","pairing"),
  "channel_amounts":("channel","blood_qi"),"correspondence":("entity","counterpart"),
  "cardinality":("collection","count"),"member":("collection","member"),
  "time_of":("event","time"), "goal":("action","purpose"),"reference":("work","passage"),
  "comparison":("entity","comparand"),"purpose":("action","purpose"),"expectation":("condition","outcome"),
}
KINDS = {
 "observed_sign":"表现 症状 症候 证候 所见 所生病 是动病 现象 征候 兼证 兼症 反见 或见 色候 病状 候 外证 内证",
 "disease_sign":"病候", "pulse":"脉象 脉 脉候 脉状 脉变 脉形", "tongue":"舌象 舌苔",
 "classification":"归属 归于 分类 属 属于 类别 病证所属 分为 所归 所属 所指 归例",
 "attribution":"皆属","reference":"据 出典 所本 方见 回指 引据 记载 参见 参看 行文 见载 署源 载于 见于 方文回指",
 "result":"结果 后果 发生 所成 变化 影响 所得", "prognosis":"预后 预期后果 预期结果",
 "outcome":"转归 结局","assessment":"判断 辨为 判为 断为 推断", "diagnosis":"诊断 辨证",
 "located":"位于 在于 所在 所居 部位 位置 病位 俞位 脉位 所居之位",
 "transmission":"传 传变 传至 传入 传于 所传 经过 传经", "trajectory":"循行 路径 流注 循行路线",
 "prescribed":"所用方 选方 择方 用方 基方 主方", "intervention":"处置 处理 禁忌",
 "treatment":"治法 治则 取治 用药 所取 取法 刺 所刺 疗法 治疗 用针",
 "cause":"病因 成因 诱因 所因 致病 所伤","mechanism":"病机 机制",
 "comparison":"与同 比拟 比作 比较 类比 相比 区别","correspondence":"对应 应 所应",
 "member":"所列 列有 列举 举例 类目 包括 成员","called":"名为 名称 命名 称为 名曰 原称 所谓",
 "cardinality":"数量 数 计数 数目 合计 总数","time_of":"时点 发时 时序 日期 时限 时长 期",
 "expectation":"预期 法当 所当 预见 预期反应","purpose":"目的 用意 所欲 目标",
 "preparation":"制法 炮制 修治 煎法","administration":"服法 服用 服药 服用法","dose":"用量 原量 分量 服量",
 "effect":"功效", "indication":"主治", "flavour":"味",
}
PRED = {key:op for op,words in KINDS.items() for key in words.split()}
# 词义连同本次动作、对象、脉位等限定进入参数。相同显示不能使两个算子互换。
ROLE = {"time":"temporal_relation","measure":"measurement","procedure":"procedure_step",
        "site":"anatomical_relation","cause":"causal_relation","class":"type_relation",
        "observation":"sign_feature","formula":"prescription_relation","material":"material_relation",
        "intervention":"intervention_relation","source":"textual_relation","course":"course_relation",
        "case":"episode_relation","entity":"property"}
QUERY = {"设问":"question","语境":"context","异文":"variant","设例":"example","待考":"pending","推测":"conjecture"}
GENERIC = {"本条病者","病人","病者","原文病者"}
MODAL = {"预见":"forecast","预期":"expected","法当":"expected","目的":"purpose","预期反应":"expected",
         "推测":"possible","或见":"possible","通常":"typical","多见":"typical"}
SENSES = {
    "渴":"thirst","呕":"vomiting","恶寒":"aversion_cold","气上冲":"qi_upward","汗出":"perspiration",
    "汗大出":"profuse_perspiration","发汗":"induced_sweating","身烦疼":"distressing_body_pain",
    "兼寒":"concurrent_cold","呕止":"vomiting_ceased","一服汗出":"sweat_after_first_dose",
    "病瘥":"illness_resolved","下后":"after_purgation","病不除":"illness_persists",
    "湿家":"damp_patient","湿温":"damp_warmth","温病":"warm_disease","热病":"heat_disease",
    "痉":"spasm","项强":"stiff_neck","下血":"bleeding_below","脉浮":"floating_pulse",
    "身热":"body_heat","发热":"fever","咳":"cough","阳明病":"yangming_disease",
    "淋家":"lin_patient","衄家":"epistaxis_patient","疮家":"sore_patient","桂枝汤":"guizhi",
    "生姜半夏汤":"ginger_pinellia","十枣汤":"shizao","银翘散":"yinqiao",
    "有毒":"toxic","宜制":"suitable_for_processing","水停心下":"water_below_heart"
}
# 只在这些明确的条件上采用同项反面，不根据“不”字机械造反义词。
NEGATIVE = {"不渴":"渴","不呕":"呕","不咳":"咳","不恶寒":"恶寒","无汗":"汗出","汗不出":"汗出",
            "不汗出":"汗出","不上冲":"气上冲","不兼寒":"兼寒","不兼湿":"兼湿","不受邪":"受邪",
            "按之不芤":"按之芤","不转矢气":"转矢气","不发热":"发热","不下":"下后",
            "脉不浮":"脉浮","不痛":"痛","不差":"差","不利":"下利","气不反":"气复反"}
ALIASES = {"按之反芤":"按之芤"}
VARIABLES = {
    "episode":["person","course","episode","observation"], "course":["person","course","time"],
    "decision":["person","course","episode","time","decision"], "recipe":["prescription","preparation"],
    "material":["material","part","process"], "calendar":["year","phase"], "entity":["entity"],
    "text":["work","speaker","claim"],"event_pair":["person","course","episode","first","second"]
}


def freeze(x):
    if isinstance(x,dict):
        return tuple((k,freeze(v)) for k,v in sorted(x.items()))
    if isinstance(x,list):
        return tuple(map(freeze,x))
    return x


def condition_tree(value):
    if type(value) is list:
        require(value and value[0] in ("and","or","not"),value)
        return [value[0],*(condition_tree(t) for t in value[1:])]
    require(isinstance(value,str) and value,value)
    if value in ALTERNATIVES:
        return ["or",*ALTERNATIVES[value]]
    if "或" in value and all(value.split("或")) and not value.startswith(("或","有或")):
        return ["or",*value.split("或")]
    if "且" in value and all(value.split("且")):
        return ["and",*value.split("且")]
    return value


def normal_forms(tree, negative=False):
    """在显式证据上求最小前件，反对合取只需一项明否，反对析取须每一项明否。"""
    if type(tree) is str:
        return [[(tree,not negative)]]
    op,*args = tree
    if op=="not":
        require(len(args)==1,tree)
        return normal_forms(args[0],not negative)
    require(op in ("and","or"),tree)
    parts=[normal_forms(t,negative) for t in args]
    if (op=="and")!=negative:
        return [sum(p,[]) for p in product(*parts)]
    return [a for xs in parts for a in xs]


def subject_sort(s, pred, d, item):
    if s in GENERIC: return "patient"
    if s in ("心","肝","脾","肺","肾","胆","胃","小肠","大肠","膀胱","三焦"):return "organ"
    if item["layer"]=="方文" and (s.endswith(("汤","散","丸","饮","膏","丹","方")) or pred=="ingredient"):
        return "prescription"
    if item["id"].startswith("BC") and item["layer"]!="目录" and not item["id"].startswith("BC000."):
        return "material"
    return SIG.get(pred,(d,"entity"))[0]


def frame(item, meta, pred, subj, temporal):
    k=item["id"]
    if k in jg_reports.REPORTS:return "episode"
    if k in ("SH05A.3@1","SH05A.4@1","SH08B.5@1","SH08E.8@1",
             "WB01E.3@2","WB01E.3@5","WB02C.8@2","WB01D.3@7"):
        return "episode"
    if k in global_frames.OVERRIDES:return global_frames.OVERRIDES[k]
    if temporal and temporal.get("op")=="before" and "second" in temporal:
        return "event_pair"
    if pred in ("repeat_dose","repeat_application","stop_condition","stop_dosing","increase_dose"):
        return "decision"
    if item["layer"]=="目录" or meta["kind"]=="记载" or item["mode"] in ("语境","设问"):
        return "text"
    if pred=="ingredient" or item["layer"]=="方文":
        return "recipe"
    if item["id"].startswith("BC") and not item["id"].startswith("BC000."):
        return "material"
    if re.search("司天|在泉|之岁|之气|主气|客气",subj) or item["relation"] in ("物候","列运","同列岁组"):
        return "calendar"
    if item["mode"] in ("宜","可","禁"):return "decision"
    if pred in ("seasonal_prediction","transmission","trajectory") or temporal:return "course"
    if subj in GENERIC or meta["domain"] in ("实例","症候","病因","传变","治则"):return "episode"
    return "entity"


def overlay(existing,extra,merge_bind):
    """原读改变实参时清除已有的合取。None 表示删除上一层给定的值。"""
    if not extra:return existing
    result=dict(existing)
    if "conditions" in extra and "guard" not in extra:
        result.pop("guard",None)
    for field,value in extra.items():
        if field=="bind" and value is not None and merge_bind:
            value={**existing.get("bind",{}),**value}
            # 明写未知的参数仍有位置。只有覆盖旧的实值时，None 才撤掉旧值。
            value={k:v for k,v in value.items() if v is not None or
                   k not in extra["bind"] or existing.get("bind",{}).get(k) is None}
        elif field=="basis" and existing.get("basis") and existing["basis"]!=value:
            value=existing["basis"]+"。"+value
        if value is None and field!="time":
            result.pop(field,None)
        else:result[field]=value
    return result


def contextualize(loc,it,additional):
    code=loc["batch"][:2]
    book=BOOKS[code]
    k=it["id"]
    base=additional.get(k)
    if base is None:
        base=preface(loc,it) if code=="BC" else resolve(loc,it,warm(loc,it)) if code=="WB" else {}
    special=book.math_binding(loc,it)
    out=qualify(loc,it,overlay(base,special,True) if base else special)
    if code in CONDITION_SCOPE:out=CONDITION_SCOPE[code].bind(loc,it,out)
    out=global_subjects.bind(loc,it,out)
    if code=="WB":
        out=wb_gains_extra.bind(loc,it,out)
        out=wb_forecast.bind(loc,it,out)
    elif code in ("SW","LS"):out=neijing_outcomes.bind(loc,it,out)
    elif code in ("SH","JG"):out=shjg_forecast.bind(loc,it,out)
    return global_polarity.bind(loc,it,out)


def original(loc,it,meta,bindings):
    code=loc["batch"][:2]
    change=ls_binding.alternate(loc,it) or BOOKS[code].original_binding(loc,it)
    if not change:return None
    require(change.get("basis"),("原读差异缺少依据",it["id"]))
    original=overlay(bindings,change,code in ("WB","BC"))
    frm=proposition(loc,it,meta,original)
    return dict(form=frm,basis=change["basis"],gap=change.get("gap"))


def proposition(loc,it,meta,b):
    """从有类型实参构造有向规则。签名与原关系分存，保留不同种类的内含模态。"""
    k,r,m = it["id"],b.get("relation",it["relation"]),it["mode"]
    s,v = b.get("subject",it["subject"]), b.get("object",it["object"])
    d=DOMAINS[meta["domain"]]
    pred=b.get("predicate", PRED.get(r,ROLE[d]))
    args=dict(b.get("bind",{}))
    if k in PAIRED or k=="JG02B.7@2":
        pred="treatment"
    if k in ("WB00B.21@12","LS19.37@92"):
        pred="intervention"
    if pred=="ingredient" and args.get("prescription"):
        s,v=args["prescription"],args.get("material",v)
    if r=="所用方" and not args.get("prescription"):
        args["prescription"]=v
    if k=="JG17B.17@18":
        require(b["conditions"]==jg.corrected_conditions(it),"桂枝汤停服前件")
    t=b.get("time",time_term(it["time"]))
    guard=b.get("guard",["and",*b.get("conditions",it["conditions"])])
    exclude=b.get("exceptions",it["exceptions"])
    xguard=args["exception_guard"] if args.get("exception_policy")=="exclude" else ["or",*exclude]
    if args.get("exception_policy")=="require":
        require(guard==args["exception_guard"],k)
    guard=condition_tree(guard)
    xguard=condition_tree(xguard)
    # 量词不外推。forall 只约束满足本条明示类型、所给条件和语境限制的赋值。
    typ=frame(it,meta,pred,s,t)
    if "class_key" in args:
        typ="entity"
    elif k=="WB04A.11@28":
        typ="text"
    elif args.get("cited_diagnosis") or args.get("reported_context") or k in (
            "JG25.71@2","JG25.71@3","JG25.71@4","JG25.71@5"):
        typ="episode"
    elif typ=="recipe" and s in GENERIC:
        typ="episode" if pred=="diagnosis" else "decision"
    t=global_frames.time_scope(k,t)
    time_role=b.get("time_role",args.get("time_role"))
    if t and not time_role:
        time_role="result" if t["op"] in ("day_gap","next_season","sustained","throughout","persists") and (
            pred in ("result","seasonal_prediction","outcome","prognosis","increase_dose","repeat_dose")
            or t["op"]=="next_season") else "guard"
    if t and k.startswith(("JG17A.3@","JG12B.73@")):time_role="guard"
    if t and pred=="ordered_treatment":time_role="guard"
    if t and t["op"]=="priority":time_role="result"
    if t and k in ("SH11B.29@2","WB03C.32@3"):time_role="history"
    if t and pred=="seasonal_prediction" and t["op"]=="next_season":
        time_role="result"
    if "time_role" in args:args["time_role"]=time_role if t else None
    quant=b.get("quantifier")
    if quant is None:
        if m=="设例":quant="instance"
        elif m=="设问":quant="query"
        elif meta["kind"]=="定义":quant="definition"
        elif "cardinality" in args:quant="count"
        elif m in ("宜","可","禁") or guard!=["and"] or xguard!=["or"]:quant="forall"
        elif meta["kind"]=="事实" or typ in ("episode","material","recipe","text"):quant="instance"
        else:quant="unspecified"
    # 强度与肯否是两个维度。例如必不、不可、未言分别保留。
    strength=b.get("strength",MODAL.get(r,MODE[m]))
    if v.startswith("必") and m in ("陈述","否定") and not v.startswith(("必须","必需","必要")):
        args["embedded_strength"]="necessary"
    if it["mode"]=="否定" and ("不必" in it["quote"] and r in ("必需","需","必用","必要","必要性")):
        args["negated_modality"]="necessary"
    if m=="可" and r in ("或见","可能","可能结果","可能病位","预期","预后","结果","趋向"):
        strength="possible"
    if m=="推测" and "必" in it["quote"]:
        args.setdefault("embedded_scope","qualified")
    if pred in ("observed_sign","disease_sign","pulse","tongue","result","outcome","sign_feature"):
        args.setdefault("bearer", s if s not in GENERIC else "$patient")
        args.setdefault("feature", v)
    if pred in ("intervention","treatment","prescribed","principle","administration","repeat_dose"):
        args.setdefault("action","用方" if pred=="prescribed" else v)
    if pred in ("classification","member","listed_subclass","type_relation"):
        if pred in ("member","listed_subclass"):args.setdefault("member",v)
        args.setdefault("direction","member_to_collection" if pred in ("member","listed_subclass") else "source_to_target")
    if pred in ("effect","indication","cause","mechanism","reference","comparison","purpose","goal"):
        args.setdefault("direction","forward")
    if pred=="dose" and "quantity" not in args:
        if q:=sh.measure(v):args["quantity"]=q
    if pred in ("declared","cardinality","measurement") and "quantity" not in args:
        if (n:=sh.number(v)) is not None:
            args.setdefault("cardinality",n)
    if pred in ("treatment","intervention","prescribed") and r=="刺":
        args.update(action="刺",target=v)
    if k in ("SH06C.17@2","JG13.14@2"):
        args.update(action="发汗", outcome="便血", embedded_strength="necessary")
    if k in ("JG17A.3@2","JG17A.3@3"):
        s="病者"
    complete_parameters(pred,s,r,v,args,d)
    proposition_data={"frame":typ,"quantifier":quant,"strength":strength,"mode":m,
            "predicate":pred,"relation":r,
            "subject":[subject_sort(s,pred,d,it),s if s not in GENERIC else "$patient"],
            "object":[SIG.get(pred,(d,d))[1],v],
            "when":guard,"unless":xguard,"time":t,"time_role":time_role if t else None,"args":args}
    if k=="BC000.10@7":
        require(quant=="exists" and args["domain"]=="material",k)
        proposition_data["subject"][0]="material"
    if args.get("reported_context"):proposition_data["subject"][0]="context"
    if args.get("class_key"):proposition_data["subject"][0]="class"
    from global_people import qualify as bind_people
    bind_people(k,proposition_data)
    # 先确定原有量词再换实参域。具体患者、一次发作和明示病程不能只取一个实体槽。
    from global_carriers import attach
    attach(k,proposition_data)
    # 同一病例内可以见多种味或药物。按所指实物绑定“之”，不把服食动作外推给其他对象。
    target={**bc_food.resolve(k,proposition_data),**ls_food.BIND.get(k,{}),**sw_food.BIND.get(k,{}),
            **ls_observed_on.resolve(k,proposition_data)}
    if target:
        prior=args.get("observation_bearers",{})
        require(not prior.keys()&target.keys(),("同一条件重复指定受事",k))
        args["observation_bearers"]={**prior,**{n:list(x) for n,x in sorted(target.items())}}
    if k.startswith("WB"):wb_components.components(loc,it,proposition_data)
    elif k[:2] in ("SH","JG","BC"):material_components.components(loc,it,proposition_data)
    from global_carriers import bind_recipe
    bind_recipe(loc,it,proposition_data)
    global_polarity.attach(k,proposition_data)
    return global_arguments.application(k,proposition_data)


def compile_rows(research):
    additional=supplement(research)
    forms,rx=recipes(research)
    formulae, citations, index, classified = [],{}, {},{}
    anchors = defaultdict(list)
    for c in research["readings"]:
        for hit in c["anchor_hits"]:
            for k in hit["items"]:
                if c["id"] not in anchors[k]:anchors[k].append(c["id"])
    for loc in research["locations"]:
        code=loc["batch"][:2]
        book=BOOKS[code]
        for pos,it in enumerate(loc["items"],1):
            k=it["id"]
            require(k==f"{loc['key']}@{pos}" and k not in citations and
                    loc["text"][it["start"]:it["end"]]==it["quote"],k)
            meta=book.classify(loc,it)
            b=contextualize(loc,it,additional)
            f=proposition(loc,it,meta,b)
            alt=original(loc,it,meta,b)
            if k in rx:
                f["recipe"]=rx[k]
                if alt:alt["form"]["recipe"]=rx[k]
            key=freeze(f)
            if key not in index:
                index[key]=len(formulae)
                formulae.append(f)
            ref=index[key]
            cite={"formula":ref, "kind":meta["kind"], "domain":meta["domain"],
                  "role":b.get("role",QUERY.get(it["mode"],"assertion"))}
            if span:=global_arguments.position(loc,k):cite["source_span"]=span
            if b.get("joint"):cite["joint"]=b["joint"]
            if b.get("attribution"):
                require(b["attribution"] in ("quoted","reported_observation","cited_recipe")
                        and b.get("attributed_to"),k)
                cite.update(attribution=b["attribution"],attributed_to=b["attributed_to"])
            if b.get("basis"):cite["basis"]=b["basis"]
            if b.get("gap"):cite["gap"]=b["gap"]
            if alt:
                cite["original_binding"]=alt["form"]
                cite["original_basis"]=alt["basis"]
                if alt.get("gap"):cite["original_gap"]=alt["gap"]
                if alt["form"]["predicate"]=="textual_reading":cite["original_text_only"]=True
            if meta["limit"]:cite["limit"]=meta["limit"]
            if anchors[k]:cite["anchors"]=anchors[k]
            if it["mode"] in QUERY:cite["purpose"]=QUERY[it["mode"]]
            # 接在原分项之后。出处、原句、偏移、文字层、说话人及旧条件只保留一个权威副本。
            citations[k]=cite
            classified[k]=it
    for k,c in citations.items():
        if "joint" in c:
            require(k in c["joint"] and all(t in citations for t in c["joint"]),k)
    return formulae,citations,classified,forms
