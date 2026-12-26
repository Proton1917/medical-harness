"""《难经》分书校读与迁移。五十三难设例仅参与注明范围的路径比较。"""
import re
from fractions import Fraction
from itertools import combinations

from . import ls_limits
from .ls import (
    _alternates,
    _binding_index,
    _classify,
    _common_math,
    _inventory,
    _item,
    _joint,
    _measure,
    _number,
    _ratio,
    _read_quantity,
    _require,
    _routes,
    _time_role,
    _variant,
)
from .ls import math_binding as ls_binding

_NS = "MedicalHarness.Global.Books.NJ."


def _transfer(research, lines, findings):
    # 同一医学部位共用键。明确对读肾、肠的字形，不合并「膂膀胱」和「膀胱」。
    ls = {l["line"]: l for l in research["locations"] if l["book"] == "灵枢"}
    groups = []
    for course in _routes(ls, findings)["courses"]:
        visits = course["ids"][:4]
        objects = {i["id"]: i["object"] for i in ls[2546]["items"]}
        groups.append(dict(source="LS42.routes", origin=course["origin"],
                           path=[objects[x] for x in visits], evidence=visits[1:]))
    directions = findings["NJ53.transfer"]["data"]["路径"]
    for name, walks in zip(["传所胜", "传其子"], directions):
        path = walks[0][:6]
        ids = [_item(lines[310], u+"病", "传", v, "设例") for u, v in zip(path,path[1:])]
        _require(len(path) == 6 and path[0] == path[-1] == "心", name)
        groups.append(dict(source="NJ53.transfer", example=name, path=path, evidence=ids))
    counting = findings["NJ53.seventh"]["data"]["adopted"]
    _require(counting["seven_positions"] == directions[0][0][:7] and
             counting["seven_transfers"] == directions[0][0], "NJ53.seventh")
    edges = []
    for g in groups:
        path = g["path"]
        _require(len(path)-1 == len(set(path[:-1])) == len(g["evidence"]), g["source"])
        edges.append(dict(zip(path, path[1:])))
    # 删除对某条路径的同值要求不会删除其原文。仅要求保留的各路共用后继函数。
    def witness(selected):
        f = {}
        for i in selected:
            for x, y in edges[i].items():
                if f.setdefault(x,y) != y:
                    return None
        return f

    minimal = []
    for i,j in combinations(range(len(groups)), 2):
        bad = [dict(site=x, values=[y,edges[j][x]]) for x,y in edges[i].items()
               if x in edges[j] and edges[j][x] != y]
        if bad:
            minimal.append(dict(indices=[i,j], conflicts=bad, drop_first=witness([j]),
                                drop_second=witness([i])))
    counts = {}
    for name, indices in [("灵枢",range(7)), ("难经设例",range(7,9)), ("联合",range(9))]:
        feasible = 0
        for n in range(len(indices)+1):
            for subset in combinations(indices,n):
                model = witness(subset)
                covered = any(set(row["indices"]).issubset(subset) for row in minimal)
                _require(covered == (model is None), subset)
                if model is not None:
                    _require(all(model[x] == y for i in subset for x,y in edges[i].items()), subset)
                    feasible += 1
        counts[name] = dict(total=2**len(indices), feasible=feasible,
                            minimal=sum(set(m["indices"]).issubset(indices) for m in minimal))
    _require(len(groups) == 9 and len(minimal) == 18 and counts["联合"]["feasible"] == 59,
             "NJ.Routes.inventory")
    return dict(assumption="强统一试验。所选各路每一步只由当前部位唯一决定后继，传法和起处均不参与。",
                groups=groups, minimal=minimal, counts=counts,
                proofs=[_NS+"Routes."+name for name in ("joint_iff","minimal_pair","inventory","impossible","pass_iff","coverage","tally")])


def _apply(table, given):
    return [y for row in table if set(row["条件"]).issubset(given) for y in row["判断"]]


def _classes(research, lines, findings):
    classes = findings["X04.levels"]["data"]["five"]
    _require(classes == ["中风","伤寒","湿温","热病","温病"], "X04.levels")
    labels = ["伤寒分称" if k == "伤寒" else k for k in classes]
    members = {k:_item(lines[335], "伤寒总称", "列举", k) for k in labels}
    pulses = [_item(lines[336], "湿温", "阳脉", "濡弱"), _item(lines[336], "湿温", "阴脉", "小急"),
              _item(lines[336], "阳濡", "异读", "或作「浮」", "异文"),
              _item(lines[336], "热病", "浮取", "滑"), _item(lines[336], "热病", "沉取", "散涩")]
    data = findings["NJ57.attachment"]["data"]
    trials = []
    for reading in ["原读","校读"]:
        table = data[reading]["条件表"]
        for pulse in ["正文","异读"]:
            facts = {k:[k] for k in labels}
            facts["湿温"].append(pulse)
            if reading == "原读":
                facts["温病"].append("据底本断句")
            outputs = {k:_apply(table,g) for k,g in facts.items()}
            extra = ["浮之滑","沉之散涩"]
            _require(outputs["湿温"] == ["阳弱","阴小急","阳濡" if pulse == "正文" else "阳浮"]
                     and outputs["温病"] == (extra if reading == "原读" else [])
                     and outputs["热病"] == ["阴阳俱浮"] + (extra if reading == "校读" else [])
                     and not _apply(table,["伤寒总称"]), (reading,pulse))
            trials.append(dict(reading=reading, pulse=pulse, outputs=outputs))
    # 逐项以两个名录中的每一类建立见证。两项对应只扩展已有实例的类属；
    # 没有要求各见证互不相同，也不把命中多类的个案反推成两个病名等价。
    wb, = [l for l in research["locations"] if l["book"]=="温病条辨" and l["line"]==88]
    nine = {i["object"]:_item(wb,"温病","类目",i["object"]) for i in wb["items"]}
    _require(len(nine)==9 and "湿温" in nine,wb["key"])
    legacy = findings["X04.minimum"]["data"]
    _require(legacy["premises"]==["湿温对应","九类归入温病","难经湿温和温病互斥"],"X04.minimum")
    results = []
    for mask in range(8):
        active = [x for k,x in enumerate(legacy["premises"]) if mask & (1<<k)]
        initial = [("NJ",k) for k in members] + [("WB",k) for k in nine]
        n = {k:[idx] for idx,k in enumerate(members)}
        w = {k:[idx] for idx,k in enumerate(nine,start=len(members))}
        if mask & 1:
            w["湿温"].extend(n["湿温"])
        if mask & 2:
            n["温病"].extend(sorted({i for ids in w.values() for i in ids}))
        overlap = sorted(set(n["湿温"]).intersection(n["温病"]))
        conflict = bool((mask & 4) and overlap)
        _require(all(set(ids)<=set(range(len(initial))) and ids for ids in [*n.values(),*w.values()])
                 and (not mask & 1 or set(n["湿温"])<=set(w["湿温"]))
                 and (not mask & 2 or all(set(ids)<=set(n["温病"]) for ids in w.values())),
                 active)
        old, = [x for x in legacy["trials"] if x["active"]==active]
        _require(old["conflict"] == conflict,active)
        results.append(dict(active=active,conflict=conflict,overlap=overlap,
                            closure=dict(nanjing=n,wenbing=w)))
    feasible = sum(not row["conflict"] for row in results)
    _require(feasible==7 and results[-1]["conflict"],"X04.minimum")
    return dict(cases=["NJ.336.1","NJ.336.2"], members=members, pulses=pulses, variants=trials,
                later_members=nine, membership_trials=results,
                studies=["NJ57.attachment","X04.levels","X04.minimum"], feasible=feasible, total=len(results),
                proofs=[_NS+x for x in ("selected","extension","reachable","alternatives","joint_iff")])


def _weights(lines, findings, readings):
    _require(readings["NJ.249.1"]["decision"] == "未决" and
             not readings["NJ.249.1"]["preferred"], "NJ.249.1")
    loc = lines[249]
    weight = [_item(loc,"肝","重","四斤四两","待考"), _item(loc,"肝重四斤","异读","或作「二斤」","异文")]
    for site,word in [("心","十二两"),("脾","二斤三两"),("肺","三斤三两"),("肾","一斤一两")]:
        weight.append(_item(loc,site,"重",word))
    advice = [_item(lines[422],"上工","预期","肝当传脾",conditions=["见肝病"]),
              _item(lines[422],"上工","实","脾气","宜",["见肝病","知将传脾"],"先"),
              _item(lines[422],"实脾气","目的","勿受肝邪")]
    futures = findings["NJ77.forecast"]["data"]
    _require({x["时点二本病及脾"] for x in futures} == {True, False} and
             all(x["已见肝病时点"] == 1 and x["预期及脾时点"] == 2 and
                 x["上工原词"] == "實" and x["上工限定"] == "氣" for x in futures), advice)
    branches = []
    for row in findings["NJ42.weight"]["data"]:
        jin = row["肝斤"]
        weights = [jin*16+4,12,35,51,17]
        _require(row["肝心脾肺肾两"] == weights and sum(weights) == row["总两"], weight)
        branches.append(dict(liver=weights[0], total=sum(weights), later=[False,True]))
    _require([x["liver"] for x in branches] == [68,36], weight)
    return dict(case="NJ.249.1", weight=weight, unit="两", advice=advice, branches=branches,
                studies=["NJ42.weight","NJ77.forecast","X01.minimum","X02.forecast"],
                proof=_NS+"liver_models")


def _purpose(lines, findings):
    loc = lines[414]
    ids = [_item(loc,"金","平","木","宜",["木欲实"]), _item(loc,"泻火补水","目的","金得平木"),
           _item(loc,"金平木","原读","金不得平木","异文")]
    readings = findings["NJ75.adopted"]["data"]
    trials = []
    for key, goal in [("原读",False), ("校读",True)]:
        given = ["东方实","西方虚","木欲实"]
        answers = _apply(readings[key]["条件表"], given)
        _require(answers == ["金当平","肝实","肺虚","泻南火","补北水",
                            "欲令金得平木" if goal else "欲令金不得平木"], ids)
        for link in [False,True]:
            for norm in [False,True]:
                for realize in [False,True]:
                    # 见东方实，木欲实仍须方向前提。撤去对应后容许两种补值。
                    models = [[wood,actual] for wood in (False,True) for actual in (False,True)
                              if (not link or wood) and (not norm or not wood or actual)
                              and (not realize or goal == actual)]
                    _require(bool(models) != (not goal and link and norm and realize), ids)
                    trials.append(dict(reading=key, link=link, norm=norm, realize=realize, models=models))
    return dict(case="NJ.414.1", ids=ids, columns=["木欲实","已平木"], trials=trials,
                studies=["NJ75.minimum","NJ75.adopted","NJ75.outcome"])


_NJ = {
    "NJ01":"分呼吸、行度及昼夜周数，脉行与气行同指另验。",
    "NJ04":"按原浮沉、轻重和脉位分别判断。", "NJ08":"病脉、脉位及变脉依原次序分列。",
    "NJ14":"保留至数、四时和损至次序，异读分列。", "NJ16":"限所举得脉者，内外证不凭脉名互推。",
    "NJ19":"分脉位、男女和形证。", "NJ22":"保留经络起讫、支别和原计量对象。",
    "NJ27":"奇经路径和病候分列，譬喻不据为诊断。", "NJ30":"依原脏腑和营卫角色分列。",
    "NJ36":"按脏腑、左右及命门各项解释，计数须先固定口径。",
    "NJ42":"器官、长短、容量与重量分列，计量分数依本读法。",
    "NJ48":"区分正邪、虚实及病候，保留病因所指。", "NJ53":"限所列传法，位置数与实际传递数分开。",
    "NJ57":"区分病名层级、病候及取脉条件。", "NJ62":"保留五输、经脉及井荥等各自位置。",
    "NJ69":"限原补泻对象、方向和先后。", "NJ75":"区分所当、所欲及是否实现。",
    "NJ77":"预期、先实其脾气及是否传脾分列。", "NJ78":"保留施行次序与效果条件。",
}


def classify(loc, item):
    n, rel = loc["line"], item["relation"]
    result = _classify(loc, item, _NJ[loc["batch"]])
    if n == 236 and rel=="数":
        result.update(scope="计数域限定为五脏所配腑。三焦另属外腑，排除于本计数域，仍是腑。")
    if n == 249 and item["subject"] in ("肝","肝重四斤") and rel in ("重","异读"):
        result.update(domain="数量", scope="同一肝重选择同时决定肝重和五脏试算总量，叶数不变。",
                      limit="四斤四两和二斤四两均有传本，未见五脏合重以定其一。")
    elif n == 248 and rel in ("积","释值"):
        result.update(domain="数量", scope="括注所引乘式与末尾释值分列，不作为经文同层断言。")
    elif n == 310 and rel == "传":
        result.update(domain="传变", scope="限心起病设例中的相邻两站。传其子与传所胜不合为唯一传法。")
    elif n == 335 and rel == "列举":
        result.update(domain="类属", scope="伤寒总称下的一类，分称伤寒另列。并列不蕴含病例互斥。")
    elif n == 336 and rel in ("浮取","沉取","错简归属"):
        result.update(domain="症候", scope="取脉二项共用同一归属选择。校读承热病，错简说属温病。",
                      limit="")
    elif n == 336 and rel in ("阴脉","阳脉") and item["subject"] == "湿温":
        result.update(domain="症候", scope="湿温阳脉的濡与浮二选一，两读均保留阳弱与阴小急。")
    elif n == 414 and rel in ("目的","原读","平"):
        result.update(domain="治则", scope="金平木的目的随不字存删而变。目的实现和应然实现各为附加前提。")
    elif n == 422:
        result["domain"] = {"预期":"传变","知":"传变","目的":"治则","实":"治则"}.get(rel,result["domain"])
    ls_limits.classify(item,result)
    return result


def _volume(lines, findings):
    loc = lines[248]
    refs = [_item(loc,site,rel,value) for site,rel,value in [
        ("胃","受水谷","三斗五升"),("小肠","受谷","二斗四升"),("小肠","受水","六升三合合之太半"),
        ("回肠","受谷","一斗"),("回肠","受水","七升半"),("广肠","受谷","九升三合又八分之一合"),
        ("肠胃","合受水谷","九斗二升一合合之大半")]]
    parts = findings["X15.capacity"]["data"]["灵枢归并"]
    original = findings["NJ42.volume"]["data"]
    adopted = findings["X15.emended"]["data"]["adopted"]
    models = []
    for row in original:
        k = row["大半折格"]
        values = [350*24,303*24+k,175*24,93*24+3]
        _require(row["分项格"] == values and row["合计格"] == sum(values) and
                 row["正文格"]+3 == sum(values) and (values == parts) == (k == 16), refs)
        for other in original:
            gap = sum(values)-other["正文格"]
            _require(gap != 0, refs)
            models.append(dict(small=k, total=other["大半折格"], difference=gap, shared=values == parts))
    _require(parts == adopted["parts"] and sum(parts) == adopted["total"] == 22123
             and {m["difference"] for m in models} == {-1,3,7}, refs)
    return dict(ids=refs, unit="二十四分之一合", printed=models, adopted=adopted["total"],
                studies=["NJ42.volume","X15.capacity","X15.emended"],
                proofs=[_NS+"shared_amount",_NS+"joint_gap"])


def _tables(findings):
    # 递归读出每个实际的条件表位置。保留多次出现的表作为证据，不能把同表引用计为新规则。
    checked = []
    def visit(fid, path, data):
        if isinstance(data,dict) and "条件表" in data:
            table = data["条件表"]
            for example in data["逐例"]:
                _require(_apply(table,example["输入"]) == example["本表可得"], (fid,path))
            omit = retained = 0
            for row in table:
                given = row["条件"]
                _require(set(row["判断"]).issubset(_apply(table,given)), (fid,path))
                for x in given:
                    remaining = _apply(table, set(given)-{x})
                    omit += len(row["判断"])
                    retained += sum(y in remaining for y in row["判断"])
            checked.append(dict(finding=fid,path=path,rules=len(table),cases=len(data["逐例"]),
                                omissions=omit, supported_elsewhere=retained))
        elif isinstance(data,dict):
            for key,value in data.items():
                visit(fid,path+[key],value)
        elif isinstance(data,list):
            for index,value in enumerate(data):
                visit(fid,path+[index],value)
    for fid,f in findings.items():
        if fid.startswith("NJ"):
            visit(fid,[],f["data"])
    return checked


def check(research):
    lines, fs, stats = _inventory(research,"难经",_NJ,1907,classify)
    readings = {x["id"]:x for x in research["readings"]}
    classes = _classes(research,lines,fs)
    volume = _volume(lines,fs)
    transfer = _transfer(research,lines,fs)
    bindings, circulation = _binding_checks(research,lines,fs,volume,transfer,classes)
    return dict(batches=stats, bindings=bindings, circulation=circulation, classes=classes,
                wording=_wording(lines),
                organ_counts=_organ_counts(lines,fs),pulse_cases=_pulse_evidence(lines,fs),
                water_reading=_water_check(lines[250],fs),original_cases=_alternates(lines,original_binding),
                original_models=_original_models(research,lines),
                liver=_weights(lines,fs,readings),
                volume=volume, purpose=_purpose(lines,fs), tables=_tables(fs),
                transfer=transfer)


def math_binding(loc, item):
    out = _common_math(loc,item)
    args = out.get("bind",{})
    n,key = loc["line"],loc["batch"]
    s,r,v,m = (item[k] for k in ("subject","relation","object","mode"))
    if n==149 and r in ("各长","合长","六脉合长"):
        args.update(factor=6 if s.startswith(("手三","足三")) else 2,
                    role="per_member" if r=="各长" else "total")
    if r in ("循行","路径","朝于","多行","交贯","行","营于"):
        args.update(path_subject=s,segment=v)
    if r in ("当归","生","替作","造成","反实","反补","显现","取气于","置气于","加重","断句","必依"):
        args.update(source=s, relation=r, target=v)
    if r=="每部深浅":
        args.update(level=v,depth={"浮":1,"中":2,"沉":3}[v])
    if r=="叶数" and v=="两大组":
        args.update(group_count=2)
    if n==236 and r=="数" and s=="配属五脏之腑":
        _require(item["exceptions"]==["三焦"] and "三焦亦是一府，然不屬於五藏" in item["quote"],item["id"])
        args.pop("exclude")
        args.pop("require_negative_evidence")
        args.update(domain="腑",restrict_to="配属五脏",excluded_members=["三焦"])
        out.update(exceptions=[],basis="三十九难明载三焦亦是一府，然不属于五脏。例外修饰所计集合，不能要求另证三焦不存在。")
    if n==230 and r=="数" and s=="腑":
        args.update(domain="腑",included_members=["三焦"])
    if n==234 and r=="数" and s=="脏":
        args.update(domain="脏",included_members=["命门"])
    if n == 335 and s == "伤寒总称":
        members = [x for x in loc["items"] if x["subject"] == s]
        _joint(out,members,"count" if r=="分类数" else "member")
        args.update(parent=s, cardinality=5, disjointness="unspecified")
        if r=="列举":
            out.update(predicate="listed_subclass",quantifier="definition")
            args.update(child=v)
    elif n == 336 and r in ("阳脉","阴脉","阴阳脉","浮取","沉取"):
        args.update(disease=s, findings=list(v.removeprefix("俱")), division=r)
        if s=="湿温" and r=="阳脉":
            args.update(variants=[["濡","弱"],["浮","弱"]],selected=0)
        if r in ("浮取","沉取"):
            args.update(owners=["温病","热病"],selected=1)
            _joint(out,[x for x in loc["items"] if x["relation"] in ("浮取","沉取")],
                   "superficial" if r=="浮取" else "deep")
    elif n == 336 and s=="阳濡" and m=="异文":
        args.update(disease="湿温",division="阳脉",findings=["浮","弱"])
    elif n == 310 and r=="传":
        rows = [u for u in loc["items"] if u["start"]==item["start"] and u["relation"]=="传"]
        index = next(j for j,u in enumerate(rows) if u["id"]==item["id"])
        _require(len(rows)==5 and rows[0]["object"] in ("肺","脾"),item["id"])
        args.update(origin="心",from_site=s.removesuffix("病"), to_site=v, transition=index+1,
                    path_kind="overcomes" if rows[0]["object"]=="肺" else "nourishes")
        _joint(out,rows,"step")
    elif n==310 and r=="计数":
        args.update(origin="心",positions=7,transitions=6,last="肺",include_origin=True)
    elif n==249 and (s,r) in (("肝","重"),("肝重四斤","异读")):
        args.update(site="肝", alternatives=[_measure("四斤四两"),_measure("二斤四两")],
                    selected="unresolved", branch=1 if m=="异文" else 0)
    elif n==248 and r=="积" and "乘" in s:
        args["factors"]=s.split("乘")
    elif n==248 and r in ("受水","合受水谷") and "半" in v and s in ("小肠","肠胃"):
        whole = 63 if s=="小肠" else 921
        args.update(alternatives=[_ratio(whole+Fraction(x,24),"capacity","he") for x in (12,16)],
                    fraction="small_bowel" if s=="小肠" else "total")
        if s=="肠胃":
            args["emended"]=_ratio(Fraction(22123,24),"capacity","he")
    elif n==414 and r in ("平","泻","补"):
        args.update(action=r, agent=s,target=v)
    elif n==414 and r in ("目的","原读"):
        args.update(agent="金",target="木",action="平",desired=r=="目的",
                    reading="original" if r=="原读" else "adopted")
        out["strength"]="purpose"
    elif n==418 and r in ("补","泻"):
        rows = [x for x in loc["items"] if x["subject"]==s]
        _require([x["relation"] for x in rows]==["补","泻"],item["id"])
        args.update(deficient=s[0],excess=s[3],ordinal=1 if r=="补" else 2)
        out["time"] = dict(op="before",first="补"+s[0],second="泻"+s[3],scope="episode")
        _joint(out,rows,"step")
    elif n==422 and r in ("预期","实","目的","专治","知"):
        args.update(origin="肝",observer="中工" if s=="中工" else "上工")
        if s!="中工":
            args["anticipated_site"]="脾"
            if r=="实":
                args.update(action="实",target="脾",qualifier="气")
                out["time"]=dict(op="before",first="实其脾气",second="预期及脾",scope="course")
            elif r=="目的":
                args.update(aim="受肝邪",desired=False)
        if r in ("预期","实","目的"):
            _joint(out,[x for x in loc["items"] if x["relation"] in ("预期","实","目的")],
                   {"预期":"forecast","实":"advice","目的":"goal"}[r])
    elif key=="NJ16" and m=="设例" and s.endswith("脉"):
        rows = [u for u in loc["items"] if u["mode"]=="设例" and u["subject"].removeprefix("所得")==s.removeprefix("所得")]
        args["pulse_of"]=s.removeprefix("所得").removesuffix("脉")
        _joint(out,rows,"diagnosis" if r=="归属" else "sign")
    elif key=="NJ48" and s=="心病" and m=="设例" and item["conditions"]:
        args["cause"]=item["conditions"][0]
        rows=[u for u in loc["items"] if u["mode"]=="设例" and u["subject"]==s and u["conditions"]==item["conditions"]]
        _joint(out,rows,"sign")
    elif key=="NJ08" and m=="设例" and r in ("干","自干"):
        args.update(source=s.removesuffix("邪"),target=v,self_affection=r=="自干")
    elif r=="至数" and m=="设例":
        if match := re.fullmatch("一呼一吸各(.)至",v):
            args.update(exhale=_number(match[1]),inhale=_number(match[1]))
        elif v in ("再呼一至","再吸一至","呼吸再方一至"):
            args.update(pulses=1, span=2, phase={"再呼一至":"expire","再吸一至":"inspire",
                                                   "呼吸再方一至":"cycle"}[v])
    elif r in ("传","当传","传与","受还","欲还","传向","归责","干"):
        args.update(source=s,target=v,movement=r)
    elif r in ("藏","所主","声","色","臭","味","液","取象","通","所应"):
        args.update(entity=s,attribute=r,value=v)
    _special(loc,item,out,args)
    _scope_bindings(loc,item,out,args)
    ls_limits.apply(loc,item,out,args)
    if item["time"] or out.get("time"):
        out["time_role"]=_time_role(loc,item,out)
    if args:
        out["bind"] = args
    return out


def _binding_checks(research, lines, findings, volume, transfer, classes):
    index, stats = _binding_index(lines, math_binding)
    for label,ident in classes["members"].items():
        sub = index[ident]
        _require(sub["predicate"]=="listed_subclass" and
                 sub["bind"]["parent"]=="伤寒总称" and sub["bind"]["child"]==label and
                 sub["bind"]["disjointness"]=="unspecified",ident)
    for g in transfer["groups"][-2:]:
        for n,ident in enumerate(g["evidence"]):
            a = index[ident]["bind"]
            _require(index[ident]["quantifier"]=="instance" and
                     (a["from_site"],a["to_site"],a["transition"])==(g["path"][n],g["path"][n+1],n+1),ident)
    *parts,printed = [_read_quantity(index,x,"he")*24 for x in volume["ids"]]
    _require(sum(parts)==volume["adopted"] and sum(parts)-printed==3,"X15.emended")
    # X07 同量纲数值核验，仍保留脉与气两种主语。不将营卫的一周代入脉行五十度。
    ls = {l["line"]:l for l in research["locations"]
          if l["book"]=="灵枢" and l["line"] in (2348,2357)}
    other = {i["id"]:ls_binding(l,i) for l in ls.values() for i in l["items"]}
    def lengths(line, records):
        return [i["id"] for i in line["items"]
                if records[i["id"]].get("bind",{}).get("role")=="total"]
    left,right = lengths(ls[2357],other),lengths(lines[149],index)
    sections = findings["X07.length"]["data"]["sections_cun"]
    _require(len(left)==len(right)==len(sections)==6,"X07.length")
    for a,b,n in zip(left,right,sections):
        _require(_read_quantity(other,a,"fen")==_read_quantity(index,b,"fen")==n*10,(a,b))
    qi=_item(ls[2348],"气","循行","六寸",time="一息")
    vessel=_item(lines[5],"脉","行度","六寸",time="呼吸定息")
    _require(_read_quantity(other,qi,"fen")==_read_quantity(index,vessel,"fen")==60
             and 270*6==sum(sections) and 13500*6==50*sum(sections),"X07.reference")
    return stats,dict(studies=["X07.length","X07.reference"], sections_cun=sections,
                      section_ids=list(map(list,zip(left,right))),qi=qi,vessel=vessel,per_breath_cun=6,
                      per_circuit_breaths=270,identity_models=[True,False])


def _organ_counts(lines, findings):
    earlier = _item(lines[230],"腑","数","六",conditions=["计入三焦"])
    included = _item(lines[236],"三焦","归属","腑")
    unpaired = _item(lines[236],"三焦","归属","五脏","否定")
    row, = [i for i in lines[236]["items"] if i["subject"]=="配属五脏之腑"]
    selected = math_binding(lines[236],row)
    data = findings["NJ36.six"]["data"]["计数"]
    wide = data["三十八难腑"]
    narrow = [s for s in wide if s not in selected["bind"]["excluded_members"]]
    _require(len(set(wide))==6 and not selected["exceptions"] and
             narrow==data["三十九难所配腑"] and len(narrow)==selected["bind"]["quantity"]["numerator"],
             row["id"])
    claim = _item(lines[214],"诸腑","皆为","清净之腑","否定")
    offices = findings["NJ30.offices"]["data"]["条件表"][:5]
    domain = [x["条件"][0] for x in offices]
    clear = [x["条件"][0] for x in offices if x["判断"][0]=="清净"]
    _require(domain==math_binding(lines[214],lines[214]["items"][0])["bind"]["domain"]
             and set(domain)==set(narrow) and clear==["胆"],claim)
    return dict(ids=[earlier,included,unpaired,row["id"]],all_fu=wide,paired_fu=narrow,
                rejection=dict(claim=claim,domain=domain,clear=clear,study="NJ30.offices",
                               proofs=[_NS+x for x in ("not_all_iff","both_roles")]),
                premise="三焦是腑，未配属五脏。取计数域之差，不从其他病程抹去三焦。",
                studies=["NJ36.six","NJ36.paired"],
                proofs=["MedicalHarness.Studies.NJ36.counted","MedicalHarness.Studies.NJ36.fixed"])


def original_binding(loc,item):
    k=item["id"]
    def change(case,raw,note,**fields):
        return _variant(loc,item,math_binding,case,raw,fields,note)
    if k=="NJ04.3@5":
        return change("NJ.17.1","脾受穀氣","以括外谷气为宾语，味是另一读法。",object="谷气")
    if k=="NJ08.15@3":
        return change("NJ.57.1","其心肺氣","心肺气与心肺脉仅在本项分读。",object="心肺气绝于外")
    if k in ("NJ14.3@4","NJ14.3@10"):
        return change("NJ.68.2","五至曰困","首问两处均依括外困，后问各五至的判断独立。",object="困")
    if k=="NJ14.3@11":
        return change("NJ.68.1","四乎一至","乎按原字存疑，不能仅凭该字确定呼数。",
                      conditions=["四乎一至"],predicate="textual_reading",
                      bind=dict(grade="命绝",span_numeral=4,beats=1,token="乎",
                                unresolved_slots={"unit":{"type":"counting_unit","value":None,
                                    "candidates":["呼","语气字而省单位"],"closed":False}}))
    if k=="NJ14.10@4":
        return change("NJ.73.1","呼吸再，至，名曰無魂","依本地括注的再呼再吸合一至，采用支依本义分别计再呼一至、再吸一至。",
                      subject="病者",conditions=["再呼再吸共一至"],bind=dict(span=2,unit="breath_cycle",beats=1,grade="无魂"))
    if k=="NJ16.27@7":
        return change("NJ.126.1","脈伏結者，外無痼疾","本例取伏结，末句不浮结不随之改变。",
                      object="脉伏结而外无痼疾")
    if k=="NJ30.16@23":
        return change("NJ.206.1","其味鹼","保留原字所记碱，采用支依本义读咸。",object="碱")
    if k in ("NJ36.7@8","NJ36.7@11"):
        return change("NJ.224.1","故曰關（或作「格」","同案切换阴盛、阳盛两项。阴阳俱盛的关格保持不变。",
                      object="关" if k.endswith("@8") else "格")
    if k in ("NJ36.22@1","NJ36.23@7"):
        # 题中的“两叶”和答辞同案。校读案定位答辞，不是假定另有两份书证。
        _require("兩葉" in item["quote"],k)
        return dict(object="两叶",bind=dict(site="肝",count=2,partition="unspecified"),
                    basis="NJ.244.1，四十一难问、答均作两叶，未明所计是否大分，不预置与四十二难同一口径。")
    if k=="NJ42.5@17":
        return change("NJ.250.1","水六升三合三合之大半","保留第二个三，以三合为大半的基量。大半按三分之二试算。",
                      object="六升三合三合之大半")
    if k=="NJ53.3@2":
        path,ids=_explicit_path(loc)
        return change("NJ.309.1","假令心病傳肺","七传为传法称名，心起设例明列五次、六位。正文到返心为止，不计注文的再传肺。",
                      object="五次传递，连起点六位",predicate="path_count",quantifier="definition",
                      conditions=["心起传所胜设例"],
                      bind=dict(path_kind="overcomes",explicit_path=path,transitions=len(ids),
                                positions=len(path),named_number=7,include_origin=True,
                                unresolved_slots={"seven":{"type":"counting_basis","value":None,
                                  "candidates":["位置","传递次数","次传异说不定数"],"closed":False}}))
    if k=="NJ53.3@10":
        return change("NJ.309.1","一藏不再傷","底本为不再伤，不能直接替成不堪再伤。",conditions=["一脏不再伤"])
    return {}


def _explicit_path(loc):
    steps=[x for x in loc["items"] if x["mode"]=="设例" and x["relation"]=="传"
           and "假令心病傳肺" in x["quote"]]
    _require(len(steps)==5 and "七傳者，傳其所勝也" in loc["text"],loc["key"])
    path=[steps[0]["subject"].removesuffix("病")]+[x["object"] for x in steps]
    _require(all(x["subject"]==path[j]+"病" for j,x in enumerate(steps)),loc["key"])
    return path,[x["id"] for x in steps]


def _special(loc,i,out,args):
    n,k = loc["line"],i["id"]
    s,r,v = (i[x] for x in ("subject","relation","object"))
    if k=="NJ53.3@1":
        path,_=_explicit_path(loc)
        args.update(named_number=7,path_kind="overcomes",example=dict(origin=path[0],
                    path=path,transitions=len(path)-1,positions=len(path),explicit_only=True))
        out.update(quantifier="definition",basis="七传为传法名。仅本段心起假令明列五次传递，不能把五或七次当成每例必有步数。")
    if k=="NJ53.3@2":
        out.update(predicate="path_count",quantifier="definition",conditions=["心起传所胜设例"],
                   basis="NJ.309.1 含起点计七位，第六次再传肺为注家续推。")
        args.update(named_number=7,path_kind="overcomes",explicit_transitions=5,
                    supplied_transitions=1,counting_basis="positions")
    if i["mode"]=="设例" and s=="脉" and r=="当见":
        _require(len(i["conditions"])==1 and i["conditions"][0].startswith("色"),k)
        args.update(appearance=i["conditions"][0][1:],expected_pulse=list(v),joint_qualities=True)
        out.update(predicate="pulse",strength="expected",quantifier="instance")
    if s=="心肺与大小肠" and r=="距离":
        args.update(first_group=["心","肺"],second_group=["大肠","小肠"],distance="far",scale="qualitative")
    if i["mode"]=="设例" and r=="当平" and s=="金" and v=="木":
        args.update(agent="金",effect="平",target="木",actual="unspecified")
        out.update(guard=["and","肝实","肺虚"],strength="expected",
                   basis="八十一难假令肝实而肺虚，以金平木为应知的制约关系，不断为已经实现。")
    if n==213 and s=="诸腑":
        out.update(attribution="quoted",attributed_to="三十五难问者",
                   basis="问辞所据，答辞另辨清净的所指，不能把所问当作已采纳判断。")
        args.update(source_role="question_premise",collection=s,attribute=v)
    if n==214 and s=="诸腑" and r=="皆为":
        out.update(predicate="universal_property",quantifier="unspecified",
                   basis="三十五难非也否定的是皆为清净之腑。胆为清净之腑仍可成立。")
        args.update(quantified="all",negative_scope="outside_quantifier",
                    domain=["小肠","大肠","胃","胆","膀胱"],property="清净之腑")
    if i["mode"]=="异文" and r=="层次":
        args.update(change="text_layer",anchor=s,versions=["注文","正文"])
    if i["mode"]=="异文" and r=="异读":
        candidate = re.search("「([^」]+)」",v)
        if v.startswith("或无"):
            args.update(change="omission",anchor=s,omitted=candidate[1] if candidate else s)
        elif v.startswith("或作「") and candidate:
            args.update(change="substitution",anchor=s,variant=candidate[1])
            if "下同" in v:
                args["continues"]=True
            if "倒" in v:
                args["paired_swap"]=True
        elif v.startswith("或曰"):
            args.update(change="proposed_substitution",anchor="七",variant="次")
        else:
            args.update(change="alternate_reading",anchor=s,variant=v)
    if n==336 and r=="错简归属":
        args.update(candidate_owner="温病",alternatives_to_attribute=["浮取滑","沉取散涩"],adopted=False)
    if n==68 and r=="名为":
        if m:=re.fullmatch("([一二三四])呼([一二三四五六])至",i["conditions"][0]):
            args.update(respiratory_phase="expire",breaths=_number(m[1]),beats=_number(m[2]),
                        level=v,direction="rate_to_grade")
            out.update(quantifier="definition",predicate="pulse_rate_grade")
    if n==75 and s=="再呼一至且再吸一至":
        args.update(span=2,unit="breath_cycle",beats=2,exhale=1,inhale=1)
        out.update(subject="病者",conditions=["再呼一至","再吸一至"],
                   basis="NJ.73.1 无魂承再呼一至、再吸一至两项，合为两息再动。")
    if n in (74,75) and re.fullmatch("各[一二三四五六]至",s):
        beats=_number(s[1])
        args.update(respiratory_phase="both",exhale=beats,inhale=beats)
        out.update(conditions=[f"一呼{s[1]}至",f"一吸{s[1]}至",*i["conditions"]],
                   basis="十四难本答的各至要求同一次观察中的一呼与一吸各具所列至数。")
    if 102<=n<=106 and s.startswith("所得") and s.endswith("脉"):
        pulse=s[2:]
        signs = [x for x in loc["items"] if x["subject"]==pulse and x["mode"]=="设例"
                 and x["relation"] in ("外证","内证","病候")]
        missing = i["mode"]=="否定"
        _require(i["conditions"]==(["明确无上述证"] if missing else ["有上述证"]) and signs,k)
        terms = [x["object"] for x in signs]
        args.update(pulse_of=pulse[:-1], required_signs=terms, present=not missing,
                    match="all", evidence_scope="same_examination")
        guard = [["not",x] for x in terms] if missing else terms
        out.update(predicate="diagnosis",quantifier="instance",guard=["and","得"+pulse,*guard],
                   basis="十六难有是与无是限同一假令得脉例。按 NJ16.verdict 逐项明示有或无，缺证不作无。")
        _joint(out,[x for x in loc["items"] if x in signs or x["subject"]==s],"diagnosis")
    if 102<=n<=106 and i["mode"]=="设例" and r in ("外证","内证","病候"):
        group=[u for u in loc["items"] if (u["mode"]=="设例" and u["subject"]==s and u["relation"] in
               ("外证","内证","病候")) or u["subject"]=="所得"+s]
        _joint(out,group,"sign")
    if 110<=n<=114 and r in ("应见","结果"):
        prefix = {110:["闭目不欲见人"],111:["开目而渴","心下牢"],112:["吐血","鼽衄血"],
                  113:["谵言妄语"],114:["大腹而泄"]}[n]
        args.update(signs=prefix,assessment="expected" if r=="应见" else "adverse")
        out.update(subject="病者",conditions=prefix+i["conditions"],quantifier="forall",
                   strength="expected",basis="十七难各按本句病候。应见是预期，反脉与兼证须按原列同给才得死候。")
    if n==122 and r=="程度":
        out.update(conditions=["得肺脉结",*i["conditions"]],
                   basis="右胁积气须得肺脉结，方按结甚、结微分支。")
    if n==126 and i["mode"]=="设例":
        parts={"脉结伏而内无积聚":("结伏","积聚","内"),"脉伏结而外无痼疾":("伏结","痼疾","外"),
               "脉浮结而外无痼疾":("浮结","痼疾","外"),"积聚而脉不结伏":("结伏","积聚","内"),
               "痼疾而脉不浮结":("浮结","痼疾","外")}
        if v in parts:
            pulse,sign,site = parts[v]
            args.update(pulse=pulse,sign=sign,site=site,pulse_present=v.startswith("脉"),
                        sign_present=not v.startswith("脉"))
    if n==250 and s=="小肠" and r=="盛水":
        base=3 if v=="六升三合三合之大半" else 1
        args.update(whole_he=63, fraction_base_he=base, fraction=[2,3],
                    quantity=_ratio(63+base*Fraction(2,3),"capacity","he"))
    if 322<=n<=326:
        _accumulation(loc,i,out,args)
    if n==336 and r in ("阳脉","阴脉","阴阳脉","浮取","沉取"):
        out["quantifier"]="definition"
    if n==338 and s in ("阳虚阴盛","阳盛阴虚"):
        out.update(subject="病者",quantifier="forall")

        args.update(yang="deficient" if s=="阳虚阴盛" else "excess",
                    yin="excess" if s=="阳虚阴盛" else "deficient",exposure=i["conditions"][0])
        sweating=i["conditions"]==["汗出"]
        args.update(disease="伤寒总称",axis="表里",reading_scope="五十八难汗下",
                    interpretation="表病里和" if s=="阳虚阴盛" else "里病表和",
                    exposure_kind="induced" if sweating else "purgation",
                    literal_conditions=[s[:2],s[2:],*i["conditions"]])
        out.update(conditions=["伤寒总称",s[:2],s[2:],*(["已发汗"] if sweating else []),*i["conditions"]],
                   basis="五十八难承伤寒汗下之问。依本义、经释，阴阳在此指表里，汗出取施汗后汗出。六难同名脉诊不代本证。")
    if n==418 and r in ("补","泻"):
        out.update(subject="病者",conditions=[s[:3],s[3:]],basis="七十六难两支分别要求一方不足且另一方有余。")
    if n==426 and r=="取法" and s=="不得气者":
        out.update(conditions=["初候不得气"],basis="七十八难初候未得气，才分候。")
    if n==426 and s=="仍不得气":
        out.update(conditions=["初候不得气","已分候","分候仍不得气"],
                   basis="NJ.426.1 两次观察分列，初候未得气不足以推出末句。")


def _accumulation(loc,i,out,args):
    """五十六难每例以所传、当传、欲还的三部位绑定，意向不改作实传。"""
    relevant=["传","当传","适王","受邪","欲还","受还","据传变定时"]
    rows = [x for x in loc["items"] if x["relation"] in relevant or x["object"]=="留结为积"]
    if i not in rows:
        return
    incoming, projected, period, refusal, returning, refused, end, dated = rows
    source, origin, next_site = incoming["subject"][:-1],incoming["object"],projected["object"]
    season = period["object"]
    _require(projected["subject"]==returning["subject"]==end["subject"]==origin+"病"
             and returning["object"]==refused["subject"]==source and period["subject"]==next_site
             and refusal["subject"]==next_site and refusal["mode"]==refused["mode"]=="否定"
             and dated["object"].startswith(season), i["id"])
    args.update(source_site=source,current_site=origin,expected_site=next_site,season=season,
                stems=list(dated["object"][len(season):]), accumulation=dated["subject"])
    role=["incoming","anticipated","season","blocked","return_intent","return_blocked","result","date"][rows.index(i)]
    _joint(out,rows,role)
    if i==projected:
        out.update(strength="forecast")
    if i==returning:
        out.update(strength="purpose")
    if i!=incoming and i!=period:
        inputs=[source+"病传"+origin]
        if i in (refusal,returning,refused,end,dated):
            inputs += [origin+"当传"+next_site,next_site+season+"适王"]
        if i in (returning,refused,end,dated):
            inputs += [next_site+"不受"+origin+"病"]
        if i in (refused,end,dated):
            inputs += [origin+"欲还"+source]
        if i in (end,dated):
            inputs += [source+"不受还"]
        if i==dated:
            inputs += [origin+"病留结为积"]
        out.update(conditions=inputs,
                   basis="五十六难此积的释例从来传起，后项保留已给的传向、当令与拒受条件。")


def _pulse_evidence(lines, findings):
    groups=[]
    for line,legacy in enumerate(findings["NJ16.patterns"]["data"]["正文"],102):
        loc=lines[line]
        positive,negative=[i for i in loc["items"] if i["relation"]=="归属"]
        a,b=[math_binding(loc,i) for i in (positive,negative)]
        signs=a["bind"]["required_signs"]
        # 只对齐本题表中的「有动气」和省去有字的同处记录，足胫一处保留原句的而。
        old=[t.replace("有动气","动气").replace("足胫寒逆","足胫寒而逆") for t in signs]
        pulse="得"+legacy[0]
        _require(legacy[1:]==old and a["guard"]==["and",pulse,*signs] and
                 b["guard"]==["and",pulse,*[["not",v] for v in signs]] and
                 a["quantifier"]==b["quantifier"]=="instance",loc["key"])
        def result(seen,denied,pulse=pulse,signs=signs):
            if pulse not in seen:
                return None
            if set(signs)<=seen:
                return True
            if set(signs)<=denied:
                return False
            return None
        complete={pulse,*signs}
        _require(result(complete,set()) is True and result({pulse},set(signs)) is False and
                 all(result(complete-{v},set()) is None and
                     result({pulse},set(signs)-{v}) is None for v in signs),loc["key"])
        groups.append(dict(pulse=pulse, positive=positive["id"],negative=negative["id"],signs=signs,
                           unknown_if_omitted=2*len(signs)))
    _require(len(groups)==5,"NJ16.patterns")
    return dict(study="NJ16.patterns",groups=groups,
                proofs=[_NS+x for x in ("pulse_yes","pulse_no","pulse_pending")])


def _water_check(loc,findings):
    it,=[i for i in loc["items"] if i["subject"]=="小肠" and i["relation"]=="盛水"]
    orig=original_binding(loc,it)["bind"]["quantity"]
    adopted=math_binding(loc,it)["bind"]["quantity"]
    old,=[d for d in findings["NJ42.rearWater"]["data"] if d["大半折格"]==16]
    values=[Fraction(q["numerator"],q["denominator"])*24 for q in (orig,adopted)]
    _require(values==[old["三合另加三合之大半所计水格"],old["三合另加一合之大半所计水格"]]
             and values[0]-values[1]==32,it["id"])
    return dict(id=it["id"],reading="NJ.250.1",assumptions="以大半为三分之二，一合计二十四格。",
                original=int(values[0]),adopted=int(values[1]),study="NJ42.rearWater",
                proofs=[_NS+x for x in ("water_matches","selected_water")])


def _original_models(research,lines):
    case={x["id"]:x for x in research["readings"]}
    i,=[i for i in lines[310]["items"] if i["relation"]=="计数"]
    first=original_binding(lines[310],i)["bind"]
    adopted=math_binding(lines[310],i)["bind"]
    _require(case["NJ.309.1"]["sources"] and first["explicit_path"]==["心","肺","肝","脾","肾","心"]
             and first["named_number"]==7 and first["positions"]==6 and first["transitions"]==5
             and adopted["positions"]==7 and adopted["transitions"]==6,i["id"])
    step=dict(zip(first["explicit_path"],first["explicit_path"][1:]))
    visits=list(first["explicit_path"])
    branches=[]
    for n in range(5,8):
        if n>5:
            visits.append(step[visits[-1]])
        branches.append(dict(path=list(visits),transitions=n,positions=n+1,supplied=n-5))
    _require(branches[1]["path"][-1]=="肺" and branches[2]["path"][-1]=="肝","NJ.309.1")
    other,=[x for x in lines[68]["items"] if x["id"]=="NJ14.3@11"]
    raw=original_binding(lines[68],other)
    fixed=math_binding(lines[68],other)["bind"]
    _require(case["NJ.68.1"]["sources"] and raw["predicate"]=="textual_reading" and
             raw["bind"]["token"]=="乎" and fixed["breaths"]==4 and fixed["beats"]==1,other["id"])
    explicit,evidence=_explicit_path(lines[310])
    _require(i["layer"]=="注文" and i["speaker"]=="难经经释" and
             explicit==first["explicit_path"] and lines[310]["items"][0]["layer"]=="正文","NJ.309.1")
    return dict(counter=dict(id=i["id"],definition=lines[310]["items"][0]["id"],example=evidence,
                             reading="NJ.309.1",label_count=7,branches=branches),
                undecoded=dict(id=other["id"],reading="NJ.68.1",slots=raw["bind"]["unresolved_slots"]),
                proofs=[_NS+"Original."+n for n in ("example_path","open_end","count_iff","unit_needed")])


def _scope_bindings(loc,i,out,args):
    key=loc["key"]
    pos=int(i["id"].split("@")[1])
    if key=="NJ08.18" and pos in (2,3,4):
        colors=[u["conditions"][0].removeprefix("色") for u in loc["items"][4:9]]
        _require(colors==list("青赤黄白黑"),key)
        out.update(quantifier="forall",strength="actual" if pos==2 else "expected",
                   basis="十三难说各色所见处在面，未指一人同刻五色齐见。寸口、尺内是应相应之处，不能据此补实测脉。")
        args.update(domain="五色",members=colors,distribution="each",direction="color_to_site",
                    concurrent_required=False)
    elif key=="NJ14.9" and pos in (1,15):
        out.update(basis="十四难不大不小为同次脉形两项均明否的合称，不等于未记大小。二至与五至条件各别。")
        args.update(excluded_qualities=["大","小"],same_observation=True,compound="不大不小")
    elif key=="NJ14.27" and pos==6:
        out.update(basis="十五难不上不下为秋脉所述，尚须如循鸡羽。不作未下药，也不以三焦部位释此处。")
        args.update(quality="不上不下",examination="秋脉")
    elif key=="NJ16.25" and pos==1:
        out.update(guard=["and","右胁积气",["not","得肺脉"]],
                   basis="十八难肺脉虽不见承诊不得肺脉，须有明确诊察结论。右手脉当沉伏是所期，未据此否定肺病。")
        args.update(negated_observation="得肺脉",examined=True)
    elif key=="NJ19.11" and pos in (1,2):
        out.update(basis="二十一难形病、脉病两句是问中引经。答辞只释前者，不将脉不病当作全然无病。")
        args.update(quoted_contrast=True,answer_ref="NJ19.12@1" if pos==1 else None)
    elif key=="NJ48.25" and pos==2:
        out.update(guard=["and","欲温",["not","欲见人"]],
                   basis="五十一难不欲得见人之得有脱字异文，否定欲见人。未见到人不能代不欲见人。")
        args.update(negated_observation="欲见人")
    elif key=="NJ53.16" and pos==5:
        out.update(basis="五十六难贲豚或上或下无时。上下是行向，时无定，不限定同刻同见或固定周期。")
        args.update(directions=["上","下"],fixed_interval=None,same_instant_required=False)
    elif key=="NJ01.10" and pos in (2,3,10,11):
        out.update(strength="expected",basis="三难脉当见所列为本位常候，实测可过或不及。")
        args.update(comparison="reference",site="关前" if pos<10 else "关后")
    elif key=="NJ04.9" and 14<=pos<=21:
        out["quantifier"]="definition"
        args.update(examination="同次寸口候脉",combination=i["subject"])
        if pos in (17,21):
            out.update(time=dict(op="occasional",scope="examination",period=None),
                       basis="时一沉、时一浮保留同次候脉内的偶见，不指定间隔，也不要求主候同一刻兼见。")
            args.update(quality=i["object"][-1],temporal_mode="occasional",same_instant_required=False)
        else:
            args.update(qualities=list(i["object"]),temporal_mode="principal")
        if pos in (16,17,20,21):
            begin=16 if pos<=17 else 20
            _joint(out,loc["items"][begin-1:begin+1],"principal" if pos==begin else "occasional")
    elif key=="NJ16.27" and pos in (1,2):
        out.update(quantifier="definition",basis="十八难结脉须来去时一止且无常数，不能据一次停止补定周期。")
        args.update(irregular=True,fixed_interval=None)
        if pos==1:
            out["time"]=dict(op="occasional",scope="examination",period=None)
        _joint(out,loc["items"][:2],"interruption" if pos==1 else "frequency")
    elif i["id"] in ("NJ14.9@12","NJ14.10@2","NJ14.10@5"):
        out.update(strength="expected",basis="十四难当困、犹当着床、当死均记所期，不作已发生。")
    elif key=="NJ14.11" and pos in (1,2,3,6,7):
        upper=pos<=2
        guard=["and","上部有脉",["not","下部有脉"]] if upper else ["and",["not","上部有脉"],"下部有脉"]
        if pos==2:
            guard.append(["not","吐"])
        out.update(subject="病者",guard=guard,quantifier="forall",
                   basis="十四难上、下部脉有无均取明证。当吐据经释及纪氏读吐证预期，不吐另须阴性证据。")
        args.update(upper_pulse=upper,lower_pulse=not upper)
        if pos in (1,2,3):
            out.update(strength="expected")
        if pos==1:
            out["object"]="吐"
            args.update(consequent="吐",reading="吐证",alternative="治法")
    elif i["id"]=="NJ69.3@3":
        out.update(basis="六十九难当先补然后泻为处置次序，不能先要求本次已经补泻。")
        args.update(order_type="prescribed",performed="unspecified")
    elif key=="NJ78.12" and 3<=pos<=9:
        args.update(case_domain="hypothetical",case_origin="肝实肺虚" if pos<=6 else "肺实肝虚微少气")
        if pos in (3,4,5,6):
            out.update(conditions=["肝实","肺虚"],quantifier="instance",
                       basis="八十一难假令肝实而肺虚内的五行配属和当更相平同受本例约束。")
        elif pos==9:
            out.update(conditions=["肺实","肝虚微少气","不补其肝","反重实其肺"],quantifier="instance",
                       basis="此者承第二个假令的误治，不由中工称谓径推该项损害。")
    if 102<=loc["line"]<=106 and i["relation"]=="归属" and i["subject"].startswith("所得"):
        args["case_domain"]="hypothetical"
    if i["mode"]=="设例" and key.startswith("NJ48.") and "當" in i["quote"] and (
            pos==1 or i["object"].startswith("当")):
        out["strength"]="expected"


def _wording(lines):
    from global_math import contextualize, normal_forms, proposition

    by_key={l["key"]:l for l in lines.values()}
    def get(k):
        loc,n=k.split("@")
        l=by_key[loc]
        i=l["items"][int(n)-1]
        return proposition(l,i,classify(l,i),contextualize(l,i,{}))
    rows=[]
    for k,condition,not_seen in (("NJ16.25@1","右胁积气","得肺脉"),("NJ48.25@2","欲温","欲见人")):
        f=get(k)
        branches=normal_forms(f["when"])
        _require(branches==[[(condition,True),(not_seen,False)]],k)
        for val in (True,None,False):
            given={condition:True,not_seen:val}
            applies=any(all(given.get(x) is positive for x,positive in c) for c in branches)
            _require(applies==(val is False),(k,given))
            rows.append(dict(id=k,given=given,applies=applies))
    _require(get("NJ16.25@1")["strength"]=="expected" and
             get("NJ19.12@2")["mode"]=="否定" and get("NJ19.12@2")["object"][1]=="全然无病","不见与非无病")
    for k in ("NJ14.9@1","NJ14.9@15"):
        f=get(k)
        _require("不大不小" in f["when"] and f["args"]["excluded_qualities"]==["大","小"],k)
    _require(get("NJ14.27@6")["when"]==["and","不上不下","如循鸡羽"],"秋脉合词")
    a=get("NJ53.16@5")["args"]
    _require(a["alternatives"]==["贲豚上行","贲豚下行"] and a["choice_op"]=="any" and
             not a["exclusive"] and a["fixed_interval"] is None and not a["same_instant_required"],"贲豚无时")
    return dict(tests=rows,alternatives=a["alternatives"],scope="不见肺脉与不欲见人各须明否。无时指无定时，不是另一行向。")
