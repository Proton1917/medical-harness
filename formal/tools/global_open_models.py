"""未决参数的可执行模型。候选坐标限于本次对读，补全不是传本或新增主张。"""
from itertools import product
from math import prod
from global_ledger import require

_PREFIX = "MedicalHarness.Global.Interpretation.Alternatives."
_FINITE = ("BC.115.site1","BC.215.word1","JG.2428.reading","JG.2947.reading","JG.3247.reading",
           "NJ.249.1","SWB.1161.b","SWB.1395.b","WBA.395.a","WBA.409.a")
_SLOTS = {"SH.1370.1":31,"SH.1373.1":4,"SH.1425.1":48}
_GOALS = {"BC.115.site1":"平泽仅属鸡白蠹","BC.215.word1":"麻蕡下血按功效读",
          "JG.2428.reading":"候选药列含石膏","JG.2947.reading":"候选是原方未增减的胶艾汤",
          "JG.3247.reading":"所列相似对象中包含食芹","NJ.249.1":"五脏合重一百八十三两",
          "SWB.1161.b":"正灸脊中所治为失枕","SWB.1395.b":"北方之令取霜雪",
          "WBA.395.a":"正文与类比所指同一人","WBA.409.a":"醋单列为一味"}


def _finite(cid,row):
    d=row["domain"]
    if cid.startswith("JG"):
        require(d["attested"] is None and d["allow_other"],("不可封闭原方或校语候选域",cid))
        return d["candidates"]
    if cid=="WBA.395.a":
        require(d==["person","site","time"],cid)
        return [dict(zip(d,x)) for x in product((False,True),repeat=3)]
    if cid=="WBA.409.a":
        require(d["listed"]==35 and d["stated"]==36,cid)
        return [dict(vinegar=a,honey=b) for a,b in product((False,True),repeat=2)]
    return d


def evaluate(cid,x):
    """返回局部约束、待验命题的值和直接参与判断的量。矛盾支不输出命题值。"""
    if cid=="WBA.395.a":
        aligned=x["person"] and x["site"] and x["time"]
        return not aligned, None if aligned else x["person"], dict(aligned=aligned)
    if cid=="WBA.409.a":
        total=35+int(x["vinegar"])+int(x["honey"])
        return total==36, x["vinegar"] if total==36 else None, dict(total=total)
    if cid=="NJ.249.1":
        require(x["unit"]=="两" and x["amount"] in (36,68),cid)
        total=x["amount"]+12+35+51+17
        return True,total==183,dict(total=total,unit="两")
    if cid=="JG.2428.reading":
        return True,"石膏" in x["materials"],dict(listed=len(x["materials"]))
    if cid=="JG.2947.reading":
        return True,x.get("reference")=="胶艾汤" and x.get("change")=="none",{}
    if cid=="JG.3247.reading":
        return True,"食芹" in x["targets"],dict(relation=x["relation"])
    if cid=="BC.215.word1":
        require(len(x)==2 and x!=["主治","功效"],"未列单用下字领寒气的读法")
        return True,x[0]=="功效",dict(blood=x[0],cold=x[1])
    expected={"BC.115.site1":"鸡白蠹","SWB.1161.b":"失枕","SWB.1395.b":"霜雪"}
    return True,x==expected[cid],{}


def _candidates(cid,row):
    options=_finite(cid,row)
    require(len(options)==len(row["results"]),cid)
    choices=[]
    for i,(x,raw) in enumerate(zip(options,row["results"])):
        ok,y,details=evaluate(cid,x)
        require(ok==raw.get("compatible",True) and
                ("goal" not in raw or raw["goal"]==y),("候选含义与既有校读不符",cid,i))
        if cid=="WBA.395.a":
            require(raw["active"]==[name for name,active in zip(("同一对象","同一痛处","同一时点"),
                    x.values()) if active],cid)
        if cid=="WBA.409.a":
            require(raw["total"]==details["total"] and all(x[k]==raw[k] for k in x),cid)
        if cid=="NJ.249.1":
            require(raw["weight"]==x["amount"] and raw["total"]==details["total"],cid)
        choices.append(dict(option=i,value=x,admissible=ok,goal=y,derived=details))
    selected={b:next(i for i,c in enumerate(choices) if c["goal"] is b) for b in (True,False)}
    out=dict(question=_GOALS[cid],choices=choices,yes=selected[True],no=selected[False],
             proof=_PREFIX+"proposal_boundary",basis="已列候选内分别给出命题成立和不成立的相容读法。")
    if cid.startswith("JG"):
        out["open_remainder"]=dict(transmitted=None,other_permitted=True,
            type="composition" if row["parameter"]=="missing_recipe" else "similarity_targets",
            projection=[dict(candidate=None,test_value=b) for b in (True,False)],
            proof=_PREFIX+"beyond_list",
            inference="未见原方或未明文字保留候选以外的可能。只在无其他约束时，"
                      "允许对待验属性分别取真或假。未列值均不充作文献候选。")
    return out


def _slots(cid,row,history,locs):
    key,=row["items"]
    h=history["headers"][key]
    width=_SLOTS[cid]
    allowed=h["candidate_passages"]
    base=locs[key.split("@")[0]]
    require(h["total"]==row["domain"]["known_ordinal_count"]==width and
            h["range"]==row["domain"]["range"] and h["assignments"] is None and
            h["slots"]==list(range(1,width+1)),cid)
    # 逐项核回出处域。这里给出函数的反例，不主张前若干条就是所指的证。
    eligible=[]
    for p in locs.values():
        if p["batch"][:2]!="SH" or not p["clause"] or p["line"]>=base["line"]:continue
        if "〔"+p["clause"]+"〕" not in p["text"]:continue
        if width==4 and "太阳" not in p["chapter"]:continue
        if width==48 and not any(s in p["chapter"] for s in ("太阳","阳明","少阳","太阴","少阴","厥阴")):continue
        eligible.append(p["key"])
    require(eligible==allowed and len(set(allowed))==len(allowed)>width,cid)
    if width==4:
        lookup={int(locs[k]["clause"]):k for k in allowed}
        maps=[[[lookup[n],part] for n,part in rows] for rows in h["projections"]]
        require([[[int(locs[k]["clause"]),u] for k,u in m] for m in maps]==[
            [[23,0],[120,0],[121,0],[166,0]],[[23,0],[120,1],[120,2],[121,0]]],cid)
        target=lookup[166]
        query="按已列四证候选分组，是否计入第166条"
        scope="只用原有两组计数为四的试算，第120条两段时日拆合不一。"
    else:
        target=allowed[0]
        # 用候选域内的两个不同值替换首位。其余每一位保持原值，避免靠排列凑异。
        maps=[[[k,0] for k in allowed[:width]],[[allowed[width],0]]+[[k,0] for k in allowed[1:width]]]
        query="仅凭合数和范围，候选域首条是否计入"
        scope="仅构造两种完整的范围内赋值。分支号零表示不再细分，条号可重复，不认定任何赋值是真实回指。"
    require(all(len(v)==width and all(k in allowed and type(i) is int and i>=0 for k,i in v)
                for v in maps),cid)
    pair=sorted(maps,key=lambda m:not any(k==target for k,_ in m))
    require(any(k==target for k,_ in pair[0]) and all(k!=target for k,_ in pair[1]),cid)
    return dict(question=query,operator="slot_membership",slot_count=width,unit=h["unit"],
                target=target,domain_ref=key,range=h["range"],allowed=len(allowed),
                yes=pair[0],no=pair[1],basis=scope,
                proof=_PREFIX+("four_scope" if width==4 else "slot_alternatives"),
                complete_assignment=None)


def _solar(row,locs):
    d=row["domain"]
    space=d["types"]
    observed={t:[] for t in space if t!=d["missing"]}
    require(list(observed)==d["attested"] and d["missing"]=="太阳" and d["added_signs"] is None,
            "太阳缺文不能由补全反写")
    for it in locs["SW73.13"]["items"]:
        if it["relation"]=="病候":
            name=it["subject"].removesuffix("不退位")
            require(name in observed,("不退位病候越界",name))
            observed[name].append([it["id"],it["object"]])
    require(all(observed.values()) and "太陽不退位" not in locs["SW73.13"]["text"],"太阳不退位")
    probe="食饮不下"
    require(any(x[1]==probe for x in observed["阳明"]),"所举对照病候缺少原文")
    return dict(question="太阳不退位的未见病候集合是否含食饮不下",operator="set_membership",
                known=observed,cell="太阳",probe=probe,yes=[probe],no=[],
                basis="沿用阳明所载病候作集合成员对照。两种取值只作模型见证，均不补写第六组。",
                proof=_PREFIX+"cell_projection")


def _fragment(row,fragments,unknowns):
    xs=fragments["projections"]
    require(len(xs)==16 and [x["id"] for x in xs]==row["items"],"残句投影")
    fields=[]
    for seg in xs:
        f=unknowns[seg["id"]]["arguments"]
        require((f["numeral"],f["group"],f["targets"],f["operation"])==
                (seg["number"],seg["context"],seg["targets"],seg["operator"]),"分位与原投影")
        fields.append(dict(item=seg["id"],group=seg["context"],number=seg["number"],
                           targets=seg["targets"],operator=seg["operator"]))
    open_cells=[i for i,f in enumerate(fields) if f["group"] is None]
    pos,=[i for i,f in enumerate(fields) if f["number"]==10]
    require(pos in open_cells and fields[pos]["item"]=="SW50.34@26",pos)
    values=[x["group"] for x in fields]
    # 使用无文本指称的两个组变量。数词、操作和目标仍按原投影，不把十改为九。
    def fill(option):
        return [v if v is not None else dict(parameter=option if i==pos else 0)
                for i,v in enumerate(values)]
    return dict(question="固定杨注已指明的组和候法，十分角之变的未定组可否落在组参数一",
                operator="partial_correspondence",known=fields,open_cells=open_cells,cell=pos,
                yes=fill(1),no=fill(0),basis="零和一只区分匿名指称。十分仍读作十，未确定其为九分内序号。",
                proof=_PREFIX+"vary",ordinal_proof="MedicalHarness.Global.Fragments.branches",
                incompatible=[k for k,x in enumerate(fragments["trials"]) if not x["compatible"]])


def extension(case,value,history):
    """在保留已见投影时判定一个候选。缺文只替换空位，不能改变已见五组。"""
    if "open_remainder" in case:
        require(isinstance(value,dict) and set(value)=={"candidate","test_value"}
                and value["candidate"] is None and type(value["test_value"]) is bool,
                "未列补全不得擅指某个传本")
        return value["test_value"]
    op=case["operator"]
    if op=="slot_membership":
        allowed=history["headers"][case["domain_ref"]]["candidate_passages"]
        require(len(value)==case["slot_count"] and all(k in allowed and type(n) is int and n>=0
                for k,n in value),"证位超出题头或回指范围")
        return any(k==case["target"] for k,_ in value)
    if op=="set_membership":
        require(isinstance(value,list) and all(type(t) is str and t for t in value),"病候集合")
        return case["probe"] in value
    if op=="partial_correspondence":
        require(len(value)==len(case["known"]),"残句位置数")
        for i,f in enumerate(case["known"]):
            if i not in case["open_cells"]:
                require(value[i]==f["group"],("改动已有分组",i))
            else:
                require(isinstance(value[i],dict) and type(value[i].get("parameter")) is int
                        and value[i]["parameter"]>=0,("未定组参数",i))
        return value[case["cell"]]["parameter"]==1
    raise ValueError(op)


def _family(cases):
    options=[cases[k]["choices"] for k in _FINITE]
    dimensions=[len(x) for x in options]
    allow=[[i for i,x in enumerate(xs) if x["admissible"]] for xs in options]
    require(dimensions==[2,3,3,4,5,2,3,4,8,4] and
            allow==[list(range(n)) for n in dimensions[:8]]+[list(range(7)),[1,2]],"与已证候选域不一致")
    # 一个位置只选一次。任一案的相反模型只换该案，其他案的全部选择不变。
    baseline=[domain[0] for domain in allow]
    for i,k in enumerate(_FINITE):
        case=cases[k]
        case["comparisons"]=[baseline[:i]+[case[side]]+baseline[i+1:] for side in ("yes","no")]
    return dict(coordinates=list(_FINITE),dimension=dimensions,allowed=allow,
                total=prod(dimensions),compatible=prod(map(len,allow)),
                fixed_projection=baseline,proofs=[_PREFIX+n for n in (
                   "finite_counts","rows_iff","rows_nodup","admitted_iff","switch_meaning","product_projection",
                   "compatible_projection","complete_iff")],
                scope="只在所列案内条件彼此独立时取乘积。未加入外部跨案方程或其他医学法则。"
                      "新增联系后须逐个验证基础赋值能否扩展。")


def build(research,open_readings,unknowns,history,fragments):
    locs={p["key"]:p for p in research["locations"]}
    items={it["id"]:it for p in locs.values() for it in p["items"]}
    pending={x["id"]:x for x in research["readings"] if x["decision"]=="未决"}
    require(set(pending)==set(open_readings)==set(_FINITE)|set(_SLOTS)|{"SWA.1079","SWB.2130.a"},
            "未决案范围变化")
    require(set(unknowns)=={k for k,it in items.items() if it["mode"]=="待考"},"待考投影缺项")
    cases={}
    cells={}
    for cid,source in pending.items():
        row=open_readings[cid]
        require(row["locations"]==source["keys"] and source["sources"] and not source["preferred"],cid)
        if cid in _FINITE:data=_candidates(cid,row)
        elif cid in _SLOTS:data=_slots(cid,row,history,locs)
        elif cid=="SWA.1079":data=_fragment(row,fragments,unknowns)
        else:data=_solar(row,locs)
        if cid not in _FINITE:
            require(extension(data,data["yes"],history) and not extension(data,data["no"],history),cid)
        data.update(parameter=row["parameter"],items=row["items"],locations=row["locations"],
                    issue=source["issue"],evidence_limit=source["rationale"],
                    expression="有限对读" if cid in _FINITE else "部分函数",
                    identified=False)
        cases[cid]=data
        for pos,k in enumerate(row["items"]):
            v=unknowns[k]
            require(v["variable"]==cid and v["position"]==pos and k not in cells,k)
            item=items[k]
            cell=dict(case=cid,position=pos,operator=v["operator"],arguments=v["arguments"],
                      subject=item["subject"],relation=item["relation"],unknown=v["unknown"],
                      proof=data["proof"])
            if cid=="SWA.1079":
                cell["proposition"]=data["known"][pos]
                cell["ordinal"]="未定" if cell["proposition"]["number"] is not None else "未给出分位"
            elif cid=="BC.215.word1":
                cell["roles"]=[v["value"][pos] for v in data["choices"]]
            else:cell["proposition"]=data["question"]
            cells[k]=cell
    require(set(cells)==set(unknowns) and len(cells)==30,"未决分项标识")
    return dict(cases=cases,items=cells,product=_family(cases),
                boundary="三十个待考分项及太阳缺文共十五案。已表达存字和所列条件，"
                         "未证唯一指代、分组、失载原方或缺文。见证只供比较，不写作传本事实。")


def verify(g,research):
    data=g["open_models"]
    docs=g["open_readings"]
    history=g["history"]
    cases=data["cases"]
    family=data["product"]
    require(len(cases)==15 and set(data["items"])==set(g["unknowns"]),"分项与未决案不齐")
    # 从实际候选逐一枚举，独立于导出时的基数公式。被排除的行不给任何目标真值。
    finite=family["coordinates"]
    require(tuple(finite)==_FINITE and set(cases)==set(docs),"有限参数表及次序")
    raw,kept=0,0
    projections=[set() for _ in finite]
    for vector in product(*(range(len(docs[k]["results"])) for k in finite)):
        raw+=1
        if vector[-2]==7 or vector[-1] in (0,3):continue
        kept+=1
        for seen,x in zip(projections,vector):seen.add(x)
    require(raw==family["total"]==g["open_combinations"]["total"]==276480 and
            kept==family["compatible"]==g["open_combinations"]["compatible"]==120960 and
            [sorted(p) for p in projections]==family["allowed"],"候选枚举与可扩展投影不符")
    for i,k in enumerate(finite):
        case=cases[k]
        if "open_remainder" in case:
            unlisted=case["open_remainder"]
            require(unlisted["transmitted"] is None and unlisted["other_permitted"] and
                    [extension(case,s,history) for s in unlisted["projection"]]==[True,False],
                    ("未列候选余域被封闭",k))
        left,right=case["comparisons"]
        require([j for j,(a,b) in enumerate(zip(left,right)) if a!=b]==[i],("改动其他校读",k))
        for answer,assignment in [(True,left),(False,right)]:
            require(len(assignment)==len(projections) and all(j in p for j,p in zip(assignment,projections))
                    and case["choices"][assignment[i]]["goal"] is answer,("相反扩展",k))
        require(all((x["goal"] is not None)==x["admissible"] for x in case["choices"]),
                ("从矛盾读法推出判断",k))
    for k in set(cases)-set(_FINITE):
        x=cases[k]
        require(extension(x,x["yes"],history) and not extension(x,x["no"],history),k)
        if k in _SLOTS and _SLOTS[k]!=4:
            require(x["yes"][1:]==x["no"][1:],("回指应只改一个证位",k))
    fragment=cases["SWA.1079"]
    require(fragment["incompatible"]==[3] and
            [i for i,(a,b) in enumerate(zip(fragment["yes"],fragment["no"])) if a!=b]==
            [fragment["cell"]],"十分指称改变其他存字")
    names=[c["proof"] for c in cases.values()]+family["proofs"]+[fragment["ordinal_proof"],
              _PREFIX+"beyond_list"]
    require(all(n in g["signatures"] for n in names),"未决模型证明未注册")
    require(data==build(research,docs,g["unknowns"],history,g["fragments"]),"未决模型无法从分项和校读记录重建")
    return True
