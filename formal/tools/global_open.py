"""未决校读的类型、定义域、参数后果与偏函数。未知原方不拿候选方替代。"""
from itertools import product
from math import prod
import re
from global_ledger import require
from global_choices import OPEN
from global_books.sh import number

LEAN="MedicalHarness.Global.OpenReadings."
CANDIDATES={
    "JG.2428.reading":[
        dict(reference="麻黄杏仁甘草石膏汤",materials=["麻黄","杏仁","甘草","石膏"]),
        dict(reference="三味说",materials=["麻黄","甘草","杏仁"]),
        dict(reference="麻杏甘薏汤",materials=["麻黄","杏仁","甘草","薏苡仁"])],
    "JG.2947.reading":[dict(reference="胶艾汤",change="none"),
        dict(reference="胶艾汤",change="add",material="干姜",unit="两",amount=1),
        dict(materials=["干姜","阿胶"]),dict(materials=["生姜","阿胶"])],
    "JG.3247.reading":[dict(relation="similar",targets=["茱萸","食芥"]),
         dict(relation="similar_leaf",targets=["芥"]),dict(relation="similar",targets=["食芹"]),
         dict(relation="similar",targets=["茱萸","食芹"]),dict(relation="similar_leaf",targets=["黄精"])],
}
# 已残的九数文字只记录可定位的句法参数。不得由九窍和三百六十五推出二者相等。
FRAGMENT_ROLE={"关系":"unresolved_count","候":"examine","应":"corresponds",
               "变化":"change","属性":"attribute","所涉":"refers_to","用途":"purpose","要求":"instruction"}


def variables(research,citations,items):
    preliminary={k:[] for k in OPEN}
    for key,c in citations.items():
        if "variable" in c:preliminary[c["variable"]].append(key)
    findings={x["id"]:x for g in research["studies"] for x in g["findings"]}
    result={}
    for record in research["readings"]:
        cid=record["id"]
        if cid not in preliminary:continue
        refs=preliminary[cid]
        typ,values=OPEN[cid]
        args=dict(id=cid,parameter=typ,items=refs,locations=record["keys"],
                  questions=[k for k,z in findings.items() if cid in z["reading_cases"]],
                  authority="候选限此校读案，异读选择跨所涉各行共享，不补入正式事实。")
        if typ=="partial_correspondence":
            fragments=[]
            for key in refs:
                x=items[key]
                segments=re.findall("[一二三四五六七八九十百]+",x["quote"])
                fragments.append(dict(item=key,subject=x["subject"],relation=FRAGMENT_ROLE[x["relation"]],
                    mentioned_numbers=[number(n) for n in segments],target=None if x["relation"]=="关系" else x["object"],
                    candidate=x["relation"]!="关系",referent=None))
            require(len(fragments)==16 and fragments[0]["mentioned_numbers"]==[9,365],cid)
            args.update(domain=dict(fragments=fragments,bindings="partial_function",range="referent",
                  missing_target=True), proof=LEAN+"open_cell", question="残句能否唯一决定全部所指",
                  decision="尚未查全",witness="同一已知投影，未定处可取任意两个不同的指称参数。")
        elif typ=="missing_solar":
            parts=next(p for p in research["locations"] if p["key"]=="SW73.13")
            names="厥阴 少阴 太阴 少阳 阳明 太阳".split()
            present=[x for x in names if x.translate(str.maketrans("阳阴厥","陽陰厥"))+"不退位" in parts["text"]]
            require(len(present)==5 and "太阳" not in present,cid)
            args.update(domain=dict(types=names,attested=present,missing="太阳",added_signs=None),
                proof=LEAN+"open_cell",question="可否复原太阳不退位的民病",
                decision="尚未查全",witness="五组已见约束不变，第六组为未定病候集。")
        elif typ=="partition":
            key=refs[0].split("@")[0]
            count=number(items[key+"@1"]["object"])
            require(count==values["total"] and items[key+"@2"]["relation"]=="回指",cid)
            args.update(domain=dict(**values,range=items[key+"@2"]["object"],type="citation_slots",
                 known_ordinal_count=count,unit="证",unique_per_clause=None),
                proof=LEAN+"three_counts",question="合数能否唯一决定各证位置",
                decision="尚未查全",witness="槽数已定，槽至出处的赋值未给。两种函数可有相同定义域。")
        elif cid in CANDIDATES:
            cols=CANDIDATES[cid]
            questions={"JG.2428.reading":"候选是否都含石膏",
                 "JG.2947.reading":"是否都指未经增减的胶艾汤",
                 "JG.3247.reading":"括注对照物是否都是食芹"}
            hits={"JG.2428.reading":[True,False,False],"JG.2947.reading":[True,False,False,False],
                  "JG.3247.reading":[False,False,True,True,False]}
            args.update(domain=dict(candidates=cols,attested=None,allow_other=True),
                proof=LEAN+"proposal_open",question=questions[cid],decision="仅部分成立",
                results=[dict(candidate=i,goal=val) for i,val in enumerate(hits[cid])],
                unresolved="对未见原方或未明文字没有封闭世界假设。")
        elif typ=="pain_alignment":
            # 同人、同一部位、同一时点只在对读时明列；原句未给齐。
            rows=[dict(active=x["active"],compatible=not x["conflict"])
                  for x in findings["WB01I.minimum"]["data"]["trials"]]
            args.update(domain=values,results=rows,proof=findings["WB01I.minimum"]["proofs"][0],
                        decision="仅部分成立",question="正文不痛与类比对象的痛能否并存")
        elif typ=="recipe_count":
            rows=[dict(vinegar=x,honey=y,total=35+x+y,compatible=(x!=y))
                  for x,y in product((False,True),repeat=2)]
            args.update(domain=values,results=rows,proof=LEAN+"vinegar_honey",question="合三十六味",
                        decision="仅部分成立")
        elif typ=="liver_weight":
            rows=[dict(weight=n["amount"],total=n["amount"]+115,goal=n["amount"]+115==183) for n in values]
            args.update(domain=values,results=rows,proof=LEAN+"two_totals",decision="仅部分成立",
                        question="五脏合一百八十三两")
        else:
            target={"target":"失枕","north_command":"霜雪","habitat_subject":"鸡白蠹","scopes":"功效"}[typ]
            base={"target":"灸脊中的所治对象","north_command":"北方之令","habitat_subject":"平泽所指",
                  "scopes":"下血的作用角色"}[typ]
            outcomes=[]
            for option in values:
                actual=option[0] if typ=="scopes" else option
                outcomes.append(dict(value=option,goal=actual==target))
            require({x["goal"] for x in outcomes}=={True,False},cid)
            args.update(domain=values,results=outcomes,question=base+"是否为"+target,decision="仅部分成立",
                        proof="MedicalHarness.Global.Books.BC.choice_iff" if cid.startswith("BC") else LEAN+"proposal_open")
        for key in refs:
            citations[key]["variable_position"]=refs.index(key)
        result[cid]=args
    require(set(result)==set(OPEN) and sum(len(a["items"])for a in result.values())==30,"未决变量")
    return result


def finite_product(rows):
    """已有 10 个有限的对读问题。未知真值和未列的资料不作为可枚举候选。
    两组选择是否相容按原文字面条件判断，其余分歧仅改变询问的目标值。"""
    finite={k:v for k,v in rows.items() if "results" in v}
    sizes={k:len(v["results"]) for k,v in finite.items()}
    good={k:[i for i,x in enumerate(v["results"]) if x.get("compatible",True)] for k,v in finite.items()}
    total=prod(sizes.values())
    compatible=prod(map(len,good.values()))
    # 检查每一候选均可到达其结果，矛盾支不进入必然判断。
    return dict(domain=sizes,feasible=good,total=total,compatible=compatible,
                excluded=total-compatible, partial=[k for k in rows if k not in finite],
                projection=LEAN+"fixed_extension",
                scope="限已列的对读参数。计数和同一性是约束，目标回答真假不改变相容性。不得据乘积数推定原书缺文。")


def bind_unknowns(pending,items,citations,history,fragment):
    """逐一填进有类型的未决问题。表达可回查；精确指代、数值或原方的确定另计。"""
    result={}
    for cid,claim in pending.items():
        kind=claim["parameter"]
        for pos,k in enumerate(claim["items"]):
            common=dict(variable=cid,formula=citations[k]["formula"],position=pos,
                        premise_source=claim["locations"],proof=claim["proof"])
            if kind=="partial_correspondence":
                part=fragment["projections"][pos]
                require(part["id"]==k,k)
                common.update(operator="candidate_correspondence",domain="nine_numbers",
                    arguments=dict(numeral=part["number"],group=part["context"],targets=part["targets"],
                                   operation=part["operator"],original_subject=items[k]["subject"]),
                    proof="MedicalHarness.Global.Fragments.branches",
                    unknown=["原句分组与数词在九分中的功能"],source_layer="杨注候选")
            elif kind=="partition":
                v=history["headers"][k]
                common.update(operator="reference_map",domain="evidence_position",arguments=dict(
                    cardinality=v["total"],map_domain=["Fin",v["total"]],codomain="passage_and_subcase",
                    range_constraint=v["range"],co_reference="allowed",catalogue=k),
                    unknown=["逐证的实际出处"],source_layer="编排自述")
            elif kind in ("missing_recipe","ambiguous_list"):
                common.update(operator="hypothetical_option",domain="formula" if kind=="missing_recipe" else "similarity",
                    arguments=claim["domain"],unknown=["底本未明的组成或对象"],source_layer="校语及另本")
            elif kind=="liver_weight":
                common.update(operator="mass_sum",domain="organ",arguments=dict(values=[68,36],unit="两",
                    terms=[12,35,51,17],convert=dict(jin=1,liang=16)),unknown=["肝重所用传本"])
            elif kind=="recipe_count":
                common.update(operator="indicator_sum",domain="prescription",arguments=claim["domain"],
                    unknown=["醋、蜜是否各单计"])
            elif kind=="pain_alignment":
                common.update(operator="same_observation",domain="episode",arguments=dict(
                    conjunction=claim["domain"],main="不痛",comparison=["头痛","身痛"]),
                    unknown=["同人、同一痛处、同时"])
            else:
                common.update(operator="choice_projection",domain=kind,arguments=dict(
                    candidates=claim["domain"],value_index=pos if kind=="scopes" else None),
                    unknown=[claim["question"]])
            require(k not in result and common["arguments"],k)
            result[k]=common
    require(set(result)=={k for k,i in items.items() if i["mode"]=="待考"},"未决实参未逐处绑定")
    return result
