"""从校读案到分项、读法分支与生效条件。案号是选择的单位，短引重合不是选择依据。"""
from collections import defaultdict,Counter
from global_books import sw_readings,ls_readings,sh_readings,wb_readings,bc_readings
from global_ledger import require
from global_bridges import schema
from global_math import CONFIGS
from global_accounting import status

GROUPS=((sw_readings,("SW",)),(ls_readings,("LS","NJ")),(sh_readings,("SH","JG")),
        (wb_readings,("WB",)),(bc_readings,("BC",)))

def build(research,read,overrides,cites):
    rows={}
    for module,_ in GROUPS:
        group=module.generate(research,read,overrides)
        require(not rows.keys()&group.keys(),"同案拆入不同选择域")
        rows.update(group)
    index=defaultdict(list)
    for k,row in rows.items():
        for item in row["items"]:
            require(item in cites,(k,item))
            index[item].append(k)
    # 这里登记改变作用域的解释选择，不把它们再算一遍版本 3 的文字校读案。
    extra={"BC201.22@11":"guadi.scope","WB04C.6@25":"drug.quantity.scope",
           "LS56.14@7":"wind.proximate"}
    require(not set(overrides)-index.keys()-extra.keys(),("未回指的分支",sorted(set(overrides)-index.keys()-extra.keys())))
    return dict(cases=rows,items=dict(index),additional=extra,counts=dict(Counter(r["mode"]for r in rows.values())),
                unresolved_original={k:row["original"]["args"] for k,row in overrides.items()
                        if row.get("original",{}).get("predicate")=="textual_reading"})

def verify(g,research):
    d=g["reading_map"]
    cases={x["id"]:x for x in research["readings"]}
    require(cases.keys()==d["cases"].keys() and len(cases)==927,"校读案不完整")
    lookup=schema(g["formulae"],g["citations"])
    for mod,books in GROUPS:
        keys={cid:row for cid,row in d["cases"].items() if cases[cid]["keys"][0][:2] in books}
        mod.verify(research,lookup,g["parameters"],keys)
    reverse=defaultdict(list)
    for cid,record in d["cases"].items():
        require(record["basis"] and record["mode"] in ("variable","switch","interpretation","retained","reference")
                and (record["mode"]=="variable")== (cases[cid]["decision"]=="未决"),cid)
        for k in record["items"]:
            require(k in g["citations"] and cid not in reverse[k],("分项位置",cid,k))
            reverse[k].append(cid)
    require(reverse==d["items"] and d["counts"]==Counter(x["mode"]for x in d["cases"].values()),"校读反查")
    require(not set(g["parameters"])-set(reverse)-set(d["additional"]),"缺少分支裁定")
    require(d["additional"]=={"BC201.22@11":"guadi.scope","WB04C.6@25":"drug.quantity.scope",
            "LS56.14@7":"wind.proximate"} and
            lookup("LS56.14@7")["when"]==["and","寒温失时"] and
            g["parameters"]["LS56.14@7"]["original"]["when"]==["or","卒然喜怒不节","饮食不适","寒温失时"],
            "贼风的近因、或读或独立解释索引错误")
    original={k:v["original"]["args"] for k,v in g["parameters"].items()
              if v.get("original",{}).get("predicate")=="textual_reading"}
    require(original==d["unresolved_original"],"原读未明内容缺失")
    for k,row in original.items():
        require((row.get("unresolved_slots") or row.get("base_unknown")) and
                status(g["citations"][k],0)=="undecoded_original",("原读未知字段",k))
    for k in ("JG12B.29@4","JG12B.29@5"):
        require(k not in g["parameters"],"第12.28条括注不得换掉本地正文")
    require(lookup("JG12B.29@4")["object"][1]=="小半夏汤" and
        lookup("JG12B.29@5")["object"][1]=="小半夏加茯苓汤" and
        not g["citations"]["JG12B.29@5"].get("laws"),"小半夏汤两层")
    return True
