"""传本选择、异读变量与分项生效依据。原读不重现错接的标注，只复现底本文字。"""
from collections import defaultdict
from global_ledger import require
from global_math import ASSERT, QUERY, PAIRED, CONFIGS, normal_forms
from global_books.sh import NECESSARY

# 采用项 -> 紧邻另存的底本项。不能将整行里的所有异文对调。
ORIGINAL = {
    "LS01.8@38":"LS01.8@39","LS15.3@8":"LS15.3@9","LS15.3@13":"LS15.3@14",
    "LS15.3@17":"LS15.3@18","LS15.3@21":"LS15.3@22","LS19.37@27":"LS19.37@28",
    "LS19.37@113":"LS19.37@114","LS30.8@6":"LS30.8@7","LS33.11@42":"LS33.11@43",
    "LS37.7@2":"LS37.7@3","LS42.3@43":"LS42.3@44","LS47.8@6":"LS47.8@7",
    "LS47.35@63":"LS47.35@64","NJ75.3@22":"NJ75.3@23","JG12A.10@2":"JG12A.10@3",
    "JG12B.5@5":"JG12B.5@6","JG12B.5@9":"JG12B.5@10",
    "WB00B.21@10":"WB00B.21@11","WB01C.41@5":"WB01C.41@9",
}
BASE_VALUES = {
    "WB02K.2@2":"温", "WB03B.2@3":"阴邪挟心阳独亢于上","WB03B.20@17":"翁阖",
    "WB03F.25@6":"身病","WB03G.26@4":"清酒一斤五斗","WB03G.26@8":"泛烂如胶膝",
    "WB03H.19@8":"阳变","WB03H.53@3":"温热著里","WB04B.9@42":"绞肠瘀",
    "WB06A.9@18":"甘少酸少","WB06A.13@25":"风痉致痉十条","WB06C.9@24":"牡马之贞",
    "WB06D.4@13":"例靥黑陷",
}
EXTRA = {"WB02K.32@14","WB02L.5@8","WB02L.10@2","WB05C.14@24","WB05C.17@51"}
# 这些转引在对应范围有原文与定理双证。仅限该判断，不以引述普遍替代作者采纳。
WARRANTED = {"SW05.10@24":"X05.spring", "WB00B.21@12":"X16.adopted",
             "WB00B.21@10":"WBA.45.a","WB00B.2@9":"X17.branches"}
# 可切换解释的值域，不把未见的补文或方药任意填成一个新确定值。
OPEN = {
 "SWA.1079":("partial_correspondence",{"known_count":9,"unidentified_targets":True}),
 "SWB.1161.b":("target",["失枕","折臂","季胁牵痛"]),
 "SWB.1395.b":("north_command",["霜雪","闭塞","严贞","霰雪"]),
 "SWB.2130.a":("missing_solar",{"preserved_cases":5,"missing":"太阳不退位","unobserved":"民病"}),
 "NJ.249.1":("liver_weight", [{"unit":"两","amount":68},{"unit":"两","amount":36}]),
 "SH.1370.1":("partition",{"total":31,"members":None}),
 "SH.1373.1":("partition",{"total":4,"candidates":[120,121],"members":None}),
 "SH.1425.1":("partition",{"total":48,"count_by":["clause","sign_cluster"],"members":None}),
 "JG.2428.reading":("missing_recipe",["麻黄杏仁甘草石膏汤","三味说","麻杏甘薏汤","原方未见"]),
 "JG.2947.reading":("missing_recipe",["胶艾汤","胶艾汤加干姜","干姜配阿胶","生姜配阿胶","原方未见"]),
 "JG.3247.reading":("ambiguous_list",[["茱萸","食芥"],["食芹"],["黄精"],None]),
 "WBA.395.a":("pain_alignment",["person","site","time"]),
 "WBA.409.a":("recipe_count",{"listed":35,"stated":36,"addends":["醋","蜜"]}),
 "BC.115.site1":("habitat_subject",["诸鸡","鸡白蠹"]),
 "BC.215.word1":("scopes", [["主治","主治"],["功效","主治"],["功效","功效"]]),
}


def reading_catalog(research):
    readings={}
    by_key=defaultdict(list)
    for row in research["readings"]:
        k=row["id"]
        require((k in OPEN)==(row["decision"]=="未决"),k)
        hits=sorted(set(i for a in row["anchor_hits"] for i in a["items"]))
        x=dict(occurrences=row["keys"],intersections=hits,
               choice="variable" if k in OPEN else "preferred")
        if k in OPEN:
            x.update(parameter=OPEN[k][0],domain_ref=k)
        readings[k]=x
        for key in row["keys"]:by_key[key].append(k)
    require(len(readings)==927 and set(OPEN)<=set(readings),"校读域")
    for loc in research["locations"]:
        require(set(by_key.get(loc["key"],()))==set(loc["readings"]),loc["key"])
    return readings


def variants(key, item, form, read):
    """返回各配置的实体或语义替换。未作字面释义选择的原句仍保留在出处层。"""
    out={}
    if key in ORIGINAL:
        src=read(ORIGINAL[key])
        require(src["mode"]=="异文",key)
        x=dict(form,object=[form["object"][0],src["object"][1]],when=src["when"],
               unless=src["unless"],args=src["args"].copy())
        if key=="NJ75.3@22":
            x.update(subject=form["subject"],args=dict(objective="平木",polarity=False))
        if key=="LS01.8@38":
            x["subject"]=src["subject"]
        if key in ("JG12B.5@5","JG12B.5@9"):
            x["args"].update(quantity={"op":"components","terms":(
                [dict(unit="合",dimension="capacity",numerator=6,denominator=1)] if
                key.endswith("@5") else [dict(unit=u,dimension="unconverted",numerator=n,denominator=1)
                                          for u,n in (("钱",1),("分",7))])})
        out["original"]=x
    if key=="WB00B.21@12":
        out["original"]=dict(form,when=read("WB00B.21@11")["when"])
    if key in BASE_VALUES:
        out["original"]=dict(form,object=[form["object"][0],BASE_VALUES[key]],
                             mode="陈述",strength="actual",args=dict(lexical_value=BASE_VALUES[key]))
    if key in ("NJ57.7@8","NJ57.7@9"):
        args=dict(form["args"],reading="original",disease="温病",selected=0,bearer="温病",pulse_of="温病")
        if "arguments" in args:args["arguments"]=dict(args["arguments"],source="温病")
        out["original"]=dict(form,subject=[form["subject"][0],"温病"],args=args)
    if key in ("SW71A.49@1","SW71A.49@2","SW66.21@11","SW66.21@12","SW66.25@21","SW66.25@22","WB00B.2@9"):
        x=form["args"]
        if "base_years" in x:
            out["original"]=dict(form,args=dict(years=x["base_years"],decodable=x.get("base_decodable",True)))
            if key.startswith("WB"):
                out["original"]["when"]=["and","己亥之岁"]
            elif key.startswith("SW66"):
                label="己亥岁" if key.startswith("SW66.25") else ("已岁" if not x["base_years"] else "亥岁")
                out["original"]["subject"]=["year",label]
                out["original"]["args"].update(channel=x["channel"])
                if not x["base_years"]:
                    out["original"]["predicate"]="textual_reading"
                    if "base_unknown" in x:out["original"]["args"]["base_unknown"]=x["base_unknown"]
            else:
                out["original"]["object"]=["year","己亥"]
                out["original"]["args"].update(channel=x["channel"])
    if key in BASE_VALUES or key in EXTRA:
        out["selected"]=dict(form,mode="陈述",strength="actual")
    if key in PAIRED:
        # 原引及例外另有来源，不能将“兼寒”回写为两处转述的原话。
        out["selected"]=dict(form,unless=["or","兼寒"])
    if out:
        # 采纳会同时改变语气、实参或所引原词。不可复用旧读的应用参数。
        from global_arguments import application
        for f in out.values():
            f["args"]=f["args"].copy()
            f["args"].pop("application",None)
            application(key,f)
    return out


def use(key,item,cite,config):
    """配置决定是否采为事实或规则。成文归属、候选和问题也有数学内容，不能任意启用。"""
    if cite.get("original_text_only") and config=="original":
        return "undecoded_original"
    if key=="WB03F.25@6":return "parameter"
    if key in BASE_VALUES or (key in EXTRA and config!="original"):
        return "reading"
    if key=="JG12B.8@7" and config=="original" or key=="JG12B.8@5" and config!="original":
        return "variant"
    if key=="JG24.121@1" and config=="original":
        return "variant"
    if key in ORIGINAL.values():
        return "original_parameter" if config=="original" else "variant"
    if key in NECESSARY:
        return "necessary_forecast"
    if item["mode"] not in ASSERT:
        return QUERY[item["mode"]]
    if key in WARRANTED:
        return "confirmed"
    if key in PAIRED:
        return "assumed" if config=="strict" else "quotation"
    if cite.get("attribution")=="quoted":return "quotation"
    if cite.get("attribution")=="reported_observation":return "report"
    if cite.get("attribution")=="cited_recipe":
        return "parameter" if cite["role"]=="premise" else "cited_recipe"
    if item["layer"] in ("引文","校语") or item["layer"]=="注文" and item["speaker"]!="吴瑭":
        return "quotation"
    if item["layer"] in ("目录","序跋") or cite["kind"]=="记载":
        return "record"
    if cite["role"]=="premise":
        return "parameter"
    return "rule"

ACTIVE = {"reading","confirmed","rule","assumed","parameter","record","necessary_forecast",
          "report","cited_recipe"}
