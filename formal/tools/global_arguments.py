"""逐项登记参数及原文回指纠偏。依据是原文与校读，保留 V3 原切片、词形和偏移。"""
from global_ledger import require
from global_books import sw_arguments,ls_arguments,sh_arguments,jg_arguments,wb_arguments

MODULES=(sw_arguments,ls_arguments,sh_arguments,jg_arguments,wb_arguments)
BY_BOOK=dict(SW=sw_arguments,LS=ls_arguments,NJ=ls_arguments,SH=sh_arguments,JG=jg_arguments,
             WB=wb_arguments,BC=jg_arguments)


def application(k,f):
    detail=BY_BOOK[k[:2]].describe(k,f)
    if detail:
        require(type(detail) is dict and detail and "application" not in detail,k)
        f["args"]["application"]=detail
    return f


def position(loc,k):
    book=BY_BOOK[k[:2]]
    replace=getattr(book,"CORRECTIONS",{})
    supplement=getattr(book,"SUPPLEMENT",{})
    if k not in replace and k not in supplement:return None
    require(not (k in replace and k in supplement),("有两种定位",k))
    phrase,basis=replace.get(k) or supplement[k]
    text=loc["text"]
    require(text.count(phrase)==1 and basis and phrase,("补充原文锚点不唯一",k,phrase))
    start=text.index(phrase)
    return dict(role="corrected" if k in replace else "additional",quote=phrase,start=start,
                end=start+len(phrase),basis=basis,location=loc["key"])


def index(g):
    replacements=[]
    additional=[]
    for k,r in g["citations"].items():
        if "source_span" in r:
            (replacements if r["source_span"]["role"]=="corrected" else additional).append(k)
    return dict(corrected=replacements,additional=additional,
        applications=[k for k,r in g["citations"].items() if "application" in g["formulae"][r["formula"]]["args"]],
        convention="source_span 只修订或补充当前语义项的书证。底本及版本 3 的原短引不变。"
                   "位置为同一底本行内从零起、左闭右开的字符偏移。")


def review(g,research):
    from global_bridges import schema
    read=schema(g["formulae"],g["citations"])
    ledger=g["source_spans"]
    require(ledger==index(g),"引文修正清单与实际映射不符")
    source={r["key"]:r for r in research["locations"]}
    for label,table in (("corrected","CORRECTIONS"),("additional","SUPPLEMENT")):
        eligible={k:v for m in MODULES for k,v in getattr(m,table,{}).items()}
        require(set(eligible)==set(ledger[label]),"原句定位增删")
        for k,(phrase,basis) in eligible.items():
            loc=source[k.split("@")[0]]
            hit=g["citations"][k]["source_span"]
            raw=loc["items"][int(k.split("@")[-1])-1]
            require(raw["id"]==k and loc["text"][raw["start"]:raw["end"]]==raw["quote"]
                and hit["location"]==loc["key"] and 0<=hit["start"]<hit["end"]<=len(loc["text"])
                and hit["basis"]==basis and hit["role"]==label and
                loc["text"][hit["start"]:hit["end"]]==phrase==hit["quote"],("引用偏移",k))
    for k in g["citations"]:
        page=BY_BOOK[k[:2]]
        for f in [read(k),*g["parameters"].get(k,{}).values()]:
            require(f["args"].get("application")==page.describe(k,f),("分项应用参数遗漏或换支",k))
    return True
