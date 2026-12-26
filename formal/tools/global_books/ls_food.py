"""《五味论》多食之，之回指本句之味。五裁的欲食与《难经》不食饮另论。"""
from global_ledger import require
from outline import ROOT


# 顺序依第六十三篇黄帝所举，沿用本篇的味名，不用《九针论》的所走反推。
_CASES=(
    ("酸","酸走筋，多食之，令人癃。","癃"),
    ("咸","鹹走血，多食之，令人渴。","渴"),
    ("辛","辛走氣，多食之，令人洞心。","洞心"),
    ("苦","苦走骨，多食之，令人變嘔。","变呕"),
    ("甘","甘走肉，多食之，令人悗心。","悗心"),
)
BIND={f"LS60.18@{i}":{"多食":("taste",taste)}
      for i,(taste,_,_) in zip(range(4,13,2),_CASES)}


def verify(g):
    from global_math import freeze
    lines=(ROOT/"corpus"/"黄帝内经.txt").read_text(encoding="utf-8").splitlines()
    require(lines[2698]=="五味論第六十三" and
            "各有所走，各有所病。"+"".join(q for _,q,_ in _CASES) in lines[2700],"五味论多食回指")
    p=g["program"]
    forms={k:g["formulae"][ref["formula"]] for k,ref in g["citations"].items()
           if k.startswith(("LS","NJ"))}
    require({k for k,f in forms.items() if "多食" in f["when"]}==set(BIND),"灵枢难经多食条件覆盖")
    for n,(taste,_,outcome) in enumerate(_CASES):
        k=f"LS60.18@{4+2*n}"
        f=forms[k]
        who=("taste",taste)
        require(BIND[k]=={"多食":who} and f["subject"][1]==taste and f["object"][1]==outcome
                and f["predicate"]=="result" and f["when"]==["and","多食"] and f["unless"]==["or"],k)
        idx,=g["citations"][k]["laws"]
        body,head,role,sources=p["laws"][idx]
        require(role=="direct" and sources[k]==15 and len(body)==2 and min(body)>0 and head>0
                and {freeze(p["atoms"][i]) for i in body}=={who,("observed_on",who,"多食")}
                and freeze(p["atoms"][head])==("actual","结果",taste,"thirst" if outcome=="渴" else outcome,None),
                (k,"多食之与本味不符"))
