"""同称在不同关系中所处的论域。原分项保留词形，不把词形作为临床同一性凭据。"""
from collections import defaultdict
from global_books import sw_senses,ls_senses,sh_senses,jg_senses,wb_senses
from global_books import ls_observed_on
from global_ledger import require

MODULES=(sw_senses,ls_senses,sh_senses,jg_senses,wb_senses)
BIND={k:tuple(v) for m in MODULES for k,v in m.BIND.items()}
require(len(BIND)==sum(len(m.BIND) for m in MODULES),"主体义项重叠")
require(not BIND.keys()&ls_observed_on.SUBJECTS.keys(),"内关主体重复指定")
BIND.update(ls_observed_on.SUBJECTS)
_SPLIT="SH06C.30@12"
PROOFS=["MedicalHarness.Global.Interpretation.Senses."+s for s in (
    "path_closed","path_iff","lossless_iff","transfer_on_iff","possible_iff","joint_projection",
    "merged_possible_iff","new_conflict_iff","one_way_countermodel","separate_contexts")]


def audit(g):
    from global_math import freeze
    p=g["program"]
    ids={freeze(a):n for n,a in enumerate(p["atoms"]) if n}
    groups=defaultdict(list)
    by_name=defaultdict(set)
    inactive=[]
    for k,key in BIND.items():
        c=g["citations"][k]
        f=g["formulae"][c["formula"]]
        s=f["subject"][1] if k!=_SPLIT else "中风"
        positions=[j for j in c.get("laws",()) if p["laws"][j][2] in ("direct","record","existence")]
        if not positions:
            inactive.append(k)
            continue
        n=ids[key]
        for j in positions:
            body=p["laws"][j][0]
            if k==_SPLIT:
                require((n in body)!=(ids["scope","伤寒五六日"] in body),"第96条两种入口错接")
            else:
                require(n in body,("义项没有进入实际前件",k,key))
        groups[n].append(k)
        by_name[s].add(n)
    for a,b in [("sinew","channel"),("calendar","movement"),("stem","taste")]:
        require(any(q[0]==a for q in BIND.values()) and any(q[0]==b for q in BIND.values()),(a,b))
    require(BIND["NJ04.20@1"]==BIND["JG01B.8@5"]==("calendar","少阳") and
            BIND["WB01A.12@1"]==BIND["WB01A.12@2"]==("channel","手","太阴") and
            BIND[_SPLIT]==("class","SH","中风"),"同义异词或省称漏接")
    require(len(by_name["辛"])>=2 and len(by_name["太阴"])>=2,"合并了同名异义")
    return dict(items=len(BIND),inactive=sorted(inactive),groups=[[n,ks] for n,ks in sorted(groups.items())],
                compared={w:sorted(ns) for w,ns in sorted(by_name.items()) if len(ns)>1},
                proofs=PROOFS,boundary="保留同一义项的全部实参。仅对举出原文范围的主体作替换，"
                "未由同名、同部位或同一示例建立反向同义。")


def verify(g):
    require(g["sense_scope"]==audit(g) and all(k in g["dependencies"] for k in PROOFS),"义项与定理断链")
    for m in MODULES:
        key=m.__name__.split(".")[-1]
        require(g["senses"][key]["bindings"]=={k:list(v) for k,v in m.BIND.items()},key)
