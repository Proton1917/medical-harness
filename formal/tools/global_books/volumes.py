"""四十二难与平人绝谷的共同计量。分项提供常元，按配置解同一组等式。
旧题仅用于书证与命题定位，赋值从正式公式和相应原读重建。
"""
from copy import deepcopy
from fractions import Fraction
from itertools import product

from global_choices import OPEN
from global_ledger import require

_NS = "MedicalHarness.Global.Books.NJ.Volumes."
_PROOFS = [_NS + name for name in (
    "grouping","from_both","residue","threshold","no_fraction_pair","radius_boundary",
    "water_scope","mass_ledger","throat_equal","model_iff","common_iff","releases")]
_PROFILES = {"original": (True,False), "adopted": (False,True),
             "joint": (False,True), "strict": (True,True)}
# 一个参数可有多个出处。按横屈时胃容量取数，并不认为平人肠胃始终同时充盈。
# 列为共享的是本题明确比较的同名器官及内容物，不把回肠换作大肠或广肠换作肛门。
_INPUTS = {
    "stomach": ("胃","受水谷",350*24,["NJ42.3@5","LS30.11@5"]),
    "small_grain": ("小肠","受谷",240*24,["NJ42.3@20","LS30.12@4"]),
    "small_water": ("小肠","受水",63*24+16,["NJ42.3@21","LS30.12@5"]),
    "hui_grain": ("回肠","受谷",100*24,["NJ42.3@26","LS30.12@9"]),
    "hui_water": ("回肠","受水",75*24,["NJ42.3@27","LS30.12@10"]),
    "wide_grain": ("广肠","受谷",93*24+3,["NJ42.3@32","LS30.12@14"]),
    "written": ("肠胃","合受水谷",921*24+16,["NJ42.3@35","LS30.13@2"]),
    "stomach_grain": ("胃","常留谷",200*24,["NJ42.3@6","LS30.11@6"]),
    "stomach_water": ("胃","常留水",150*24,["NJ42.3@7","LS30.11@7"]),
    "rear_grain": ("小肠","盛谷",240*24,["NJ42.5@16"]),
    "rear_water": ("小肠","盛水",63*24+16,["NJ42.5@17"]),
    "tongue": ("舌","重",10*24,["NJ42.6@5","LS30.6@7"]),
    "throat": ("咽门","重",10*24,["NJ42.6@8","LS30.6@10"]),
    "heart": ("心","重",12*24,["NJ42.4@7"]),
    "spleen": ("脾","重",35*24,["NJ42.4@12"]),
    "lung": ("肺","重",51*24,["NJ42.4@19"]),
    "kidney": ("肾","重",17*24,["NJ42.4@25"]),
}
_UNITS = {"capacity":{"unit":"he","ticks":24,"dou":100,"sheng":10},
          "mass":{"unit":"zhu","liang":24,"jin":384}}
# [等号左侧, 右侧各加数]。所有容量数都以 1/24 合为一格，质量以铢计。
_EQUATIONS = [
    ["stomach","stomach_grain","stomach_water"],
    ["small_water","whole_small","major_fraction"],
    ["wide_grain","whole_wide","eighth"],
    ["written","whole_total","major_fraction"],
    ["corrected","whole_total","corrected_fraction"],
    ["corrected_fraction","major_fraction","eighth"],
    ["calculated","corrected"],
    ["small","small_grain","small_water"],["hui","hui_grain","hui_water"],
    ["calculated","stomach","small","hui","wide_grain"],
    ["calculated","stomach","small_grain","small_water","hui_grain","hui_water","wide_grain"],
    ["calculated","written","gap"],
    ["rear_small","rear_grain","rear_water"],["rear_small","small","rear_gap"],
    ["other_mass","heart","spleen","lung","kidney"],["five_mass","liver","other_mass"]
]
_SCOPE = [
    "胃横屈，按四部同量纲连续加总。胃中常留谷和水与胃容量核对，不再重复计入总量。",
    "大半按三分之二，广肠余八分之一合。两书所载正文总数保留，采用计算另依《难经集注》校数。",
    "后段小肠水量单独比较，原读第二个三保留，采用读法据本义及经释以一合为分数基量。",
    "原读按正文数取总量，采用与有据联合按分项合计。强统一另要求两种精确等式同时成立。",
    "五脏计重限四十二难，肝重由 NJ.249.1 共选。两书只直接比较肠胃篇及四十二难的舌和咽门。",
]


def _ticks(q,dimension):
    require(q.get("dimension")==dimension and q.get("unit")==_UNITS[dimension]["unit"]
            and type(q.get("numerator")) is int and type(q.get("denominator")) is int
            and q["denominator"]>0,("量纲或单位",q))
    n=Fraction(q["numerator"],q["denominator"])*_UNITS[dimension].get("ticks",1)
    require(n.denominator==1 and n>0,("计量格",q))
    return int(n)


def _sources(research,read,overrides):
    lines={l["key"]:l for l in research["locations"] if l["batch"] in ("NJ42","LS30")}
    def fetch(key):
        row,seq=key.split("@")
        loc=lines[row]
        item=loc["items"][int(seq)-1]
        require(item["id"]==key and loc["text"][item["start"]:item["end"]]==item["quote"],key)
        form=read(key)
        require((form["subject"][1],form["object"][1],form["relation"],form["mode"])==
                (item["subject"],item["object"],item["relation"],item["mode"]),key)
        require(form["unless"]==["or"] and form["when"]==["and",*item["conditions"]]
                and form["time"] is None,key)
        return form,item
    sources={}
    for slot,(site,rel,expected,refs) in _INPUTS.items():
        dim="mass" if rel=="重" else "capacity"
        for key in refs:
            f,it=fetch(key)
            q=_ticks(f["args"]["quantity"],dim)
            relation={"LS30.13@2":"受水谷","LS30.11@7":"受水"}.get(key,rel)
            require(q==expected and it["subject"]==site and it["relation"]==relation
                    and it["mode"]=="陈述" and it["layer"]=="正文"
                    and it["conditions"]==(["横屈"] if key=="LS30.11@5" else []),key)
            value=sources.setdefault(slot,dict(sources=list(refs),dimension=dim,value=q))
            require(value["value"]==q,key)
            if key!="NJ42.5@17":
                require(not overrides.get(key),("未审定的计量改读",key))
    rear,raw=fetch("NJ42.5@17")
    original=overrides["NJ42.5@17"]["original"]
    require("水六升三合三合之大半" in raw["quote"] and original["when"]==rear["when"] and
            original["unless"]==rear["unless"] and original["subject"]==rear["subject"] and
            original["relation"]=="盛水" and original["object"][1]=="六升三合三合之大半" and
            original["mode"]=="陈述","NJ.250.1")
    for f,factor in ((original,3),(rear,1)):
        a=f["args"]
        require(a["whole_he"]==63 and a["fraction_base_he"]==factor and a["fraction"]==[2,3]
                and _ticks(a["quantity"],"capacity")==63*24+factor*16,"NJ.250.1")
    sources["rear_water"]["original"]=_ticks(original["args"]["quantity"],"capacity")
    printed=fetch("NJ42.3@35")[0]["args"]
    require(_ticks(printed["emended"],"capacity")==921*24+19,"校读总量")
    sources["corrected"]=dict(sources=["NJ42.3@35"],reading="X15.emended",dimension="capacity",
                              value=_ticks(printed["emended"],"capacity"))
    for key,base in (("NJ42.3@21",63),("NJ42.3@35",921)):
        q=fetch(key)[0]["args"]["alternatives"]
        require([_ticks(v,"capacity")-24*base for v in q]==[12,16],key)
    # 括注末的释值不覆盖文内实际采用的分数。乘式单独以无量纲有理数核对。
    ratios=[]
    for key in ("NJ42.3@16","NJ42.3@17","NJ42.3@18"):
        form,it=fetch(key)
        q=form["args"]["quantity"]
        require(q["dimension"]=="ratio" and q["unit"]=="one" and it["layer"] in ("引文","注文"),key)
        ratios.append(Fraction(q["numerator"],q["denominator"]))
    require(ratios==[Fraction(2,9),Fraction(1,3),Fraction(1,2)],"大半释值")
    for k,token in (("NJ42.3@36","八斗七升六合八分合之一"),("NJ42.6@11","十二两"),("NJ42.4@6","二斤")):
        f,it=fetch(k)
        require(it["mode"]=="异文" and f["args"]["variant"]==token,k)
    sources["other_total"]=dict(sources=["NJ42.3@36"],dimension="capacity",value=876*24+3)
    sources["other_throat"]=dict(sources=["NJ42.6@11"],dimension="mass",value=12*24)
    liver,li=fetch("NJ42.4@1")
    domain=[_ticks(x,"mass") for x in liver["args"]["alternatives"]]
    case,=[x for x in research["readings"] if x["id"]=="NJ.249.1"]
    name,values=OPEN[case["id"]]
    require(case["decision"]=="未决" and not case["preferred"] and li["mode"]=="待考"
            and "肝重四斤（或作「二斤」。）四兩" in li["quote"] and name=="liver_weight" and
            domain==[v["amount"]*24 for v in values if v["unit"]=="两"]==[68*24,36*24]
            and liver["args"]["selected"]=="unresolved" and
            fetch("NJ42.4@6")[0]["args"]["alternatives"]==liver["args"]["alternatives"],case["id"])
    sources["liver"]=dict(sources=["NJ42.4@1","NJ42.4@6"],variable=case["id"],parameter=name,
                          dimension="mass",domain=domain)
    return sources


def _probes(src):
    # 四对分数按完整整数格重算。精度只放宽正文总量，未调整任一分项。
    inputs=[src[k]["value"] for k in ("stomach","small_grain","small_water","hui_grain","hui_water","wide_grain")]
    amounts=[]
    for small,total in product((12,16),repeat=2):
        calculated=sum(inputs)-16+small
        stated=src["written"]["value"]-16+total
        gap=calculated-stated
        amounts.append(dict(small=small,total=total,calculated=calculated,written=stated,
                            difference=gap,minimum_radius=abs(gap),required_remainder=small+3))
    return dict(fractions=amounts,annotation=dict(sources=["NJ42.3@16","NJ42.3@17","NJ42.3@18"],
                product=[2,9],minor=[1,3],stated=[1,2],required=[2,3]),
                other_total_gap=sum(inputs)-src["other_total"]["value"],
                throat_gap_zhu=src["other_throat"]["value"]-src["throat"]["value"])


def _profile(src,config):
    literal,exact=_PROFILES[config]
    fixed={k:(v["original"] if config=="original" and "original" in v else v["value"])
           for k,v in src.items() if "value" in v and not k.startswith("other_")}
    for k,name,rest in (("small_water","whole_small","major_fraction"),
                        ("written","whole_total","major_fraction"),
                        ("wide_grain","whole_wide","eighth"),
                        ("corrected","whole_total","corrected_fraction")):
        n,r=divmod(fixed[k],_UNITS["capacity"]["ticks"])
        require(fixed.setdefault(name,n*24)==n*24 and fixed.setdefault(rest,r)==r,k)
    fixed["small"]=fixed["small_grain"]+fixed["small_water"]
    fixed["hui"]=fixed["hui_grain"]+fixed["hui_water"]
    fixed["calculated"]=fixed["stomach"]+fixed["small"]+fixed["hui"]+fixed["wide_grain"]
    fixed["gap"]=fixed["calculated"]-fixed["written"]
    fixed["rear_small"]=fixed["rear_grain"]+fixed["rear_water"]
    fixed["rear_gap"]=fixed["rear_small"]-fixed["small"]
    fixed["other_mass"]=sum(fixed[k] for k in ("heart","spleen","lung","kidney"))
    require(fixed["calculated"]==fixed["corrected"],"分项与校数")
    active=(["written"] if literal else [])+(["calculated"] if exact else [])
    models=[]
    for j,liver in enumerate(src["liver"]["domain"]):
        candidates={fixed[k] for k in active}
        choice=dict(assignment={"NJ.249.1":j},liver=liver,five_mass=fixed["other_mass"]+liver)
        if len(candidates)==1:
            choice.update(selected=candidates.pop())
        else:
            choice.update(selected=None,core=list(active),
                          released=[dict(drop=x,selected=fixed[y]) for x,y in (active,active[::-1])])
        models.append(choice)
    return dict(common=fixed,equalities=[["selected",v] for v in active],branches=models,
                satisfiable=all(row["selected"] is not None for row in models))


def generate(research,read,overrides):
    src=_sources(research,read,overrides)
    return dict(units=deepcopy(_UNITS),assumptions=list(_SCOPE),sources=src,equations=deepcopy(_EQUATIONS),
                profiles={p:_profile(src,p) for p in _PROFILES},trials=_probes(src),proofs=list(_PROOFS))


def verify(research,read,overrides,data):
    """从分项独立回代证书，检查每个有效等式、单位、开关及全部撤项赋值。"""
    src=_sources(research,read,overrides)
    require(set(data)=={"units","assumptions","sources","equations","profiles","trials","proofs"},
            "计量字段")
    require(data["sources"]==src and data["units"]==_UNITS and data["equations"]==_EQUATIONS
            and data["assumptions"]==_SCOPE and data["proofs"]==_PROOFS,"计量来源及约束")
    require(set(data["profiles"])==set(_PROFILES),"四种计量配置")
    for config,p in data["profiles"].items():
        expected=["written"] if config=="original" else ["calculated"]
        if config=="strict":
            expected=["written","calculated"]
        require(p["equalities"]==[["selected",x] for x in expected] and
                p["satisfiable"]==(config!="strict") and len(p["branches"])==2,config)
        fixed=p["common"]
        require(all(type(v) is int and v>=0 for v in fixed.values()),("非整数或负数",config))
        for slot,source in src.items():
            if slot=="liver" or slot.startswith("other_"):
                continue
            field="original" if config=="original" and slot=="rear_water" else "value"
            require(fixed[slot]==source[field],(config,slot))
        require(fixed["whole_small"]==63*24 and fixed["whole_wide"]==93*24 and
                fixed["whole_total"]==921*24 and fixed["major_fraction"]==16 and
                fixed["eighth"]==3 and fixed["corrected_fraction"]==19,("分解",config))
        require(fixed["calculated"]==fixed["corrected"]==22123 and fixed["written"]==22120 and
                fixed["gap"]==3 and fixed["rear_gap"]==(32 if config=="original" else 0),config)
        for j,branch in enumerate(p["branches"]):
            require(type(branch["liver"]) is int and type(branch["five_mass"]) is int and
                    type(branch["assignment"]["NJ.249.1"]) is int,"肝重选位")
            require(branch["assignment"]=={"NJ.249.1":j} and branch["liver"]==src["liver"]["domain"][j]
                    and branch["five_mass"]==(183 if j==0 else 151)*24,(config,j))
            assignment=dict(fixed,liver=branch["liver"],five_mass=branch["five_mass"])
            for lhs,*rhs in data["equations"]:
                require(assignment[lhs]==sum(assignment[x] for x in rhs),(config,lhs))
            if config=="strict":
                require(branch["selected"] is None and branch["core"]==expected
                        and fixed["written"]!=fixed["calculated"] and len(branch["released"])==2
                        and {r["drop"] for r in branch["released"]}==set(expected),"强统一最小冲突")
                for row in branch["released"]:
                    require(all(row["selected"]==fixed[k] for k in expected if k!=row["drop"]),"撤项")
            else:
                require(branch["selected"]==fixed[expected[0]] and "core" not in branch,config)
    probes=data["trials"]
    require(probes["other_total_gap"]==1096 and probes["throat_gap_zhu"]==48 and
            probes["annotation"]==dict(sources=["NJ42.3@16","NJ42.3@17","NJ42.3@18"],
              product=[2,9],minor=[1,3],stated=[1,2],required=[2,3]),"异文")
    require(len(probes["fractions"])==4 and
            {(x["small"],x["total"]) for x in probes["fractions"]}==set(product((12,16),repeat=2)),"余分域")
    for x in probes["fractions"]:
        a,b=x["small"],x["total"]
        d=a+3-b
        require(x["calculated"]==921*24+a+3 and x["written"]==921*24+b and x["difference"]==d!=0
                and x["required_remainder"]==a+3 and x["minimum_radius"]==abs(d),"临界值")
    return True
