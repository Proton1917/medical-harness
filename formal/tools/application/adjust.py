"""按《温病条辨》各制本的方后分项核对药位增减。"""
import argparse
from collections import defaultdict
from functools import lru_cache
import gzip
from itertools import product
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
OUT = ROOT/"solver/data/adjust.json"
LINES = (103,111,151,169,309,324,368,392,505,607,648,677,694,736,776,781,876,959,1031,1130,1145,1151,1171)
OPERATIONS = dict(加药="add",加味="add",复纳="add",去药="remove",减味="remove",增至="set",复用="keep")
NOTES = {
    103:"原列淡豆豉与去豆豉须核同指。后段承接麦地与起病阶段分问。",
    111:"犀角承邪初入营支。微渴不直接作方后渴，二三日不解另给。",
    151:"得吐止后服与不吐再服另按服后反应核对。",
    309:"喉阻与咽部不痛分列。服如银翘散法不转入银翘散加减。",
    324:"不吐再服、吐停后服另核。",
    392:"汗后咳不止另有去加。去羌活只约束后段不留，不反推曾用。",
    677:"术是否指白术另给。足前成是合原量的总数，去与还用同见须核先后。",
    876:"只核本条明列的两项；加减如伤寒论中法所及另考。",
    959:"生甘草原列仅作「錢」，所用校读量须复核。",
    1031:"同味加药重复出现时不将未定量相加。",
    1151:"痛甚限本条胁痛。",
    1171:"久病恶汤作丸的剂型变化须另查。"
}


@lru_cache(None)
def data():
    with gzip.open(ROOT/"solver/data/versions.json.gz") as stream:
        return json.load(stream)


def form(k):
    d=data()
    return d["parameters"].get(k,{}).get("selected",d["formulae"][str(d["citations"][k]["formula"])])


def dnf(expr):
    if isinstance(expr,str):
        return [[expr]]
    op,*terms=expr
    if op=="or":
        return [p for term in terms for p in dnf(term)]
    if op=="and":
        return [sum(groups,[]) for groups in product(*(dnf(t) for t in terms))]
    raise ValueError(expr)


def operations(k):
    x=data()["items"][k]
    args=form(k)["args"]
    items=args.get("components",[args])
    return [dict(op=OPERATIONS[x["relation"]],material=part.get("material",x["object"]),
                 quantity=part.get("quantity")) for part in items]


@lru_cache(None)
def export():
    d=data()
    corpus=(ROOT/"corpus/温病条辨.txt").read_text(encoding="utf8").splitlines()
    table={}
    for i,r in enumerate(d["recipes"]):
        loc=r["occurrences"][0]["locations"]
        n=d["locations"][loc[1]]["line"]
        if not loc[0].startswith("WB") or n not in LINES:
            continue
        for k in loc:
            src=d["locations"][k]
            if src["text"]!=corpus[src["line"]-1]:
                raise ValueError(k)
        rules=[]
        for k in r["clauses"]:
            item=d["items"][k]
            if k.split("@")[0] not in loc[2:] or item["relation"] not in OPERATIONS:
                continue
            f=form(k)
            paths,blocks=dnf(f["when"]),dnf(f["unless"])
            rule=dict(id=k,needs=paths,blocks=blocks,phase="本次",bindings={})
            if f["time"] is not None:
                if f["time"]=={"op":"day_in","days":[2,3]}:
                    rule.update(phase="二三日",needs=[["二三日",*p] for p in paths])
                elif f["time"]=={"op":"after","event":"汗","scope":"course"}:
                    rule.update(phase="汗后",needs=[["汗后",*p] for p in paths])
                else:
                    raise ValueError((k,f["time"]))
            if k=="WB01A.19@19":
                rule["bindings"]["豆豉"]=["豆豉指淡豆豉","淡豆豉"]
            if k=="WB01A.19@23":
                rule.update(phase="续察",needs=[["承接麦地",*p] for p in paths],blocks=[["初起"]],
                            carry="WB01A.19@22",evidence=["WB01A.19@24","WB01A.20@80"])
            if k=="WB01B.7@4":
                rule["phase"]="二三日不解"
            if n==677 and any(a["material"]=="术" for a in operations(k)):
                rule["bindings"]["术"]=["术指白术","白术"]
            if n==309:
                rule["needs"]=[["咽不痛","喉阻甚"]]
            if k=="WB03E.27@5":
                rule["needs"]=[["胁痛甚"]]
            if not paths or not all(paths) or not all(a["material"] for a in operations(k)):
                raise ValueError(k)
            rules.append(rule)
        if not rules:
            raise ValueError(n)
        entry=dict(id=i,book="WB",line=n,rules=rules,notes=NOTES.get(n,""))
        if n==392:
            entry["links"]=[["兼泄泻腹满","泄泻腹满"],["泄泻腹满","兼泄泻腹满"],
                            ["汗后咳不止","汗后"],["汗后咳不止","咳不止"]]
        if n==103:
            entry["links"]=[["第二日","二三日"],["第三日","二三日"]]
        table[f"WB/{n}"]=entry
    if len(table)!=len(LINES):
        raise ValueError("登记制本未对齐")
    return dict(operations=OPERATIONS,forms=table)


def original(i):
    d=data()
    slots=[]
    for pos,keys in enumerate(d["slots"][i],1):
        ordered=sorted(keys,key=d["recipes"][i]["clauses"].index)
        root,=[k for k in keys if d["citations"][k]["role"]=="member"]
        material=form(root)["args"]["material"]
        qty=[form(k)["args"].get("quantity") for k in ordered if form(k)["relation"] in ("用量","原量","校读量")]
        process=[[d["process"][k]["kind"],d["items"][k]["object"]] for k in ordered if k in d["process"]]
        head=d["items"][root]
        for k in d["recipes"][i]["clauses"]:
            p=d["items"][k]
            if (p["relation"]=="处理" and p["subject"]==d["recipes"][i]["name"]+"中"+material
                    and k.split("@")[0]==root.split("@")[0] and head["start"]<=p["start"]<p["end"]<=head["end"]):
                process.append(["negative" if p["mode"]=="否定" else "preparation",p["object"]])
        slots.append(dict(position=pos,material=material,quantity=qty[-1] if qty else None,
                          process=process,root=root))
    return slots


def flip(term):
    return term[1:] if term.startswith("!") else "!"+term


def query(req):
    spec=export()["forms"].get(f'{req["book"]}/{req["line"]}')
    if not spec:
        return {"supported":False}
    facts=set(req.get("facts",[]))
    while True:
        inc={b for a,b in spec.get("links",[]) if a in facts}-facts
        if not inc: break
        facts |= inc
    if any(flip(k) in facts for k in facts):
        return dict(supported=True,status="相抵",complete=False,confirmed_slots=None)
    result=dict(supported=True,id=spec["id"],matched=[],pending=[],blocked=[],opposed=[])
    slots=original(spec["id"])
    unresolved=[]
    forbidden=set()
    def adjust(k,action,binding):
        op,m,q=action["op"],action["material"],action["quantity"]
        if m in binding:
            guard,actual=binding[m]
            if guard not in facts:
                unresolved.append((k,m,"同指未定"))
                return
            m=actual
        current=next((s for s in slots if s["material"]==m),None)
        if op=="remove":
            if current: slots.remove(current)
            forbidden.add(m)
        elif op=="add":
            if current: unresolved.append((k,m,"重复加药"))
            else: slots.append(dict(position=0,material=m,quantity=q,process=[],root=k))
        elif current and op=="set":
            current.update(quantity=q)
        elif not current:
            unresolved.append((k,m,"原位缺失"))
        for pos,s in enumerate(slots,1):s["position"]=pos
    steps=[]
    active=[]
    for rule in spec["rules"]:
        k=rule["id"]
        may=lambda g:all(flip(t) not in facts for t in g)
        hit=lambda g:set(g)<=facts
        if not any(map(may,rule["needs"])):
            label="opposed"
        elif any(map(hit,rule["blocks"])):
            label="blocked"
        elif not any(map(hit,rule["needs"])) or any(map(may,rule["blocks"])):
            label="pending"
        else:
            label="matched"
            if rule.get("carry") and rule["carry"] not in result[label]:
                for a in operations(rule["carry"]):adjust(rule["carry"],a,{})
                steps.append([s.copy() for s in slots])
            for a in operations(k):
                actual=rule["bindings"].get(a["material"],[None,a["material"]])[1]
                if actual in forbidden and a["op"]!="remove":
                    unresolved.append((k,actual,"去留相抵"))
                active.append((actual,a["op"],rule["phase"]))
                adjust(k,a,rule["bindings"])
            steps.append([s.copy() for s in slots])
        result[label].append(k)
    for m,op,phase in active:
        if op!="remove" and any(m==b and phase==p and u=="remove" for b,u,p in active):
            unresolved.append((m,"去留相抵"))
    complete=not result["pending"] and not unresolved and all(s["quantity"] for s in slots)
    result.update(slots=slots,complete=complete,confirmed_slots=slots if complete else None,steps=steps)
    return result


def check():
    spec=export()
    if json.loads(OUT.read_text(encoding="utf8"))!=spec:
        raise ValueError("导出与原分项不合")
    counts=defaultdict(int)
    for s in spec["forms"].values():
        counts["versions"]+=1
        for r in s["rules"]:
            counts["clauses"]+=1
            counts["operations"]+=len(operations(r["id"]))
            for path in r["needs"]:
                facts=path+[flip(b[0]) for b in r["blocks"]]
                if r["id"] not in query(dict(book=s["book"],line=s["line"],facts=facts))["matched"]:
                    raise ValueError(r["id"])
                for fact in path:
                    short=[x for x in facts if fact!=x]
                    observed=query(dict(book=s["book"],line=s["line"],facts=short))
                    if r["id"] not in observed["pending"]:raise ValueError((r["id"],fact))
                    counts["omissions"]+=1
    return counts


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true")
    parser.add_argument("--check",action="store_true")
    parser.add_argument("--case",type=json.loads)
    args=parser.parse_args()
    if args.write: OUT.write_text(json.dumps(export(),ensure_ascii=False,indent=2)+"\n",encoding="utf8")
    print(json.dumps(query(args.case) if args.case else check(),ensure_ascii=False))
