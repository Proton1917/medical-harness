"""由完整取舍表直接作整数有限差分，并在每一行反向求和。"""
import argparse
from collections import defaultdict
from itertools import combinations, product
from pathlib import Path
import gzip
import json
import math
import subprocess

ROOT = Path(__file__).resolve().parents[3]
DATA = ROOT / "solver/data"
FILE = DATA / "interaction.json"


def source_data():
    with gzip.open(DATA/"versions.json.gz") as f:
        return json.load(f)


def build():
    db=source_data()
    refs=json.loads((DATA/"materia.composition.json").read_text(encoding="utf8"))
    text=(ROOT/"corpus/温病条辨.txt").read_text(encoding="utf8").splitlines()
    sources={}
    def cite(k):
        item=db["items"][k]
        loc=db["locations"][k.split("@")[0]]
        line=loc["line"]
        if text[line-1][item["start"]:item["end"]]!=item["quote"]:
            raise ValueError(k)
        sources[k]=dict(line=line,chapter=loc["chapter"],clause=loc["clause"],quote=item["quote"])
        return item
    for key in refs["branches"]+[refs["method"]]+refs["members"]+[refs["replacement"]]:
        cite(key)
    groups=[]
    for group in refs["groups"]:
        items=[]
        for key in group["refs"]:
            item=cite(key)
            if group["transfer"]:
                items.append(item["subject"])
            else:
                if item["conditions"]!=["欲"+group["goal"]]:
                    raise ValueError(key)
                items.append(item["object"])
        groups.append(dict(group,items=items))
    return dict(display_limit=512,node_limit=300000,width=1024,check_width=16,
        juices=dict(groups=groups,sources=sources,
                    scope="固定第五十一条的病类与给证及同一份五汁饮底方，只变化方后所列加药位和另试的桑叶。",
                    modes=[dict(id="明文各支",single=True),dict(id="完整组累用"),
                           dict(id="拆为任一味的假设",split=True),dict(id="桑叶转用假设",transfer=True)]),
        triples=dict(positions=["第一位","第二位","第三位"],whole="整列可扩充",local="逐对可扩充",
                     scope="按原位置、药名、角色。开关取一表示核定该位，取零表示不限定。"))


def table():
    return json.loads(FILE.read_text(encoding="utf8"))


def juices(cfg):
    groups=cfg["groups"]
    items=[k for g in groups for k in g["items"]]
    worlds=[]
    for mode in cfg["modes"]:
        needs=defaultdict(list)
        blocks=[]
        live=[]
        for group in groups:
            matter=group["items"]
            if group["transfer"] and not mode.get("transfer"):
                blocks.extend([[k] for k in matter])
                continue
            if mode.get("split"):
                needs[group["goal"]].extend([[k] for k in matter])
            else:
                needs[group["goal"]].append(matter)
                for a,b in combinations(matter,2):
                    blocks.extend([[a,"!"+b],[b,"!"+a]])
            live.append(matter)
        if mode.get("single"):
            for a,b in combinations(live,2):
                blocks.extend([list(p) for p in product(a,b)])
        worlds.append(dict(id=mode["id"],needs=needs,blocks=blocks))
    return dict(items=items,worlds=worlds)


def triples(cfg):
    d=source_data()
    items=cfg["positions"]
    rows=[]
    for i,r in enumerate(d["recipes"]):
        if len(r["members"])!=len(items):continue
        cols=[]
        for group in d["slots"][i]:
            k,=[k for k in group if d["citations"][k]["role"] in ("member","removed","coating")]
            f=d["parameters"].get(k,{}).get("selected",d["formulae"][str(d["citations"][k]["formula"])])
            cols.append((f["args"]["material"],f["args"].get("role","member")))
        rows.append(tuple(cols))
    exact=set(rows)
    pairs=list(combinations(range(len(items)),2))
    legal={(i,j):{(r[i],r[j]) for r in exact} for i,j in pairs}
    joined={r for r in product(*(set(col) for col in zip(*exact)))
            if all((r[i],r[j]) in legal[i,j] for i,j in pairs)}
    return rows,exact,joined,sorted(joined-exact)


def evaluate(items,fn):
    n=len(items)
    if n>table()["check_width"]:raise ValueError("超出穷举核对范围")
    vals=[int(fn({k for i,k in enumerate(items) if mask>>i&1})) for mask in range(1<<n)]
    coeffs=vals.copy()
    for i in range(n):
        for mask in range(len(vals)):
            if mask>>i&1:coeffs[mask]-=coeffs[mask^(1<<i)]
    restored=coeffs.copy()
    for i in reversed(range(n)):
        for mask in range(len(vals)):
            if mask>>i&1:restored[mask]+=restored[mask^(1<<i)]
    if vals!=restored:raise ValueError("逆变换")
    return {tuple(k for i,k in enumerate(items) if mask>>i&1):str(c) for mask,c in enumerate(coeffs) if c}


def baseline(req):
    items=list(req.get("items",[]))
    for w in req["worlds"]:
        for name,bundles in sorted(w["needs"].items()):
            for b in bundles:
                for t in b:
                    k=t.lstrip("!")
                    if k not in items:items.append(k)
    def hits(s,groups):
        return any(all((t.lstrip("!") in s)!=t.startswith("!") for t in row) for row in groups)
    out={}
    for w in req["worlds"]:
        h=w["needs"]
        ban=req.get("blocks",[])+w.get("blocks",[])
        coverage={k:evaluate(items,lambda s:hits(s,v)) for k,v in h.items()}
        c=evaluate(items,lambda s:not hits(s,ban))
        accepted=evaluate(items,lambda s:bool(h) and all(hits(s,v) for v in h.values()) and not hits(s,ban))
        out[w["id"]]=dict(H=coverage,C=c,accepted=accepted)
    return out


def check():
    cfg=table()
    if cfg!=build():raise ValueError("条件、出处与现表不一致")
    x=baseline(juices(cfg["juices"]))
    if x["明文各支"]["H"]["清表热"]!={("竹叶","连翘"):"1"} or x["明文各支"]["accepted"]:
        raise ValueError("整组给证")
    if x["桑叶转用假设"]["H"]["宣肺气"][("杏仁","桑叶")]!="-1":
        raise ValueError("替代假设")
    t=cfg["triples"]
    rows,whole,pairs,extra=triples(t)
    for r in extra:
        def f(selected):
            return any(all(k not in selected or v==rv for k,v,rv in zip(t["positions"],row,r)) for row in whole)
        if evaluate(t["positions"],f)!={(): "1",tuple(t["positions"]):"-1"}:
            raise ValueError("整列差分")
    return dict(worlds=len(x),versions=len(rows),original=len(whole),joined=len(pairs),extra=extra)


def cross():
    """同一输入比较 Rust 稀疏图与逐行差分。大域只核对可封闭求和的分阶数。"""
    names=["甲","乙","丙"]
    cases=[]
    for mask in range(256):
        cover=[[(("" if j>>i&1 else "!")+x) for i,x in enumerate(names)]
               for j in range(8) if mask>>j&1]
        cases.append(dict(items=names,worlds=[dict(id="同诊",needs={"目标":cover},blocks=[["甲","!乙"]])]))
    cases.extend([{"example":"juices"},{"example":"triples"}])
    items=[str(i) for i in range(446)]
    for groups in ([[k] for k in items],[["!"+k for k in items]],[items],[[items[0],items[-1]]]):
        cases.append(dict(items=items,worlds=[dict(id="结构",needs={"命中":groups})]))
    payload="".join(json.dumps(dict(topic="interaction",case=q))+"\n" for q in cases)
    results=[json.loads(x) for x in subprocess.check_output(
        [ROOT/"solver/target/release/medical-harness","--batch"],input=payload,text=True).splitlines()]
    if len(results)!=len(cases):
        raise ValueError("行数不符")
    def read(v):
        return {tuple(t["items"]):t["coef"] for t in v["terms"]}
    for q,row in zip(cases[:256]+[juices(table()["juices"])],results):
        got={w["id"]:dict(H={k:read(p) for k,p in w["H"].items()},C=read(w["C"]),
                          accepted=read(w["accepted"])) for w in row["worlds"]}
        if baseline(q)!=got:
            raise ValueError(q)
    encoded=results[257]
    if [r["row"] for r in encoded["evidence"]["extra"]]!=json.loads(json.dumps(check()["extra"])):
        raise ValueError("错列不合")
    for w in encoded["worlds"]:
        if read(w["H"]["整列可扩充"])!={(): "1",tuple(encoded["items"]):"-1"} or read(w["H"]["逐对可扩充"])!={(): "1"}:
            raise ValueError("三位药列不合")
    poly=[r["worlds"][0]["H"]["命中"] for r in results[-4:]]
    if [int(p["count"]) for p in poly]!=[(1<<446)-1,1<<446,1,1]:
        raise ValueError("总项数不合")
    if list(map(int,poly[0]["orders"]))!=[0]+[math.comb(446,k) for k in range(1,447)]:
        raise ValueError("各阶计数不合")
    return dict(three_variables=256, examples=2, wide=len(poly), nodes=len(poly[0]["nodes"]))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true")
    parser.add_argument("--check",action="store_true")
    parser.add_argument("--cross",action="store_true")
    parser.add_argument("--case",type=json.loads)
    args=parser.parse_args()
    if args.write:
        FILE.write_text(json.dumps(build(),ensure_ascii=False,indent=2)+"\n",encoding="utf8")
    if args.cross:
        print(json.dumps(cross(),ensure_ascii=False))
    elif args.case:
        def encode(obj):
            if not obj or all(isinstance(k,tuple) for k in obj):
                return [dict(items=k,coef=v) for k,v in obj.items()]
            return {k:encode(v) for k,v in obj.items()}
        print(json.dumps(encode(baseline(args.case)),ensure_ascii=False))
    else:
        print(json.dumps(check(),ensure_ascii=False))
