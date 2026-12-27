"""独立枚举每格允许关系，核对目标、投影和方后复察的有据动作。"""
import argparse
import csv
from itertools import combinations,product
import json
from pathlib import Path
import re
import unittest

ROOT=Path(__file__).resolve().parents[3]
DATA=ROOT/"solver/data/transitions.json"


def settings():
    return json.loads(DATA.read_text(encoding="utf-8"))


def neg(x):
    return x[1:] if x.startswith("!") else "!"+x


def subsets(s):
    for k in range(len(s)+1):
        yield from map(frozenset,combinations(sorted(s),k))


def actions(spec,now,before):
    return {out for rule in spec["rules"]
            if set(rule["needs"])<=now and set(rule.get("before",[]))<=before
            for out in rule["gives"]}


def valid(spec,x):
    return (all(neg(t) not in x for t in x)
            and len(x.intersection(spec["doses"]))<=1
            and not any(set(pair)<=x for pair in spec["exclusive"]))


def review(spec,req):
    facts=set(req["facts"])
    previous=set(req.get("previous",[]))
    ordered=req.get("ordered",False)
    before=previous if ordered else set()
    if not valid(spec,facts) or not valid(spec,previous):
        return dict(status="相抵",supported=[],possible=[],robust=[],witnesses=[])
    rules=[]
    missing=set()
    for r in spec["rules"]:
        needs=set(r["needs"])
        opposed={x for x in needs if neg(x) in facts}
        prior=set(r.get("before",[]))-before
        gaps=needs-facts-opposed
        rules.append(dict(rule=r,missing=sorted(gaps),opposed=sorted(opposed),
                          before_missing=sorted(prior),triggered=not (gaps or opposed or prior)))
        changeable={x.lstrip("!") for x in gaps}
        if not opposed and not prior and changeable<=set(spec["observations"]):
            missing.update(changeable)
    def conflict(x):
        return any(set(g)<=x for g in spec["conflicts"])
    witnesses=[]
    def fill(xs):
        if not xs:
            yield set()
            return
        y=xs.pop()
        for val in fill(xs):
            yield val|{neg(y)}
            yield val|{y}
    for extra in fill(sorted(missing,reverse=True)):
        full=facts|extra
        if not valid(spec,full):
            continue
        h=sorted(actions(spec,full,before))
        witnesses.append(dict(extra=sorted(extra),actions=h,conflict=conflict(full),
                              accepted=[] if conflict(full) else h))
    sets=[set(w["accepted"]) for w in witnesses]
    now=actions(spec,facts,before)
    direct=actions(spec,facts,set())
    return dict(status="复察相抵" if conflict(facts) else "已核",facts=sorted(facts),
        previous=sorted(previous),ordered=ordered,supported=sorted(now),
        possible=sorted(set.union(*sets)),robust=sorted(set.intersection(*sets)),
        without_order=sorted(direct),order_dependent=sorted(now-direct),
        witnesses=witnesses,rules=rules,sources=spec["sources"],note=spec["note"])


def protocol(spec):
    cfg=spec["protocol"]
    rows={}
    for f,base in cfg["forms"].items():
        rows[f]={}
        for x,given in cfg["states"].items():
            h=sorted(actions(spec,set(given+base),set()))
            rows[f][x]=dict(allowed=h,mandatory=h)
    return dict(kind=cfg["kind"],note=cfg["note"],nonempty=False,rows=rows,
        states=list(cfg["states"]),forms=list(cfg["forms"]),
        outcomes=sorted({y for rule in spec["rules"] for y in rule["gives"]}),
        views=spec["views"],protocol=cfg,rules=spec["rules"],sources=spec["sources"])


def families(m,f,x):
    cell=m.get("rows",{}).get(f,{}).get(x,{})
    lo=set(cell.get("mandatory",[]))
    hi=set(cell.get("allowed",m["outcomes"]))
    if not lo<=hi<=set(m["outcomes"]):
        raise ValueError("后继越界")
    require=cell.get("nonempty",m.get("nonempty",False))
    result={s for s in subsets(hi) if lo<=s and (s or not require)}
    if not result:
        raise ValueError("空族")
    return result


def summary(family):
    return dict(mandatory=sorted(frozenset.intersection(*family)),
                allowed=sorted(frozenset.union(*family)),can_be_empty=frozenset() in family)


def project(family,view):
    return {frozenset(view[v] for v in r) for r in family}


def compose(m,domain,view,request):
    a,b,c=(request[key] for key in ("first","next","direct"))
    if set(m["states"])!=set(m["outcomes"]):
        raise ValueError("中间状态未对齐")
    exact=True
    selected={}
    for f in sorted({a,b,c}):
        selected[f]={}
        for x in m["states"]:
            family=families(m,f,x)
            exact &= len(family)==1
            value=request.get("selection",{}).get(f,{}).get(x,max(family,key=len))
            if frozenset(value) not in family:
                raise ValueError("补值不合前提")
            selected[f][x]=sorted(value)
    paths={}
    diff=[]
    for x in domain:
        through={y:selected[b][y] for y in selected[a][x]}
        left=sorted({view[z] for row in through.values() for z in row})
        right=sorted({view[z] for z in selected[c][x]})
        paths[x]=dict(through=through,sequential=left,direct=right)
        if left!=right:
            diff.append(x)
    return dict(exact=exact,selected=selected,paths=paths,differ=diff)


def query(req):
    cfg=settings()
    if req.get("op")=="review":
        return review(cfg["review"],req)
    model=req.get("model",cfg["default"])
    if req.get("op")=="protocol":
        model=protocol(cfg["review"])
    elif isinstance(model,str):
        model=cfg["models"][model]
    domain=sorted(req.get("domain",model["states"]))
    forms=sorted(req.get("forms",model["forms"]))
    view=req.get("precision",{s:s for s in model["outcomes"]})
    if isinstance(view,str):
        view=model["views"][view]
    supplied=req.get("target",view.values())
    if isinstance(supplied,dict) and set(supplied)!=set(domain):
        raise ValueError("逐状态目标与所问域不一致")
    target={x:sorted(supplied[x] if isinstance(supplied,dict) else set(supplied)) for x in domain}
    if not domain or not forms or any(not set(s)<=set(view.values()) for s in target.values()):
        raise ValueError("域或目标不合范围")
    preimage={x:sorted(a for a,b in view.items() if b in target[x]) for x in domain}
    cells={}
    classes={"full":{},"observed":{}}
    for f in forms:
        cells[f]={k:{} for k in ("full","observed","ensure","reach")}
        rows=[families(model,f,x) for x in domain]
        images=[project(family,view) for family in rows]
        for name,row in (("full",rows),("observed",images)):
            key=tuple(map(frozenset,row))
            classes[name].setdefault(key,[]).append(f)
        for x,family,image in zip(domain,rows,images):
            goal=set(preimage[x])
            cells[f]["full"][x]=summary(family)
            cells[f]["observed"][x]=summary(image)
            l=frozenset.intersection(*family)
            u=frozenset.union(*family)
            for mode in ("ensure","reach"):
                good={s for s in family if (s and s<=goal if mode=="ensure" else s&goal)}
                bad=family-good
                # 见证次序与求解入口一致，真假用集合枚举独立判断。
                def pick(s,restricted):
                    witness=l|set(sorted(s)[:1])
                    if witness not in restricted:
                        raise ValueError("见证未通过原问题")
                    return sorted(witness)
                cells[f][mode][x]=dict(possible=bool(good),robust=not bad,
                    witness=pick(u&goal,good) if good else None,
                    counterexample=pick(u-goal,bad) if bad else None)
    inverse={mode:{t:[f for f in forms if all(cells[f][mode][x][t] for x in domain)]
                   for t in ("possible","robust")} for mode in ("ensure","reach")}
    result=dict(model=model,domain=domain,forms=forms,view=view,target=target,
                preimage=preimage,cells=cells,inverse=inverse,
                classes={k:list(groups.values()) for k,groups in classes.items()})
    if "compose" in req:
        result["composition"]=compose(model,domain,view,req["compose"])
    return result

def examples():
    # 三个互异后继的所有合法上下界和目标。非空选择只改变下界为空的格。
    states=["甲","乙","丙"]
    for u in subsets(states):
        for l in subsets(u):
            for nonempty in (False,True):
                if nonempty and not u:
                    continue
                row=dict(mandatory=sorted(l),allowed=sorted(u),nonempty=nonempty)
                model=dict(states=["始"],forms=["F"],outcomes=states,rows={"F":{"始":row}})
                for goal in subsets(states):
                    yield dict(model=model,target=sorted(goal))
                yield dict(model=model,precision={"甲":"并","乙":"并","丙":"异"},target=["并"])
    for phase in ("初服","再服"):
        for x,y in product(("服后汗出","!服后汗出",None),("病差","!病差",None)):
            yield dict(op="review",facts=[t for t in ["已服仲景桂枝汤",phase,x,y] if t],
                       previous=["已服仲景桂枝汤","初服","!服后汗出"] if phase=="再服" else [],ordered=phase=="再服")
    for x,y in product(("病退","!病退",None),("不知","!不知",None)):
        yield dict(op="review",facts=[t for t in ["已服吴氏白虎汤",x,y] if t])
    base="已服吴氏桂枝汤 原属太阴温病 原属第四条例内 原见恶风寒".split()
    for bits in product((False,True,None),repeat=3):
        yield dict(op="review",facts=base+[x if b else neg(x)
                   for x,b in zip(("恶寒解","余病不解","余证悉减"),bits) if b is not None])
    yield dict(op="review",facts=["已服吴氏白虎汤","已服吴氏桂枝汤"])
    yield dict(op="review",facts=["初服","服后汗出","病差"])
    yield dict(op="protocol",domain=["未见效且未汗"],precision="处置方向",target=["续"])
    yield dict(op="protocol",precision="处置方向",target={"未见效且未汗":["续"],"汗出病差且病退":["停"]})
    yield dict(target=["病已解"])
    yield dict(precision="是否好转",target=["好转或已解"])
    yield sequence()
    yield sequence(coarse=True)


def sequence(coarse=False):
    # 一条合乎文意的记录补值，转方实际实施另给。只比较事件序列的可见记录。
    states=["服前","已服桂枝汤后待复察","复察后转银翘散","同次合用"]
    a,b,c,d=states
    req = dict(domain=[a],model=dict(states=states,outcomes=states,forms=["先服","复察再服","合用"]),
               compose=dict(first="先服",next="复察再服",direct="合用",
                            selection={"先服":{a:[b]},"复察再服":{b:[c]},"合用":{a:[d]}}))
    if coarse:
        req["precision"]={a:"未服",b:"只服桂枝汤",c:"两方均服",d:"两方均服"}
    return req


class Check(unittest.TestCase):
    def test_text(self):
        spec=settings()["review"]
        ids={k for row in spec["rules"] for k in row["sources"]}
        self.assertEqual(ids,spec["sources"].keys())
        with (ROOT/"docs/统一理论/学说与文献.tsv").open(encoding="utf-8") as f:
            table={r[1]:r for r in csv.reader(f,delimiter="\t") if r[0]=="分项" and r[1] in ids}
        for key in ids:
            record=spec["sources"][key]
            path,n,i,j=re.fullmatch(r"(.+)#L(\d+)\[(\d+),(\d+)\)",record["location"]).groups()
            line=(ROOT/path).read_text(encoding="utf-8").splitlines()[int(n)-1]
            self.assertEqual(line[int(i):int(j)],record["text"])
            self.assertEqual([table[key][3],table[key][5],table[key][7]],
                             [record["book"],record["text"],record["location"]])

    def test_images(self):
        for req in examples():
            ans=query(req)
            if "model" not in ans:
                continue
            for f in ans["forms"]:
                for x in ans["domain"]:
                    obs=ans["cells"][f]["observed"][x]
                    lo=set(obs["mandatory"])
                    expected={v for v in subsets(obs["allowed"]) if lo<=v and (v or obs["can_be_empty"])}
                    self.assertEqual(expected,project(families(ans["model"],f,x),ans["view"]))

    def test_review(self):
        r=dict(op="review",facts="已服吴氏桂枝汤 原属太阴温病 原属第四条例内 原见恶风寒 恶寒解 余病不解".split())
        results=query(r)
        self.assertIn("改用银翘散",results["robust"])
        self.assertIn("减银翘散之制",results["possible"])
        self.assertNotIn("减银翘散之制",results["robust"])
        self.assertEqual(query(dict(op="review",facts=["初服","病差","服后汗出"]))["possible"],[])
        self.assertEqual(query(dict(op="review",facts=["已服吴氏白虎汤"]))["supported"],[])
        self.assertEqual(query(dict(op="review",facts=["已服吴氏白虎汤","病退","不知"]))["possible"],[])
        self.assertEqual(query(dict(target=["病已解"]))["inverse"]["reach"]["robust"],[])
        self.assertEqual(query(sequence())["composition"]["differ"],["服前"])
        self.assertEqual(query(sequence(coarse=True))["composition"]["differ"],[])


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--case",type=json.loads)
    p.add_argument("--check",action="store_true")
    p.add_argument("--sequence",action="store_true")
    args=p.parse_args()
    if args.check:
        if not unittest.TextTestRunner().run(unittest.defaultTestLoader.loadTestsFromTestCase(Check)).wasSuccessful():
            raise SystemExit(1)
    if args.sequence or args.case is not None:
        print(json.dumps(query(sequence() if args.sequence else args.case),ensure_ascii=False,indent=2))


if __name__=="__main__":
    main()
