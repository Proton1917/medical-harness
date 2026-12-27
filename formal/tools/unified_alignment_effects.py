"""同诊补证、跨书等同和新增原说。按正式有据联合逐列核对，不保存候选新表。"""
from itertools import product
from global_conflicts import legal
from global_ledger import require
from global_solver_trials import _audit
from global_witness import expand
from unified_branches import check
from unified_case import Corpus, Diagnosis
from unified_classification import J, W, WU, TRIAD, TOPIC, bridge
from unified_event_clock import sources
from unified_overlap import BOOK, scopes

ADD = 38395
SIGNS = "+-0"
NAMES = ("两名均未强制", "只强制仲景", "只强制吴氏", "两名均强制")


def sign(m, q):
    return "+" if q in m else "-" if -q in m else "0"


def equality(d):
    """仅作同诊有号等同的检验。两面各一对蕴涵。"""
    extra = [bridge([s*x], s*y, "align/" + str(s*x))
             for x,y in ((J,W), (W,J)) for s in (1,-1)]
    return dict(d.p, laws=d.laws+extra), [*d.active, *range(len(d.laws),len(d.laws)+len(extra))]


def inspect(d):
    items = {"SH08A.5@5", "WB02A.3@2", "WB02A.3@6", "SH06A.45@2", "WB01A.20@1"}
    text = sources({"research":{"locations": d.corpus.locations.values()}}, items)
    for k in sorted(text):
        print(k, text[k])
    for j, source, body, head in (
            (26781,"SH08A.5@5",TRIAD|{TOPIC},38036),
            (53293,"link/state.SH08A.5@5",{38036},J),
            (38394,"WB02A.3@1",WU,53129),
            (ADD,"WB02A.3@2",WU,53138),
            (53303,"link/state.WB02A.3@2",{53138},W),
            (25168,"SH06A.45@2",{TOPIC,3289},34667),
            (36068,"WB01A.20@1",{48727},33957),
            (53688,"norms",{34667,33957},0)):
        b,h,_,refs=d.laws[j]
        require(j in d.indices and h==head and set(b)==body and refs[source] & d.mask,(j,source))
    require(set(d.laws[ADD][3])=={"WB02A.3@2"} and d.laws[ADD][2]=="direct", "另有并用来源")
    require(len(TRIAD)==3 and len(WU)==13 and not TRIAD&WU and
            TRIAD|WU|{3289} <= d.external, "给证菜单变化")
    for x in sorted(TRIAD|WU):
        print(x,d.atoms[abs(x)])
    print("共同取值",len(d.fixed),"共享项",len(d.shared),"受诊者",d.person,
          "生效律",len(d.active),"真析取",len(d.options))


def audit(d, active, rows):
    inputs, models = zip(*rows)
    _audit(d.p, sorted(active), dict(inputs=list(inputs),model=list(models),bad=[]))
    require(all(d.same_fixed(m) and legal(d.atoms,m) for m in models), "共同量或绑定变化")


def verify(d, before, visible):
    # 固定生效律。能触发的前件组若未齐，在极大边界上恰缺一项。
    active = d.indices - {ADD} if before else d.indices
    rows, certificates = [], {}
    rejected = 0
    for lost_j, lost_w in product([None,*sorted(TRIAD)], [None] if before else [None,*sorted(WU)]):
        facts=(TRIAD|WU)-{lost_j,lost_w}
        present = {}
        for side in product(SIGNS,repeat=2):
            extra = {q if val=="+" else -q for val,q in zip(side,(J,W)) if val!="0"}
            omit = {k for val,q in zip(side,(J,W)) if val=="0" for k in (q,-q)}
            trial = d.solve(facts|extra,omit,active)
            if trial["status"]=="incompatible":
                d.replay_conflict(trial,active)
                rejected+=1
            else:
                m=frozenset(trial["model"])
                require(m.isdisjoint(omit) and side==(sign(m,J),sign(m,W)),"有号结果不合")
                present["".join(side)]=m
                rows.append((sorted(d.background | facts | extra),sorted(m)))
        expected={a+b for a,b in product(SIGNS if lost_j else "+", SIGNS if before or lost_w else "+")}
        require(set(present)==expected,("两列有额外相互约束",lost_j,lost_w,set(present)))
        certificates[lost_j,lost_w]=present
    audit(d,active,rows)
    print("未加原说" if before else "含原说","边界",len(certificates),
          "模型逐律回代",len(rows),"反证重放",rejected)

    # 三个完整赋值相差的项均在该分书的可见范围之外。
    for book, missing, code in (("SH", [None] if before else WU, lambda x:(None,x)),
                                ("WB", TRIAD, lambda x:(x,None))):
        changes=set()
        for x in missing:
            models={pair:m for pair,m in certificates[code(x)].items() if pair[0 if book=="SH" else 1]=="+"}
            sig={frozenset(a for a in m if abs(a) in visible[book]) for m in models.values()}
            require(len(sig)==1 and len(models)==3, ("需另取同一书内赋值",book,x,[sorted(v ^ next(iter(sig))) for v in sig]))
            v=list(models.values())
            changes.update(v[0]^v[1],v[1]^v[2])
        print(book,"整行相同的三值反例",len(missing),"组，差异只在",sorted(changes))

    # EvidenceComparison.compress 把任意缺项归到一份极大给证。各组只需按齐备与否计数。
    groups={}
    for (j,w), checked in certificates.items():
        m=int(j is None)+2*int(not before and w is None)
        pairs=frozenset(checked)
        require(groups.setdefault(m,pairs)==pairs,("同类边界不同答",m))
    unchanged = full = total = 0
    for m,pairs in sorted(groups.items()):
        left = 1 if m & 1 else 2**len(TRIAD)-1
        right = 2**len(WU) if before else (1 if m & 2 else 2**len(WU)-1)
        count=left*right
        total+=count
        diagonal=frozenset(p for p in pairs if p[0]==p[1])
        require(diagonal,"无相容对角见证")
        print(NAMES[m],count,"两列",sorted(pairs),"加等同",sorted(diagonal))
        if all({p[i] for p in pairs}=={p[i] for p in diagonal} for i in range(2)):
            unchanged+=count
        if pairs==diagonal:
            full+=count
    require(total==2**len(TRIAD|WU),"分类计数未覆盖全部菜单")
    print("加等同后，两标签各自答案集均不变",unchanged,"全部原模型均保留",full)
    return certificates


def main():
    d=Diagnosis(Corpus(),"joint","joint")
    inspect(d)
    mask,_=scopes(d.corpus.g,"joint")
    visible={k:{x for x,m in mask.items() if m&(1<<BOOK.index(k))} for k in ("SH","WB")}
    print("按本书实引的无号项", {k:len(xs) for k,xs in visible.items()})
    before=verify(d,True,visible)
    after=verify(d,False,visible)
    # 补入原说前的完整旧赋值须能指出受影响的律，不能只看标签总数。
    witness=before[None,None]["+-"]
    lost=[j for j in d.active if witness.issuperset(d.laws[j][0]) and d.laws[j][1] not in witness]
    require(lost==[ADD],("另有违规律",lost))
    print("复入原说后，原先J肯定、W明否模型违反",lost)
    p,active=equality(d)
    rows=[(sorted(d.background|((TRIAD|WU)-{j,w})),sorted(m))
          for (j,w),vals in after.items() for pair,m in vals.items() if pair[0]==pair[1]]
    _audit(p, active, dict(inputs=[x for x,m in rows],model=[m for x,m in rows],bad=[]))
    ids,base,old=expand(d.corpus.g,"joint")
    fixed=[sorted(d.fixed|set(xs)) for xs in base["inputs"]]
    revised=check(p,active,fixed,d.shared,d.fixed)
    failures=[k for k,m in zip(ids,revised) if not m]
    outside=[k for k,m in zip(ids,old["model"]) if sign(m,J)!=sign(m,W)]
    print("加等同后可补规定列",len(ids)-len(failures),"/",len(ids),"不可补",failures[:10],
          "原见证不再逐字合格",len(outside),"前十列",outside[:10])
    for k in outside:
        i=ids.index(k)
        labels=[label for label,col in d.corpus.g["profiles"]["joint"]["mandatory"].items() if col==k]
        print("规定列",k,"来历",labels,"另给",sorted(set(fixed[i])-d.fixed),
              "原见证",sign(old["model"][i],J)+sign(old["model"][i],W),
              "新见证",sign(revised[i],J)+sign(revised[i],W) if revised[i] else "无解")
    extra=d.solve(TRIAD|WU|{3289})
    require(extra["status"]=="incompatible" and any(r.get("law")==53688 for r in extra["reasons"]),
            "另给脉浮后须复核")
    d.replay_conflict(extra,None)
    print("补脉浮后已无模型，不能报告自动判别。触发",sorted({25168,36068,53688}&set(extra["fired"])))


if __name__=="__main__":
    main()
