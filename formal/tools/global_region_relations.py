"""在一份全局参数和同一非空观察域上联立三对外延。
每个组合的三位五进制数依次表示 BC、AB、AC。正例提供共同模型，
反例按包含最小的不可行开关集及每种参数缺少的见证域给出。
"""
from collections import Counter, defaultdict
from itertools import product
import io

from global_ledger import require
from global_regions import table, FAMILIES
from global_replay import invoke

PAIRS = {"BC":(2,4),"AB":(1,2),"AC":(1,4)}
NAMES = ["相等","左真包含于右","右真包含于左","真重叠","互斥"]
# 从低位起依次要求交集、左差、右差非空。未置位的区域必须为空。
ZONES = (1,5,3,7,6)
TRIPLES = tuple(product(range(5),repeat=3))
PROOFS = ["MedicalHarness.Global.Solver.RelationShapes."+name for name in
          ("pair_exact","joint_exact","checked","three_witnesses","incompatible_equalities",
           "forced_overlap","common_container")]


def _minimal(masks):
    return [m for m in sorted(masks) if all((m^(1<<j)) not in masks for j in range(8) if m>>j&1)]


def _bits(index):
    return sum(1<<i for i in index)


def _source(group,name):
    args,points=table(group["pools"],name)
    base=group["experiments"][name]
    require(points==base["points"] and len(base["proof"]["rows"])==256,("脉候候选错位",name))
    # 点索引沿用原试验。最低三位分别为该诊察点的 A、B、C。
    source=group["pools"][base["rule52"]]
    require(all(all((v if r>>i&1 else -v) in source["model"][r]
                    for i,v in enumerate(source["fields"][:3])) for r in set(points)),
            ("脉名不符原始模型",name))
    require(all(all(points[i]&bit for i in args["domains"][key])
                for key,bit in (("name_A",1),("name_B_with_features",2),("name_C_with_features",4))),
            ("非空要求缺项",name))
    return args,points


def _program(args,points):
    needs={key:_bits(v) for key,v in args["domains"].items()}
    sides={k:_bits(i for i,p in enumerate(points) if p&k) for k in (1,2,4)}
    zones=[]
    for name,(x,y) in PAIRS.items():
        left,right=sides[x],sides[y]
        zones.append([(name+"/交集",left&right),(name+"/左差",left & ~right),
                      (name+"/右差",right & ~left)])
    params={k:_bits(i for i,s in enumerate(args["parameters"]) if s==k)
            for k in sorted(set(args["parameters"]))}
    available=[]
    for m in range(256):
        allowed=_bits(i for i,x in enumerate(args["masks"]) if x & m == m)
        available.append([(k,allowed&v) for k,v in params.items()])
    for triple in TRIPLES:
        domains=dict(needs)
        excluded=0
        for q,partition in zip(triple,zones):
            for j,(key,bits) in enumerate(partition):
                if ZONES[q] >> j & 1:
                    domains[key]=bits
                else:
                    excluded |= bits
        yield domains,excluded,available


def _summary(rows):
    possible=[row for row in rows if row["joint"]]
    forced={}
    for name in PAIRS:
        found=defaultdict(set)
        for row in possible:
            shapes=row["pairs"][name]
            if len(shapes)==1:
                found[shapes[0]].add(row["mask"])
        forced[name]=[dict(shape=k,count=len(ms),minimal=_minimal(ms)) for k,ms in sorted(found.items())]
    return dict(compatible=len(possible),feasible=sum(len(r["joint"]) for r in rows),
                total=256*125,forced=forced)


def _build_family(args,points):
    models,lookup,cover=[],{},[]
    rows=[dict(mask=m,joint=[],pairs={n:[] for n in PAIRS}) for m in range(256)]
    for code,(needs,excluded,available) in enumerate(_program(args,points)):
        failed={}
        for mask,pools in enumerate(available):
            missing=[]
            for theta,pool in pools:
                permitted=pool & ~excluded
                selected=0
                for key,domain in needs.items():
                    candidates=permitted & domain
                    if not candidates:
                        missing.append([theta,key])
                        break
                    if not selected & domain:
                        selected |= candidates & -candidates
                else:
                    identity=(theta,selected)
                    if identity not in lookup:
                        ids=[]
                        while selected:
                            bit=selected & -selected
                            ids.append(bit.bit_length()-1)
                            selected ^= bit
                        lookup[identity]=len(models)
                        models.append(dict(parameter=theta,points=ids))
                    rows[mask]["joint"].append([code,lookup[identity]])
                    break
            else:
                failed[mask]=missing
        cover.append(dict(code=code,count=len(failed),minimal=[[m,failed[m]] for m in _minimal(failed)]))
    for row in rows:
        for j,key in enumerate(PAIRS):
            row["pairs"][key]=sorted({TRIPLES[c][j] for c,_ in row["joint"]})
    return dict(rows=rows,models=models,cover=cover,summary=_summary(rows))


def _pair_type(left,right):
    require(left and right,"空外延不得充作五种关系的见证")
    if left==right:return 0
    if left<right:return 1
    if right<left:return 2
    return 4 if left.isdisjoint(right) else 3


def _shape(sets):
    return tuple(_pair_type(sets[x],sets[y]) for x,y in PAIRS.values())


def _occupancies():
    # 只按三种脉名的归属，不按额外假设切分。全不属三者的点对关系无影响。
    out=[]
    for bits in range(128):
        cells=[v for v in range(1,8) if bits>>(v-1)&1]
        sets={x:{v for v in cells if v&x} for x in (1,2,4)}
        if all(sets.values()):
            out.append((bits,cells,TRIPLES.index(_shape(sets))))
    return out


def _enumerate(args,points,patterns,mask):
    """独立判定。逐一尝试七种非空归属格子的出现模式，同一参数内合并所能覆盖的输入域。"""
    answer=set()
    for case_support in patterns.values():
        cells=[0]*8
        available=0
        for i,bits in case_support:
            if args["masks"][i] | mask == args["masks"][i]:
                cell=points[i]&7
                cells[cell] |= bits
                if cell:available |= 1<<(cell-1)
        for need,chosen,code in OCCUPANCIES:
            if available & need != need or code in answer:continue
            covered=cells[0]
            for c in chosen:covered |= cells[c]
            if covered+1==1<<len(args["domains"]):answer.add(code)
    return answer


OCCUPANCIES=_occupancies()


def _verify_family(args,points,base,data):
    rows=data["rows"]
    domains={k:set(v) for k,v in args["domains"].items()}
    require(len(rows)==256 and len(data["cover"])==125,"配置或关系组合遗漏")
    patterns=defaultdict(list)
    for i,p in enumerate(args["parameters"]):
        coverage=sum(1<<j for j,d in enumerate(domains.values()) if i in d)
        patterns[p].append((i,coverage))
    verified=[]
    for model in data["models"]:
        theta=model["parameter"]
        ids=model["points"]
        require(type(theta) is int and ids and ids==sorted(set(ids)) and
                all(type(i) is int and 0<=i<len(points) and args["parameters"][i]==theta for i in ids),
                "不在同一参数解释下")
        require(all(not d.isdisjoint(ids) for d in domains.values()),"见证漏掉必要病例")
        sets={x:{i for i in ids if points[i]&x} for x in (1,2,4)}
        gates=255
        for i in ids:gates &= args["masks"][i]
        verified.append((TRIPLES.index(_shape(sets)),gates))
    used=set()
    reject=[set() for _ in TRIPLES]
    for m,row in enumerate(rows):
        require(m==row["mask"],"开关位错序")
        actual=set()
        for code,j in row["joint"]:
            require(type(j) is int and 0<=j<len(verified) and type(code) is int and
                    verified[j][0]==code and verified[j][1]&m==m and code not in actual,
                    ("三对关系不能由这个模型同时满足",m,code))
            actual.add(code)
            used.add(j)
        require(actual==_enumerate(args,points,patterns,m),("归属格独立枚举不符",m))
        previous=base["proof"]["rows"][m]
        require(bool(actual)==(previous["model"] is not None),("原模型遗漏",m))
        # 对照旧表三个单列查询及前三个假设。三对联立仍须由一份模型证明。
        for bit,k in enumerate(("B_and_C","only_B","only_C")):
            hits={bool(ZONES[TRIPLES[c][0]] & (1<<bit)) for c in actual}
            q=previous["targets"][k]
            require((True in hits)==(q["yes"] is not None) and
                    (False in hits)==(q["no"] is not None),("旧交差查询不符",m,k))
        for k,idx,yes in (("H1",1,{0,2}),("H2",2,{0,2}),("H3",0,{4})):
            hits={TRIPLES[c][idx] in yes for c in actual}
            q=previous["hypotheses"][k]
            require((True in hits)==(q["yes"] is not None) and
                    (False in hits)==(q["no"] is not None),("原假设判定不符",m,k))
        require(row["pairs"]=={k:sorted({TRIPLES[c][i] for c in actual})
                                for i,k in enumerate(PAIRS)},("逐对投影不符",m))
        for c in range(125):
            if c not in actual:reject[c].add(m)
    require(used==set(range(len(verified))),"模型有遗漏或多余")
    for i,(needs,excluded,available) in enumerate(_program(args,points)):
        entry=data["cover"][i]
        minima=set()
        for m,bad in entry["minimal"]:
            require(m in reject[i] and m not in minima and
                    all((m ^ (1<<j)) not in reject[i] for j in range(8) if m >> j & 1),
                    ("非极小排除",i,m))
            minima.add(m)
            require([p for p,_ in bad]==sorted(patterns),"遗漏全局参数分支")
            for p,k in bad:
                require(k in needs and not (dict(available[m])[p]&~excluded&needs[k]),
                        ("无解理由没有排除该参数",i,m,p,k))
        require(i==entry["code"] and entry["count"]==len(reject[i]) and
                {m for m in range(256) if any(u&m==u for u in minima)}==reject[i],
                ("不可能组合覆盖不全",i))
    require(data["summary"]==_summary(rows),"边界汇总不符")


def _boundaries(group,data):
    """记录关掉一项即可恢复另一种关系的真实模型。点号均回指相应族。"""
    base=data["open"]["rows"][0]
    separate=[]
    # B、C 互斥，A=B，A=C。各自都有见证，却不能同时成立。
    for index,value in enumerate((4,0,0)):
        code,j=next(x for x in base["joint"] if TRIPLES[x[0]][index]==value)
        separate.append([code,j])
    require(not any(c==100 for c,_ in base["joint"]),"把三个模型拼成同一个域")
    contrast=[]
    for family,key in (("open","AC"),("retained","AB"),("retained","AC")):
        pair=list(PAIRS).index(key)
        tab=data[family]
        row=tab["rows"][164]
        require(row["pairs"][key]==[3],("三项假设不再强制真重叠",family,key))
        _,xs=_source(group,family)
        chosen=row["joint"][0][1]
        ids=tab["models"][chosen]["points"]
        x,y=PAIRS[key]
        witnesses=[next(i for i in ids if (bool(xs[i]&x),bool(xs[i]&y))==flags)
                   for flags in ((True,True),(True,False),(False,True))]
        drops=[]
        for k in (3,6,8):
            m=164 ^ (1<<(k-1))
            c,j=next(a for a in tab["rows"][m]["joint"] if TRIPLES[a[0]][pair]!=3)
            drops.append(dict(drop="H"+str(k),mask=m,code=c,model=j))
        contrast.append(dict(family=family,pair=key,mask=164,model=chosen,
                             intersection=witnesses[0],left_only=witnesses[1],right_only=witnesses[2],
                             deletions=drops))
    return dict(separate=dict(family="open",mask=0,code=100,individual=separate),
                forced_overlap=contrast,alignment={k:v["rows"][164]["pairs"] for k,v in data.items()})


def _settings():
    return dict(pairs=list(PAIRS),shapes=NAMES,encoding="组合号为 BC × 25 + AB × 5 + AC，下标从零开始。",
                scope="原有九种读法和各自的八项选择分别计算。每个可行组合共用一个非空观察域和同一套参数。"
                      "点号回指同一读法的候选点。仅按表内逐点约束和预先指定的非空要求计算。",
                proofs=PROOFS)


def build(g):
    group=g["regions"]
    data={key:_build_family(*_source(group,key)) for key in FAMILIES}
    return dict(_settings(),families=data,boundaries=_boundaries(group,data))


def verify(g):
    group=g["regions"]
    record=g["relation_shapes"]
    for k,v in _settings().items():
        require(record[k]==v,("关系方向或范围错位",k))
    data=record["families"]
    require(set(data)==set(FAMILIES)==set(group["experiments"]),"读法不齐")
    for name,entry in data.items():
        _verify_family(*_source(group,name),group["experiments"][name],entry)
    require(record["boundaries"]==_boundaries(group,data),"反例或最小假设变动")
    controls()
    _negative(group,data["open"])
    return sum(d["summary"]["feasible"] for d in data.values())


def controls():
    # θ₀ 能同时见交集和左差，θ₁ 能见交集和右差，任何一个 θ 都没有真重叠见证。
    points=[3,7,5,7]
    args=dict(masks=[255]*4,parameters=[0,0,1,1],
              domains={"A":[0,1,2,3],"B":[0,1,3],"C":[1,2,3]})
    separate=_build_family(args,points)
    require(separate["rows"][0]["pairs"]["BC"]==[0,1,2],"逐列借用参数或错误要求互斥")
    common=_build_family(dict(args,parameters=[0]*4),points)
    require(3 in common["rows"][0]["pairs"]["BC"],"共同模型漏真重叠")
    require(len(OCCUPANCIES)==109 and len({x[2] for x in OCCUPANCIES})==54,
            "非空三域基本关系未穷尽")


def emit(g):
    """每个零号位置由 Lean 直接检查无模型，不信任 Python 的极小集合或组合计数。"""
    buf=io.StringIO()

    def write(xs):
        buf.write(" ".join(map(str,xs))+"\n")

    write([len(FAMILIES)])
    for key in FAMILIES:
        args,points=_source(g["regions"],key)
        data=g["relation_shapes"]["families"][key]
        write([len(points),len(args["domains"]),len(data["models"])])
        write(args["masks"])
        write(args["parameters"])
        write([r&7 for r in points])
        for ds in args["domains"].values():write(ds)
        for model in data["models"]:write([model["parameter"],*model["points"]])
        for row in data["rows"]:
            slots=[0]*125
            for c,j in row["joint"]:slots[c]=j+1
            write([row["mask"],*slots])
    return buf.getvalue()


def replay(g):
    print(invoke(["--run","ReplayRelationShapes.lean"],emit(g),len(FAMILIES)),flush=True)


def _negative(group,source):
    from copy import deepcopy
    from controls import reject

    args,points=_source(group,"open")
    base=group["experiments"]["open"]
    for label,bad in [
            ("遗漏不可行组合的参数反证",lambda x:x["cover"][100]["minimal"][0][1].pop()),
            ("伪造相等且互斥",lambda x:x["rows"][0]["joint"].append([100,0])),
            ("逐诊更换公共参数",lambda x:x["models"][0].update(parameter=1-x["models"][0]["parameter"])),
            ("遗漏真实共同模型",lambda x:x["rows"][164]["joint"].pop())]:
        copy=deepcopy(source)
        bad(copy)
        reject(lambda:_verify_family(args,points,base,copy),label)
