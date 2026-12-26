"""比较固定全表下 joint 与 strict 的两种极小输入。每个编号都指向本配置
conflicts.inputs 的零基下标。固定受诊者时沿用 clusters 指向的原编号，
只从参与集合比较的条件中扣除受诊者，不改动原证书。
"""
from global_closure import accepted
from global_conflicts import relevant
from global_ledger import require
from global_solver_archive import open_table
from global_solver_patient import _topic
from global_solver_projection import _incidence, _all_inside, _verification_index

PROOFS = ["MedicalHarness.Global."+k for k in (
    "Joint.cover_exact","Joint.inherited_conflict","Solver.Provenance.monotone",
    "Solver.Provenance.fixed_rules","Solver.Patient.projected_cover")]
NAMES=("joint","strict")


def _difference(left,right):
    return dict(joint=len(left),strict=len(right),intersection=len(left & right),
                union=len(left | right),joint_only=sorted(left-right),strict_only=sorted(right-left))


def _read(g):
    """只查已生成的固定边界及患者投影。重新从原生效律提取两份允许输入域。"""
    program=g["program"]
    patient=g["patient_projection"]
    t=_topic(g)
    require(t==patient["topic"],"比较投影的受诊者标记不符")
    domains,rules,ordinary,patients={},{},{},{}
    for name in NAMES:
        raw=g["conflicts"][name]
        if isinstance(raw["cores"],dict):raw=open_table(raw,validation=True)
        active=list(accepted(program["laws"],name))
        external=relevant(program["laws"],active)[0]
        require(active==g["profiles"][name]["active"] and raw["external"]==sorted(external)
                and t in external and -t not in external and raw["uncovered"]==0,
                ("跨配置比较的规则或输入范围不符",name))
        domains[name],rules[name]=external,set(active)
        rows={}
        for i,(n,_) in enumerate(raw["inputs"]):
            require(type(n) is int and 0<=n<len(raw["cores"]),("边界未指向逐支反证",name,i))
            xs=raw["cores"][n][0]
            facts=frozenset(xs)
            require(facts and len(facts)==len(xs) and facts<=external,("边界输入不符",name,i))
            rows[i]=facts
        ordinary[name]=rows
        keep=[i for i,_ in patient["profiles"][name]["clusters"]]
        require(keep==sorted(set(keep)) and all(type(i) is int and i in rows for i in keep),
                ("患者投影的原编号错误",name))
        patients[name]={i:rows[i]-{t} for i in keep}
        for table in (rows,patients[name]):
            require(all(table.values()) and len(set(table.values()))==len(table),
                    ("极小输入重复或为空",name))
    meta=dict(rules=_difference(rules["joint"],rules["strict"]),
              domain=_difference(domains["joint"],domains["strict"]),
              topic=t,proofs=list(PROOFS),
              scope="比较同一有向表中两份配置的固定输入边界。ordinary 为原外给域，patient 固定受诊者后只比额外条件。"
                    "编号回指本配置 conflicts.inputs。common 每对依次为联合、严格编号。"
                    "各侧独有项中，covered 列本侧编号和对侧全部更小边界号，compatible 列对侧局部有模型的编号，"
                    "outside 列本侧编号和对侧域外项。未判定跨列共同模型或临床可见性。")
    return meta,domains,ordinary,patients


def _summary(tables,common):
    a,b=map(len,(tables["joint"],tables["strict"]))
    return dict(joint=a,strict=b,intersection=common,union=a+b-common,
                joint_only=a-common,strict_only=b-common)


def _partition(tables,domains):
    """按有符号原子集合配对。某边界离开另一张极小表后，可能仍含更小的冲突。"""
    left,right=tables["joint"],tables["strict"]
    reverse={xs:k for k,xs in right.items()}
    pairs=[[i,reverse[xs]] for i,xs in left.items() if xs in reverse]
    del reverse
    result=dict(summary=_summary(tables,len(pairs)),common=pairs)
    for side,other,pos in (("joint","strict",0),("strict","joint",1)):
        matched={pair[pos] for pair in pairs}
        ids=list(tables[other])
        targets=list(tables[other].values())
        index=_incidence(targets)
        covered,compatible,outside=[],[],[]
        for i,xs in tables[side].items():
            if i in matched:continue
            missing=xs-domains[other]
            if missing:
                outside.append([i,sorted(missing)])
                continue
            hits=_all_inside(xs,index,targets)
            if hits:covered.append([i,[ids[n] for n in hits]])
            else:compatible.append(i)
        result[side+"_only"]=dict(covered=covered,compatible=compatible,outside=outside)
    return result


def build(g):
    meta,domains,ordinary,patients=_read(g)
    return dict(meta,ordinary=_partition(ordinary,domains),patient=_partition(patients,domains))


def _verify(tables,domains,result,*,source=None,topic=None):
    """核证端按全表频次构造独立的前缀索引，不采用生成端分桶或其配对结果。"""
    require(set(result)=={"summary","common","joint_only","strict_only"},"比较表字段错误")
    pairs=result["common"]
    require(all(type(i) is int and type(k) is int for i,k in pairs)
            and pairs==sorted(pairs) and len({i for i,k in pairs})==len({k for i,k in pairs})==len(pairs),
            "共同边界编号有重复或无序")
    require(all(i in tables["joint"] and k in tables["strict"]
                and tables["joint"][i]==tables["strict"][k] for i,k in pairs),
            "同一输入的两侧编号错配")
    require(result["summary"]==_summary(tables,len(pairs)),"交并计数不符")
    for side,other,pos in (("joint","strict",0),("strict","joint",1)):
        rows=tables[side]
        counterpart=tables[other]
        ids=list(counterpart)
        lookup=_verification_index(list(counterpart.values()))
        if source is not None:
            # 复验每条原边界都投影到某条保留项，保留项自身只命中本项。
            for k,facts in source[other].items():
                hits=lookup(facts-{topic})
                require(hits and (k not in counterpart or [ids[n] for n in hits]==[k]),
                        ("固定患者后缺边界或仍有真超集",other,k))
        both={p[pos]:p[1-pos] for p in pairs}
        part=result[side+"_only"]
        require(set(part)=={"covered","compatible","outside"},"独有项分类字段不符")
        covered,compatible,outside=part["covered"],part["compatible"],part["outside"]
        for seq in ([i for i,_ in covered],compatible,[i for i,_ in outside]):
            require(seq==sorted(set(seq)) and all(type(i) is int and i in rows for i in seq),
                    ("独有项编号无效或重复",side))
        require(len(rows)==len(both)+len(covered)+len(compatible)+len(outside),
                ("独有项与共同项数目不符",side))
        covered,compatible,outside=dict(covered),set(compatible),dict(outside)
        for i,xs in rows.items():
            missing=xs-domains[other]
            if missing:
                require(outside.get(i)==sorted(missing),("域外项错接",side,i))
                continue
            hits=[ids[n] for n in lookup(xs)]
            if i in both:
                require(hits==[both[i]],("共同项遗漏或含更小项",side,i))
            elif hits:
                require(covered.get(i)==hits and all(type(k) is int and counterpart[k]<xs
                        for k in covered[i]),("遗漏覆盖、等项冒充真包含或反向错接",side,i))
            else:
                require(i in compatible,("未覆盖输入的判定有误",side,i))
    return result["summary"]


def verify(g):
    controls()
    data=g["profile_comparison"]
    meta,domains,ordinary,patients=_read(g)
    require(set(data)==set(meta)|{"ordinary","patient"} and all(data[k]==v for k,v in meta.items()),
            "两配置比较的依据、适用范围或原表差异不符")
    if "dependencies" in g:
        require(all(k in g["dependencies"] for k in PROOFS),"缺少跨配置比较所用定理")
    raw=_verify(ordinary,domains,data["ordinary"])
    fixed=_verify(patients,domains,data["patient"],source=ordinary,topic=meta["topic"])
    # 仅在一方确实保留另一方每条有向律时，冲突才必须沿此方向继承。
    # 域外项单列，绝不把对侧不可送验的条件算作有模型。
    for low,high in (("joint","strict"),("strict","joint")):
        if meta["rules"][low+"_only"]:continue
        for key in ("ordinary","patient"):
            part=data[key]
            require(not part[low+"_only"]["compatible"] and not part[high+"_only"]["covered"],
                    ("冲突继承与实际规则包含方向矛盾",key,low,high))
    return dict(ordinary=raw,patient=fixed)


def controls():
    """独立小表保留多重吸收，区分域外、明否、未覆盖与反方向更小的边界。"""
    from copy import deepcopy
    from controls import reject
    tables=dict(joint={0:frozenset({1,2}),3:frozenset({3}),4:frozenset({4}),
                       7:frozenset({5}),8:frozenset({6})},
                strict={1:frozenset({1}),5:frozenset({2}),7:frozenset({3}),
                        9:frozenset({-5}),10:frozenset({6,7})})
    domains=dict(joint={1,2,3,4,5,-5,6,7},strict={1,2,3,5,-5,6,7})
    row=_partition(tables,domains)
    require(row["common"]==[[3,7]] and row["joint_only"]==
            dict(covered=[[0,[1,5]]],compatible=[7,8],outside=[[4,[4]]]) and
            row["strict_only"]==dict(covered=[[10,[8]]],compatible=[1,5,9],outside=[]),
            "有符号输入或多个覆盖被混同")
    _verify(tables,domains,row)
    for change,label in ((lambda d:d["common"][0].reverse(),"对侧编号错位"),
                         (lambda d:d["joint_only"]["covered"][0][1].pop(),"漏掉另一更小冲突"),
                         (lambda d:d["strict_only"]["compatible"].pop(),"漏掉对侧相容项"),
                         (lambda d:d["joint_only"]["outside"][0][1].clear(),"域外项遗漏")):
        bad=deepcopy(row)
        change(bad)
        reject(lambda:_verify(tables,domains,bad),label)
