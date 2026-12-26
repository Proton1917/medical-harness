"""从每个有实质内容的分项取完整对象、类型、量词、条件和有向结论。
未采纳的式与主张分表；有实质内容的问句给出可询问的命题，不加入真值表。
"""
from collections import Counter,defaultdict
from global_accounting import status
from global_choices import ACTIVE
from global_math import CONFIGS,freeze
from global_ledger import require
from global_program import Table,content,selector,circumstances,ordered_codes
from global_terms import FALLBACK


def _connections(g,research):
    """旧题的证据与采用后的引文位置分别留存。交叠只说明可回查，不能直接作推理边。"""
    citations=g["citations"]
    source={p["key"]:p for p in research["locations"]}
    out={}
    for batch in research["studies"]:
        for q in batch["findings"]:
            old=g["questions"][q["id"]]
            require(q["proofs"]==old["theorem_signatures"] and
                    all(k in g["dependencies"] for k in q["proofs"]),q["id"])
            uses=[]
            for line,ranges in zip(q["evidence"],old["evidence_hits"]):
                loc=source[line["key"]]
                records=set()
                for left,right,_ in ranges:
                    require(loc["text"][left:right]==line["quote"],q["id"])
                    for item in loc["items"]:
                        ref=citations[item["id"]].get("source_span")
                        sections=[ref] if ref and ref["role"]=="corrected" else (
                                [item,ref] if ref else [item])
                        if any(t["end"]>left and t["start"]<right for t in sections):
                            records.add(item["id"])
                uses.append(sorted(records))
            require(len(uses)==len(q["evidence"]),q["id"])
            out[q["id"]]=uses
    return out


def _inactive(g):
    """未启用的分项只登记结构。保留原关系、作用力与参数表；不可据此触发主表。"""
    p=g["program"]
    t=Table()
    t.atoms=list(p["atoms"])
    t.names={freeze(a):j for j,a in enumerate(t.atoms) if j}
    links={}
    base=len(t.atoms)
    for k,c in g["citations"].items():
        if c["math"]!="bound":continue
        variants=g["parameters"].get(k,{})
        f=g["formulae"][c["formula"]]
        reasons=defaultdict(int)
        for n in range(4):
            use=status(c,n)
            if use not in ACTIVE:
                choice="original" if n==0 else "selected"
                reasons[use,choice if choice in variants else "main"]|=1<<n
        stages=[]
        for (use,branch),mask in reasons.items():
            form=variants.get(branch,f)
            if use=="undecoded_original":
                stages.append(dict(reason=use,branch=branch,mask=mask,kind="unresolved_reading"))
                continue
            t.declaration(k,form,mask,"conditional")
            # 同一条可有前一项引过的支，按实际出处与掩码双向取回。
            js=[j for j in t.routes[k] if t.sources[j][k]&mask]
            require(js,("非断言未实例化",k))
            purpose="question" if use=="question" else "variant" if use in ("variant","original_parameter") else "conditional"
            stages.append(dict(reason=use,branch=branch,mask=mask,kind=purpose,laws=js))
        if stages:links[k]=stages
    def encode(value):
        if type(value) in (tuple,list):return [encode(v) for v in value]
        return value
    return dict(first_atom=base,extra_atoms=encode(t.atoms[base:]),laws=[[*law,t.sources[j]] for j,law in enumerate(t.rules)],
                options=t.options,items=links,active=False,
                scope="本表只存候选命题和参数。编号在本表内取律，原子先查主表，再按 first_atom 取扩展。"
                      "引述、设例与未决值不会因在此出现就成为医学事实。")


def _audit(g):
    fms,cs,p=g["formulae"],g["citations"],g["program"]
    same={}
    uses=Counter()
    schema=defaultdict(set)
    templates=g["instantiation"]
    signs=Counter()
    for k,c in cs.items():
        i=c["formula"]
        f=fms[i]
        if c["math"]=="reference":continue
        if c["math"]=="variable":
            require(k in g["open_models"]["items"] and c["open_proof"] in g["dependencies"],k)
            uses["open"]+=1
            continue
        require(c["math"]=="bound" and f["args"] and f["relation"] and f["predicate"] and
            f["subject"][0] and f["object"][0] and f["subject"][1] and f["object"][1],("实质项缺少实参",k))
        if f["predicate"] in FALLBACK and f["args"].get("arguments",{}).get("operator")=="relation":
            remaining=set(f["args"])-{"arguments","subject_variable","target_term","source_term","time_role",
                  "source","target","context","field","relation","subject","value","name","action","type","predicate","domain"}
            require(remaining,("只保留无约束的关系标签",k))
        require(sorted(f["args"])==templates["templates"][templates["formula"][i]]["parameters"] and
                k in g["quantifiers"]["index"],("模板不能恢复全部参数",k))
        if status(c,2)=="parameter":
            require(k in g["premises"] and all(case["bindings"] for case in g["premises"][k]),k)
            uses["premise"]+=1
        elif status(c,2) in ACTIVE:uses["direct"]+=1
        else:uses["inactive"]+=1
        # 同式同实参在联合程序里不能分配为不同医学命题。
        key=(freeze(selector(k,f)),freeze(content(k,f)),
             tuple(tuple((freeze(a),v) for a,v in part) for part in circumstances(k,f)))
        require(same.setdefault(i,key)==key,("共用公式但条件或作用对象不同",k))
        role=f["args"].get("application",{})
        op=role.get("operator",role.get("type",f["predicate"]))
        schema[op].add((f["subject"][0],f["object"][0],f["frame"]))
        signs[f["quantifier"]]+=1
    require(sum(uses.values())==g["ledger"]["total"]["substantive"],"数学表达检查分母不等")
    return dict(joint=dict(uses),quantifiers=dict(signs),expressions=len(same),
                signatures={name:[list(v) for v in sorted(vals)] for name,vals in sorted(schema.items())})


def build(g,research):
    return dict(**_audit(g),inactive=_inactive(g),study_items=_connections(g,research),
        proof_source="questions",proof_graph="dependencies",
        scope="主表从分项的 laws 和具体配置取值，合成前件从 premises 取各个实参，"
           "未决量查 open_models。问题由 study_items 依原引文次序回查，重叠位置不表示旧证明已证明新的全称判断。")


def verify(g,research):
    d=g["registry"]
    require(all(d[k]==x for k,x in _audit(g).items()) and d["study_items"]==_connections(g,research),
            "命题、实参范围或旧题回接错误")
    ext=d["inactive"]
    require(ext==_inactive(g) and ext["first_atom"]==len(g["program"]["atoms"]) and
            ext["active"] is False,"未采纳的表达被改写")
    # 从独立验收器重建明否、量词与时序前件，不依赖 dormant 表的路由。
    from verify_global import needed
    ids={freeze(x):i for i,x in enumerate([*g["program"]["atoms"],*ext["extra_atoms"]]) if i}
    for k,c in g["citations"].items():
        if c["math"]!="bound":continue
        positions=ext["items"].get(k,[])
        for n,cfg in enumerate(CONFIGS):
            use=status(c,n)
            here=[m for m in positions if m["mask"]&(1<<n)]
            require(len(here)==int(use not in ACTIVE),("未采纳项遗漏或重复",k,cfg))
            if not here:continue
            row=here[0]
            require(row["reason"]==use,(k,cfg))
            if use=="undecoded_original":
                require(row["kind"]=="unresolved_reading" and c["original_text_only"],k)
                continue
            f=g["parameters"].get(k,{}).get(row["branch"],g["formulae"][c["formula"]])
            head=ids[freeze(content(k,f))]*(-1 if f["mode"]=="否定" else 1)
            actual=set()
            for j in row["laws"]:
                body,h,role,refs=ext["laws"][j]
                require(refs[k]&(1<<n),(k,cfg,j))
                if role in ("direct","record","existence"):actual.add((tuple(body),h))
            require(actual=={(b,head) for b in needed(k,f,ids)},("未启用项的数学内容不等",k,cfg))
    return True
