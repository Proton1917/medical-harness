"""制本和本草主体共用一张带类型的属性表。病例只在完整前件成立时读取对象。
所有来源、条件、变体值通过分项标识和配置取得，表中不复制整段引文。
"""
from collections import Counter,defaultdict
from global_book_terms import METHODS
from global_books.sh import MEMBER_ROLE
from global_math import CONFIGS,freeze
from global_ledger import require
from global_program import content

_PROOFS=["MedicalHarness.Global.Interpretation.Objects."+s for s in (
    "single_iff","guarded_iff","object_projection","common_iff","no_switch","keep_conflict",
    "no_prescription")]
_MEMBER={"列药","组成","入方","丸衣","减味"}
_AMOUNT={"用量","原量","校读量"}
_QUALIFIER={"处理","制法","修治","用量","取材","选用","取材部位","代用","替代物"}
_MATERIAL={"味","性","毒性","原称","别名","部位或所取物","状态限定","附载对象","合称","色"}


def _form(forms,citations,parameters,k,n):
    branch="selected" if n else "original"
    return parameters.get(k,{}).get(branch,forms[citations[k]["formula"]])


def _amount(q):
    # 原单位内比较。等分只给比例关系，不冲抵枚数、重量或容量。
    if q.get("op") in ("sum","components"):
        terms=q["terms"]
        require(terms and all(x.get("unit") and x.get("dimension") and
            type(x.get("numerator")) is int and type(x.get("denominator")) is int and
            x["denominator"]>0 for x in terms),("量词不完整",q))
        return ("terms",freeze(terms))
    return freeze(q)


def _process_kind(relation):
    # 复用分书已经确定的参数角色。选材、规格、采期、加入时点不是炮制动作。
    return MEMBER_ROLE.get(relation,METHODS.get(relation))


def _process_value(k,f,citations):
    """按药位内制法来源的次序读整列。入方和用量也带整列，不能占用动作序位。"""
    a=f["args"]
    kind=_process_kind(f["relation"])
    require(kind and kind==citations[k]["role"],("药位限定角色",k,kind))
    if "prepared" in a:
        refs=[s for s in citations[k]["joint"] if citations[s]["role"]=="preparation"]
        require(kind=="preparation" and refs.count(k)==1 and len(refs)==len(a["prepared"]),
                ("制法在整列中没有唯一位置",k,refs))
        offset=refs.index(k)
        return dict(kind=kind,value=a["prepared"][offset],offset=offset)
    require(kind in a,("药位限定缺实参",k,kind))
    return dict(kind=kind,value=a[kind])


def _process_index(index,forms,citations,program,items):
    """逐项回到分书表。原子不含的实参只由分项及公式给出，不改写原程序。"""
    sources={}
    groups=[]
    for i,rx in enumerate(index["recipes"]):
        for pos,slot in enumerate(rx,1):
            packed=[k for k in slot if forms[citations[k]["formula"]]["args"].get("prepared")]
            if packed:
                # 以本行原有分项顺序独立复原，保留重复值，不能按去重公式或药名定位。
                refs=[k for k in slot if items[k]["relation"] in ("制法","炮制")]
                require(refs and len({k.split("@")[0] for k in refs})==1,("制法整列跨行",i,pos))
                refs.sort(key=lambda k:int(k.split("@")[1]))
                values=[items[k]["object"] for k in refs]
                heads=set()
                for k in packed:
                    ref=citations[k]
                    require([s for s in ref["joint"] if citations[s]["role"]=="preparation"]==refs and
                            forms[ref["formula"]]["args"]["prepared"]==values,("制法整列错位",k))
                    for j in ref["laws"]:
                        head=program["laws"][j][1]
                        require(head>0 and freeze(program["atoms"][head][6])==tuple(values),
                                ("原子制法整列不符",k,j))
                        heads.add(head)
                groups.append(dict(sources=refs,values=values,atoms=sorted(heads)))
            for k in slot:
                ref=citations[k]
                f=forms[ref["formula"]]
                if f["relation"] in _MEMBER or f["relation"] in _AMOUNT:continue
                a,it=f["args"],items[k]
                src=_process_value(k,f,citations)
                drug,rxname=a["material"],a["prescription"]
                require(it["id"]==k and it["relation"]==f["relation"] and it["object"]==src["value"]
                        and it["subject"] in (drug,rxname+"中"+drug,rxname+"·"+drug),
                        ("药位限定与原分项不符",k))
                require(len(ref["laws"])==1,("药位限定有多条来源律，须分读法核对",k))
                j=ref["laws"][0]
                head=program["laws"][j][1]
                require(head>0 and k in program["laws"][j][3],("药位限定未进入来源律",k,j))
                # 现有 ingredient 头仅有这三种载值位置。其余仍按来源读公式实参。
                payload="prepared" if "offset" in src else (
                    src["kind"] if src["kind"] in ("preparation","harvest") else None)
                sources[k]=dict(**src,law=j,atom=head,payload=payload)
    return dict(sources=sources,groups=groups)


def _property(f,process=None):
    a,r=f["args"],f["relation"]
    if f["predicate"]=="ingredient" and "position" in a:
        # 量或制法附在同一药位。炮制辅料和条件代用品各守自己的角色。
        i=f["recipe"]
        pos=a["position"]
        role=a.get("role","member")
        auxiliary=a.get("count_role")=="processing" or role=="processing"
        other=role=="substitute"
        guard=() if f["when"] in (["and"],["and",a["prescription"]]) else freeze(f["when"])
        base=(i,pos)
        if auxiliary or other or guard:
            base+=("processing" if auxiliary else "substitute" if other else "conditional",
                   a["material"],guard)
        if r in _MEMBER:
            field,value=("member",),(a["material"],role)
        elif r in _AMOUNT:
            q=a.get("quantity")
            if not q or q.get("op") in ("unspecified","unbounded"):
                field,value=("unquantified",),(q or {}).get("expression","未量化")
            elif q.get("op")=="equal_parts":
                field,value=("proportion",),"equal_parts"
            else:
                field,value=("quantity",),_amount(q)
        else:
            # ingredient 的 object 是药材。多项共用同一公式时，必须另有来源序位。
            kind=_process_kind(r)
            if "prepared" in a:
                offset=process.get("offset") if process else (0 if len(a["prepared"])==1 else None)
                require(kind=="preparation" and type(offset) is int and 0<=offset<len(a["prepared"]),
                        ("制法整列缺少分项位置",i,pos))
                label=a["prepared"][offset]
            else:
                require(kind in a,("未识别的药位限定",r,i,pos))
                label=a[kind]
            require(not process or (process["kind"],process["value"])==(kind,label),
                    ("药位限定与配置实参不符",i,pos,r))
            field,value=("process",r,freeze(label)),True
        return ("recipe",*base,field),value,("formulation",i)
    if "recipe" in f and r in _QUALIFIER:
        # 同一药列内未由位置表拆出的处理或条件用量。原主体和条件共同界定作用域。
        i=f["recipe"]
        context=(f["subject"][1],r,freeze(f["when"]),freeze(f["unless"]),freeze(f["time"]),f["strength"])
        value=_amount(a["quantity"]) if a.get("quantity") else f["object"][1]
        field=context if r=="用量" else (*context,f["object"][1])
        return ("qualification",i,field),value,("formulation",i)
    if f["frame"]=="material" and r in _MATERIAL:
        name,scope,bearer=a["material"],a["scope"],a["bearer"]
        key=("herb",name,scope,bearer,freeze(f["when"]),freeze(f["unless"]))
        if r=="毒性":
            require(a["positive"]==(f["mode"]!="否定"),("毒性肯否",name,scope,bearer))
            return key+("toxicity",),a["positive"],("material",name)
        # 允许多味、别名和部位共存。同一特征的明确正反面不能共存。
        field=(f["predicate"],r,f["object"][1])
        return key+(field,),f["mode"]!="否定",("material",name)
    return None


def _catalogue(forms,citations,recipes):
    herbs=defaultdict(list)
    ingredients=defaultdict(list)
    for k,ref in citations.items():
        f=forms[ref["formula"]]
        a=f["args"]
        if f["predicate"]=="ingredient" and "position" in a:
            i=f.get("recipe")
            require(type(i) is int and 0<=i<len(recipes) and k in recipes[i]["clauses"],
                    ("药位未归制本",k))
            require(1<=a["position"]<=len(recipes[i]["members"]),("药位越界",k))
            ingredients[i,a["position"]].append(k)
        elif f["frame"]=="material" and f["relation"] in _MATERIAL:
            herbs[a["material"],a["scope"],a["bearer"]].append(k)
    by_recipe=[]
    qualifications=[]
    for i,rx in enumerate(recipes):
        slots=[]
        for pos in range(1,len(rx["members"])+1):
            members=ingredients[i,pos]
            roots=[k for k in members if forms[citations[k]["formula"]]["relation"] in _MEMBER]
            require(len(roots)==1,("主列位置错接",i,pos,roots))
            slots.append(members)
        by_recipe.append(slots)
        owned={k for position in slots for k in position}
        lines={k.split("@")[0] for k in owned}
        extra=[k for k in rx["clauses"] if k not in owned and k.split("@")[0] in lines
               and forms[citations[k]["formula"]]["relation"] in _QUALIFIER]
        if extra:qualifications.append([i,extra])
    require(sum(map(len,by_recipe))==2751 and len({s[0] for s in herbs if s[1]=="main"})==365,
            "方位或主药范围")
    return dict(recipes=by_recipe,qualifications=qualifications,herbs=[[*key,refs] for key,refs in sorted(herbs.items())])


def _profiles(forms,citations,parameters,program,profiles,recipes,index):
    keys=[k for rx in index["recipes"] for position in rx for k in position]
    keys.extend(k for _,_,_,xs in index["herbs"] for k in xs)
    keys.extend(k for _,extra in index["qualifications"] for k in extra)
    atoms,laws=program["atoms"],program["laws"]
    results={}
    for n,config in enumerate(CONFIGS):
        mask=1<<n
        profile=profiles[config]
        active=set(profile["active"])
        # 各列保留原赋值。表外及已报反证的列不冒充相容模型。
        failed={row["input"] for row in profile["bad"]}
        seen=defaultdict(set)
        for i,m in enumerate(profile["model"]):
            if i not in failed:
                for atom in m:seen[atom].add(i)
        rows=defaultdict(lambda:defaultdict(list))
        entries=defaultdict(set)
        uses=Counter()
        firing=0
        process_reads=0
        head_only={}
        guarded=[]
        for k in keys:
            f=_form(forms,citations,parameters,k,n)
            js=[j for j in citations[k].get("laws",()) if j in active and
                laws[j][2] in ("record","direct","existence") and laws[j][3].get(k,0)&mask]
            if not js:continue
            process=index["process"]["sources"].get(k)
            key,val,selector=_property(f,process)
            rows[key][val].append(k)
            uses[key[0]]+=1
            for j in js:
                need,head=laws[j][:2]
                require(head and any(x>0 and tuple(atoms[x])==selector for x in need),
                        ("缺少制本或药条前件",k,config,j))
                require(freeze(atoms[abs(head)])==freeze(content(k,f)) and
                        (head<0)==(f["mode"]=="否定"),("对象模型与作用原子不符",config,k,j))
                cohort=set.intersection(*(seen[x] for x in need))
                require(cohort<=seen[head] and cohort.isdisjoint(seen[-head]),
                        ("病例读取与固定属性不符",k,config,j))
                if process:
                    process_reads+=len(cohort)
                    # 同一头可由其他制本或同一药位另一动作得到。只凭头不能取本来源。
                    if extra:=seen[head]-cohort:head_only[k]=sorted(extra)
                if j not in entries:firing+=len(cohort)
                entries[j].add(k)
                if len(need)>1:guarded.append(j)
        incompatible=[]
        parts=defaultdict(dict)
        preparation=defaultdict(list)
        for key,values in rows.items():
            if len(values)>1:
                incompatible.append(dict(attribute=list(key),branches=list(values.values())))
                continue
            if key[0]=="recipe" and len(key)==4:
                _,i,pos,field=key
                parts[i,pos][field]=next(iter(values))
            if key[0]=="qualification":
                preparation[key[1]].append((key[2],next(iter(values))))
        series=defaultdict(list)
        counts=Counter()
        missing=[]
        # 不因题名同字或方后条件相同就共用药列。每个制本的顺序、量、明列处理均须相同。
        # 此处只比较目录中已知属性，未给量处仍保留未给。
        for i,rx in enumerate(recipes):
            signature=[]
            for pos in range(1,len(rx["members"])+1):
                data=parts[i,pos]
                if ("member",) in data:
                    counts[data[("member",)][1]]+=1
                if ("member",) not in data:missing.append([i,pos])
                slot=[]
                for field,value in data.items():
                    if field[0]=="process":
                        # 同一已确定药物的相同操作字样只在这里对读，不生成全书同义。
                        slot.append(("process",_process_kind(field[1]),field[-1]))
                    else:slot.append((field[0],value))
                signature.append(frozenset(slot))
            # 缺项不参与同一性判定。即使组成相同也不转移方后。
            if all(("member",) in parts[i,p] for p in range(1,len(rx["members"])+1)):
                series[tuple(signature),tuple(preparation[i])].append(i)
        results[config]=dict(sources=dict(uses),attributes=len(rows),laws=sorted(entries),
            process=dict(reads=process_reads,head_only=head_only),
            additional_guards=sorted(set(guarded)),applications=firing,positions=dict(counts),
            same_components=[group for group in series.values() if len(group)>1],missing_slots=missing,
            conflicts=incompatible,functional=not incompatible,prior_failed=sorted(failed))
    return results


def build(forms,citations,parameters,program,profiles,recipes,items):
    index=_catalogue(forms,citations,recipes)
    index["process"]=_process_index(index,forms,citations,program,items)
    results=_profiles(forms,citations,parameters,program,profiles,recipes,index)
    names=defaultdict(list)
    for i,rx in enumerate(recipes):names[rx["name"]].append(i)
    tests=contrasts(forms,citations,parameters,recipes,results)
    return dict(index=index,profiles=results,contrasts=tests,same_names={s:v for s,v in names.items() if len(v)>1},
        proofs=_PROOFS,scope="制本按本次方文索引及药位读取。主药、附载、部位、状态各有主体，"
            "不由别名合并。同一位置的绝对量和比例分列。相同药列只比较所录材料、量及分项列出的操作，"
            "同类同字在本药位对读，整组与单项分开，选材、规格、采期、加入时点分列。"
            "不承诺原文逐字相同、未录处理相同或方后相同。"
            "属性在同一配置下跨病例固定。读取仍需选中对象及原条件，旧冲突保留。")


def contrasts(forms,citations,parameters,recipes,results):
    def at(k,n=2):return _form(forms,citations,parameters,k,n)
    def same(a,b):
        x,y=at(a)["recipe"],at(b)["recipe"]
        return any(x in row and y in row for row in results["joint"]["same_components"])
    # 同名异制。最先一味的单位不同，只比较原单位，不能由此反推换算值。
    titles=[i for i,rx in enumerate(recipes) if rx["name"]=="桂枝汤"]
    require(len(titles)>=3 and len({tuple(recipes[i]["members"]) for i in titles})>=2,
            "桂枝汤不同药列被合并")
    jg="JG17B.17@18"
    pre="JG10.54@1"
    require(same(pre,"JG17B.16@1") and at(pre)["recipe"]!=at(jg)["recipe"] and
            jg not in recipes[at(pre)["recipe"]]["clauses"] and
            at(jg)["when"]==["and","一服汗出","病瘥"],"桂枝汤方后不能跨制本")
    sh,jin="SH07B.6@12","JG12B.5@13"
    require(same("SH07B.5@1","JG12B.4@1") and at(sh)["when"]==["and","下后","病不除"]
            and at(jin)["when"]==["and","不下"],"十枣汤异方后")
    raw,selected="JG12B.8@5","JG12B.8@7"
    a,b=_property(at(raw,0)),_property(at(selected))
    require(a[0]==b[0] and a[1]!=b[1] and
            citations[raw]["use"]==["rule","variant","variant","variant"] and
            citations[selected]["use"]==["variant","rule","rule","rule"],"桂枝原量与校读量未分支")
    main,other="BC201.30@5","BC201.30@17"
    ma,mb=_property(at(main)),_property(at(other))
    require(ma[0][1]==mb[0][1] and ma[0][2:4]==("main","麻蕡") and
            mb[0][2:4]==("associated","麻子") and ma[1] and not mb[1],"主附药误合并")
    # 两处猪肤同为一斤，吴氏另有处理要求，相同药名与量不能消去处理。
    require(not same("SH11B.27@1","WB03C.30@1") and
            "刮去肥" in at("WB03C.30@3")["object"][1],"猪肤处理被消去")
    conditional=["SH11B.58@12","SH13.19@6","JG17B.40@5"]
    require(all("强人" in at(k)["when"] and at(k)["object"][1]=="四两" for k in conditional),
            "强人四两不能改作固定量")
    return dict(same_title=titles,extra_condition=conditional,
                extra_preparation=["SH11B.27@1","WB03C.30@1","WB03C.30@3"],same_list_different_post=[[pre,jg],[sh,jin]],
                conflict_if_same_value=[[raw,selected],[main,other]],
                conditions=["同制本同药位同时采用互异量","把麻蕡主药与麻子附药的毒性肯否强制同值"])



def properties(g,config):
    """从对象索引及实际生效配置取固定键、值、出处。相反值并列，禁止最后一条覆盖。"""
    ix=g["objects"]["index"]
    n=CONFIGS.index(config)
    active=set(g["objects"]["profiles"][config]["laws"])
    citations,laws=g["citations"],g["program"]["laws"]
    keys=[k for groups in ix["recipes"] for xs in groups for k in xs]
    keys.extend(k for _,xs in ix["qualifications"] for k in xs)
    keys.extend(k for _,_,_,xs in ix["herbs"] for k in xs)
    result={}
    for k in keys:
        if any(j in active and laws[j][3].get(k,0)&(1<<n) for j in citations[k].get("laws",())):
            f=_form(g["formulae"],citations,g["parameters"],k,n)
            process=ix["process"]["sources"].get(k) if "process" in ix else None
            if "process" not in ix and f["args"].get("prepared") and citations[k]["role"]=="preparation":
                # 旧交付没有逐项索引，仍可由同药位的有序联合分项复原。
                process=_process_value(k,f,citations)
            key,value,_=_property(f,process)
            result.setdefault(key,{}).setdefault(value,[]).append(k)
    return result


def verify(g,research):
    """按分书药表复原每一味的次序和对象，同一配置逐列检查完整前件。"""
    from global_context import recipes as recover
    out=g["objects"]
    f,c,p,profiles=g["formulae"],g["citations"],g["program"],g["profiles"]
    rx,locations=recover(research)
    require(rx==g["recipes"],"制本药列或方后来源变化")
    ix=out["index"]
    require(len(ix["recipes"])==len(rx),"制本索引范围")
    source={it["id"]:it for loc in research["locations"] for it in loc["items"]}
    for i,positions in enumerate(ix["recipes"]):
        require(len(positions)==len(rx[i]["members"]),("药位总数",i))
        for n,ids in enumerate(positions,1):
            roots=[]
            for k in ids:
                row=f[c[k]["formula"]]
                require(locations[k]==i and row["recipe"]==i and row["args"]["position"]==n,
                        ("制本或药位错置",k))
                if row["relation"] in _MEMBER:roots.append(k)
            require(len(roots)==1 and source[roots[0]]["quote"] in rx[i]["members"][n-1],
                    ("列药引用不在本位",i,n,roots))
    for material,scope,bearer,keys in ix["herbs"]:
        for k in keys:
            row=f[c[k]["formula"]]
            require(row["args"]["material"]==material and row["args"]["scope"]==scope and
                    row["args"]["bearer"]==bearer and source[k]["subject"]==bearer,
                    ("本草主体或作用范围",k))
    for name,entry in out["profiles"].items():
        m=profiles[name]
        attributes=properties(g,name)
        require(len(attributes)==entry["attributes"] and
                all(len(v)==1 for v in attributes.values())==entry["functional"],
                ("固定对象取值不符",name))
        require(entry["prior_failed"]==sorted(x["input"] for x in m["bad"]) and
                set(entry["laws"])<=set(m["active"]),("对象表掩盖原冲突或漏规则",name))
        # 用首项索引候选行，与生成时多列交集法分开。
        index=defaultdict(list)
        for j in entry["laws"]:
            need,head=p["laws"][j][:2]
            require(need and head,"对象属性不应无条件激活")
            index[need[0]].append((need,head))
        hits=0
        for facts in m["model"]:
            available=set(facts)
            for a in facts:
                for need,head in index.get(a,()):
                    if available.issuperset(need):
                        require(head in available and -head not in available,("对象属性未回代",name,head))
                        hits+=1
        require(hits==entry["applications"],("属性命中次数不符",name,hits))
    require(all(x in g["signatures"] for x in _PROOFS),"属性证明未接入")
    require(build(f,c,g["parameters"],p,profiles,rx,source)==out,"对象表无法从正式规则及来源重建")
    return True
