"""跨表共用的参数。每个参数用一组有出处的观测约束，同一配置中只取一个值。"""
from collections import defaultdict
from itertools import product
from global_ledger import require

CHANNELS=("太阳","少阳","阳明","少阴","厥阴","太阴")
COMMON=CHANNELS[:3]
TASTES=("酸","辛","甘","苦","咸")
TASTE_CELLS={"SW21.42":(2,4,6,8,10),"LS60.18":(3,5,7,9,11),"LS78.7":(41,42,43,44,45)}
BLOOD_CELLS={"SW21.51":range(2,8),"LS64.23":(9,10,11,12,13,15),"LS78.8":range(1,13)}


def cell_names(mapping):
    return [f"{row}@{j}" for row,xs in mapping.items() for j in xs]


def five_paths(read):
    where=defaultdict(lambda:defaultdict(list))
    for key in cell_names(TASTE_CELLS):
        row=read(key)
        require(row["relation"]=="走" and row["mode"]=="陈述" and row["when"]==["and"],key)
        where[row["subject"][1]][row["object"][1]].append(key)
    require(set(where)==set(TASTES) and all(sum(map(len,x.values()))==3 for x in where.values()),"五走三篇")
    require(set(where["苦"])==set(where["咸"])=={"血","骨"},"五走异说")
    trials=[]
    for mask in product((False,True),repeat=5):
        enabled=[t for t,on in zip(TASTES,mask) if on]
        consistent=all(len(where[t])==1 for t in enabled)
        trials.append(dict(functional=enabled,feasible=consistent))
    require(sum(t["feasible"]for t in trials)==8,"五走同值")
    return dict(relations={name:dict(xs) for name,xs in where.items()},trial=trials,
        minimal=[dict(require=t,remove=[],witness={n:list(ys) for n,ys in where.items()}) for t in TASTES if len(where[t])>1],
        reading="LSC.2848.3",proofs=["MedicalHarness.Global.Correspondence."+n for n in
        ("permits_both","scoped_iff","alignment","subsets_count","no_merger","avoid_table","excess_scope")])


def align_measurements(table,read):
    """固定背景保留所有分量，同值约束只在指明的经名启用。"""
    attached={}
    def attach(name,terms,head,mask,basis,refs):
        origin="shared/"+name
        j=table.add(terms,head,origin,mask,"bridge" if head else "integrity")
        attached[name]=dict(law=j,sites=refs,configs=mask,basis=basis)
    def head_of(k):
        js=table.routes[k]
        main=[j for j in js if table.sources[j][k]&4 and table.rules[j][2] in ("direct","record","existence")]
        values={table.rules[j][1] for j in main}
        require(len(values)==1,k)
        return values.pop()
    for k in cell_names(BLOOD_CELLS):
        a=read(k)["args"]
        ch=a["channel"]
        for field in ("blood_high","qi_high"):
            if field not in a:continue
            number=table.code(("common_amount",ch,field),a[field])
            attach("amount."+ch+"."+a["context"]+"."+field,[head_of(k)],number,12 if ch in COMMON else 8,
                 "X19 只比较同一经名的同一分量，三阳共同列与另试同值分开。",[k])
    for taste,places in five_paths(read)["relations"].items():
        if len(places)>1:
            x,y=places.values()
            # 每处证据仍提供自己的关系。禁止双值为附加假设，不能反向改写原句。
            facts=[head_of(x[0]),head_of(y[0])]
            require(all(head_of(k)==facts[0] for k in x) and all(head_of(k)==facts[1] for k in y),taste)
            attach("taste."+taste,facts,0,8,"强制一味只能有一个所走。",x+y)
    # “同名同规则”以相同后续资格的外延表示。互相排除的是适用性，不否定任一书的建议。
    for tag,key in (("song","SH07B.6@12"),("jin","JG12B.5@13")):
        f=read(key)
        test=table.code(("eligible","十枣汤",tag))
        act=table.code(("follow_up","十枣汤"))
        done=table.code(("response","shizao","purged"))
        remains=table.code(("response","shizao","illness_persists"))
        if tag=="song":
            require(f["when"]==["and","下后","病不除"],key)
            attach("post.song.positive",[act,done,remains],test,15,"下后病不除同给。",[key])
            attach("post.song.negative",[act,-done],-test,15,"未下不满足宋本所列前件。",[key])
            attach("post.song.resolved",[act,done,-remains],-test,15,"已下且病已除不满足宋本所列前件。",[key])
        else:
            require(f["when"]==["and","不下"],key)
            attach("post.jin.positive",[act,-done],test,15,"未下须有明确证据。",[key])
            attach("post.jin.negative",[act,done],-test,15,"已下不满足金匮所列前件。",[key])
    left,right=(table.code(("eligible","十枣汤",x)) for x in ("song","jin"))
    attach("post.require.song",[right],left,8,"强令未下分支也满足伤寒论次日条件。",["JG12B.5@13","SH07B.6@12"])
    attach("post.require.jin",[left],right,8,"强令下后病未除分支也满足金匮次日条件。",["SH07B.6@12","JG12B.5@13"])
    return attached


def common_uses(program,items):
    """原式相等时仍审查原词与角色。只确认所列关系，类属相同不产生别的等价替换。"""
    groups=[]
    for n,(need,head,role,refs) in enumerate(program["laws"]):
        if not head or role in ("detail","bridge","integrity"):continue
        ids=[k for k,mask in refs.items() if k in items and mask&4]
        if len({k[:2] for k in ids})<2:continue
        x=items[ids[0]]
        rel=x["relation"]
        if rel in ("走","入","藏","合","色","通","所恶","所主","行于","先入","结","起于"):
            basis="所指关系与两端相同。不能由所走反推所入，脏与组织之合不能代替脏腑配属。"
        elif rel in ("重","大","径","常留谷","受谷","受水","数量","长度"):
            basis="同一部位、量纲、口径下比较，不将分项相同推广到整表相同。"
        elif rel in ("表现","脉象","转归","结果","所见"):
            basis="按本次同一病候或事件所列条件共用该结果。不能倒推病名、病史、时点或其他症候。"
        elif x["mode"] in ("宜","禁","可"):
            basis="同范围同处置的原语气。不能据效果推许可，不移用其他条件或方后。"
        else:
            basis="只对读本条有类型的主项、关系、宾项及原限定。话题相同不定为同一患者。"
        groups.append(dict(law=n,items=ids,basis=basis))
    return groups


def cross_topics(ledger,questions,program,citations,links):
    """按实际原句切片而非同一行取证。论文式试设、局部证明与有据联合生效分开。"""
    refs={k:set(v["questions"]) for k,v in ledger["lists"]["joint"].items()}
    index={}
    for batch,ids in refs.items():
        parts=set()
        for name in ids:
            for quotes in questions[name]["evidence_hits"]:
                for start,end,items in quotes:
                    parts.update(items)
        doc=ledger["lists"]["joint"][batch]
        seen={j for k in parts for j in citations[k].get("laws",()) if program["laws"][j][3].get(k,0)&4}
        linked=[item["id"] for item in links if set(item["sources"])&parts]
        tests=[name for name,x in program["shared"].items() if set(x["sites"])&parts]
        index[batch]=dict(questions=sorted(ids),source_items=sorted(parts),direct=sorted(seen),
                links=linked,shared=tests,transfer=doc["transfer"],limit=doc["boundary"],
                proofs=sorted({n for key in ids for n in questions[key]["theorem_signatures"]}))
    require(len(index)==20 and sum(len(x["questions"]) for x in index.values())==48,"联合专题清单")
    return index
