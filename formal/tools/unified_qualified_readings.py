"""在五项读法的共同规则和合并规则之间核对两类名及其单诊判断。"""
from collections import ChainMap
from itertools import product
from unified_alignment_effects import ADD, J, W, WU, TRIAD, SIGNS, TOPIC, Corpus, Diagnosis, inspect, sign
from global_closure import accepted, consequences
from global_conflicts import legal, relevant
from global_ledger import require
from global_solver_trials import _solve, _audit
from unified_event_clock import sources
from unified_overlap import BOOK, scopes
from unified_reading_family import variant

PERMISSION, BAN = 34667,33957


def tables(g, reading):
    """逐个比较实际生效的前件与后件。只将有差别的律另列，原律号不移动。"""
    base=reading["table"]
    p=base["program"]
    indices=base["profiles"]["joint"]["active"]
    choice={25168,25169,25170,25171,37041,*reading["added"]}
    fixed=set(indices)-choice
    alternatives={j:{} for j in sorted(choice)}
    used={n:set() for n in range(32)}
    extra=[]
    for n in range(32):
        alt=variant(g,reading,n)
        laws=alt["laws"]
        require(alt["atoms"] is p["atoms"] and alt["options"] is p["options"], "词号或析取变动")
        require(len(laws)==len(p["laws"]) and
                all(row==p["laws"][j] or j in choice for j,row in enumerate(laws)),
                ("另有改动",n))
        active=set(accepted(laws,"joint"))
        require(fixed<=active<=set(indices),("生效范围变化",n))
        for j in choice&active:
            row=laws[j]
            require(row[2:]==p["laws"][j][2:],("来源改变",j))
            key=tuple(row[0]),row[1]
            if key not in alternatives[j]:
                alternatives[j][key]=len(laws)+len(extra)
                extra.append(row)
            used[n].add(alternatives[j][key])
    # 每个实际读法都包含 lo，且被 hi 包含。仅用于给出共同见证。
    program=dict(p,laws=p["laws"]+extra)
    lo=sorted(fixed)
    hi=lo+list(range(len(p["laws"]),len(program["laws"])))
    require(not set.intersection(*used.values()) and set.union(*used.values())==set(hi)-fixed,
            "开关的共同、可选部分不合")
    print("各可变律的不同生效写法",[(j,len(v)) for j,v in alternatives.items()])
    print("共同律、合并后律数",len(lo),len(hi))
    # 任一读法的本书可见项均含于该书全关、全开两词表的并。
    zero=variant(g,reading,0)
    view=ChainMap(dict(program=zero,profiles={"joint":{"active":list(accepted(zero["laws"],"joint"))}}),base)
    at0,_=scopes(view,"joint")
    at31,_=scopes(base,"joint")
    visible={k:{a for a in at0.keys()|at31.keys()
                if (at0.get(a,0)|at31.get(a,0)) & (1<<BOOK.index(k))} for k in ("SH","WB")}
    for j in choice:
        # 新加两桥按跨书试设处理，不增加任一家单书的可见词。
        if j in reading["added"]:
            continue
        for pos in alternatives[j].values():
            v=program["laws"][pos]
            for k in v[3]:
                require({abs(x) for x in v[0]+[v[1]]}<=visible[k[:2]],("分书词表有漏",j))
    print("分书各读法坐标并集",[(k,len(xs)) for k,xs in visible.items()])
    ext=relevant(program["laws"],lo)[0]
    require(TRIAD|WU|{TOPIC}<=ext,"共同外给条件不足以支撑菜单")
    return program,lo,hi,visible,ext,used


def solve(p,active,reading,rows):
    plan=_solve(p,active,rows)
    _audit(p,active,dict(plan,inputs=rows))
    for m in plan["model"]:
        if m:
            require(legal(p["atoms"],set(m)) and
                    {x for x in m if abs(x) in reading["shared"]}==reading["fixed"],"证据或共同量不符")
    return plan


def boundary(p,lo,hi,reading,visible,before):
    low=[j for j in lo if not before or j!=ADD]
    high=[j for j in hi if not before or j!=ADD]
    backgrounds=reading["fixed"]|{TOPIC}
    columns=[]; cases={}
    for j,w in product([None,*sorted(TRIAD)],[None] if before else [None,*sorted(WU)]):
        given=backgrounds|((TRIAD|WU)-{j,w})
        for a,b in product(SIGNS if j else "+",SIGNS if before or w else "+"):
            extra={key if z=="+" else -key for key,z in ((J,a),(W,b)) if z!="0"}
            cases[j,w,a+b]=len(columns)
            columns.append(sorted(given|extra))
    # 统一回代最强合并表，故这些见证不需要按开关重新选择。
    plan=solve(p,high,reading,columns)
    require(not plan["bad"],("合并规则无共同见证",plan["bad"][:2]))
    results={k:frozenset(plan["model"][n]) for k,n in cases.items()}
    require(all(sign(m,J)+sign(m,W)==sig for (_,_,sig),m in results.items()),"未取项被补入")
    checks=[sorted(backgrounds|TRIAD),sorted(backgrounds|WU)]
    held,_,bad=consequences(p["laws"],low,checks)
    require(not bad and 0 in held[J] and (1 in held[W])!=before,"最低要求与原说不符")
    print("命名律", "停用" if before else "启用", "边界",len({x[:2] for x in results}),
          "每份均适用全部32读法",len(results))
    groups={}
    for j,w in {(j,w) for j,w,_ in results}:
        observed={v for a,b,v in results if j==a and w==b}
        key=j is None,not before and w is None
        require(groups.setdefault(key,observed)==observed,"相同条件完成状态出现不同答案")
    total=single=whole=0
    for (a,b),pairs in sorted(groups.items()):
        copies=(1 if a else 2**len(TRIAD)-1)*(2**len(WU) if before else 1 if b else 2**len(WU)-1)
        diagonal={v for v in pairs if v[0]==v[1]}
        require(diagonal,"等同试读本身无解")
        total+=copies
        if all({v[i] for v in pairs}=={v[i] for v in diagonal} for i in (0,1)):
            single+=copies
        if diagonal==pairs:
            whole+=copies
        print("同类给证数", copies, "原联合",sorted(pairs),"等同后",sorted(diagonal))
    require(total==2**len(TRIAD|WU),"菜单漏项")
    print("两边单问均未改变",single,"全行保留",whole)
    # 固定一份已实现的本家完整解释再求另一方三种答案。这只作模型投影检验。
    for book,missing in (("SH",[None] if before else WU),("WB",TRIAD)):
        def mark(x,s):
            return (None,x,"+"+s) if book=="SH" else (x,None,s+"+")
        def project(m):
            return frozenset(u for u in m if abs(u) in visible[book])
        trials={}
        for x in missing:
            models=[results[mark(x,s)] for s in SIGNS]
            fixed=project(models[0])
            for s,m in zip(SIGNS,models):
                if project(m)!=fixed:
                    trials[mark(x,s)]=sorted(fixed|m)
        if trials:
            plan=solve(p,high,reading,list(trials.values()))
            require(not plan["bad"],("该行不能固定",book,plan["bad"][:2]))
            for (j,w,sig),m in zip(trials,plan["model"]):
                require(sign(m,J)+sign(m,W)==sig and project(m)==project(results[j,w,"++"]),
                        ("另给共同项改变分书投影",book,j,w,sig))
        print(book,"同一整行、对方三值的组数",len(missing),"其中补齐同一投影",len(trials))
    return results


def permissions(p,lo,hi,reading,external,used):
    fixed=reading["fixed"]|{TOPIC}
    laws=p["laws"]
    yes,=[i for i in lo if "SH08D.24@2" in laws[i][3] and laws[i][1]==PERMISSION]
    need=set(laws[yes][0])
    require(J in need and laws[25543][:2]==[[TOPIC,36411],BAN] and
            laws[53688][:2]==[[BAN,PERMISSION],0],"汗法对应不符")
    print("许可",yes,"前件",[(x,p["atoms"][x]) for x in sorted(need)])
    # 单独保留各自的给证，不能将第234条与第83条拼为同一病例。
    cases=[TRIAD|(need-{J}), TRIAD|{36411}]
    require(all(c<=external for c in cases),"设例含非外给材料")
    given=[sorted(fixed|c) for c in cases]
    live,_,bad=consequences(laws,lo,given)
    require(not bad and live[PERMISSION]=={0} and live[BAN]=={1},"未取得独立许可和禁令")
    variants=given+[sorted(xs+[-W]) for xs in given]
    feasible=solve(p,hi,reading,variants)
    require(not feasible["bad"] and
            [sign(m,J)+sign(m,W) for m in feasible["model"]]==["+0","+0","+-","+-"],
            "两名相同的见证未成立")
    print("每种选择均有J肯定、W未取的两列，分别强制发汗许可和禁令。另试W明否也成立。")

    # 另试同一份仲景三项、吴氏名和脉浮原称。没有明给温病总类、仲景伤寒及表实。
    basic=TRIAD|{W,3289}
    require(basic<=external,"补给标签不可直接输入")
    positive=sorted(fixed|basic)
    for direct,warm in product((False,True),repeat=2):
        group=[n for n in used if (not n&3)==direct and bool(n&8)==warm]
        rows=[used[n] for n in group]
        low=lo+sorted(set.intersection(*rows))
        high=lo+sorted(set.union(*rows))
        tests=[positive,sorted([*positive,PERMISSION]),sorted([*positive,-PERMISSION])]
        lower=solve(p,low,reading,tests)
        upper=solve(p,high,reading,tests)
        require([bool(x) for x in lower["model"]]==[bool(x) for x in upper["model"]],
                ("端点未夹定",group))
        if not lower["model"][0]:
            print("两名肯定且脉浮",group,"受阻",lower["bad"][0]["reason"])
            continue
        m,pos,neg=upper["model"]
        live,_,bad=consequences(laws,low,[positive])
        require(not bad and sign(m,J)+sign(m,W)=="++","类名未同时取得")
        empty=sign(m,PERMISSION)=="0"
        require(empty or 0 in live[PERMISSION] or 0 in live[-PERMISSION],"许可悬置待验")
        vals="".join(s for s,v in zip(SIGNS,(pos,neg,empty)) if v)
        print("两名肯定且脉浮",group,"许可可取",vals,"禁令有直接证据",0 in live[BAN])


def main():
    corpus=Corpus()
    d=Diagnosis(corpus,"joint","joint")
    inspect(d)
    reading=corpus.candidate
    p,lo,hi,visible,external,used=tables(corpus.g,reading)
    texts=sources({"research":{"locations":corpus.locations.values()}},{"SH08D.24@2","SH06C.16@1"})
    print(texts)
    require({26781,53293,38394,38395,53303,36068,53688}<=set(lo),"原标志或许可读法改变")
    after=boundary(p,lo,hi,reading,visible,False)
    before=boundary(p,lo,hi,reading,visible,True)
    m=before[None,None,"+-"]
    require([j for j in hi if m.issuperset(p["laws"][j][0]) and p["laws"][j][1] not in m]==[ADD],
            "旧赋值还违反了其他要求")
    print("复入吴氏命名律前的异值模型只违反",ADD)
    # 规定列按候选合读分受事，先验共同完备，再强加同诊同值。
    from unified_classification import bridge
    all_laws=p["laws"]+[bridge([s*x],s*y,"signed/"+str(s*x)) for x,y in ((J,W),(W,J)) for s in (1,-1)]
    plus=dict(p,laws=all_laws)
    on=hi+list(range(len(p["laws"]),len(all_laws)))
    plan=solve(plus,on,reading,reading["required"])
    print("同一套规定列可同时满足32种条件及等同",len(plan["model"])-len(plan["bad"]),
          "无解",[(reading["required_ids"][x["input"]],x["reason"]) for x in plan["bad"]][:5])
    require(not plan["bad"] and all(sign(m,J)==sign(m,W) for m in plan["model"]),
            "规定列未找到共同等同见证")
    print("原说完整时的错配见证",sign(after[None,53135,"+-"],J),sign(after[None,53135,"+-"],W))
    permissions(p,lo,hi,reading,external,used)


if __name__=="__main__":
    main()
