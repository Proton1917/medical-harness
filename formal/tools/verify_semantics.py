"""把 TSV 中的判断、限定、校读和 Lean 输出逐项对照。"""
from collections import Counter,defaultdict
from copy import deepcopy
import re
from check_data import HEADINGS, require
from controls import reject
from outline import BOOKS, FORMAL
from semantics import ASSERTIVE, positions, load_items, load_cases, check_coverage

CONTEXT = ("location", "layer", "speaker", "subject", "time")
PROOFS = """parse_label tested_coherent tested_world tested_assertion applies_iff
preserves_claim missing_is_underdetermined blocked_excludes missing_required
no_closed_world reference_not_asserted preserved_by_extension conclude_iff
all_models silence_models""".split()


def chapter_display(text):
    """篇名原字另由 chapter_line 回查。这一步只复核显示，不据简化字合并概念。"""
    src = (FORMAL/"MedicalHarness/Display.lean").read_text(encoding="utf-8")
    before, after = re.findall(r'private def (?:source|target) := "(.*?)"',src)
    trans = {ord(a):b for a,b in zip(before,after) if a not in "俱藉"}
    return {s:s.translate(trans).replace("干坤","乾坤").replace("干卦","乾卦").replace("干宫","乾宫")
            for s in text}


def replay(key, item):
    """两个极端模型足以区分前提已知、缺证和相反。这里的变量只在本项内取值。"""
    needs = set(item["conditions"])
    excludes = set(item["exceptions"])
    domain = needs | excludes
    frame = (key, *(item[k] for k in CONTEXT[1:]))
    active = item["mode"] in ASSERTIVE

    def verdict(ctx, yes, no):
        if ctx != frame: return "不同语境"
        if not active: return "仅供回查"
        if yes & no or needs & excludes: return "前提矛盾"
        low, high = yes, domain - no
        if needs <= low and not high & excludes: return "本项适用"
        if needs - high or low & excludes: return "排除"
        return "缺证"

    full = verdict(frame, needs, excludes)
    n = moved = 0
    for i in range(len(frame)):
        changed = frame[:i] + ("另期" if not frame[i] else "",) + frame[i+1:]
        moved += verdict(changed, needs, excludes) == "不同语境"
    require(moved==len(frame) and full==("本项适用" if active else "仅供回查"),key+" 语境或前提不合")
    if active:
        for s in domain:
            yes,no = needs-{s},excludes-{s}
            require(verdict(frame,yes,no)=="缺证",key+" 撤去前提结果错误")
            if s in needs: no.add(s)
            else: yes.add(s)
            require(verdict(frame,yes,no)=="排除",key+" 反转前提结果错误")
            n+=1
    return dict(full=full,omissions=n,reversals=n,context_changes=moved)


def check_row(p, items, ids, cases):
    key=p["key"]
    require(p["readings"]==ids,key+" 校读回指不符")
    pending=any(cases[k]["decision"]=="未决" for k in ids)
    if p["role"] in HEADINGS:
        scope="结构定位"
        require(not items and not ids,key+" 结构行被当成判断")
    else:
        require(items,key+" 缺语义分项")
        require(pending or all(r["mode"]!="待考" for r in items),key+" 待考项无未决书证")
        scope=("分项有未决" if pending else "语境已核" if
               all(r["mode"] in ("设问","语境") for r in items) else "分项已核")
    require(scope==p["scope"],key+" 核查状态与实际判断不同")
    require(len(items)==len(p["items"]),key+" 分项缺漏或多出")
    seen={}
    for i,(expected,actual) in enumerate(zip(items,p["items"]),1):
        uid=f"{key}@{i}"
        target=tuple(expected[t] for t in ("layer","speaker","subject","relation","object","time"))+(
            tuple(sorted(expected["conditions"])),tuple(sorted(expected["exceptions"])))
        last=seen.get((target,expected["mode"]))
        require(last is None or last<=expected["start"],uid+" 相同条件、结论和语气重复占用同一短引")
        seen[target,expected["mode"]]=expected["end"]
        row=dict(expected,id=uid,test=replay(key,expected))
        require(row==actual and all(type(actual[k]) is int for k in ("start","end")) and
                all(type(actual["test"][k]) is int for k in ("omissions","reversals","context_changes")),
                f"{uid} 与逐字切片、角色、限定或逐项对照不符")


def check_case(actual, expected):
    require(actual==expected, expected["id"]+" 校读裁决、异读、引文或书证信息改变")


def anchor_hits(case,locs):
    p=locs[case["keys"][0]]
    start=0
    hits=[]
    while True:
        a=p["text"].find(case["anchor"],start)
        if a<0:break
        b=a+len(case["anchor"])
        match=[r["id"] for r in p["items"] if r["start"]<b and a<r["end"]]
        require(match,case["id"]+" 短引未落在分项上")
        hits.append(dict(start=a,end=b,items=match))
        start=a+1
    require(hits,case["id"]+" 找不到首行短引")
    return hits


def contrasts_for(locs):
    pairs=[]
    opposed={"否定":{"陈述"},"禁":{"可","宜"}}
    for p in locs.values():
        grouped=defaultdict(list)
        for r in p["items"]:
            key=tuple(r[k] for k in ("layer","speaker","subject","time","relation","object"))
            grouped[key].append(r)
        for rows in grouped.values():
            for a in rows:
                if a["mode"] not in opposed:continue
                for b in rows:
                    if b["mode"] not in opposed[a["mode"]]:continue
                    need=set(a["conditions"]+b["conditions"])
                    excluded=set(a["exceptions"]+b["exceptions"])
                    pairs.append((a["id"],b["id"],need.isdisjoint(excluded)))
    return sorted(pairs)


def check_contrasts(research,locs,checked):
    contrast=research["contrasts"]
    expected={"MedicalHarness.SemanticAudit."+x for x in
              ("modes_active","joint_iff","coactivation_iff","no_transfer")}
    require(set(contrast["proofs"])==expected<=checked.keys(),"语义对照定理断链")
    actual=sorted((r["negative"],r["other"],r["joint_literals"]) for r in contrast["pairs"])
    require(all(type(x[-1]) is bool for x in actual) and actual==contrasts_for(locs),"相反语气或同一条件复算不符")
    return len(actual)


def study_links(research,cases):
    source=(FORMAL/"MedicalHarness/Review.lean").read_text(encoding="utf-8")
    section=source.split("def studiesOfReadings :",1)[1].split("def checkReadingStudies",1)[0]
    index={k:re.findall(r'"([^"]+)"',v) for k,v in re.findall(r'\("([^"]+)",\[([^\]]+)\]\)',section)}
    require(index and "X20.measures" in index,"跨书校读联系清单为空或漏题")
    active=set()
    for g in research["studies"]:
        for f in g["findings"]:
            use=f["reading_cases"]
            require(use==index.get(f["id"],[]),f["id"]+" 与校读引用表不同")
            refs={q["key"] for q in f["evidence"]}
            for id_ in use:
                require(id_ in cases and refs.intersection(cases[id_]["keys"]),f["id"]+" 错接校读 "+id_)
                active.add(f["id"])
    require(active==set(index),"校读专题遗漏")
    return len(active)


def negative_controls(locs,items,cases,links):
    """原始条目先通过同一检查，每次只改变内存副本中的一个要素。"""
    key=next(k for k,rows in items.items() if len(rows)>1 and
             any(r["conditions"] and r["mode"] in ASSERTIVE for r in rows))
    def bad(p):
        check_row(p,items[key],links[key],cases)
    for name in ("id","start","end","quote","layer","speaker","subject","relation","object",
                 "mode","conditions","exceptions","time","note","test"):
        p=deepcopy(locs[key])
        r=next(r for r in p["items"] if r["conditions"] and r["mode"] in ASSERTIVE)
        if name=="test":r[name]["omissions"]-=1
        elif name=="conditions":r[name].pop()
        elif name=="exceptions":r[name].append("额外例外")
        elif name in ("start","end"):r[name]+=1
        else:r[name]+="误"
        reject(lambda:bad(p),"分项字段 "+name)
    p=deepcopy(locs[key])
    del p["items"][1]
    reject(lambda:bad(p),"同一行漏去第二个判断")
    c=next(r for r in cases.values() if r["decision"]=="采用")
    k=c["keys"][0]
    reject(lambda:check_row(dict(locs[k],readings=[]),items[k],links[k],cases),"丢失校读回指")
    for field in ("preferred","other","rationale","keys","decision","sources","anchor_hits"):
        changed=deepcopy(c)
        if field in ("keys","anchor_hits"):changed[field]=[]
        elif field=="sources":changed[field][0]["quote"]+="误"
        else:changed[field]+="误"
        reject(lambda:check_case(changed,c),"校读字段 "+field)


def check_semantics(doc,locs,files,checked):
    research=doc["research"]
    proof=research["semantics"]
    names=["MedicalHarness.Semantics."+k for k in PROOFS]
    require(proof["modes"]==ASSERTIVE and proof["proofs"]==names and set(names)<=checked.keys(),
            "分项通用定理或语气缺漏")
    source=positions(BOOKS)
    items=load_items(source,BOOKS,1,10**7)
    check_coverage(source,items)
    cases,links=load_cases(source,BOOKS)
    require(len(cases)==len(research["readings"]),"书证案数不符")
    chapters=chapter_display({v["text"] for v in locs.values() if v["role"]=="篇题"})
    stats=Counter()
    for key,p in locs.items():
        book=BOOKS[p["batch"][:2]]
        title=files[book][p["chapter_line"]]
        require(p["chapter"]==chapters.get(title),key+" 显示篇名与当前篇题不合")
        if p["role"] not in ("药名","药文"):
            require(p["initial_scope"]==("结构定位" if p["role"] in HEADINGS else "部分提取"),
                    key+" 首轮记录被覆盖")
        check_row(p,items.get(key,[]),links[key],cases)
        for r in p["items"]:
            stats["分项"]+=1
            stats[r["test"]["full"]]+=1
            for k,title in [("omissions","逐项撤前提"),("reversals","逐项反转前提"),("context_changes","换语境")]:
                stats[title]+=r["test"][k]
    for actual,case in zip(research["readings"],cases.values()):
        case["anchor_hits"]=anchor_hits(case,locs)
        check_case(actual,case)
        stats["题引落点"]+=len(actual["anchor_hits"])
    stats["校读专题"]=study_links(research,cases)
    stats["反向语气对照"]=check_contrasts(research,locs,checked)
    stats.update(r["decision"] for r in cases.values())
    stats["书证引次"]=sum(len(r["sources"]) for r in cases.values())
    negative_controls(locs,items,cases,links)
    return stats
