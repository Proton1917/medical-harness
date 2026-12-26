"""同一病程内的日期、先后、再服和复发。日序、日差、事件次序分别检验。
按原式保留前件和排除依据。这里只检验时间投影与指定的条件输入，不假定每条已经触发。
"""
from itertools import product
from global_ledger import require

LEAN = "MedicalHarness.Global.Books.SH.Courses."
SH = "MedicalHarness.Global.Books.SH."
JG = "MedicalHarness.Global.Books.JG."
# 明确要求同一组观察或同一处方的相邻阶段。日期均来自原表，不把迟早不明补成某日。
PAIRS = [
    ("SH08E.25@1","SH08E.25@3","visits"),
    ("JG03.45@6","JG03.45@7","eyes"),
    ("JG03.49@4","JG03.49@5","shared_day"),
    ("JG03.53@4","JG03.53@5","shared_day"),
]
ORDERS = [
    ("JG12B.73@1","JG17A.3@1",JG+"open_time"),
    ("JG17A.3@2","JG17A.3@1",JG+"matched"),
    ("JG16.25@1","JG16.29@1",JG+"blood_order"),
    ("JG14B.3@2","JG14B.3@4","MedicalHarness.Global.Event.before_scope"),
]
REPEATS = {"SH05B.4@14","SH05B.4@16","SH05B.4@17","SH07B.6@12","JG12B.5@13",
           "JG10.44@9","JG10.44@10","JG17A.60@11","JG17B.17@18"}


def window(t):
    """仅解释已经给出起讫、日次或日差的式子。无上界沿用 None。"""
    op=t["op"]
    if op=="day_in":
        days=t["days"]
        require(days and days==list(range(days[0],days[-1]+1)),t)
        return [days[0],days[-1]]
    if op in ("day_number","day_gap"):
        n=t["value" if op=="day_number" else "days"]
        return [n,n]
    if op=="interval" and t.get("unit")=="day":
        return [t.get("start",0),t.get("end")]
    return None


def inside(bounds,n):
    a,b=bounds
    return a<=n and (b is None or n<=b)


def anchor(k,t):
    if t.get("anchor"):return t["anchor"]
    if t["op"]=="day_gap":
        return "prior_observation" if k.startswith("SH01.23") else "prior_dose"
    if k.startswith("JG04.3@"):return "month_start"
    if k.startswith("JG20.2@"):return "pregnancy"
    if k.startswith("SH03.28@"):return "pulse_observation"
    if k.startswith("SH12A.12@"):return "stage_day"
    return "illness"


def project(k,f):
    t=f["time"]
    if not t:return None
    w=window(t)
    if w:
        require(0<=w[0] and inside(w,w[0]),k)
        sample={w[0]}
        if w[0]:sample.add(w[0]-1)
        if w[1] is not None:sample.update((w[1],w[1]+1))
        return dict(op=t["op"],bounds=w,anchor=anchor(k,t),role=f["time_role"],
                    prior_days=t.get("prior_days"),boundary=[[n,inside(w,n)] for n in sorted(sample)])
    if t["op"]=="before" and "first" in t and "second" in t:
        require(t["first"]!=t["second"],k)
        return dict(op="before",events=[t["first"],t["second"]],scope=t["scope"],role=f["time_role"])
    if t["op"] in ("duration","persists") and t.get("unit")=="day":
        n=t.get("duration",t.get("value"))
        require(type(n) is int and n>0,k)
        return dict(op=t["op"],length=n,event=t.get("event"),role=f["time_role"])
    return None


def sources(research):
    return {i["id"]:i for l in research["locations"] if l["batch"][:2] in ("SH","JG") for i in l["items"]}


def variants_of(k,read,overrides):
    base=read(k)
    changes=overrides.get(k,{})
    return changes.get("original",base),changes.get("selected",base)


def projected_inputs(research,read,overrides):
    grouped={}
    reference=[]
    for k,it in sources(research).items():
        orig,selected=variants_of(k,read,overrides)
        a,b=project(k,orig),project(k,selected)
        if a or b:
            grouped[k]=dict(main=b,original=a) if a!=b else dict(main=b)
            if it["mode"] not in ("陈述","否定","禁","宜","可"):
                reference.append(k)
    return grouped,reference


def visit_checks(read,overrides):
    out=[]
    for l,r,proof in PAIRS:
        x,y=(project(k,read(k)) for k in (l,r))
        a,b=x["bounds"],y["bounds"]
        require(x["anchor"]==y["anchor"] and a[1]<b[0],(l,r))
        same=max(a[0],b[0])
        item=dict(first=l,second=r,proof=LEAN+proof,
                  simultaneous=inside(a,same) and inside(b,same),
                  gap=[b[0]-a[1],b[1]-a[0]])
        if proof=="visits":
            require(x["prior_days"]==y["prior_days"]==[2,3] and a==[4,5] and b==[6,6],l)
            require(read("SH08E.25@4")["args"]["quantity"]["terms"][0]["unit"]=="升",r)
            item["allowed"]=[list(p) for p in product(x["prior_days"],range(4,6),[6])]
            item["dose"]="SH08E.25@4"
            item["formulations"]=[f["object"][1] for f in variants_of(r,read,overrides)]
            require(item["formulations"]==["承气汤","小承气汤"],r)
        elif proof=="eyes":
            require(a==[3,4] and b==[7,8],l)
            item["allowed"]=[list(p) for p in product(range(3,5),range(7,9))]
            item["next"]=["JG03.45@9","JG03.45@10"]
            require("能食" in read(item["next"][0])["when"] and
                    "脓已成" in read(item["next"][1])["when"],l)
        else:
            require(a==[5,5] and b==[7,7] and read(l)["mode"]=="可" and read(r)["mode"]=="否定",l)
            item["unassigned_day"]=6
        out.append(item)
    return out


def repeat_checks(read):
    """给正面证据集合，不填补沉默；本函数只检验同方、同一先前服次下的条件资格。"""
    out={}
    for k in sorted(REPEATS):
        f=read(k)
        require(f["when"][0]=="and" and f["unless"]==["or"],k)
        terms=f["when"][1:]
        require(all(type(x) is str for x in terms),k)
        day=window(f["time"]) if f["time"] else None
        trials=[]
        for bits in product((False,True),repeat=len(terms)):
            facts=[x for x,flag in zip(terms,bits) if flag]
            for elapsed in ([0,1,2] if day else [None]):
                # 处置要求针对将来的哪一天，不把该日已服药当成条件。
                applies=all(x in facts for x in terms)
                support=applies and (day is None or inside(day,elapsed))
                trials.append([facts,elapsed,support])
        out[k]=dict(prescription=f["subject"][1],mode=f["mode"],terms=terms,
                    day=day,role=f["time_role"],trials=trials)
    require(out["SH07B.6@12"]["terms"]==["下后","病不除"] and
            out["JG12B.5@13"]["terms"]==["不下"] and
            out["JG17A.60@11"]["terms"]==["呕止"] and
            out["JG17B.17@18"]["terms"]==["一服汗出","病瘥"],"再服条件")
    return out


def ordered_trace(events,steps,scope="episode"):
    """事件用（人、病程、发作、出现标识）索引。steps 是观察的严格先后序列，可有同刻组。"""
    require(steps and all(steps) and len({x for part in steps for x in part})==sum(map(len,steps)),
            "同次事件出现两次")
    if len(set(events))!=len(events):
        return False
    place={x:j for j,part in enumerate(steps) for x in part}
    if any(x not in place for x in events):
        return None
    if len({x[:2] for x in events})!=1:
        return False
    if scope=="episode" and len({x[:3] for x in events})!=1:
        return False
    return all(place[a]<place[b] for a,b in zip(events,events[1:]))


def retry_trials():
    # 这些是时间顺序的逻辑对照；不赋予初服到再与或再与到复诊的具体天数。
    a,b,c,d = [(0,0,0,0),(0,0,1,0),(0,0,1,1),(0,0,1,2)]
    outsider=(1,0,1,2)
    later=(0,0,2,2)
    trials=[]
    for label,events,stages in [
            ("ordered",[a,b,c,d],[[a],[b],[c],[d]]),
            ("before_relapse",[a,b,c,d],[[a],[c],[b],[d]]),
            ("coincident",[a,b,c,d],[[a],[b,c],[d]]),
            ("absent_reassessment",[a,b,c,d],[[a],[b],[c]]),
            ("same_occurrence",[a,b,b,d],[[a],[b],[d]]),
            ("other_course",[a,b,c,outsider],[[a],[b],[c],[outsider]]),
            ("other_episode",[a,b,c,later],[[a],[b],[c],[later]])]:
        prior=ordered_trace(events[:2],stages,"course")
        after=ordered_trace(events[1:],stages)
        ok=False if False in (prior,after) else None if None in (prior,after) else True
        trials.append(dict(case=label,events=[list(e) for e in events],
                           stages=[[list(e) for e in part] for part in stages],order=ok))
    return trials


def steady():
    # 五个日位，未列出者表示缺证而不是症候已止。
    return [dict(days=[i+1 for i,has in enumerate(bits) if has],supported=all(bits))
            for bits in product((False,True),repeat=5)]


def generate(research,read,overrides):
    terms,reference=projected_inputs(research,read,overrides)
    ordered=[]
    for positive,inverse,proof in ORDERS:
        a,b=(terms[k]["main"] for k in (positive,inverse))
        require(a["events"]==b["events"][::-1] and a["scope"]==b["scope"]=="episode",positive)
        ordered.append(dict(earlier=positive,reverse=inverse,proof=proof))
    recurrence=["JG12B.13@1","JG12B.13@3","JG12B.13@4"]
    trial=read(recurrence[2])
    require(trial["args"]["prior_dose"]==2 and trial["args"]["requires_non_recovery"] and
            trial["time_role"]=="guard" and terms[recurrence[1]]["main"]["bounds"]==[3,3],recurrence)
    require(terms["SH07A.33@7"]["main"]["length"]==5,"五日不止")
    return dict(scope="仅核对时序投影。分项启用和其余条件依各配置原式，不能仅凭日期推断实际处置。",
        assumptions=["同人同病程。先后以指定事件对比较，所列复发允许另一次发作。",
                     "日序从所列参照点按原文日次计，次日是日差一，不以日次代替日差。",
                     "五日不止按连续五个日位均有证据，未给日位不当作已止。",
                     "再服表固定本方、本次先前服药与观察。每例仅列已有证据、目标日差及该条件能否支持原语气。"],
        projections=terms,non_assertive=reference,visits=visit_checks(read,overrides),orders=ordered,
        repeat=repeat_checks(read),
        continuity=dict(item="SH07A.33@7",cases=steady(),proof=LEAN+"continuous"),
        relapse=dict(items=recurrence,steps=["初服","复发","再与","仍不愈"],strict_pairs=[[0,1],[1,2],[2,3]],
                     reappears_on=3,required="实",initial_dose=1,next_dose=2,trials=retry_trials(),
                     proof=LEAN+"retry_order",witness=LEAN+"retry_exists"),
        proofs=[LEAN+x for x in ("window_iff","shared_day","separated","unique_gap",
                "different_occurrences","tomorrow_not_today","continuous")]+[
                SH+"repeated",SH+"next_day",JG+"stop_query",JG+"relapse",JG+"cross_episode"],
        limits="只纳入明定日数、日差、同次事件比较和所列再服分支。半日许、数十日、月尽等不补成固定日数。")


def verify(research,read,overrides,data):
    """从原式重建应有范围，并独立用整数日位、顺序和证据集合核验各例。"""
    require(data==generate(research,read,overrides),"病程约束与分项不符")
    for k,record in data["projections"].items():
        for phase,f in zip(("original","main"),variants_of(k,read,overrides)):
            q=record.get(phase,record["main"])
            if q is None:continue
            if "boundary" in q:
                t=f["time"]
                for day,yes in q["boundary"]:
                    op=t["op"]
                    if op=="day_in":actual=day in t["days"]
                    elif op=="day_number":actual=day==t["value"]
                    elif op=="day_gap":actual=day==t["days"]
                    else:actual=day>=t.get("start",0) and ("end" not in t or day<=t["end"])
                    require(actual==yes,k)
            if q["op"]=="before":
                x,y=q["events"]
                require(x!=y and [x,y]==[f["time"]["first"],f["time"]["second"]],k)
    for row in data["visits"]:
        left,right=(read(row[key])["time"] for key in ["first","second"])
        def all_days(t):
            return t["days"] if t["op"]=="day_in" else [t["value"]]
        points=[(a,b) for a,b in product(all_days(left),all_days(right))]
        gaps=[b-a for a,b in points]
        require(min(gaps)>0 and [min(gaps),max(gaps)]==row["gap"] and not row["simultaneous"],row)
    for k,row in data["repeat"].items():
        for facts,gap,yes in row["trials"]:
            expected=set(row["terms"])<=set(facts)
            if gap is not None:
                expected &= gap==(0 if k=="JG10.44@10" else 1)
            require(expected==yes,k)
    require(read("JG10.44@9")["when"]==["and","不差"] and
            read("JG10.44@10")["mode"]=="禁","乌头煎")
    require([x["order"] for x in data["relapse"]["trials"]]==
            [True,False,False,None,False,False,False],"复发次序错误")
    require(len(data["continuity"]["cases"])==32 and
            all(t["supported"]==(set(t["days"])=={1,2,3,4,5}) for t in data["continuity"]["cases"]),
            "谵语持续性")
    return True
