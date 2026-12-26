"""《素问》年位与气次的分书联立。干支年位以甲子为零，气次显示一至六。
年序包括轮次，表中同一位置可在下一轮重现，但不据此把两次观察合在一起。
"""
from collections import Counter, defaultdict
from itertools import product

from . import sw
from global_math import CONFIGS, normal_forms
from global_ledger import require


_PREFIX = "MedicalHarness.Global.Books.SW.Calendar."
_STAGES = ("初之气","二之气","三之气","四之气","五之气","终之气")
_ICE = ("SW71A.23@5","SW71A.23@49")
_PHASE_LINES = (1640,1649,1657,1665,1673,1680)
_OPPOSITE = {"主胜":"客胜","客胜":"主胜"}
_NAMES = tuple(sw._YEAR)


def _locations(research):
    return {r["line"]:r for r in research["locations"] if r["book"]=="素问"}


def _items(rows):
    for n,row in rows.items():
        for i in row["items"]:
            if (i["relation"]=="物候" or n in (1913,1914)
                or n in _PHASE_LINES and i["time"] in _STAGES):
                yield row,i


def _calendar(rows,read):
    """由六政前表每一对年组的司天、中运、在泉和岁名构造，不另造缺列的后表。"""
    seasons={}
    for n in _PHASE_LINES:
        marks=[i for i in rows[n]["items"] if i["relation"]=="气次"]
        require([i["time"] for i in marks]==list(_STAGES),n)
        sky=marks[0]["subject"].removesuffix("司天")
        require(sky not in seasons,sky)
        seasons[sky]=[i["id"] for i in marks]
    positions={}
    for n,row in rows.items():
        if row["batch"]!="SW71A":
            continue
        stations=[x for x in row["items"] if x["relation"] in ("司天","中运","在泉")]
        if not stations:
            continue
        ids=[i["id"] for i in stations]
        triple=[read(k) for k in ids]
        require([f["relation"] for f in triple]==["司天","中运","在泉"],n)
        sky,tone,earth=[f["object"][1] for f in triple]
        years=[f["args"]["years"] for f in triple]
        require(years[0]==years[1]==years[2] and len(set(years[0]))==2,n)
        for k in years[0]:
            labels=[x["id"] for x in row["items"]
                    if x["relation"]=="属表" and x["subject"]==_NAMES[k]+"年"]
            require(k not in positions and labels and sky in seasons,n)
            positions[k]=dict(year=_NAMES[k],sky=sky,earth=earth,tone=tone,
                    motion=dict(zip("角征宫商羽","木火土金水"))[tone[1]],
                    seats=ids,year_sources=labels,phases=seasons[sky])
    require(len(positions)==60,"前表六十岁")
    return [positions[k] for k in range(60)]


def _predicate(f,terms):
    """只取可由岁位决定的条件。太过、不及与主客胜均不从年名反推。"""
    subject=f["subject"][1]
    gate=dict(sky=None,earth=None,motion=None,branches=None,year=None,phase=None,winner=None)
    evidence=[]
    if subject.endswith(("司天","在泉")) and subject[:2] in sw._SHAO:
        gate["sky" if subject.endswith("司天") else "earth"]=subject[:2]
    elif subject.startswith("岁") and subject[1:2] in sw._MOTION and subject[2:] in ("太过","不及"):
        gate["motion"]=subject[1]
        evidence.append(subject)
    else:
        # 升降、失位、郁发等额外事件须另有证据。以事件本身作条件，不把它推成年表常态。
        evidence.append(subject)
    t=f["time"]
    if t:
        require(f["time_role"]=="guard",f)
        if t["op"]=="year_branch":
            gate["branches"]=t["branches"]
        elif t["op"]=="calendar":
            gate["year"]=t["year"]
        else:
            require(t["op"]=="qi_phase" and 1<=t["index"]<=6,t)
            gate["phase"]=t["index"]
    for c,required in terms:
        require(required,(f,c))
        if c in _OPPOSITE:
            gate["winner"]=c
        elif c.startswith("上临") and c[2:] in sw._SHAO:
            require(gate["sky"] in (None,c[2:]),c)
            gate["sky"]=c[2:]
        elif c.endswith("之岁") and c[:-2] in sw._BRANCH_PAIRS:
            gate["branches"]=list(c[:-2])
        else:
            evidence.append(c)
    return {k:v for k,v in gate.items() if v is not None},evidence


def _matches(gate,slot,year):
    return (("sky" not in gate or gate["sky"]==year["sky"])
        and ("earth" not in gate or gate["earth"]==year["earth"])
        and ("motion" not in gate or gate["motion"]==year["motion"])
        and ("branches" not in gate or year["year"][1] in gate["branches"])
        and ("year" not in gate or slot==gate["year"]))


def _project(calendar,f):
    require(f["unless"]==["or"] and f["mode"]=="陈述",f)
    # 正面取用本条报告，不从未列的物候推出其反面。
    head=[f["strength"],f["relation"],f["object"][1]]
    for terms in normal_forms(f["when"]):
        gate,needs=_predicate(f,terms)
        bound=any(k in gate for k in ("year","sky","earth","motion","branches"))
        slots=[j for j,y in enumerate(calendar) if _matches(gate,j,y)] if bound else None
        require(slots!=[],(gate,f["subject"]))
        yield dict(gate=gate,slots=slots,needs=needs,head=head)


def _versions(k,read,overrides):
    current=read(k)
    alt=overrides.get(k,{})
    if "original" in alt:
        yield 1,alt["original"]
        yield 14,current
    else:
        yield 15,current


def _fits(rule,year,phase,winner,facts):
    if rule["slots"] is not None and (year is None or year%60 not in rule["slots"]):
        return False
    g=rule["gate"]
    return (("phase" not in g or phase==g["phase"])
            and ("winner" not in g or winner==g["winner"])
            and all(c in facts for c in rule["needs"]))


def lookup(result,config,year=None,phase=None,winner=None,facts=()):
    """按同一次输入取报告。year 是从甲子起算的非负年序，空值不匹配有年位要求的项。"""
    require(year is None or type(year) is int and year>=0,"年序")
    require(phase is None or type(phase) is int and 1<=phase<=6,"气次")
    require(winner is None or winner in _OPPOSITE,"主客")
    require(config in CONFIGS,config)
    mask=1<<CONFIGS.index(config)
    evidence=set(facts)
    return [j for j,r in enumerate(result["rules"]) if r["mask"]&mask
            and _fits(r,year,phase,winner,evidence)]


def _ice_trials():
    # 同一水体、两个阶段各可观察。四格次序见返回值。
    rows=[]
    for body,stage in product((False,True),repeat=2):
        valid=[]
        for a,b,c,d in product((False,True),repeat=4):
            if a and not d and (not body or (a,b)==(c,d)) and (not stage or a==b and c==d):
                valid.append([a,b,c,d])
        rows.append(dict(same_water=body,same_phase=stage,models=len(valid),
                         witness=valid[0] if valid else None))
    return dict(sources=list(_ICE),order=["水初冰","水终冰","流水初冰","流水终冰"],
                trials=rows,minimum=["same_water","same_phase"],
                basis="卯酉年初之气水迺冰，终之气流水不冰。强令同一水体且两次共用一个时点才矛盾。")


def generate(research,read,overrides):
    rows=_locations(research)
    cal=_calendar(rows,read)
    rules=[]
    removed=[]
    for _,i in _items(rows):
        k=i["id"]
        for mask,f in _versions(k,read,overrides):
            if f["predicate"]=="textual_reading":
                removed.append(dict(id=k,mask=mask,reason="底本文字未解，采用分支另列。"))
                continue
            for x in _project(cal,f):
                rules.append(dict(id=k,mask=mask,**x))
    summary={}
    for idx,c in enumerate(CONFIGS):
        active=[x for x in rules if x["mask"] & (1<<idx)]
        summary[c]=dict(items=len({x["id"] for x in active}),branches=len(active),
                        year_bound=sum(x["slots"] is not None for x in active),
                        matching_slots=sum(len(x["slots"] or []) for x in active),
                        phases=sum("phase" in x["gate"] for x in active),
                        winners=sum("winner" in x["gate"] for x in active))
    return dict(calendar=cal,rules=rules,profiles=summary,unread=removed,ice=_ice_trials(),
        delayed=_delayed(rows,read,overrides),
        proofs=[_PREFIX+s for s in ("same_year","same_moment","repeats","shared_seats",
            "unknown_year","witnessed","no_mixing","supports","necessary_iff","joint_iff","ice_iff",
            "no_renwei","unresolved_entry","next_year","corrected_entry","transition_labels",
            "delayed_sky","delayed_examples","names_not_dates")],
        scope="前表六十岁按甲子为零，轮次另计，气次从一到六。主客、太过不及、升降与复另取输入。"
              "全年概述不强配具体气次，未明年的原句不补年。结果只报告当前输入触发的原项。")


def _check_calendar(rows,read,research,calendar):
    # 与生成方向相反，从后表及两组另存的补读逐年回查六政和逐气标记。
    f={v["id"]:v["data"] for group in research["studies"] if group["batch"] in {"SW71A","SW71B"}
       for v in group["findings"]}
    slots={y:r for r in f["SW71B.restored"]["adopted"] for y in r["years"]}
    gov={y:r for r in f["SW71A.schedule"] for y in r["年位"]}
    require(len(calendar)==60 and set(gov)==set(slots)==set(_NAMES),"六政和后表")
    for j,y in enumerate(calendar):
        name="甲乙丙丁戊己庚辛壬癸"[j%10]+"子丑寅卯辰巳午未申酉戌亥"[j%12]
        g,r=gov[name],slots[name]
        require(y["year"]==name and y["motion"]==r["middle"][-1] and
                y["sky"]==g["司天"]==r["sky"][:2] and y["earth"]==g["在泉"]==r["earth"][:2]
                and y["tone"]==r["middle"][:2].replace("徵","征"),name)
        # 后表补行用于对读，不能冒充底本文字。每个赋值须另有前表明文。
        front=rows[int(g["气次原行"])]
        require(y["phases"]==[i["id"] for i in front["items"] if i["relation"]=="气次"] and
                [read(k)["args"]["channel"] for k in y["phases"]]==[g["司天"]]*6 and
                [read(k)["time"]["index"] for k in y["phases"]]==list(range(1,7)),name)
        labels=[i for n in range(1634,1681) for i in rows.get(n,{}).get("items",())
                if i["relation"]=="属表" and i["subject"]==name+"年"]
        require(labels and y["year_sources"]==[i["id"] for i in labels],name)
        group={i["id"].split("@")[0] for i in labels}
        require(len(group)==1 and len(y["seats"])==3 and
                all(k.split("@")[0] in group for k in y["seats"]) and
                [read(k)["object"][1] for k in y["seats"]]==[y["sky"],y["tone"],y["earth"]],name)


def _inspect(loc,i,compiled,original):
    """以分项、校读和明确的气次标志独立取条件，不读生成的门槛及年位索引。"""
    k=i["id"]
    b=sw.math_binding(loc,i)
    if original:
        b.update(sw.original_binding(loc,i))
    v=b.get("object",i["object"])
    s=b.get("subject",i["subject"])
    power="expected" if i["relation"]=="预后" else "actual"
    if v in ("民善暴死","善暴死"):
        require("善暴死" in i["quote"] and compiled["args"]["individual_occurrence"] is None,k)
        power="typical"
    require(compiled["subject"][1]==s and compiled["object"][1]==v and
            compiled["relation"]==i["relation"] and compiled["mode"]==i["mode"]=="陈述" and
            compiled["strength"]==power and
            compiled["unless"]==["or"],k)
    if b.get("predicate")=="textual_reading":
        require(compiled["predicate"]=="textual_reading",k)
        return []
    require(compiled["predicate"]!="textual_reading" and not b.get("exceptions",i["exceptions"]),k)
    cs=b.get("conditions",i["conditions"])
    if cs==["上临少阴或少阳"]:
        branches=[["上临少阴"],["上临少阳"]]
    else:
        branches=[cs]
    require([[t for t,positive in a if positive] for a in normal_forms(compiled["when"])]==branches,k)
    facts=[]
    gate={}
    if s in {q+"司天" for q in sw._SHAO}:
        gate["sky"]=s[:2]
    elif s in {q+"在泉" for q in sw._SHAO}:
        gate["earth"]=s[:2]
    else:
        facts.append(s)
        if s in {"岁"+x+t for x in "木火土金水" for t in ("太过","不及")}:
            gate["motion"]=s[1]
    if i["time"] in _STAGES:
        section=[q for q in loc["items"] if q["relation"]=="气次" and q["start"]<=i["start"]]
        require(section and section[-1]["object"]==i["time"] and compiled["time"]["index"]==len(section),k)
        gate["phase"]=len(section)
    elif i["time"]:
        require(i["time"][:-1] in sw._BRANCH_PAIRS,k)
        if original and i["time"]=="巳亥年":
            require(compiled["time"]["year"]==35,k)
            gate["year"]=35
        else:
            require(compiled["time"]["branches"]==list(i["time"][:-1]),k)
            gate["branches"]=list(i["time"][:-1])
    else:
        require(compiled["time"] is None,k)
    expected=[]
    for branch in branches:
        constraints=gate.copy()
        needs=facts.copy()
        for c in branch:
            if c in {"主胜","客胜"}:
                constraints["winner"]=c
            elif c.startswith("上临"):
                constraints["sky"]=c[2:]
            elif c.endswith("之岁"):
                constraints["branches"]=list(c[:-2])
            else:
                needs.append(c)
        expected.append((constraints,needs,[compiled["strength"],i["relation"],v]))
    return expected


def _check_support(rule,cal):
    """用年表的逆像重建可取年位，逐个给见证，并分别撤掉时间、主体与附加条件。"""
    g=rule["gate"]
    choices=None
    for attr,key in (("sky","sky"),("earth","earth"),("motion","motion"),
                     ("branches","year"),("year","year")):
        if attr not in g:
            continue
        if attr=="branches":
            values={j for j,y in enumerate(cal) if y[key][-1] in g[attr]}
        elif attr=="year":
            values={g[attr]}
        else:
            values={j for j,y in enumerate(cal) if y[key]==g[attr]}
        choices=values if choices is None else choices & values
    k=rule["id"]
    require(rule["slots"]==(None if choices is None else sorted(choices)) and choices!=set(),k)
    p,w,obs=g.get("phase"),g.get("winner"),set(rule["needs"])
    for year in (choices if choices is not None else [None]):
        require(_fits(rule,year,p,w,obs),k)
    year=rule["slots"][0] if choices else None
    if year is not None:
        require(not _fits(rule,None,p,w,obs) and _fits(rule,year+60,p,w,obs),k)
    if p is not None:
        require(not _fits(rule,year,None,w,obs) and not _fits(rule,year,p%6+1,w,obs),k)
    if w is not None:
        require(not _fits(rule,year,p,None,obs) and not _fits(rule,year,p,_OPPOSITE[w],obs),k)
    for x in obs:
        require(not _fits(rule,year,p,w,obs-{x}),k)


def verify(research,read,overrides,result):
    """独立读回全部来源、四套配置、前件及反例。"""
    rows=_locations(research)
    cal=result["calendar"]
    _check_calendar(rows,read,research,cal)
    _verify_delayed(read,overrides,cal,result["delayed"])
    source={i["id"]:(l,i) for l,i in _items(rows)}
    require(len(source)==917 and sum(x[1]["relation"]=="物候" for x in source.values())==640,"物候范围")
    observed=defaultdict(list)
    for row in result["rules"]:
        require(row["id"] in source and row["mask"] in (1,14,15),row["id"])
        observed[row["id"],row["mask"]].append((row["gate"],row["needs"],row["head"]))
        _check_support(row,cal)
    missing=[]
    for k,(loc,i) in source.items():
        changed=bool(sw.original_binding(loc,i))
        require(changed==("original" in overrides.get(k,{})),k)
        for mask in ((1,14) if changed else (15,)):
            f=overrides[k]["original"] if mask==1 else read(k)
            wanted=_inspect(loc,i,f,mask==1)
            require(observed.pop((k,mask),[])==wanted,("年历送验",k,mask))
            if not wanted:
                missing.append((k,mask))
    require(not observed and [(x["id"],x["mask"]) for x in result["unread"]]==missing,"年历覆盖")
    for name,profile in result["profiles"].items():
        mask=1<<CONFIGS.index(name)
        rs=[v for v in result["rules"] if mask&v["mask"]]
        require(profile==dict(items=len({v["id"] for v in rs}),branches=len(rs),
                year_bound=sum(v["slots"] is not None for v in rs),
                matching_slots=sum(len(v["slots"] or []) for v in rs),
                phases=sum("phase" in v["gate"] for v in rs),
                winners=sum("winner" in v["gate"] for v in rs)),name)
    require(set(result["profiles"])==set(CONFIGS),"年历配置缺失")
    def hits(config="joint",**kw):
        return {result["rules"][j]["id"] for j in lookup(result,config,**kw)}
    first,last=_ICE
    require(first in hits(year=3,phase=1) and last not in hits(year=3,phase=1)
            and last in hits(year=3,phase=6) and first not in hits(year=3,phase=6)
            and first not in hits(phase=1) and last not in hits(year=3),"水冰分时")
    require("SW74C.16@45" in hits(year=4,winner="客胜",facts=["感寒"]) and
            "SW74C.16@45" not in hits(year=4,winner="主胜",facts=["感寒"]) and
            "SW74C.16@45" not in hits(year=4,winner="客胜") and
            "SW74C.17@45" not in hits(year=4,facts=["寒复内余"]) and
            "SW74C.17@45" in hits(year=1,facts=["寒复内余"]),"司天与在泉主客条件")
    episode=["君火欲升","升不前"]
    require("SW73.7@20" not in hits("original",year=53,facts=episode) and
            "SW73.7@20" in hits("original",year=35,facts=episode) and
            "SW73.7@20" in hits("adopted",year=53,facts=episode),"己亥与巳亥")
    ice=result["ice"]
    require(ice["sources"]==list(_ICE) and
            {i["quote"] for _,i in (source[k] for k in _ICE)}=={"水迺冰，","流水不冰，"} and
            len(ice["trials"])==4 and [z["models"] for z in ice["trials"]]==[4,1,1,0],"水冰模型数")
    for trial,(same,aligned) in zip(ice["trials"],product((False,True),repeat=2)):
        require((trial["same_water"],trial["same_phase"])==(same,aligned),"水冰读法")
        if same and aligned:
            require(trial["witness"] is None,"水冰强合无解")
        else:
            a,b,c,d=trial["witness"]
            require(a and not d and (not same or (a==c and b==d))
                    and (not aligned or (a==b and c==d)),"水冰撤项见证")


def _delayed(rows,read,overrides):
    """按名义年归并同一设例，不将失守例当作实际年份观测。"""
    groups={}
    for x in rows[2134]["items"]:
        k=x["id"]
        if x["mode"]!="设例" or x["relation"] not in {"司天","在泉","司地","右间"}:
            continue
        a=read(k)["args"]
        year=a["nominal_year"]
        entry=groups.setdefault(year,dict(nominal=year,previous=a["previous_year"],
             original_entered=overrides.get(k,{}).get("original",read(k))["args"]["entered_year"],
             adopted_entered=a["entered_year"],sources=[]))
        entry["sources"].append(k)
        entry[a["position"]]=a["channel"]
        if "prior_seat" in a:
            entry["named_position"]=a["prior_seat"]
    return dict(reading="SWB.2134.f",examples=list(groups.values()),
                shared_slot=[x["id"] for x in rows[2134]["items"] if "已交壬午" in x["conditions"]],
                basis="五例列前岁司天未退、本岁在泉已迁，前岁在泉者作右间。"
                      "保留壬未交年未定，壬午只作校读。去岁名号不可径作前一实际年。")


def _verify_delayed(read,overrides,cal,delayed):
    cases=delayed["examples"]
    require([x["nominal"] for x in cases]==[0,2,16,18,44],"失守五例")
    for row,first in zip(cases,(9,26,45,64,81)):
        now=row["nominal"]
        prev=(now-1)%60
        require(row["previous"]==prev and row["adopted_entered"]==now and
                row["original_entered"]==(None if now==18 else now) and
                row["sky"]==cal[prev]["sky"]!=cal[now]["sky"] and
                row["earth"]==cal[now]["earth"] and row["right_interval"]==cal[prev]["earth"] and
                not any(t["sky"]==row["sky"] and t["earth"]==row["earth"] for t in cal),now)
        require(row["sources"]==[f"SW73.17@{j}" for j in range(first,first+3)],now)
        for key,role in zip(row["sources"],("sky","earth","right_interval")):
            f=read(key)
            require(f["mode"]=="设例" and f["args"]["position"]==role and
                    f["args"]["channel"]==row[role] and row[role] in f["object"][1],key)
        if now in (18,44):
            seat=row["named_position"]
            require(seat==prev+15 and seat!=prev and cal[seat]["sky"]==row["right_interval"],now)
    shared=delayed["shared_slot"]
    require(shared==[f"SW73.17@{j}" for j in range(64,75)] and
            [j for j in range(60) if j%10==8 and j%12==6]==[18] and
            not any(j%10==8 and j%12==7 for j in range(60)),"壬未与壬午")
    for k in shared:
        old=overrides[k]["original"]
        a=old["args"]
        variable,=a["unresolved_slots"]
        require(old["mode"]=="设例" and old["predicate"]=="calendar_example" and
                old["when"]==["and","辛巳天数有余","已交壬未"] and
                a["nominal_year"]==18 and a["entered_year"] is None and
                variable["type"]=="sexagenary_year" and variable["literal"]=="壬未" and
                variable["value"] is None and variable["shared"] and variable["reading"]==delayed["reading"] and
                read(k)["args"]["entered_year"]==18,k)
