"""《素问》脉候在同一诊次内的合取。原有分项和校读经 read 取回，保留诊断、预期与设例方向。"""
from collections import Counter

from global_ledger import require

_LEAN = "MedicalHarness.Global.Books.SW.Pulse."
_SEASONS = ("春","夏","长夏","秋","冬")
_LOCATIONS = ("person","course","episode","time","exam")
_ONLY = ("弦","钩","代","毛","石")
_NORMAL = ("弦","钩","耎弱","毛","石")
_ORGAN = ("肝","心","脾","肺","肾")


def _point(*features,site=None,side=None,method=None,absent=(),sole=None,degree=None):
    return dict(site=site,side=side,method=method,present=list(features),absent=list(absent),
                sole=sole,degree=degree or {})


def _sources(research):
    return {i["id"]:(l,i) for l in research["locations"] if l["book"]=="素问" for i in l["items"]}


def _clauses(read,source):
    rules=[]
    def add(key,*points,seasons=(),facts=(),without=(),beats=None):
        f=read(key)
        require(f["mode"]=="陈述" and f["unless"]==["or"],key)
        rules.append(dict(id=key,points=list(points),seasons=list(seasons),facts=list(facts),
                          without=list(without),beats=beats,
                          conclusion=[f["strength"],f["relation"],f["object"][1]]))

    for pos,values in enumerate((("沉","细","数"),("沉","细","数","散"),("浮","散")),9):
        add(f"SW17.34@{pos}",_point(*values))
    for j in (1,2):
        add(f"SW17.35@{j}",_point("浮",absent=["躁"]))
    add("SW17.35@3",_point("浮","躁"))
    for j in (4,5):
        add(f"SW17.35@{j}",_point("细","沉"))
    add("SW17.35@6",_point("细","沉","静"))
    # 尺热是另处所察，不能用脉的滑涩或未记来抵消。
    add("SW17.39@8",_point("躁"),facts=["尺热"],beats=dict(expire=3,inspire=3))
    add("SW17.39@9",_point("躁","滑"),without=["尺热"],beats=dict(expire=3,inspire=3))
    for j,terms in enumerate((("中手短",),("中手长",),("促上击",),("沉","坚"),("浮","盛"),
                              ("沉","弱"),("沉","弱"),("沉","横"),("沉","横"),("沉","喘")),1):
        add(f"SW17.46@{j}",_point(*terms,site="寸口"))
    for j,terms in enumerate((("盛","滑","坚"),("小","实","坚"),("小","弱","涩"),
                              ("滑","浮","疾"),("急",),("滑",),("涩",),("缓","滑"),("中盛","紧")),1):
        add(f"SW17.47@{j}",_point(*terms))
    # 未有脏形在两篇都是共同前件。春夏“瘦”与“沉涩”不作同义。
    for key,features in (("SW17.51@2",["瘦"]),("SW19.49@2",["沉","涩"])):
        add(key,_point(*features),seasons=["春","夏"],without=["脏形"])
        add(key,_point("浮","大"),seasons=["秋","冬"],without=["脏形"])
    for season,pulse in (("春","肺脉"),("夏","肾脉"),("秋","心脉"),("冬","脾脉")):
        add("SW19.49@1",_point(pulse,"悬绝","沉","涩"),seasons=[season])
    add("SW17.52@3",_point(absent=["胃气"]))
    for j,season in enumerate(_SEASONS):
        ids=[i["id"] for i in (source[f"SW17.{40+j}@1"][0]["items"]) if i["subject"]==season+"脉"]
        require(len(ids)==5,season)
        mild,major,pure,next_season,now=ids
        dominant=("弦","钩","弱","毛","石")[j]
        add(mild,_point("胃气",_NORMAL[j],degree={_NORMAL[j]:"微"}),seasons=[season])
        add(major,_point(dominant,"胃气",degree={dominant:"多","胃气":"少"}),seasons=[season])
        add(pure,_point(_ONLY[j],absent=["胃气"],sole=_ONLY[j]),seasons=[season])
        first,other=(("胃气","毛"),("胃气","石"),("耎弱","石"),("毛","弦"),("石","钩"))[j]
        add(next_season,_point(first,other),seasons=[season])
        extra="弱" if season=="长夏" else other
        add(now,_point(extra,degree={extra:"甚"}),seasons=[season])
    # 问答中明示左右，不要求同一侧具备四个脉候。
    r=_point("沉","紧",side="右")
    l=_point("浮","迟",side="左")
    add("SW46.10@1",r,seasons=["冬"])
    add("SW46.10@2",l,seasons=["冬"])
    for j in (3,4):
        add(f"SW46.10@{j}",r,l,seasons=["冬"],facts=["病厥"])
    for j in (1,2):
        add(f"SW46.55@{j}",_point("大","紧"),facts=["如有水状","不能食食少"],without=["身痛","形瘦"])
    for j,qualities in enumerate((("沉",),("浮",),("虚",),("小","弦")),9):
        add(f"SW46.59@{j}",_point(*qualities,site="肾脉"),_point(*qualities,site="肝脉"))
    for j in (3,4):
        add(f"SW46.61@{j}",_point("小","缓",site="肝脉"))
    for j in (5,6):
        add(f"SW46.61@{j}",_point("小","搏","沉",site="肾脉"))
    add("SW46.63@7",_point("浮合","如数"),beats=dict(per_breath_at_least=10))
    add("SW75.23@8",_point("浮","弦"),facts=["雷公头痛例"])
    add("SW75.23@9",_point("沉","石"),facts=["雷公头痛例"])
    for j in (9,10):
        add(f"SW75.24@{j}",_point("浮","大","虚"))
    add("SW25.80@1",_point("沉"),facts=["肠澼下白沫"])
    add("SW25.80@2",_point("浮"),facts=["肠澼下白沫"])
    return rules


def _point_fits(wanted,given):
    return (all(wanted[field] is None or given.get(field)==wanted[field]
                for field in ("site","side","method","sole")) and
            all(set(wanted[p])<=set(given.get(p,())) for p in ("present","absent")) and
            all(given.get("degree",{}).get(k)==v for k,v in wanted["degree"].items()))


def _applies(rule,observation):
    if rule["seasons"] and observation.get("season") not in rule["seasons"]:
        return False
    if not set(rule["facts"])<=set(observation.get("facts",())) or not set(rule["without"])<=set(observation.get("without",())):
        return False
    for feature,n in (rule["beats"] or {}).items():
        if feature=="per_breath_at_least":
            if observation.get("beats",{}).get("per_breath",-1)<n:
                return False
        elif observation.get("beats",{}).get(feature)!=n:
            return False
    return all(any(_point_fits(wanted,p) for p in observation["points"]) for wanted in rule["points"])


def _group_by_site(exams):
    groups={}
    for exam in exams:
        require(all(type(exam.get(k)) is int and exam[k]>=0 for k in _LOCATIONS),"脉诊定位")
        for p in exam["points"]:
            location={k:exam[k] for k in _LOCATIONS}
            where={k:p.get(k) for k in ("side","site","method")}
            # 同一条明文合候可直接使用。多记录合并需要完整的定位和取法。
            key=tuple(location.values())+tuple(where.values())
            if not all(where.values()):
                key=key+(len(groups),)
            _,point=groups.setdefault(key,(location,_point(**where)))
            for flag in ("present","absent"):
                point[flag].extend(x for x in p.get(flag,()) if x not in point[flag])
            if p.get("sole") is not None:
                require(point["sole"] in (None,p["sole"]),"同一取法的但脉限定")
                point["sole"]=p["sole"]
            for sign,degree in p.get("degree",{}).items():
                require(point["degree"].setdefault(sign,degree)==degree,"同次同位程度不合")
            require(not set(point["present"]) & set(point["absent"]),"同项正反同给")
    return groups.values()


def lookup(data,observation):
    """输入限一人、同病程、同发作、同刻、同次诊察。每一部位的一组脉象独立给出。"""
    require(not set(observation.get("facts",())) & set(observation.get("without",())),"兼候正反同给")
    joined=dict(observation,points=[p for _,p in _group_by_site([observation])])
    return list(dict.fromkeys(r["id"] for r in data["rules"] if _applies(r,joined)))


def _witness(r):
    d={key:0 for key in _LOCATIONS}
    d.update(points=r["points"],facts=r["facts"],without=r["without"],
             season=r["seasons"][0] if r["seasons"] else None,
             beats={("per_breath" if k=="per_breath_at_least" else k):n for k,n in (r["beats"] or {}).items()})
    return d


def _tests(data):
    examples=[]
    def sample(name,*points,**extra):
        d={key:0 for key in _LOCATIONS}
        d.update(points=list(points),**extra)
        examples.append(dict(name=name,input=d,triggered=lookup(data,d)))
    sample("同位三候",_point("浮","紧","数"))
    sample("冬诊病厥",_point("沉","紧",side="右"),_point("浮","迟",side="左"),season="冬",facts=["病厥"])
    sample("冬诊互换",_point("沉","紧",side="左"),_point("浮","迟",side="右"),season="冬",facts=["病厥"])
    sample("滑浮而疾",_point("滑","浮","疾"))
    sample("滑浮而数",_point("滑","浮","数"))
    sample("沉细数",_point("沉","细","数"))
    sample("沉细数散",_point("沉","细","数","散"))
    sample("寸口浮盛",_point("浮","盛",site="寸口"))
    sample("寸口未明",_point("浮","盛"))
    sample("肾肝并浮",_point("浮",site="肾脉"),_point("浮",site="肝脉"))
    sample("但代无胃",_point("代",sole="代",absent=["胃气"]),season="长夏")
    sample("但弱无胃",_point("弱",sole="弱",absent=["胃气"]),season="长夏")
    sample("但代胃气未记",_point("代",sole="代"),season="长夏")
    sample("反时同见",_point("浮","大"),season="秋",without=["脏形"])
    sample("反时缺项",_point("浮","大"),season="秋")
    sample("春夏沉涩",_point("沉","涩"),season="春",without=["脏形"])
    sample("春夏瘦",_point("瘦"),season="春",without=["脏形"])
    sample("浮合如数",_point("浮合","如数"),beats={"per_breath":10})
    sample("浮数十至",_point("浮","数"),beats={"per_breath":10})
    return examples


def simultaneous(exams,features):
    """联合词的取证。返回的是满足条件的观测坐标，不是跨行累积的患者标签。"""
    require(bool(features),"脉候组不能为空")
    return [dict(loc,side=p["side"],site=p["site"],method=p["method"])
            for loc,p in _group_by_site(exams) if set(features)<=set(p["present"])]


def _comparisons(data):
    # “浮紧”“浮数”只作用户所问的投影查询，不由它们造一条诊断规则。
    trials=[]
    cases=data["examples"]
    for positions in ((),("浮",),("紧",),("数",),("浮","紧"),("浮","数"),("紧","数"),("浮","紧","数")):
        x=dict(cases[0]["input"],points=[_point(*positions,site="寸口",side="左")])
        trials.append(dict(given=list(positions),tight=bool(simultaneous([x],["浮","紧"])),
                           rapid=bool(simultaneous([x],["浮","数"])),
                           triple=bool(simultaneous([x],["浮","紧","数"]))))
    return trials


def _descriptions(read):
    """所述脉是后件，不据后件反推病属或六气。"""
    rows=[]
    def record(k,present,absent=(),role="description"):
        f=read(k)
        rows.append(dict(id=k,role=role,subject=f["subject"][1],when=f["when"],
                         point=_point(*present,absent=absent),direction="source_to_features"))
    record("SW17.52@10",["浮","大","短"])
    record("SW17.52@8",["乍数乍疏"],role="alternation")
    for n,q in enumerate((["弦"],["钩"],["沉"],["大","浮"],["短","涩"],["大","长"]),1):
        record(f"SW74C.35@{n}",q,role="qi_arrival")
    record("SW79.9@2",["弦","浮"],["沉"])
    record("SW79.9@6",["弦","沉","急"],["鼓"])
    record("SW79.10@2",["伏","鼓"],["浮"])
    record("SW75.22@11",["浮","弦"],role="example")
    record("SW75.22@12",["石坚"],role="example_palpation")
    return rows


def generate(research,read,overrides):
    source=_sources(research)
    rules=_clauses(read,source)
    result=dict(rules=rules,descriptions=_descriptions(read),
        positions=list(_LOCATIONS)+["side","site","method"],
        seasonal_depth=[dict(id=k,season=_SEASONS[j],depth=read(k)["object"][1]) for j,k in
            zip((0,1,3,4),["SW17.15@2","SW17.15@4","SW17.15@6","SW17.15@8"])],
        autumn_name=dict(id="SW19.16@4",requires=read("SW19.16@4")["when"],
                         designation=read("SW19.16@4")["object"][1]),
        references=["SW46.9@1","SW46.54@1","SW17.52@4","SW19.15@1"],
        scope="多候合取须在同一诊次同一脉位。只有明列两侧或两脏的分支分别验位。"
              "但限本项脉候，胃气须明说无，未记不补。预期保留原语气，不反推实际转归。",
        limitation="滑浮而疾的疾、浮合如数的如数不改作数。中盛、浮合各保留原组。"
                   "沉细数散可投影到沉细数，不推出两判断互为定义。春日浮与秋脉命名不互换。",
        old=["SW17.time","SW17.movement","SW17.combination","SW19.pulses","SW25.paired",
             "SW46.cases","SW46.odd","SW75.teaching","SW75.learning","SW79.name","SW79.lead","SW74C.rhythm"],
        proofs=[_LEAN+s for s in ("conjunction","component","same_site","cannot_pool","three_four",
                                  "floating_pairs","recent","winter_exam","only_scoped","summer_exception","agitation_readings",
                                  "new_illness","same_autumn","distinct_spring")])
    result["witnesses"]=list(entries())
    result["comparisons"]=_textual_comparisons()
    result["examples"]=_tests(result)
    result["pairs"]=_comparisons(result)
    return result


def _verify_origins(source,read,overrides,data):
    keys={row["id"] for row in data["rules"]+data["descriptions"]+data["seasonal_depth"]}
    keys.update(data["references"]+[data["autumn_name"]["id"]])
    for k in keys:
        loc,i=source[k]
        f=read(k)
        require(k not in overrides and loc["text"][i["start"]:i["end"]]==i["quote"] and
                f["mode"]==i["mode"] and f["subject"][1]==i["subject"] and
                f["object"][1]==i["object"] and not i["exceptions"],k)
        if k=="SW19.49@1":
            require(f["when"]==["and",["or",["and","春","肺脉"],["and","夏","肾脉"],
                          ["and","秋","心脉"],["and","冬","脾脉"]],"悬绝沉涩"],k)
        elif k=="SW19.49@2":
            require(f["when"]==["and",["or",["and",["or","春","夏"],"沉涩"],
                          ["and",["or","秋","冬"],"浮大"]],"未有脏形"],k)
        else:
            require(f["when"]==["and",*i["conditions"]],k)
    for k,raw in (("SW17.34@9","有脈俱沉細數者"),("SW17.34@10","沉細數散者"),
                  ("SW17.47@4","脈滑浮而疾者"),("SW17.52@10","浮大而短"),
                  ("SW17.52@4","但得真藏脈，不得胃氣也"),("SW17.46@5","寸口脈，浮而盛者"),
                  ("SW46.9@1","右脈沉而緊，左脈浮而遲"),("SW46.10@1","冬診之"),
                  ("SW46.63@7","浮合如數，一息十至以上"),("SW75.24@9","脈浮大虛者"),
                  ("SW79.9@2","弦浮而不沉"),("SW19.16@4","來輕虛以浮，來急去散")):
        require(raw in source[k][1]["quote"],k)
    for k,terms in (("SW17.35@1",["不躁"]),("SW17.35@2",["不躁"]),("SW17.35@3",["躁"]),
                    ("SW17.46@5",["浮盛"]),("SW17.51@2",["未有脏形"]),("SW46.10@1",["沉紧"]),
                    ("SW46.10@2",["浮迟"]),("SW46.10@3",["右沉紧","左浮迟"]),
                    ("SW46.10@4",["右沉紧","左浮迟"]),("SW46.59@10",["并浮"]),
                    ("SW46.63@7",["一息十至以上"]),("SW79.9@2",["至手太阴"])):
        require(read(k)["when"]==["and",*terms],k)
    require([x["depth"] for x in data["seasonal_depth"]]==["浮","肤","肤下","骨"]
            and data["autumn_name"]["requires"]==["and","来轻虚以浮","来急去散"],"春秋脉位与命名")
    require(all(read(f"SW46.10@{n}")["time"]["allowed"]==["冬"] for n in (1,2,3,4)),"冬诊条件")
    require(read("SW46.55@2")["when"]==["and","脉大紧","身无痛","形不瘦","不能食食少"],"肾风兼候")
    for j,(season,term,pure) in enumerate(zip(_SEASONS,_NORMAL,_ONLY)):
        sid=f"SW17.{40+j}"
        rules=[x for x in data["rules"] if x["id"].startswith(sid+"@")]
        require(len(rules)==5 and all(x["seasons"]==[season] for x in rules),sid)
        values=[source[x["id"]][1]["conditions"][0] for x in rules]
        require(values[:3]==[("春" if j==0 else "")+"胃微"+term,
                ("弱" if j==2 else term)+"多胃少","但"+pure+"无胃"] and
                rules[1]["conclusion"][2]==_ORGAN[j]+"病",sid)
    require(not any(t in row[0]["text"] for row in source.values()
                    for t in ("脈浮緊","脈浮數","脈浮而緊","脈浮而數")),"复合词直载需重新核读")


def _verify_branches(data):
    # 每条次序单独检查可达和漏证。删去触发条件只检验这条，不能否定其他来源。
    from copy import deepcopy
    counts=Counter()
    for row in data["rules"]:
        x=_witness(row)
        require(_applies(row,x) and row["id"] in lookup(data,x),row["id"])
        for field in ("facts","without","beats"):
            for part in x[field]:
                changed=deepcopy(x)
                if field=="beats":
                    changed[field][part]-=1
                else:
                    changed[field].remove(part)
                require(not _applies(row,changed),row["id"])
                counts[field]+=1
        if row["seasons"]:
            for season in (None,*_SEASONS):
                require(_applies(row,dict(x,season=season))==(season in row["seasons"]),row["id"])
        for j,p in enumerate(x["points"]):
            for field in ("site","side","sole","degree","present","absent"):
                if not p[field]:
                    continue
                y=deepcopy(x)
                q=y["points"][j]
                if field in ("site","side","sole"):
                    q[field]=None
                elif field=="degree":
                    q[field]={}
                else:
                    for term in p[field]:
                        q[field]=[v for v in p[field] if v!=term]
                        require(not _applies(row,y),row["id"])
                        counts[field]+=1
                    continue
                require(not _applies(row,y),row["id"])
                counts[field]+=1
    require(all(counts[k] for k in ("present","absent","side","site","sole","degree","beats")),"脉候撤项")


def verify(research,read,overrides,data):
    source=_sources(research)
    _verify_origins(source,read,overrides,data)
    require(len(data["rules"])==85 and len({r["id"] for r in data["rules"]})==80,"脉候分支")
    require(data==generate(research,read,overrides),"脉候表及见证")
    _verify_branches(data)
    cases={t["name"]:set(t["triggered"]) for t in data["examples"]}
    for key,yes,no in (("SW46.10@3","冬诊病厥","冬诊互换"),("SW17.47@4","滑浮而疾","滑浮而数"),
                       ("SW17.34@10","沉细数散","沉细数"),("SW17.46@5","寸口浮盛","寸口未明"),
                       ("SW17.42@3","但代无胃","但弱无胃"),("SW17.42@3","但代无胃","但代胃气未记"),
                       ("SW17.51@2","反时同见","反时缺项"),("SW19.49@2","反时同见","反时缺项"),
                       ("SW17.51@2","春夏瘦","春夏沉涩"),("SW19.49@2","春夏沉涩","春夏瘦"),
                       ("SW46.63@7","浮合如数","浮数十至")):
        require(key in cases[yes] and key not in cases[no],key)
    require({"SW17.34@9","SW17.34@10"}<=cases["沉细数散"] and
            "SW17.52@3" in cases["但弱无胃"] and "SW17.52@3" not in cases["但代胃气未记"],
            "四候投影及独立无胃分支")
    require(len(data["pairs"])==8 and all(q["triple"]==(q["tight"] and q["rapid"])
            for q in data["pairs"]),"同一脉位的交集")
    exam=data["examples"][1]["input"]
    require(not simultaneous([exam],["浮","紧"]),"不拼左右")
    x=dict(exam,points=[_point("浮",site="寸口",side="左",method="同次轻取")])
    both=dict(exam,points=[_point("紧","数",site="寸口",side="左",method="同次轻取")])
    require(simultaneous([x,both],["浮","紧","数"]),"明确同位合见")
    for field,value in (("site","尺"),("side","右"),("method","同次重取"),("method",None)):
        changed=dict(both,points=[dict(both["points"][0],**{field:value})])
        require(not simultaneous([x,changed],["浮","紧"]),field)
    a=_point("滑","浮",site="寸口",side="右",method="同次取脉")
    b=_point("疾",site="寸口",side="右",method="同次取脉")
    require("SW17.47@4" in lookup(data,dict(exam,points=[a,b])) and
            "SW17.47@4" not in lookup(data,dict(exam,points=[a,dict(b,side="左")])), "同位合读")
    trials=data["comparisons"]
    require([row["triggered"] for row in trials["recent"]["cases"]]==[
            ["素问"],[],["甲乙经"],["太素"],["太素分列试读"],["素问","甲乙经"]],"新病原异读")
    require([(v["base"],v["taisu"]) for v in trials["floating"]["cases"]]==
            [(True,False),(False,True),(False,False)],"躁与不躁")
    for dim in _LOCATIONS:
        y=dict(both,**{dim:1})
        require(not simultaneous([x,y],["浮","紧"]) and not simultaneous([x,y],["浮","数"]),dim)


# 经文分支与注家解释分列。全部可从项目书页存档逐字复核。
_EXCERPTS=(
    ("重廣補注黃帝內經素問","平人气象论·王注","言微似弦，不謂微而弦也。鉤及耎弱毛石義並同。",
     "微修饰季脉程度，不拼成并列微脉与弦脉。"),
    ("重廣補注黃帝內經素問","平人气象论·新校正","按〈玉機真藏論〉，『瘦』作『沉濇』。",
     "两篇以不同文字保留，不能据校语把细和涩等同。"),
    ("重廣補注黃帝內經素問","平人气象论·王注","春夏脈瘦，謂沉細也。",
     "沉细是对瘦的一种注释，限本条对读。"),
    ("重廣補注黃帝內經素問","平人气象论·王注","但代無胃曰死（謂動而中止不能自還也。）。",
     "把代解为动中止且不能自还。"),
    ("黃帝內經太素","卷十五·尺寸诊·杨注","脾受氣時，其脈不動，稱之曰代。代，息也。當代之時，胃氣當見；",
     "代可指呼吸定息时的受气。"),
    ("類經","脉色类·五脏之气脉有常数","但代無胃曰死者，乃言胃氣去而真臟見者死，亦非謂代為止也。",
     "反对在此把代一概解释成止。"),
    ("黃帝素問直解","平人气象论","代，軟弱之極也。軟弱極而無胃氣，則曰死脈。",
     "另试软弱之极，普通弱不代极弱。"),
    ("黃帝內經太素","卷十五·五脏脉诊","諸浮而躁者皆在陽，則為熱，其右躁者在左手；",
     "与本篇不躁分读，不能把两版本同时并成无须辨躁的规则。"),
    ("針灸甲乙經","卷四·经脉第一","諸浮而不躁者，皆在陽，則為熱；其有躁者，在手。",
     "与项目底本同为不躁。"),
    ("黃帝內經太素","卷十五·尺寸诊","脈澀浮而大疾者，謂之新病。",
     "平行本文作涩浮而大疾，并存大疾合读或分列。"),
    ("針灸甲乙經","卷四·经脉第一","脈浮滑而實大（《素問》作滑浮而疾）者，謂之新病。",
     "正文实大与括注疾不并为五候。"),
    ("類經","脉色类·寸口尺脉诊诸病","滑而浮者，脈之陽也。陽脈而疾，邪之盛也。",
     "本条分辨滑、浮及疾三个条件。"),
    ("類經","疾病类·厥腰痛","右脈左脈，皆以兩尺為言。",
     "两尺为注家定位。底本只有左右。"),
    ("重廣補注黃帝內經素問","平人气象论·王注","緩，謂縱緩之狀，非動之遲緩也。",
     "缓和迟在此不可按近义替换。"),
)


def entries():
    titles={"重廣補注黃帝內經素問":"重广补注黄帝内经素问","黃帝內經太素":"黄帝内经太素",
            "針灸甲乙經":"针灸甲乙经","類經":"类经","黃帝素問直解":"黄帝素问直解"}
    for name,part,q,why in _EXCERPTS:
        yield dict(scope="pulse",archive=name,title=titles[name],section=part,quote=q,reading=why,
                   url="https://jicheng.tw/tcm/book/"+name+"/index.html")


def _textual_comparisons():
    recent=[dict(book=t,present=q) for t,q in
            (("素问",["滑","浮","疾"]),("太素",["涩","浮","大疾"]),
             ("太素分列试读",["涩","浮","大","疾"]),("甲乙经",["浮","滑","实","大"]))]
    # 只作声明所列输入的比较，不以恰好满足一套读法推出其他读法不可能。
    probes=[["滑","浮","疾"],["浮","滑","数"],["浮","滑","实","大"],
            ["浮","涩","大疾"],["浮","涩","大","疾"],["滑","浮","疾","实","大"]]
    rows=[dict(given=obs,triggered=[x["book"] for x in recent if set(x["present"])<=set(obs)])
          for obs in probes]
    agitated=[dict(agitation=q,base=q is False,taisu=q is True) for q in (False,True,None)]
    return dict(recent=dict(item="SW17.47@4",readings=recent,cases=rows),
        floating=dict(items=["SW17.35@1","SW17.35@2"],present=["浮"],cases=agitated),
        long_summer=dict(item="SW17.42@3",shared=["长夏","无胃"],
            readings=[dict(source="王注",requires=["动而中止","不能自还"]),
                      dict(source="杨注",requires=["脾受气时","脉不动"]),
                      dict(source="直解",requires=["软弱之极"]),
                      dict(source="类经",rejected_equivalence=["代","止"])]),
        extent=dict(item="SW17.40@5",degree_of="弦",degree="微",independent_features=False),
        sites=dict(item="SW46.10@3",base=["左","右"],commentary=["左尺","右尺"]),
        thin=dict(first="SW17.51@2",second="SW19.49@2",base="瘦",commentary=["沉","细"],
                  parallel=["沉","涩"],global_equivalence=False))
