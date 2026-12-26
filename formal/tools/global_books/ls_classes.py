"""五色、脉口人迎、汗后脉候的分部判断。输入为有出处的观察条件或明确标成设例的试验。"""

from itertools import product

from global_books import nj_classes
from global_ledger import require

# 各列为色、所命脏、色脉所应、十三难当见及同色在《五色》的两次提示。
_COLORS=(
    ("青","肝","弦","弦急",69,27,13,"痛","痛"),
    ("赤","心","钩","浮大散",70,30,12,"热","风"),
    ("黄","脾","代","中缓大",72,29,11,"热","风"),
    ("白","肺","毛","浮涩短",71,31,15,"寒","寒"),
    ("黑","肾","石","沉濡滑",73,28,14,"痛","痛"),
)
_WITNESSES=(
    ("黃帝內經靈樞集註","五色引倪冲之","黃赤者。火土之色。故為熱。"),
    ("黃帝內經靈樞集註","五色","風乃天之陽邪。故色見黃赤。"),
    ("黃帝內經靈樞註證發微","五色","黃與赤者為有風，青與黑者為有痛，白者為有寒，黃色而如膏之澤者為有膿，赤甚者為有血。"),
    ("類經","色藏部位脉病易难","凡五色之見於面部者，皆可因此而知其病矣。"),
    ("類經","手厥阴心包络经脉注","心之華在面，目者心之使，故病則面赤目黃。"),
)


def _source(research,read):
    items={i["id"]:(i,l) for l in research["locations"] if l["book"] in ("灵枢","难经") for i in l["items"]}
    sources={}
    def get(k):
        i,l=items[k]
        f=read(k)
        require(i["quote"]==l["text"][i["start"]:i["end"]] and f["relation"]==i["relation"] and
                f["mode"]==i["mode"] and f["object"][1]==i["object"] and f["unless"]==["or"],k)
        sources[k]=dict(line=l["line"],chapter=l["chapter"],quote=i["quote"])
        return f
    return get,sources


def _face(get,classes):
    require(get("NJ08.18@2")["object"][1]=="面" and get("LS47.35@68")["object"][1]=="命脏","面色所指")
    exam=("甲","同一病程",1)
    rows=[]
    for j,(color,organ,pulse,expected,site,first,second,x,y) in enumerate(_COLORS):
        claims=[]
        for k,relation,target in (
            (f"LS47.35@{site}","对应",organ),(f"LS04.5@{j+2}","对应",pulse),
            (f"LS47.30@{first}","提示",x),(f"LS47.35@{second}","提示",y)):
            f=get(k)
            require(f["subject"][1]==color and f["when"]==["and"] and f["relation"]==relation and
                    f["object"][1]==target and f["mode"]=="陈述",k)
            claims.append(dict(id=k,relation=relation,target=target))
        k=f"NJ08.18@{j+5}"
        f=get(k)
        require(f["when"]==["and","色"+color] and f["args"]["expected_pulse"]==list(expected) and
                f["strength"]=="expected" and f["mode"]=="设例" and f["relation"]=="当见",k)
        case=next(c for c in classes if c["label"]==organ)
        face=next(s for s in case["signs"] if s["term"]=="面"+color and s["role"]=="外证")
        require(get(face["id"])["object"][1]==face["term"],face)
        term=(face["term"],None,True)
        full=set(nj_classes.criteria(case,True))
        without=full-{term}
        results=[]
        for obs in ({exam:{term}},{exam:without},{exam:full},
                    {exam:without|{("唇色"+color,None,True)}},{exam:without|{("目色"+color,None,True)}},
                    {exam:without,("甲","同一病程",2):{term}}):
            results.append(nj_classes.classify(classes,obs,exam)["hits"])
        require(results==[[],[],[case["positive"]],[],[],[]],color)
        rows.append(dict(color=color,local=claims,expected=dict(id=k,qualities=list(expected)),observed=face,
                         attribution=case["positive"],tests=results))
    return rows


def _contexts(get):
    rows=[]
    for k,sub,conditions,color in (
        ("LS08.19@17","少阴终",[],"黑"),("LS08.19@31","太阴终",["逆"],"赤"),
        ("LS08.19@33","太阴终",["上下不通"],"黑"),
        ("LS10.11@22","心主手厥阴心包络之脉",["心主手厥阴心包络之脉是动病"],"赤"),
        ("LS33.4@4","气海",["气海有余"],"赤"),
    ):
        f=get(k)
        require(f["subject"][1]==sub and f["when"]==["and",*conditions] and f["object"][1]=="面"+color and
                f["args"]["direction"] in ("forward","context_to_sign"),k)
        rows.append(dict(id=k,context=sub,when=conditions,sign=f["object"][1]))
    # 单向蕴涵的反例。每次只给齐一组前提，所见可相同，另一组前提未必成立。
    models=[]
    for row in rows:
        given={row["context"],*row["when"]}
        hits=[r["id"] for r in rows if {r["context"],*r["when"]}<=given]
        other=[r["id"] for r in rows if r["sign"]==row["sign"] and r["id"] not in hits]
        require(hits==[row["id"]] and other,row)
        models.append(dict(given=sorted(given),applies=hits,sign=row["sign"],not_implied=other))
    return dict(forward=rows,models=models)


def _rules(get):
    rules=[]
    def add(k,subject,guard,head,atoms,role):
        f=get(k)
        require(f["subject"][1]==subject and f["when"]==["and",*guard] and f["object"][1]==head,k)
        rules.append(dict(id=k,requires=[list(x) for x in atoms],role=role,result=head,mode=f["mode"]))
    # 病名或体征条件是就同一患者另给的证据。四列为部位、取法、时段、内容。
    for j,conditions,target,atoms in (
        (39,["手足躁"],"筋间",[("面","望","本次","青"),("脑","未定","本次","痛"),
                            ("手足","未定","本次","躁")]),
        (77,["已得汗","脉仍躁盛"],"死",[("身","未定","本次","已得汗"),("脉","未定","汗后","仍躁盛")]),
        (78,["得汗脉静"],"生",[("身","未定","本次","已得汗"),("脉","未定","汗后","静")]),
    ):
        k=f"LS19.37@{j}"
        require(get(k)["strength"]==("advised" if j==39 else "expected"),k)
        add(k,"热病面青脑痛" if j==39 else "热病",conditions,target,
            [("病程","所给","本次","热病"),*atoms],"所取" if j==39 else "预后")
    require(get("LS47.33@12")["strength"]=="necessary","赤色出两颧")
    add("LS47.33@12","$patient",["病小愈","赤色出两颧","大如拇指"],"必卒死",
        [("病程","所给","本次","病小愈"),("两颧","望","本次","赤"),("两颧","望","本次","大如拇指")],"预后")
    add("LS47.35@16","色",["黄","膏润"],"脓",[("面","望","本次",v) for v in ("黄","膏润")],"提示")
    for j,(method1,method2,label) in enumerate((("浮","沉","阴盛阳虚"),("沉","浮","阳盛阴虚")),1):
        add(f"NJ04.15@{j}","脉",[method1+"损小",method2+"实大"],label,
            [("同一脉位",method1+"取","本次","损小"),("同一脉位",method2+"取","本次","实大")],"名为")
    for j,qualities in enumerate(("浮涩短","大缓","浮大散","小滑"),8):
        k=f"NJ08.20@{j}"
        require(get(k)["mode"]=="设例",k)
        add(k,"色脉",["色青","脉"+qualities],"相胜" if j<=9 else "相生",
            [("面","望","本次","青"),*(("脉","未定","本次",q) for q in qualities)],"设例归属")
    for j,site,qualities,target in (
        (4,"脉口","滑小紧沉","益甚"),(5,"脉口","滑小紧沉","在中"),(6,"人迎","大紧浮","益甚"),
        (7,"人迎","大紧浮","在外"),(8,"脉口","浮滑","日进"),(9,"人迎","沉滑","日损"),
        (10,"脉口","滑沉","日进"),(11,"脉口","滑沉","在内"),(12,"人迎","滑盛浮","日进"),
        (13,"人迎","滑盛浮","在外"),(18,"人迎","盛坚","伤寒"),(19,"气口","盛坚","伤食"),
    ):
        k=f"LS47.31@{j}"
        f=get(k)
        a=f["args"]
        require(a["pulse_site"]==site and a["pulse_components"]==list(qualities) and a["same_observation"],k)
        first=site+("气" if j in (6,7) else "")+qualities[0]
        add(k,"病" if j<18 else site,[first,*qualities[1:]],target,
            [*((("病程","所给","本次","病"),) if j<18 else ()),*((site,"未定","本次",q) for q in qualities)],
            f["relation"])
    return rules


def classify(rules,observations,exam):
    facts={tuple(x) for x in observations.get(exam,())}
    return [r["id"] for r in rules if all(tuple(x) in facts for x in r["requires"])]


def _replay(rules):
    exam=("甲","同一病程",1)
    other=("甲","同一病程",2)
    by={r["id"]:{tuple(x) for x in r["requires"]} for r in rules}
    removed=0
    for k,atoms in by.items():
        require(k in classify(rules,{exam:atoms},exam),k)
        for q in atoms:
            for obs in ({exam:atoms-{q}},{exam:atoms-{q},other:{q}}):
                require(k not in classify(rules,obs,exam),(k,q))
            removed+=1
    outcomes=[]
    def run(facts,expected):
        hits=classify(rules,{exam:facts},exam)
        require(hits==expected,(facts,hits,expected))
        outcomes.append(dict(given=[list(q) for q in sorted(facts)],hits=hits))
    run({("面","望","本次","青")},[])
    run({("面","望","本次","黄")},[])
    run(by["LS47.33@12"],["LS47.33@12"])
    run({("面" if s=="两颧" else s,m,t,v) for s,m,t,v in by["LS47.33@12"]},[])
    run(by["LS47.35@16"],["LS47.35@16"])
    run(by["LS19.37@39"]|by["NJ08.20@8"],["LS19.37@39","NJ08.20@8"])
    run(by["LS47.31@8"]|by["LS47.31@9"],["LS47.31@8","LS47.31@9"])
    run(by["LS47.31@18"]|by["LS47.31@19"],["LS47.31@18","LS47.31@19"])
    run(by["LS47.31@4"],["LS47.31@4","LS47.31@5","LS47.31@10","LS47.31@11"])
    run({("病程","所给","本次","病"),("人迎","未定","本次","滑"),("脉口","未定","本次","浮")},[])
    for j in (1,2):
        k=f"NJ04.15@{j}"
        run(by[k],[k])
        run({(s,"浮取",t,v) for s,m,t,v in by[k]},[])
    run(by["LS19.37@77"]|{("脉","未定","汗前","静")},["LS19.37@77"])
    run(by["LS19.37@78"]|{("脉","未定","汗前","仍躁盛")},["LS19.37@78"])
    return dict(removed=removed,moved=removed,cases=outcomes)


def _trends(rules):
    # 目标的病、比较尺度和时段分开绑定。未要求对齐的维度可以同一也可以不同。
    exam=("甲","同一病程",1)
    by={r["id"]:r for r in rules}
    samples=[]
    for j in (8,10,12):
        k=f"LS47.31@{j}"
        other="LS47.31@9"
        given=by[k]["requires"]+[x for x in by[other]["requires"] if x not in by[k]["requires"]]
        hits=classify(rules,{exam:given},exam)
        require({k,other}<=set(hits) and {by[h]["result"] for h in (k,other)}=={"日进","日损"},k)
        # 人迎一处同时见浮与沉的可达性留待考证，另测明令同处浮沉互斥的附加条件。
        location={q[0] for q in given if q[3]=="浮"} & {q[0] for q in given if q[3]=="沉"}
        require(bool(location)==(j==12),k)
        samples.append(dict(up=k,down=other,inputs=given,hits=hits,single_site_float_sink=sorted(location)))
    trials=[]
    for a,b,c,d in product((False,True),repeat=4):
        # 固定日进的目标为 (0,0,0)，为日损寻可用的目标赋值。
        models=[list(t) for t in product((0,1),repeat=3)
                if all(not aligned or axis==0 for aligned,axis in zip((a,b,c),t)) and
                (not d or t!=(0,0,0))]
        require(bool(models)!=(a and b and c and d),"病势互斥条件")
        trials.append(dict(same_disease=a,same_scale=b,same_interval=c,exclude=d,
                           conflict=not models,witness=models[0] if models else None))
    return dict(samples=samples,trials=trials,
                limit="三例均检所给条件能否导出两种趋势，不断言同病实见。第三例另须同位同取法浮沉能否并见。")


def generate(research,read,overrides):
    get,sources=_source(research,read)
    classes=nj_classes.generate(research,read,overrides)["classes"]
    colors=_face(get,classes)
    contexts=_contexts(get)
    rules=_rules(get)
    # 分部输入已齐。是否比较病势，还取决于所指病、趋势含义、目标时段及额外互斥前提。
    return dict(colors=colors,contexts=contexts,rules=rules,sources=sources,replay=_replay(rules),
                fields=["部位","取法","时段","所给内容"],directions=_trends(rules),
                tests=["仅给面色","其余齐而缺面色","全具","缺面色而有同色唇","缺面色而有同色目","面色取自另诊"],
                proofs=["MedicalHarness.Global.Books.LS.Classes."+name for name in
                    ("face_cases","nonunique","two_readings","cheeks","paired_sites","one_site","trends")],
                witnesses=[dict(source=b,section=s,quote=q,url=f"https://jicheng.tw/tcm/book/{b}/index.html")
                           for b,s,q in _WITNESSES],
                scope="一次诊察内按部位和取法核对。同一面色可有多种提示，所应脉不当实见，不倒推唯一病名。")


def verify(research,read,overrides,data):
    require(data==generate(research,read,overrides),"分部与分类重放")
