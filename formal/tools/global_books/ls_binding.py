"""《贼风》的近因、《玉版》与七十六难的营卫、百病始生的同程留着。"""
from itertools import product
from global_ledger import require


WIND="LS56.14@7"
JADE="LS60.3@1"
NEEDLES=tuple(f"NJ75.6@{n}" for n in range(3,7))
AXIS=("axis","营卫")
_EVENTS=("卒然喜怒不节","饮食不适","寒温失时")
_MA=("有故邪","卒然","喜怒不节","饮食不适","寒温失时")


def evidence():
    """按项目存档的一起算行号核对原句。章义说明另列，行号不作原书条号。"""
    from outline import FORMAL
    base=FORMAL/".lake"/"tmp"/"library"
    urls=dict(s.split("\t") for s in (base/"sources.tsv").read_text(encoding="utf-8").splitlines() if s)
    pages={}
    result={}
    def cite(keys,book,section,line,quote,basis):
        if book not in pages:
            pages[book]=(base/(book+".txt")).read_text(encoding="utf-8").splitlines()
        require(line>0 and quote in pages[book][line-1],("灵枢难经书证",book,line,quote))
        for k in keys:
            result.setdefault(k,[]).append(dict(book=book,section=section,line=line,quote=quote,
                                               url=urls[book],basis=basis))
    cite(("SW05.10@21",),"黃帝內經素問集註","阴阳应象大论篇第五",29,
         "若喜怒不恆。寒暑過度。則表裡陰陽俱損。生何可以固久乎。",
         "本段论生不固。未明说寒温不时，也不能据此补出卒然。")
    cite((WIND,),"類經","三十三、贼风鬼神",887,
         "或卒然喜怒不節，則氣有所逆；或飲食不適其宜，則內有所傷；或寒溫不時，致腠理閉而衛氣不通。",
         "三事分述，卒然紧承喜怒，第三事才直接接腠理闭。")
    cite((WIND,),"黃帝內經靈樞集註","贼风第五十八",1237,
         "寒溫不時。則傷在外之形氣。形氣傷則腠理閉而不通。",
         "本注经外在形气受伤解释腠理闭，未说单凭喜怒或饮食之一便足。")
    cite((WIND,),"黃帝內經靈樞註證發微","贼风第五十八",1484,
         "又猝然有喜怒、飲食、寒溫各失其常，所以腠理閉而不通也。",
         "马莳承上文故邪。另试三者合具，不据各字断定每项都可单独推出。")
    cite((WIND,),"黃帝內經太素","诸风杂论",509,
         "又因喜怒飲食寒溫失理，遂令腠理閉塞，壅而不通。",
         "杨注合举三事，未分别给出各自是否充分。")
    cite((JADE,),"黃帝內經靈樞註證發微","玉版第六十",1517,
         "陰氣者，營氣也。陽氣者，衛氣也。惟營氣不足，衛氣有餘，",
         "本项据此以营卫解释阴阳。病初机理不能直接充作后来诊察所见。")
    cite((JADE,),"類經","八十九、痈疽五逆",1180,
         "陰氣不足，故營有不行；陽氣有餘，故熱從而聚，皆足以致癰疽也。",
         "另有分述病因的读法，未断定五项缺一即不能成病。")
    cite(NEEDLES,"難經經釋","七十六难",238,
         "衛為陽，營為陰，衛虛而營實，則補陽瀉陰；營虛而衛實，則補陰瀉陽，",
         "与玉版马注同取营卫。须同人同次且虚实两项齐备。")
    cite(NEEDLES[:2],"難經集註","七十六难虞氏",1048,
         "虞曰。假令膽不足。肝有餘。先補足少陽。而後瀉足厥陰也。",
         "虞氏另以胆肝为例，不自动接营卫，也不外推到所有脏腑。")
    cite(NEEDLES[2:],"難經集註","七十六难虞氏",1050,
         "虞曰。反於上法。","上法回指同注前举胆肝一例。")
    cite(("LS66.3@1",),"類經","二、百病始生邪分三部",721,
         "邪之中人，必由表入里，始於皮膚，","论已经中人之邪的传舍起点。")
    cite(("LS66.3@28",),"黃帝內經靈樞註證發微","百病始生第六十六",1642,
         "時則留著於脈，若稽留而不去，則息而成積矣，其在於腸胃之外者又如此。",
         "留着、稽留同承本次传舍，不能只凭到达前站便断定成积。")
    cite(("LS66.3@28",),"黃帝內經太素","邪传",498,
         "謂邪著於經絡之脈，傳入腸胃之間，長息成於積病，此句是總也。",
         "杨注另作总句，不把此前每一处传舍强作所有成积的必经处。")
    cite(("LS66.3@28",),"靈樞識","百病始生第六十六引楼氏",2092,
         "以上數端。皆邪氣襲虛。留而不解去。以次相傳。未曾留著。無有定所。",
         "逐次相传与留着有定处分开。")
    return result


def bind(loc,it,out):
    k=it["id"]
    if k==WIND:
        require("卒然喜怒不節，飲食不適，寒溫不時，腠理閉而不通" in it["quote"],k)
        out.update(guard=["and","寒温失时"],
            basis="据《类经·贼风鬼神》与《灵枢集注》，卒然承喜怒，三事各有所伤，腠理闭近承寒温不时。")
        out["bind"].update(antecedent="寒温失时",parallel_events=list(_EVENTS),
            alternative_joint=list(_MA),alternative_basis="马莳《灵枢注证发微》以故邪在前、又猝然三者各失其常合读。")
    elif k==JADE or k in NEEDLES:
        pair=("阴不足","阳有余") if k==JADE or k in NEEDLES[2:] else ("阳不足","阴有余")
        require(set(pair)<=set(out.get("conditions",it["conditions"])),k)
        out["bind"].update(observation_bearers={x:list(AXIS) for x in pair},
                           same_course=True,same_episode=True,axis_terms={"阴":"营","阳":"卫"})
        out["basis"]=("《灵枢注证发微·玉版》以阴气为营、阳气为卫，保留病初所列条件。" if k==JADE else
            "依《难经经释》取营卫虚实，须同次两项齐备，先补不足而后泻有余。虞氏所举胆肝另作脏腑经读。")
    elif k=="LS66.3@1":
        require("虛邪之中人也，始於皮膚" in it["quote"],k)
        out.update(conditions=["虚邪中人"],basis="始于皮肤承虚邪已中人，未中者不由此条推得。")
    elif k=="LS66.3@28":
        require("留著於脈，稽留而不去，息而成積" in it["quote"],k)
        out["bind"].update(same_course=True,observation_bearers={"稽留不去":["process","虚邪留着于脉"]})
        out.update(basis="据《灵枢注证发微·百病始生》，本次虚邪留着于脉又稽留不去方论成积。"
                         "《太素·邪传》以此为总句，前述传舍处不作所有积的必经处。")
    return out


def alternate(loc,it):
    if it["id"]!=WIND:return None
    # 原表已释为“或”，原句没有或字。仍须把卒然保留在第一项。
    return dict(guard=["or",*_EVENTS],basis="版本3的或读作解释对照，卒然限喜怒，不是异本文字。",
                bind=dict(antecedent=["or",*_EVENTS],consequent="腠理闭",scope="same_episode",direction="forward"))


def verify(g):
    from global_math import freeze
    from global_instantiation import signature,environment
    p=g["program"]
    def read(k):return g["formulae"][g["citations"][k]["formula"]]
    def rows(k):
        for j in g["citations"][k]["laws"]:
            b,z,role,src=p["laws"][j]
            if role=="direct":
                require(z>0 and all(i!=0 for i in b),k)
                terms={freeze(p["atoms"][i]) if i>0 else ("not",freeze(p["atoms"][-i])) for i in b}
                yield terms,freeze(p["atoms"][z]),src[k]
    def one(k):
        (body,y,mask),=rows(k)
        require(mask==15,k)
        return body,y
    patient=("scope","patient")
    def obs(w):return ("observed",w)
    def on(w):return ("observed_on",AXIS,w)

    f=read(WIND)
    other=g["parameters"][WIND]["original"]
    require(f["when"]==["and","寒温失时"] and other["when"]==["or",*_EVENTS] and
            f["args"]["parallel_events"]==list(_EVENTS) and f["args"]["alternative_joint"]==list(_MA),WIND)
    paths=list(rows(WIND))
    head=("actual","结果","$patient","腠理闭",None)
    require(len(paths)==3 and all(({patient,obs(w)},head,15 if w=="寒温失时" else 1) in paths
                                  for w in _EVENTS),WIND)
    # 五项均是输入证据。马注仅在此处比较，不与当前主读合并。
    for bits in product((False,True),repeat=5):
        old,sudden,anger,diet,season=bits
        given={patient}|{obs(w) for w,b in zip(_MA,bits) if b}
        if sudden and anger:given.add(obs(_EVENTS[0]))
        for mask,want in ((1,(sudden and anger) or diet or season),(14,season)):
            require(any(m&mask and b<=given for b,_,m in paths)==want,WIND)
        require(all(obs(w) in given for w in f["args"]["alternative_joint"])==
                (old and sudden and anger and diet and season),"马莳合读")
    sw,_=one("SW05.10@21")
    require(not any(b<=sw|{patient} for b,_,_ in paths),"喜怒不节不能独证腠理闭")

    jade,_=one(JADE)
    pair={on("阴不足"),on("阳有余")}
    require(jade==pair|{("scope","病之初生"),obs("喜怒不测"),("not",obs("饮食有节")),obs("营气不行")},JADE)
    def context(k,**change):
        values=dict(person=0,course=0,episode=0,observation=0,first=1,second=2)
        values.update(change)
        key=dict(environment(read(k),values)[0])
        return tuple(key[t] for t in ("person","course","episode"))
    for k in NEEDLES:
        need,y=one(k)
        f=read(k)
        terms=f["when"][1:]
        require(need=={patient,*map(on,terms)} and len(need)==3 and f["time_role"]=="result"
                and y[0]=="advised" and y[-1]==freeze(f["time"]),k)
        require((need<=jade|{patient})==(k in NEEDLES[2:]),k)
        require(not need<={patient,*map(obs,terms)} and not need<=jade,k)
        if k in NEEDLES[2:]:
            evidence={(context(JADE),v) for v in jade}
            for change in ({},{"person":1},{"course":1},{"episode":1}):
                shared={v for frame,v in evidence if frame==context(k,**change)}
                require((need<=shared|{patient})==(not change),k)
    for step,n in enumerate((1,8,11,14,17,20,27,28)):
        k=f"LS66.3@{n}"
        require(signature(read(k))["slots"]==["person","course","time"] and
                read(k)["args"]["scope"]=="course" and read(k)["args"]["transition"]==step,k)
    require(one("LS66.3@1")[0]=={("scope","虚邪"),obs("虚邪中人")},"虚邪未中人")
    require(one("LS66.3@28")[0]=={("scope","虚邪留着于脉"),
            ("observed_on",("process","虚邪留着于脉"),"稽留不去")},"稽留须承同程虚邪")
    f=read("LS66.3@28")
    origin=dict(person=0,course=0,time=0)
    point=environment(f,origin)[0]
    require(f["args"]["retention_required"] and f["args"]["attachment"]=="脉" and
            all(environment(f,dict(origin,**{k:1}))[0]!=point for k in origin),"留着与稽留不可拼诊")
