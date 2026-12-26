"""同名主语的论域。分项号只回指原文，不成为参数。"""
from collections import Counter
from global_ledger import require

_SIX=("太阳","阳明","少阳","太阴","少阴","厥阴")
_TASTES=("酸","苦","甘","辛","咸")
BIND={}
_TERMS={}
_REASONS={}


def _put(block,parts,term,binding,reason):
    for n in parts:
        k=f"SW{block}@{n}"
        require(k not in BIND,k)
        BIND[k]=binding
        _TERMS[k]=term
        _REASONS[k]=reason


# 五味关系有生、伤、胜、入、走、先入之别。只同一味名，关系仍从原式取。
for n,taste,other in zip(range(5),_TASTES,("辛","咸","酸","苦","甘")):
    for block,injury in [(f"05.{12+n}",29 if n==0 else 23),(f"66.{52+3*n}",6 if n==0 else 7)]:
        origin=block if block.startswith("05") else f"66.{(49,53,56,59,62)[n]}"
        _put(origin,[4],taste,("taste",taste),"五方相生")
        _put(block,[injury],taste,("taste",taste),"五方所伤")
        _put(block,[injury+1],other,("taste",other),"五味相胜")
    _put("74D.25",[3+n],taste,("taste",taste),"五味先入")
for block,words,parts in [
    ("21.34","辛酸甘苦咸",range(26,31)),("21.37","酸辛苦咸甘",range(2,7)),
    ("21.42","辛咸苦甘酸",range(2,11,2)),("74D.6","咸咸",[5,6])]:
    for word,j in zip(words,parts):_put(block,[j],word,("taste",word),"五味本义")
_put("46.45",[7],"甘",("taste","甘"),"脾瘅食例")

# 泛称血气常数，另有指明手足的表里、根结及脉气所发各条。
for j,c in enumerate(("太阳","少阳","阳明","少阴","厥阴","太阴"),2):
    _put("21.51",[j],c,("channel",c),"血气常数")
for side,n,rows in [("足",9,[40,43,46]),("手",13,[50,53,52])]:
    for i,c in enumerate(("太阳","少阳","阳明")):
        _put("21.51",[n+i],side+c,("channel",side,c),"手足表里")
        _put(f"56.{rows[i]}",[1],side+c,("channel",side,c),"所发之穴")
_put("56.58",[6],"手少阴",("channel","手","少阴"),"所发之穴")
_put("29.11",range(1,6),"足太阴",("channel","足","太阴"),"经脉循行")
for b,ns,c in [
    ("05.41",[6,7,8],"太阳"),("05.42",[4,5],"阳明"),("05.43",[2,3],"少阳"),
    ("05.46",[1,2],"太阴"),("05.46",[4,5],"少阴"),("05.46",[7,8,9],"厥阴")]:
    _put(b,ns,c,("channel","足",c),"根结所指足经")
for row,channels,start in [("05.43",("太阳","阳明","少阳"),4),("05.47",("太阴","厥阴","少阴"),1)]:
    for j,c in enumerate(channels,start):
        _put(row,[j],c,("channel",c),"三经开阖枢")
for b,ns in [("29.11",[6,7,8]),("29.14",[1]),("29.16",[1]),("31.6",[5]),("31.18",[1]),
             ("31.66",[4]),("42.47",[1,2])]:
    _put(b,ns,"阳明",("channel","足","阳明"),"胃脉")
for b,n,c in [("29.16",2,"阳明"),("31.6",6,"阳明"),("31.6",13,"少阳"),("31.7",2,"太阴"),
              ("31.7",6,"少阴"),("31.7",11,"厥阴"),("39.9",10,"厥阴"),("46.12",1,"少阴")]:
    _put(b,[n],c+"脉",("channel","足",c),"经脉循行")
_put("31.6",[12],"少阳",("channel","足","少阳"),"胆脉")
_put("60.19",[4],"少阴",("channel","足","少阴"),"肾脉")
_put("31.4",[1,2,3],"巨阳",("channel","足","太阳"),"热论巨阳")
# 经终段接本段，不把终证的一项征候套给通常经脉。
_put("12.64",[6],"阳明",("scope","阳明终"),"承经终")
_put("12.65",[5],"厥阴",("scope","厥阴终"),"承经终")
for j,c in [(7,"太阳"),(8,"少阳"),(9,"少阳"),(10,"阳明")]:
    _put("17.52",[j],c+"脉至",("site","脉诊",c),"三阳脉至")
_put("46.20",[1],"阳明",("site","脉诊","阳明","常动处"),"阳厥诊候")
for b,c,num in [(24,"厥阴",4),(25,"少阴",6),(26,"太阴",6),(27,"阳明",6),(28,"太阳",6),(29,"少阳",7)]:
    _put(f"63.{b}",range(1,num+1),c,("site","经脉诊候",c),"六经盛衰滑涩")

# 受病与司天各有本句条件，不能由临床标签导入气化。
_put("25.93",[4,5],"中风",("class","SW","中风"),"通评虚实论中风")
_put("31.4",[4,5],"伤寒",("scope","伤于寒"),"伤于寒")
_put("31.6",[1,2,3,4,11,16],"伤寒",("class","SW","伤寒"),"热论伤寒病程")
_put("31.7",[1,5,10],"伤寒",("class","SW","伤寒"),"热论伤寒病程")
for c,a,b in [("太阳",15,16),("阳明",17,18),("少阳",19,20),("太阴",21,22),("少阴",23,25),("厥阴",26,30)]:
    _put("31.7",range(a,b+1),"巨阳" if c=="太阳" else c,("class","SW31",c),"热论病衰")
for c in _SIX:
    _put("68.5",[3+("少阳","阳明","太阳","厥阴","少阴","太阴").index(c),
                 14+2*("少阳","阳明","太阳","厥阴","少阴","太阴").index(c)],c,("movement",c),"六气标本")
    order=("厥阴","少阴","太阴","少阳","阳明","太阳").index(c)
    _put(f"74A.{16+order}",range(1,5),c,("movement",c),"六气分位")
    _put("72.14",[5+4*order],c,("movement",c),"岁气不退位")
    _put("74C.40",[1+("少阳","太阴","少阴","太阳","阳明","厥阴").index(c)],c,("movement",c),"从标本中气")
for b,j,c in [("66.21",13,"少阴"),("66.21",14,"厥阴"),("74C.24",1,"阳明"),("74C.26",1,"厥阴")]:
    _put(b,[j],c,("movement",c),"六气名义")
# 本段续问风厥，巨阳先受邪，少阴得热上从。不能只凭泛称少阴或某一岁气送入。
_put("31.38",[1,2],"巨阳",("scope","风厥巨阳"),"风厥表里")
_put("31.38",[3,4],"少阴",("scope","风厥少阴"),"风厥表里")

_WITNESSES=[
 ("類經","类经","阴阳离合论","太陰起於足大趾，故根於隱白。"),
 ("類經","类经","热论","巨陽，足太陽也，為三陽之表，而脈連風府，故凡病傷寒者多從太陽始。"),
 ("重廣補注黃帝內經素問","重广补注黄帝内经素问","痿论·王注","陽明，胃脈也，胃為水穀之海也。"),
 ("重廣補注黃帝內經素問","重广补注黄帝内经素问","水热穴论·王注","腎少陰脈從腎上貫肝鬲，入肺中，故云：「其本在腎，其末在肺也。」"),
 ("重廣補注黃帝內經素問","重广补注黄帝内经素问","病能论·王注","陽明常動者，動於結喉傍，是謂人迎、氣舍之分位也。"),
 ("類經","类经","病能论","陽明常動者，謂如下關、地倉、大迎、人迎、氣衝、衝陽之類，皆有脈常動者也。"),
 ("重廣補注黃帝內經素問","重广补注黄帝内经素问","四时刺逆从论·王注","有餘，謂厥陰氣盛滿，故陰發於外而為寒痹。"),
 ("類經","类经","诊要经终论","不知疼痛，謂之不仁，是肌肉之敗也。此皆陽明氣竭之候。"),
 ("類經","类经","奇病论","肥者，味厚助陽，故能生熱。甘者，性緩不散，故能留中。"),
]


def entries():
    for src,title,part,q in _WITNESSES:
        yield dict(scope="sw_senses",archive=src,title=title,section=part,quote=q,
                   url="https://jicheng.tw/tcm/book/"+src+"/index.html",evidence="注文")


def _comparison(read):
    # 固定各条例外、时点及其余所需条件都已分别核过，只比较主语能否相代。
    labels={k:BIND[k] for k in ("SW74A.18@1","SW21.51@7","SW05.46@1","SW63.26@1","SW31.7@21")}
    labels.update({"SH10.3@1":("class","SH","太阴"),"WB01A.10@1":("class","WB","太阴病")})
    rows=[]
    for k,label in labels.items():
        f=read(k)
        rows.append(dict(item=k,label=list(label),requires=f["when"],time=f["time"],
                         target=f["object"][1],by_subject=[n for n,v in labels.items() if v==label],
                         if_merged=list(labels)))
    return rows


def generate(research,read,overrides):
    loc={l["key"]:l for l in research["locations"]}
    def cite(k):
        block,j=k.split("@")
        l=loc[block]
        i=l["items"][int(j)-1]
        require(i["id"]==k and i["quote"]==l["text"][i["start"]:i["end"]],k)
        f=read(k)
        return dict(book=l["book"],chapter=l["chapter"],line=l["line"],clause=l["clause"],quote=i["quote"],
                    layer=i["layer"],speaker=i["speaker"],subject=f["subject"][1],relation=f["relation"],
                    target=f["object"][1],when=f["when"],unless=f["unless"],time=f["time"],
                    time_role=f["time_role"],mode=f["mode"],strength=f["strength"])
    items={}
    for k,label in BIND.items():
        item=cite(k)
        require(item["subject"]==_TERMS[k] and k not in overrides,k)
        items[k]=dict(**item,basis=_REASONS[k])
    compare=_comparison(read)
    also=["SW46.45@2","SW46.45@5","SW46.45@6","SW31.6@7","SW31.7@3","SW31.7@7","SW31.7@12",
          "SW12.64@1","SW12.65@1","SW74A.17@3","SW74A.17@4","SH10.3@1","WB01A.10@1",
          "LS60.18@5","LS78.7@44","LS64.23@10","LS78.8@7","LS78.8@8"]
    sweet=read("SW46.45@7")
    diet=[]
    for case,history in ((False,False),(False,True),(True,False),(True,True)):
        given=(["脾瘅"] if case else [])+(["数食甘美多肥"] if history else [])
        diet.append(dict(given=given,local=set(sweet["when"][1:])<=set(given),if_unrestricted=True))
    return dict(bindings={k:list(v) for k,v in BIND.items()},items=items,
                evidence={k:cite(k) for k in also},sources=list(entries()),comparison=compare,diet=diet,
                counts=dict(Counter(x[0] for x in BIND.values())),
                scope=["只换明列位置的主语。原有时间、条件、例外、语气和引述身份不变。对照表中的误合只试主语，不表示其余条件已出现。",
                       "阴阳离合论根结依本段足端所举，开阖枢则就三经离合泛称。阳明常动王注限人迎、气舍，类经另举数处，未推所有阳明处必动。",
                       "热论巨阳依本段义归足太阳，七日巨阳病衰按太阳受病后的病程读，不把太阳字样一概逆换巨阳。"
                       "病衰仍需不两感与本日次。另列的阳明受病等急起表现未明持续到衰退日，不从病衰日的同经名自动补齐。",
                       "终候承同一经终段，保留不仁或甚。风厥承同一问。热论伤于寒的致病语境与分经伤寒病程分读，不能用季节伤寒或中风字样给齐异书病类。",
                       "五味的相生、所入、所走、宜食和药物之味有别。脾瘅一例兼有数食甘美而多肥，甘味单项不推出中满。"
                       "血气形志常数仍保留篇别，五走同味单值及跨篇血气同值仍另试。"])


def verify(research,read,overrides,data):
    require(data==generate(research,read,overrides),"素问主语读回")
    require(len(BIND)==len(_TERMS)==247 and len(set(BIND.values()))==50,"主语范围")
    for row in data["comparison"]:
        require(row["by_subject"]==[row["item"]] and len(row["if_merged"])==7,row["item"])
    require([x["local"] for x in data["diet"]]==[False,False,False,True] and
            read("SW46.45@6")["when"]==read("SW46.45@7")["when"]==["and","脾瘅","数食甘美多肥"],"食甘肥")
    for c in _SIX:
        k,=[k for k,v in BIND.items() if v==("channel",c) and k.startswith("SW21.51@")]
        require(read(k)["args"]["channel"]==c and read(k)["args"]["context"]=="血气形志",k)
        for k,v in BIND.items():
            if v==("class","SW31",c):
                require(read(k)["when"]==["and","不两感"] and
                        read(k)["time"]==dict(op="course_day",day=7+_SIX.index(c)),k)
            if v==("site","经脉诊候",c):
                require(read(k)["when"][1:] in (["有余"],["不足"],["滑"],["涩"]),k)
    for a,b in (("SW29.14@1","SW31.66@4"),("SW21.51@9","SW56.40@1"),
                ("SW21.51@13","SW56.50@1"),("SW21.37@5","SW21.42@4")):
        require(BIND[a]==BIND[b],(a,b))
    require(BIND["SW21.51@9"]!=BIND["SW21.51@13"] and
            read("SW74A.17@3")["mode"]=="否定" and read("SW74A.17@4")["relation"]=="居气","手足、居气")
    require(read("SW12.64@6")["when"]==["and","不仁"] and read("SW12.65@5")["when"]==["and","甚"],"终候")
    require([read(k)["object"][1] for k in ("SW21.42@4","LS60.18@5","LS78.7@44")]==["血","血","骨"]
            and read("SW21.51@7")["args"]["blood_high"] is False and
            read("LS64.23@10")["args"]["blood_high"] is read("LS78.8@7")["args"]["blood_high"] is True,
            "保留五走与血气异说")
