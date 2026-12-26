"""《伤寒论》阳明篇第208条“其熱不潮”的否定范围。"""
from global_ledger import require

BASIS={
    ("热不潮","潮热"):"第208条先列有潮热，后以微发热恶寒与其热不潮相承。否定的是同一热候呈潮，未否定有热。第201条发作有时可释潮热，第209条潮热是肯定所见。成注1129、金鉴916分表未解与里未实，未另立诊次。"
}
_KEYS=tuple(f"SH08C.1@{n}" for n in range(10,14))
BIND={(k,"热不潮"):("潮热",False) for k in _KEYS}
NOTES={
    (k,"热不潮"):(
        "其热回指前句微发热，保留微热及汗多、恶寒，另须明言不潮。底本未明写大小，采用读据成注取大承气，否定范围不随方名改变。"
        if k==_KEYS[0] else
        "沿第208条承前读，既有发热又有明确不潮，腹大满不通另举小承气微和。后句未明重述热度，未把微热、汗多、恶寒都移入此支。")
    for k in _KEYS
}

# 段号依项目存档。第209条后段仅说其后发热，未据邻句补为潮热。
EVIDENCE={
    "註解傷寒論":{
        1114:"陽明病，脈浮而緊者，必潮熱，發作有時。",
        1129:"其熱不潮，是熱未成實，故不可便與大承氣湯，雖有腹大滿不通之急，亦不可與大承氣湯。與小承氣湯微和胃氣。",
        1138:"陽明病，潮熱，大便微硬者，可與大承氣湯"},
    "醫宗金鑑·訂正仲景全書傷寒論註":{
        916:"微發熱惡寒者，則外猶未解也，其熱不潮者，裏猶未實也，不可與承氣湯。",
        918:"若汗出雖多，猶見發熱惡寒，則表尚在也，其熱不潮，汗亦非手足濈然之汗，安可與承氣以攻之乎！"},
    "金匱玉函經":{342:"其熱不潮，未可與承氣湯。若腹大滿不通者，可與小承氣湯，微和其胃氣"}
}


def citations():
    from outline import FORMAL
    rows=[]
    for book,passages in EVIDENCE.items():
        lines=(FORMAL/".lake"/"tmp"/"library"/(book+".txt")).read_text(encoding="utf-8").splitlines()
        for line,quote in passages.items():
            text=lines[line-1]
            require(quote in text,("第208条对文",book,line))
            rows.append(dict(archive=book,line=line,start=text.index(quote),quote=quote))
    return rows


def bind(loc,it,out):
    k=it["id"]
    if k not in _KEYS:return out
    require("若汗多，微發熱惡寒者，外未解也，其熱不潮，未可與承氣湯" in loc["text"],k)
    terms=list(out.get("conditions",it["conditions"]))
    require(terms[-1]=="热不潮" and out.get("guard",["and",*terms])==["and",*terms],k)
    if k==_KEYS[0]:
        require("微热" in terms,k)
    else:
        # 原词位保留给有号转换。热的观察另取既有发热，不把没有热度记录当作微热。
        terms.insert(-1,"发热")
        out.update(conditions=terms,guard=["and",*terms])
    return out


def verify(g,research):
    """查回两读的实际规则，分别撤去热度、有热及不潮，核同次正反与换人换诊。"""
    from global_math import freeze
    from global_program import sign
    from global_instantiation import signature,specialize
    from global_closure import consequences
    from global_conflicts import legal
    p=g["program"];laws=p["laws"];c=g["citations"]
    codes={freeze(a):i for i,a in enumerate(p["atoms"]) if i}
    def read(k):return g["formulae"][c[k]["formula"]]
    def observed(word):
        a,val=sign(word)
        require(val and a in codes,word)
        return codes[a]
    def direct(k,mask):
        rows=[j for j in c[k]["laws"] if laws[j][2]=="direct" and laws[j][3][k]&mask]
        require(len(rows)==1,(k,mask))
        return rows[0]
    def terms(k):return set(laws[direct(k,4)][0])
    def evidence(k):return g["parameters"].get(k,{}).get("original",read(k))
    locs={l["key"]:l for l in research["locations"] if l["key"] in ("SH08C.1","SH08C.8")}
    for l in locs.values():
        for it in l["items"]:
            require(it["quote"]==l["text"][it["start"]:it["end"]],it["id"])
    require({i["id"] for i in locs["SH08C.1"]["items"] if "热不潮" in i["conditions"]}==set(_KEYS)
            and "陽明病，潮熱，大便微鞕者" in locs["SH08C.8"]["text"],"第208、209条词位")
    k=_KEYS[0]
    require(evidence(k)["object"][1]=="承气汤" and read(k)["object"][1]=="大承气汤" and
            read(k)["strength"]==evidence(k)["strength"]=="forbidden","保留第208条两读")
    tide,fever,mild=map(observed,("潮热","发热","微热"))
    require(len({tide,fever,mild})==3,"热型和热度不互代")
    no_tide=-tide
    prior=terms("SH08C.1@9")
    require(mild in prior and not prior&{tide,no_tide} and laws[direct("SH08C.1@9",4)][1]<0,
            "微热、恶寒的外未解支没有另加不潮")
    for key in ("SH08C.1@5","SH08C.1@6","SH08C.1@7","SH08C.1@8","SH08C.8@1","SH08C.8@2"):
        require(tide in terms(key) and no_tide not in terms(key),key)
    for key in ("SH08C.8@13","SH08C.8@14"):
        require(fever in terms(key) and not terms(key)&{tide,no_tide},key)
    tests=[];moves=0
    for key in _KEYS:
        for mask in (1,2,4,8):
            f=evidence(key) if mask==1 else read(key)
            j=direct(key,mask)
            body=set(laws[j][0])
            heat=mild if key==k else fever
            require(heat in body and no_tide in body and not body&{tide,-fever} and
                    f["args"]["signed_terms"]["热不潮"]==["潮热",False] and f["time"] is None,(key,mask))
            if key==k:require(body==prior|{no_tide},key)
            else:
                require({observed("腹大满"),observed("不通"),observed("脉迟")}<=body and mild not in body,key)
            if mask not in (1,4):continue
            tests.append((j,body,True))
            tests.extend((j,body-{x},False) for x in body)
            tests.append((j,body-{no_tide}|{tide},False))
            tests.append((j,body-{heat}|{-fever},False))
            if key==k:tests.append((j,body-{mild}|{fever},False))
            point=dict.fromkeys(signature(f)["slots"],0)
            required,_=specialize(f,laws[j],point,chosen=point)
            for axis in ("person","course","episode"):
                require(axis in point,key)
                alt=dict(point,**{axis:1})
                other,_=specialize(f,laws[j],alt,chosen=alt)
                mixed={t for t in required if t[1]!=no_tide}|{t for t in other if t[1]==no_tide}
                require(len(mixed)==len(required) and not set(required)<=mixed,(key,axis))
                moves+=1
    require(not legal(p["atoms"],terms(k)|terms("SH08C.8@1")) and
            legal(p["atoms"],{mild,tide}) and legal(p["atoms"],{mild,no_tide}),
            "同次潮热与不潮不可共给。微热本身不判潮否")
    selected=sorted({j for j,_,_ in tests})
    _,hit,bad=consequences(laws,selected,[list(x) for _,x,_ in tests])
    require(not bad and all((i in hit[j])==expect for i,(j,_,expect) in enumerate(tests)),
            "第208条给齐、撤项、换热候")
    return dict(inputs=len(tests),moves=moves)

