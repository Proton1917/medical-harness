"""同一次观察的汗、热与病解。药后反应另系本方，不把病史抹成当前症状。"""
from global_ledger import require

BIND={}
SUBJECTS={}
NOTES={}
BASIS={}


def _pairs(left,rights,reason):
    for right in rights.split():
        require((left,right) not in BASIS,(left,right))
        BASIS[left,right]=reason


_pairs("不汗","有汗","《伤寒论》38条“不汗出而煩躁”与“汗出惡風”就当次汗出相反。《温病条辨》上焦四十条“有汗”为肯定项。方后不汗须看本方本次反应。")
_pairs("不汗","已汗 可汗","《温病条辨》下焦五条“已汗而不得汗”可同时有施法史与未得汗。中焦痢门“可汗則汗”另为指征。二者都不足以证明本次已有汗出。")
_pairs("不汗","得汗","《温病条辨》新加香薷饮方后“得汗止後服；不汗再服”同一次服药后的结果相反。椒桂汤先不汗、再服后得汗可先后并见。")
_pairs("无寒","寒 有寒 得寒","《素问·长刺节论》癫病无寒与《温病条辨》下焦四十一条无寒但潮热各限本证。《灵枢》孙络之积有寒、沫得寒则聚及《伤寒论》89条胃中冷均不能仅靠寒字替换。")
_pairs("不得汗","得汗","《灵枢·热病》“不得汗出”是所见。《素问·热论》得汗、《温病条辨》方后得汗另有病程或药次，火熏、施汗之后不得汗限对应反应。")
_pairs("不得汗","已得汗","《灵枢·热病》“已得汗而脈尚躁盛”与“脈尚盛躁而不得汗”就同次所辨得汗与否取正反。已得汗不等于仍在汗出。")
_pairs("未曾汗","有汗 已汗 可汗 得汗","《灵枢·热病》“未曾汗者”限所论病程至此未曾出汗。当前有汗、曾行汗法、可汗、服后得汗的窗口或动作不同。未给病程对齐不将未曾改作本时的否定。")
_pairs("头无汗","头汗 头有汗","《伤寒论·平脉法》“頭無汗者可治，有汗者死”后句承头字。148条“頭汗出”同取头部汗，不能以身汗替代，亦不补其余处无汗。")
_pairs("未发热","发热 已发热","《伤寒论》3条“或已發熱，或未發熱”按截至诊时是否已发热对读。曾发热而今已退仍可能，不能把发热史改为此刻发热。")
_pairs("无热","热 有热 得热","《伤寒论》7条“發熱惡寒”对“無熱惡寒”，无热仅在该支否定发热。《金匮要略》3.13脉数无热与16.6脉数有热按同诊有无热象对读。得热与治热、肠中热等不共此义。")
_pairs("表不解","表解","《伤寒论》40、170条表不解与152条表解，同一表证本时明否相对。未给表解不能当作未解。")
_pairs("太阳证不罢","太阳证罢","《伤寒论》48、220条同为二阳并病，太阳证不罢与已罢须限同次。不能由有阳明证反推太阳证已罢。")
_pairs("不发汗","发汗 已发汗","《伤寒论》55条不发汗因致衄，承此前未行汗法，非全程禁汗。百合病发汗后及267条已行诸治均须另定处置与时段，不能据现拟发汗反推既往。")
_pairs("身无大热","身大热","《伤寒论》61条身无大热仅否定11条所说身大热，未排除微热。")
_pairs("无大热","大热","《素问·通评虚实论》“掖癰大熱”未定局部或全身。《伤寒论》63、162、169条无大热与《温病条辨》中焦十条大热大渴不据大字强定同一观察部位。")
_pairs("外不解","外已解","《伤寒论》106条“其外不解者，尚未可攻”与“外解已，但少腹急結者，乃可攻之”同次同一外证不能兼给，先后可以。231条外不解在刺后小差之时。未把外证和所有表证合并。")
_pairs("反不恶寒","反恶寒","《伤寒论》121条今反不恶寒、317条身反不恶寒与68条反恶寒，反字保留其反常语气，现见恶寒的极性相反。134条医反下之前的观察不移到其后。")
_pairs("表未解","表解","《伤寒论》134条“表未解也，醫反下之”取误下前状态，与164条后来表解可分时成立，不回填为误下后仍未解。")
_pairs("反无汗","反汗","《伤寒论》196条法多汗而反无汗，与下后利不休条“極寒，反汗出”实际汗况相反。反汗出不同于先下反汗之处置。")
_pairs("无余证","有余证","《伤寒论》232条除脉但浮以外无余证；《温病条辨》上焦二十五条服香薷饮微汗后仍有余证。所扣除的已知条件与时点不同。")
_pairs("发汗不解","发汗已解","《伤寒论》57条发汗已解后半日许复烦，与248、254条发汗不解的比较须先认同一次汗法及其初次转归。复烦不抹去已解。")
_pairs("无表里证","表里证","《伤寒论》74条有表里证对举252、257条无表里证。表里两证俱有、只有其一、两者皆无须分开。仅否定两者俱有不足以证明两者皆无。吴氏中焦燥证另存。")
_pairs("热少","热","《伤寒论》339条热少微厥仍可有热；不能把热少变成无热，也不把寒热程度移给药性。")
_pairs("无寒热","寒热","《金匮要略》6.5、9.2、16.10、20.1等均明说无寒热。只否定本诊寒热合候，不分别推出不恶寒和不发热。")
_pairs("不恶风","恶风","《金匮要略》14.1 风水恶风与皮水不恶风，同次对恶风取明否。不能由不恶风反推皮水。")
_pairs("身无热","身热","《金匮要略》18.3“身無熱”限此时身热一项，脉数可并见。不能推出病机无热。")
_pairs("不恶风寒","恶风寒","《温病条辨》上焦四条注“不惡風寒，則不兼寒風可知”对该条初起恶风寒，只取这一合候的反面。")
_pairs("汗不止","汗止","《温病条辨》上焦二十六条当下汗不止不限此前已否发汗；《伤寒论》甘草附子汤方后汗止复烦是服后转归。未对齐该服次不互斥。")
_pairs("热不退","热退","《温病条辨》中焦十五条“熱不退，或退不盡”保留两支。下焦五条热不退承已下，原病篇舌本烂热退另有限定，不以部分退作同一时段全退。")
_pairs("身不热","身热","《温病条辨》中焦三十三条下后身不热，下焦四条服二三帖后及桃花粥方后身不热，均只明否各时段的身热。")
_pairs("不寒热","寒热","《温病条辨》中焦五十一条“寒熱身痛，或不寒熱，但腹中痛”两支共承既吐且利。仅对当时寒热一项取反。")
_pairs("汗不自出","汗自出","《温病条辨》卷四汗论分别说“不能自出者”和“止其自出之汗”，自出之一项同诊取反。不自出仍可施法后得汗。")


def _keys(spec):
    for entry in spec.split():
        row,items=entry.split("@")
        for i in items.split(","):
            yield row+"@"+i


def _mark(spec,term,feature,positive,why,bearer=None):
    for k in _keys(spec):
        require((k,term) not in BIND,(k,term))
        BIND[k,term]=(feature,positive) if bearer is None else (feature,positive,bearer)
        NOTES[k,term]=why


# 有汗七处沿用有汗至汗出的既有单向投射，不能由汗出倒推更具体的字面前件。
_mark("SH06A.22@1","不汗","汗出",False,"《伤寒论》38条“不汗出而煩躁”明确否定同诊汗出。与后一支汗出恶风相反。")
_mark("JG18.12@3","不汗","汗出",False,"《金匮要略》18.5“若汗出，設不汗者云何”所问是该诊次汗出与否。")
_mark("SW35.45@17","不汗","汗出",False,"《素问》温疟条明言“溫瘧汗不出”，非尚未施用汗法。")
_mark("LS19.27@6","不得汗","汗出",False,"《灵枢·热病》“振寒洒洒鼓頷，不得汗出”按当时未出汗取。")
_mark("LS19.37@79,80","不得汗","已得汗",False,"《灵枢·热病》以脉尚盛躁时是否得汗分阴阳脉之极。不能移至先前的另一次得汗。")
_mark("SH02.18@13","头无汗","头汗",False,"《伤寒论·平脉法》头无汗者可治，否定部位限头。")
_mark("SH02.18@14","头有汗","头汗",True,"《伤寒论·平脉法》有汗者死承上句头字。若读为泛指有汗，不能由头无汗排除身汗。")
_mark("SH05A.4@1","未发热","已发热",False,"《伤寒论》3条二分截至本诊的发热史，未记不满足任何一支。")
_mark("SH05A.8@2","无热","发热",False,"《伤寒论》7条发热恶寒与无热恶寒对举，恶寒仍为两支共同所见。")
_mark("JG03.45@1,2,3,4,5,6,7,9,10","无热","有热",False,"《金匮要略》3.13脉数无热，取该病例观察的热象。与16.6脉数而有热对读，不排除其后另见热。")
_mark("SH06A.27@1,2,3,4,5,6,7,8,9 SH07C.2@1","表不解","表解",False,"《伤寒论》40、170条表仍未解，取诊断当时，与获得解表处置分开。")
_mark("SH06A.42@4,5,6","太阳证不罢","太阳证罢",False,"《伤寒论》48条与220条同为二阳并病，是否尚有太阳证按此次定。")
_mark("SH06B.7@1","身无大热","身大热",False,"《伤寒论》61条与11条按同一人的身大热与否，未否定所有热象。")
_mark("SH06D.10@4,5","外不解","外已解",False,"《伤寒论》106条热结膀胱下两支分外未解与已解，不由病名推断任一支。")
_mark("SH08D.14@14","外不解","外已解",False,"《伤寒论》231条刺后小差而外不解，前后诊次不可互填。")
_mark("SH06D.40@2 SH11B.56@6,7,8,9,10,11","反不恶寒","恶寒",False,"《伤寒论》121条今反不恶寒、317条身反不恶寒，保留与原先所期相反的说明。")
_mark("SH04.3@1 JG02A.2@1 JG15.20@1 SH06B.35@1,2 SH07A.12@5","反恶寒","恶寒",True,
      "《伤寒论》刚痓、68及134条与《金匮要略》2.1、15.14均指本阶段明见恶寒。反字指异于所期。")
_mark("SH07A.12@16","反恶寒","恶寒",True,"第134条先反恶寒，误下后但头汗出另论。",("history","误下前"))
_mark("SH07A.12@6,7,8,9,10,11,12,13,16","表未解","表解",False,
      "《伤寒论》134条误下时表尚未解，只取误下前的表证状态。",("history","误下前"))
_mark("SH08B.11@2","反无汗","汗出",False,"《伤寒论》196条法多汗为预期，反无汗为此次所见。")
_mark("SH20.12@11","反汗","汗出",True,"《伤寒论·辨不可下病脉证并治》极寒而反汗出。这里不是误施汗法。")
_mark("JG05.12@2 JG06.9@1 JG09.3@1 JG16.11@1,2,3,4,5,6,7,8,9,10,11 JG20.2@6,7","无寒热","寒热",False,
      "《金匮要略》防己地黄汤、虚劳、胸痹、瘀血及妊娠诸条，无寒热明否本次寒热合候，不拆成无寒和无热。")
_mark("JG14A.2@15","不恶风","恶风",False,"《金匮要略》14.1 皮水不恶风，风水恶风，一项肯否不等于整组辨证。")
_mark("JG18.4@8,9","身无热","身热",False,"《金匮要略》18.3“身無熱，脈數”保留身部限定。")
_mark("WB01A.13@26,27","不恶风寒","恶风寒",False,"《温病条辨》上焦第四条注就恶风寒合候明否。")
_mark("WB02D.12@1,2 WB03A.10@5 WB03C.25@9","身不热","身热",False,
      "《温病条辨》中焦三十三条、下焦四与二十三条只对各次所见否定身热。")
_mark("WB02G.1@2","不寒热","寒热",False,"《温病条辨》中焦五十一条同一吐利发作中，寒热身痛与不寒热但腹中痛两支相对。")
_mark("WB04A.3@12","汗不自出","汗自出",False,"《温病条辨·汗论》仅否定自出，不用此式否定一切汗出。")

# 同一方后反应核对方名、药次。无从确定具体次数则只绑定本次服药，不擅填第几服。
_RX={}
def _response(name,negative,positive="",first=False):
    for spec,word,yes in ((negative,"不汗",False),(positive,"得汗",True)):
        if not spec:continue
        reason=name+"方后"+word+"限本方此次服后的反应。不同服次、不同制本和本次一般汗况均不可借用。"
        _mark(spec,word,"汗出",yes,reason,("prescription",name))
        for k in _keys(spec):_RX[k]=(name,word,first)


_response("续命汤","JG05.37@10")
_response("甘草麻黄汤","JG14B.19@12")
_response("桂枝加黄耆汤","JG14B.34@11")
_response("桂枝汤","SH05B.4@16",first=True)
_response("新加香薷饮","WB01D.15@5,6","WB01D.15@4")
_response("椒桂汤","WB03F.53@5,6","WB03F.53@7,8")


def bind(loc,it,out):
    k=it["id"]
    if k not in _RX:return out
    name,word,first=_RX[k]
    a=out.setdefault("bind",{})
    require(out.get("subject",it["subject"])==name and word in it["conditions"],k)
    a.update(shared_course=True,shared_episode=True,dose_event_required=True,prescription=name)
    if first:require(out["time"]["occurrence"]==1,k)
    if k in ("JG05.37@10","JG14B.19@12","JG14B.34@11"):
        a["required_times"]=[*a.get("required_times",()),dict(op="after",event="服",prescription=name,scope="recipe")]
    if name=="椒桂汤":
        require("不汗，服第二碗，接飲生薑湯促之；得汗，次早服第三碗" in loc["text"],k)
        if word=="不汗":
            a["prior_dose"]=1
            a["required_times"]=[*a.get("required_times",()),dict(op="after",event="服一碗",after_dose=1,scope="recipe")]
        else:
            a["response_stage"]="得汗后"
            a["dose_index_fixed"]=False
    out["basis"]=out.get("basis","")+NOTES[k,word]
    return out


def verify(g,research):
    """从实际生效前件读回极性和受事；不从显示词生成病人的缺失症状。"""
    from global_math import freeze,normal_forms
    from global_program import norm,phase
    from global_instantiation import signature,specialize
    refs=g["citations"]
    p=g["program"]
    sources={}
    selected={k for k,_ in BIND}
    for loc in research["locations"]:
        for it in loc["items"]:
            if it["id"] in selected:sources[it["id"]]=(loc,it)
    require(set(sources)==selected and len(BASIS)==43 and set(NOTES)==set(BIND),"汗热与外解定位")
    def laws(k):
        return [p["laws"][j] for j in refs[k].get("laws",()) if p["laws"][j][2] in
                ("direct","record","existence") and p["laws"][j][3].get(k,0)&4]
    def body(law):return {(freeze(p["atoms"][abs(i)]),i>0) for i in law[0]}
    def form(k):return g["formulae"][refs[k]["formula"]]
    def has(k,word,val=True):
        return any((("observed",norm(word)),val) in body(law) for law in laws(k))
    for (k,w),binding in BIND.items():
        loc,it=sources[k]
        require(it["quote"] and it["quote"]==loc["text"][it["start"]:it["end"]],k)
        f=form(k)
        require(any(x==w and v for group in normal_forms(f["when"]) for x,v in group)
                or w in f["args"].get("observations",[]),(k,w))
        feature,positive,*bearer=binding
        key=("observed_on",bearer[0],norm(feature)) if bearer else ("observed",norm(feature))
        rows=laws(k)
        require(rows and any((key,positive) in body(law) for law in rows),(k,w,key))
        require(all((("observed",norm(w)),True) not in body(law) for law in rows),(k,w,"旧原子残留"))
        if k in _RX:
            name,word,_=_RX[k]
            spec=signature(f)
            require({"person","course","episode","dose_event"}<=set(spec["slots"]) and
                    f["args"]["prescription"]==name,k)
            env={s:f["args"].get(s,0) for s in spec["slots"]}
            for law in rows:
                for t in f["args"].get("required_times",[]):
                    require((("time",phase(t)),True) in body(law),k)
                need,_=specialize(f,law,env,chosen=env)
                for slot in ("person","episode","dose_event"):
                    other={**env,slot:1}
                    shifted,_=specialize(f,law,other,chosen=other)
                    require(not set(need)&set(shifted),(k,slot))
    require(has("SH06A.22@1","汗出",False) and has("SH06A.22@2","汗出") and
            has("WB06C.6@49","有汗"),"38条正反与有汗单向关系")
    require(has("SH06D.10@4","外已解",False) and has("SH06D.10@6","外已解") and
            not has("SH06D.10@4","表解",False),"106条外解两支")
    require(has("SH05A.4@1","已发热",False) and has("SH05A.4@1","已发热") and
            len(laws("SH05A.4@1"))==2,"已发热和未发热保留两支")
    require(has("WB03A.11@3","已汗") and has("WB03A.11@3","不得汗"),"施法与反应")
    require(has("SH02.18@13","头汗",False) and has("SH02.18@14","头汗") and
            not has("SH02.18@13","汗出",False),"头汗不泛化")
    return True
