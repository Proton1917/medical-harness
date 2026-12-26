"""《灵枢》《难经》同诊观察与题域，限于已核本段主语或条件的有向使用。"""
from global_ledger import require


BIND={}
BASIS={}
CONDITIONS={}
_TEXT={}


def _add(line,nums,word,quote,reason,*,scope=False):
    for n in nums:
        k=f"{line}@{n}"
        if scope:CONDITIONS.setdefault(k,[]).append(word)
        else:BIND[k]=word
        BASIS[k]=BASIS.get(k,"")+reason
        _TEXT.setdefault(k,[]).append(quote)


# 这些主语直接取本次所见。后件是目的、预期、许可时，不改为已经实现。
_add("LS19.42",[3],"耳痛","耳痛不可刺者","《厥病》耳痛与《杂病》聋而痛的耳痛同处。耳中有脓、干耵聍分支仍同需无闻。")
_add("LS26.5",range(6,10),"心痛","心痛，當九節刺之，按，已刺按之，立已。不已，上下求之，得之立已。",
     "《杂病》承九节心痛例，同一次心痛可共用。按、未已及再处置的先后仍按各项。")
_add("LS26.6",range(7,10),"腹痛","腹痛，刺臍左右動脈，已刺按之，立已。不已，刺氣街，已刺按之，立已。",
     "《杂病》同一腹痛，仍需脐左右动脉处置史或初刺按之未已等，不由腹痛直接给出立已。")
_add("LS26.6",[16,18,19],"哕","噦以草刺鼻，嚏，嚏而已。",
     "《杂病》同一哕，仍按各自所述动作或嚏判断，不把许可当结果。")
_add("LS26.24",[6,7],"耳鸣","脈有所竭者，故耳鳴","《口问》本问及篇末总答都明指耳鸣。病机不从一项耳鸣倒推。")
_add("LS26.26",[31,32],"耳鸣","耳鳴補客主人","《口问》总答明指耳鸣，与本篇分答同指，耳痛耳聋另论。")
_add("LS19.34",[30],"短气","短氣息短不屬，動作氣索","《癫狂》此处承所举短气，与前句少气分开。")
_add("LS47.27",[19],"寸口紧","緊則先刺而後灸之","《禁服》承寸口紧，后灸仍另需此例先刺的历史，不接人迎紧。")
_add("LS47.27",[21],"寸口代","代則取血絡，而後調之","《禁服》承寸口代，仍须取血络之后，不能用人迎代补。")
_add("LS08.11",[33,34],"脉实","脈實者，深刺之，以泄其氣",
     "《终始》末段泛举本次所得脉实。《类经》释“此言脈實則實，脈虛則虛”。泄气为目的，未确定脏或寸部。")
_add("LS08.11",range(35,39),"脉虚","脈虛者，淺刺之，使精氣無得出，以養其脈，獨出其邪氣",
     "《终始》末段脉虚与脉实对举，限同次同部所候。不能从一般气虚、或只见脉徐推脉虚。")
_add("LS47.28",[10],"脉急","脈急則引","《禁服》大数另举脉急，取同次所见，与《难经》十三难脉急同词。尺肤急不逆推脉急。")
_add("LS01.16",[37],"闭癃","實則閉癃，虛則遺溺，遺溺則補之，閉癃則寫之。",
     "《本输》闭癃本症可共用，马莳释“實則為病閉癃”。本段所治承三焦之别实，不能由十六难闭癃一症反推该络实。")
_add("LS71.11",[2],"气盛","視人五態，乃治之，盛者寫之","《通天》取本次所审气盛，仍须已察五态，不据谷盛或单一脉盛补此判断。")
_add("LS71.11",[3],"气虚","視人五態，乃治之，盛者寫之，虛者補之","《通天》虚与盛对举，已察五态是前提，气虚不等于没有气盛记录。")
_add("LS66.3",range(23,27),"腹胀","在腸胃之時，賁響腹脹，脹多寒則腸鳴飧泄，食不化，多熱則溏出麋",
     "《百病始生》腹胀取实见，本段另须虚邪在肠胃及所列寒热，不能把其他病程的腹胀移入。")

# 题域、病程内所处阶段或分型。沿既有 scope，不把触发条件反投成疾病判定。
_add("LS01.16",[36,37],"三焦之别","太陽之別也，上踝五寸，別入貫腨腸","《本输》两支所指均是上文入络膀胱的三焦之别。",scope=True)
_add("LS81.3",[60],"败疵","發於脇，名曰敗疵","《痈疽》此处生肉的大小承败疵一病，不能泛指所有生肉。",scope=True)
_add("LS66.3",[14],"虚邪在经","在經之時，洒淅喜驚","《百病始生》同一传舍阶段。后传仍须留经不去。",scope=True)
_add("LS66.3",[17],"虚邪在输","在輸之時，六氣不通四肢","《百病始生》同一输部阶段，留输是另需前件。",scope=True)
_add("LS66.3",[23,24,25,26,27],"虚邪在肠胃","在腸胃之時，賁響腹脹","《百病始生》同一肠胃阶段，不能从腹胀倒定所处；传舍于外仍须留而不出。",scope=True)
_add("LS71.2",[24,27],"厥气客脏腑","今厥氣客於五藏六府","《邪客》本问所说厥气客脏腑，与同段所举相同。卫气不得入阴等仍分别取证。",scope=True)
_add("LS74.24",[3,4],"虚邪入深","虛邪之入於身也深","《刺节真邪》承本段虚邪入深，另须寒热相搏、久留内着，不补热胜寒。",scope=True)
_add("LS66.10",[8],"重阳之人","重陽之人而神不先行者","《行针》前一问答所举重阳之人，后问颇有阴者仍在该类内。",scope=True)
_add("LS66.9",[9],"阴阳离合难","故神動而氣先行","《行针》承下段例外，颇有阴且阴阳离合难整组仍依原来的除外读法。",scope=True)
_add("LS19.13",[12],"胃气逆","胃氣逆則嘔苦","《四时气》前后重言胃气逆，后句仍限本条呕胆。",scope=True)
_add("LS77.11",[18,19],"折风伤人","脈絕則溢，脈閉則結不通，善暴死","《九宫八风》同段折风伤人，脉绝、脉闭另行分支。",scope=True)
_add("LS10.25",[5],"血甚无结","甚血者雖無結","《经脉》血甚无结承同句所举情形。保留例外方向，不把未记结当作无结。",scope=True)

# 仍分读的主要组。只记理由，不把这些名称变成观察原子。
SEPARATE={
    "厥逆":"《癫狂》厥逆为病，《口问》承寒气客胃而从下上散，《五色》为雷公所闻，均不能仅凭别书一项厥逆触发。",
    "厥、热厥、阳盛、阴虚":"《周痹》的痛解后之厥、热厥病类、阴阳跷的开闭及五十八难表里汗下各有本段所指。",
    "闭癃与得脉":"《难经》十六难闭癃属假例，不从此补下焦实；十八难得肺脉结另需实际得脉记录。",
    "病、脾脉、四时脉":"一般论病与已有病判断分开。四季脉与五脏脉有常候、假例和当见之别，不能据题目自动标实测。",
    "余、不足、实虚、寒热":"形气、病气、局部脉形、季时或治法解释不互代。一个字不足以确定所论对象。",
    "腠理开闭、汗出":"有热出汗与汗后受风、暑热厚衣出汗、邪入深浅各有前因和时段，不因同词抹去背景。",
    "欠、哕、转筋":"数欠、病机解释、足少阴属哕或唏的异读、阳阴分处及已作处置不可从一个现症推出。",
    "泄、脏伤、皮肤缓":"《难经》五泄分类不由一项泄自动取得；内伤、癰疽病机和受邪时皮肤缓各有语境。",
}


def bind(loc,it,out):
    k=it["id"]
    if k not in BASIS:return out
    require(all(q in loc["text"] for q in _TEXT[k]),(k,_TEXT[k]))
    out["basis"]=" ".join(x for x in (out.get("basis"),BASIS[k]) if x)
    a=out.setdefault("bind",{})
    if k in ("LS01.16@36","LS01.16@37"):
        state="虚" if k.endswith("@36") else "实"
        out["conditions"]=["三焦之别",state]
        a.setdefault("observation_bearers",{})[state]=["collateral","三焦之别"]
    elif k in ("LS71.11@2","LS71.11@3"):
        out["conditions"]=["已察五态"]
    elif k.startswith("LS66.3@") and k in BIND:
        out["conditions"]=["虚邪在肠胃",*it["conditions"]]
        a["scope"]="course"
    elif k in ("LS26.5@6","LS26.5@8","LS26.5@9"):
        # “已刺”只限定时间，尚不能识别同一九节处置。
        out["conditions"]=[*it["conditions"],"已刺九节"]
    return out


def verify(g,research):
    from global_math import freeze
    from global_program import norm,sign,phase
    from global_instantiation import signature
    loc={r["key"]:r for r in research["locations"] if r["book"] in ("灵枢","难经")}
    p=g["program"]
    def form(k):return g["formulae"][g["citations"][k]["formula"]]
    def bodies(k):
        for j in g["citations"][k]["laws"]:
            b,_,kind,refs=p["laws"][j]
            if kind=="direct":
                yield {(freeze(p["atoms"][abs(z)]),z>0) for z in b},refs[k]
    def public(word):return sign(word)
    def topic(word):return (("scope",norm(word)),True)
    require(BASIS.keys()==BIND.keys()|CONDITIONS.keys(),"灵枢难经主体裁读遗漏")
    for k in BASIS:
        l,n=k.split("@")
        f=form(k)
        i=loc[l]["items"][int(n)-1]
        require(i["id"]==k and i["quote"]==loc[l]["text"][i["start"]:i["end"]]
                and all(q in loc[l]["text"] for q in _TEXT[k]),k)
        branches=list(bodies(k))
        require(branches and f["mode"]==i["mode"],k)
        if k in BIND:
            word=BIND[k]
            require(i["subject"]==f["subject"][1]==word and word not in CONDITIONS.get(k,[])
                    and "person" in signature(f)["slots"],k)
            for b,_ in branches:
                require(public(word) in b and topic(word) not in b,k)
                if f["time_role"]=="history":
                    require((("time",phase(f["time"])),True) in b,(k,"先后未接"))
        for word in CONDITIONS.get(k,[]):
            negative=k in ("LS66.9@9","LS10.25@5")
            test=(topic(word)[0],not negative)
            require(sum(test in b for b,_ in branches)==(1 if k=="LS66.9@9" else len(branches))
                    and all(public(word)[0] not in {x for x,_ in b} for b,_ in branches),k)
    def one(k):
        (b,mask),=bodies(k)
        require(mask==15,k)
        return b
    # 既有兼证、时间与异读不能因同词转用而改变。
    require({frozenset(b) for b,_ in bodies("LS19.42@3")}==
            {frozenset(map(public,("耳痛","耳无闻",q))) for q in ("耳中有脓","耳中有干耵聍")},"耳痛两支")
    for k,word in (("LS01.16@36","虚"),("LS01.16@37","实")):
        require((("observed_on",("collateral","三焦之别"),word),True) in one(k),k)
    for k in ("LS71.11@2","LS71.11@3"):
        require(one(k)=={public(BIND[k]),public("已察五态")},k)
    for k in ("LS26.5@6","LS26.5@8","LS26.5@9"):
        require(public("已刺九节") in one(k),k)
    require(public("已刺九节并按之") in one("LS26.5@7"),"刺后按之")
    for k in ("LS26.5@6","LS26.5@8","LS26.6@8","LS47.27@19","LS47.27@21"):
        require(form(k)["time_role"]=="history",k)
    for k in ("LS26.5@7","LS26.5@9","LS26.6@7","LS26.6@9","LS26.6@16","LS26.6@18"):
        require(form(k)["time_role"]=="result" and form(k)["time"]["op"]=="after",k)
    for j in range(23,27):
        k=f"LS66.3@{j}"
        require(one(k)=={public("腹胀"),topic("虚邪在肠胃"),public("寒多" if j<26 else "热多")},k)
    for j,w in ((14,"留经不去"),(17,"留输不去"),(27,"留而不出")):
        k=f"LS66.3@{j}"
        require(public(w) in one(k) and form(k)["frame"]=="course",k)
    require({m for b,m in bodies("LS71.2@27") if public("阳跷陷") in b}=={1} and
            {m for b,m in bodies("LS71.2@27") if public("阳跷满") in b}=={14},"邪客阳跷原读与采用支")
    require((public("颇有阴")[0],False) in set.union(*(b for b,_ in bodies("LS66.9@9"))),
            "重阳例外不得漏颇有阴")
