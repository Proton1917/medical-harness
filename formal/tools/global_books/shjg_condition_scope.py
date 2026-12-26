"""仲景两书的局部诊察、吐下史和服后反应。仅按逐句校过的分项绑定。"""
from global_ledger import require

# 同一部位两种检查不混用。第128条未明说按处，保留原词，不补心下。
_SITES={}
def _site(base,indices,place,words,note):
    for i in indices:
        _SITES[f"{base}@{i}"]=(place,words,note)

_site("SH07A.46",(6,7),"心下",{"硬":"硬","痛":"痛"},
      "第149条心下满而硬痛。痛与第135、321条同指心下，另须本条他药下后等条件。")
_site("SH07A.46",(8,9,10),"心下",{"但满":"但满","不痛":"-痛"},
      "第149条但满承心下，与上支同处痛明否相反。未把但满扩成所有心下满。")
_site("SH20.35",(1,2,3),"腹",{"腹中满":"满","痛":"痛"},
      "辨可下篇腹中满痛，二者均系于腹。腹痛不说明按腹时是否痛。")
_site("JG10.28",(1,),"腹",{"腹中满":"满"},"第10.14条腹中满仍须心胸大寒痛等条件。")
_site("JG10.18",(1,),"腹",{"痛":"痛","闭":"便闭"},
      "第10.11条痛而闭依《医宗金鉴》金匮注第629段读腹痛便闭，不借心下痛，也不据注另加腹满。")
_site("JG10.3",(1,),"腹",{"按之不痛":"-按痛"},"第10.2条腹满按诊，明言按之不痛。")
_site("JG10.3",(2,3),"腹",{"按之痛":"按痛"},"第10.2条痛者承按腹，见《金匮要略心典》第487段。")
_site("SH07A.19",(1,),"心下",{"按痛":"按痛"},"第138条小结胸正在心下，按之则痛，见成注第910段。")
_site("SH12A.19",(2,),"小腹",{"按痛":"按痛"},"第340条小腹满而按之痛，见成注第1529段。")
_site("SH07B.42",(1,2,3),"头",{"头不痛":"-痛"},"第166条如桂枝证而头不痛，不能据此否定其他部位痛。")
_site("JG02B.35",(5,7),"身",{"疼":"痛","重":"重"},
      "第2.27条身热疼重，身兼领疼、重。重不是伤寒例轻重之重。")
_site("SH01.23",(4,),"身",{"身不疼":"-痛","不重":"-重"},"辨脉法明日身不疼不重，仍须明日复核。")
_site("SH06A.26",(1,),"身",{"身不疼":"-痛","但重":"重"},"第39条身不疼但重。乍有轻时仍单列。")

# 此前的处置、当次另施的处置、原病呕吐与本方服后所见分别取证。
# 第207条据《医宗金鉴》伤寒注891及成注1127。未给史料不作明否。
_HISTORY={
    "SH01.20":{"曾吐":"吐","曾下":"下"},
    "SH05B.11":{"吐":"吐","下":"下"},
    "SH06B.4":{"吐":"吐","下":"下"},
    "SH06B.39":{"下":"下"},
    "SH08A.5":{"下":"下"},
    "SH08B.22":{"不吐":"-吐","不下":"-下"},
    "SH08E.15":{"未下":"-下"},
    "SH08E.31":{"已下":"下"},
    "SH09.5":{"未吐":"-吐","未下":"-下"},
    "SH09.6":{"已吐":"吐","已下":"下"},
    "JG01B.15":{"已下":"下"},
    "JG03.9":{"已下":"下"},
    "JG03.13":{"已吐":"吐"},
    "JG10.3":{"此前未下":"-下"},
}
# 旧分项下、已下在这些句子里均指行下法之后的条件后果。不是就诊前未下史的反面。
_ACT={"SH08C.18","SH09.3","SH15.15","SH04.11","SH06A.38","SH12A.26","JG18.8",
      *("SH20."+str(i) for i in (3,4,5,6,7,8,9,10,16,19,21,22,24))}

# 方后同名同反应可复用。取效、知、预期与实际观察各保留其原来角色。
_REACTIONS={}
def _rx(keys,rx,word,feature,notes):
    for k in keys.split():
        require(k not in _REACTIONS,k)
        _REACTIONS[k]=(rx,word,feature,notes)

_rx("SH07A.32@9","三物白散","不利","-利","膈下必利是预期，服后不利才接热粥，见《医宗金鉴》伤寒注287。")
_rx("SH07A.32@10","三物白散","利过不止","利过不止","冷粥另须本方利过不止，未以一般下利代替。")
_rx("SH06D.46@6","抵当汤","不下","-下","第124条方后只言不下，未将丸方晬时与下血限定移入汤方。")
_rx("SH06D.51@6","抵当丸","不下","-下血","第126条方后晬时当下血，若不下承下血，见成注876。")
_rx("SH07A.9@14 SH07A.9@15","大陷胸丸","不下","-下","第131条方后先言一宿乃下，再说如不下，见成注892。")
_rx("SH07B.45@13 JG10.71@6","瓜蒂散","不吐","-吐","两书均为服瓜蒂散后不吐，见成注1010、《金匮要略心典》569。")
_rx("SH07B.45@14","瓜蒂散","得快吐","得快吐","止服须本方得快吐，保留快字。")
_rx("SH05B.14@1","桂枝汤","吐","吐","第19条服桂枝汤后吐，之后吐脓血是后果。")
_rx("JG04.19@10","牡蛎汤","吐","吐","外台牝疟方温服后吐，才说勿更服。")
for key,name in (("SH06B.58@9 JG17B.37@11","栀子豉汤"),("SH06B.61@9","栀子甘草豉汤"),
                 ("SH06B.64@9","栀子生姜豉汤"),("SH06C.6@7","栀子厚朴汤"),("SH06C.10@7","栀子干姜汤")):
    _rx(key,name,"得吐","吐","温进一服，得吐与否只就本方。保留底本止服，不以得吐反推已愈。")
_rx("SH08C.4@12 JG02A.23@13","大承气汤","得下","下","两书大承气汤分温再服后得下，余勿服。")
for key,name in (("JG05.30@9","乌头汤"),("JG06.18@6","天雄散"),("JG09.37@7","乌头赤石脂丸"),
                 ("JG10.39@10","赤丸"),("JG13.18@9","栝蒌瞿麦丸"),("JG20.6@7","桂枝茯苓丸")):
    _rx(key,name,"不知","-知","不知限本方所求之应。栝蒌瞿麦丸小便利、腹中温不作诸方统一标准。")
_rx("JG10.52@8","乌头桂枝汤","初服不知","-初服知","初服二合不知，另核服三合后的反应。")
_rx("JG10.52@9","乌头桂枝汤","服三合又不知","-服三合知","又不知系前次三合，不用初服二合之不知替代。")
_rx("JG10.52@10","乌头桂枝汤","知","知","其知者如醉状，未限定是哪一服。")
_rx("JG10.52@11","乌头桂枝汤","得吐","吐","得吐为本方中病之候，不能触发他方停服。")
for key,name in (("SH11B.39@8","苦酒汤"),("JG09.22@7","茯苓杏仁甘草汤"),("JG10.44@9","乌头煎")):
    _rx(key,name,"不差","-差","本方后不差才议后服或重作。乌头煎明日是续服日。")
_rx("SH12B.36@6 JG17B.33@8","白头翁汤","不愈","-愈","两书白头翁汤服后不愈，后服量按各自文字。")
_rx("SH06D.8@8","柴胡加芒硝汤","不解","-解","本方后未解才更作。")
_rx("JG03.31@5 JG03.31@6","百合滑石散","微利","微利","本方后见微利，不由预期认作实见。")
_rx("JG12B.19@8","木防己去石膏加茯苓芒硝汤","微利","微利","第12.24条后方微利，不是初方之应。")

def _words(tree):
    if isinstance(tree,str):
        yield tree
    elif isinstance(tree,list):
        for t in tree:yield from _words(t)


def bind(loc,it,out):
    """接在 qualify 后。保留旧条件原词、合取析取、分支与药方量。"""
    k=it["id"]
    if not k.startswith(("SH","JG")):return out
    base=loc["key"]
    # 同一词只登记一次，按条件树首次出现的次序写出。集合遍历会在不同进程间颠倒吐、下。
    terms=dict.fromkeys(_words(out.get("guard",out.get("conditions",it["conditions"]))))
    def add(kind,who,words,why):
        a=out.setdefault("bind",{})
        mapping=a.setdefault("observation_bearers",{})
        for w,to in words.items():
            require(w in terms and w not in mapping and not a.get("observation_bearer"),(k,w,terms))
            mapping[w]=[kind,who]
            if to.startswith("-"):a.setdefault("observation_negatives",{})[w]=to[1:]
            elif w!=to:a.setdefault("observation_features",{})[w]=to
        out["basis"]=out.get("basis","")+why
    if k in _SITES:
        site,mapping,note=_SITES[k]
        add("site",site,mapping,note)
    if base in _HISTORY:
        words={w:t for w,t in _HISTORY[base].items() if w in terms}
        if words:
            note=("第207条不吐不下，据《医宗金鉴》伤寒注891读未经吐、下而烦。异读另保留，不与方后不下混用。"
                  if base=="SH08B.22" else "吐、下史仅按同一病程截至本诊的有无取证，与当次另施及服药反应分开。")
            add("history","同一病程",words,note)
    elif base in _ACT:
        act={w:"吐" if w=="吐" else "下" for w in terms if w in ("吐","下","已下")}
        if k in ("SH09.3@3","SH09.3@4"):
            require("吐下則悸而驚" in it["quote"] and it["conditions"][-1]=="吐或下",k)
            out["basis"]=("第264条沿版本3分项取吐或下各可引出悸、惊的宽读。底本连写吐下，未明写或。"
                          "成无己、程知分别论吐与悸、下与惊，汪琥另说误吐且下。三种解释见本条对读。")
        if act:add("intervention","本次处置",act,"吐、下在这里是施行处置后论其后果，不用本病吐利或此前处置史替代。")
    if k=="JG10.3@4":
        add("intervention","本次处置",{"下之":"下"},"舌黄此前未下，今下之始论黄去，两个时点不可并作同一事件。")
    if k in _REACTIONS:
        name,word,feature,note=_REACTIONS[k]
        if k not in ("JG12B.19@8","SH05B.14@1"):
            require(out.get("subject",it["subject"])==name,k)
        add("prescription",name,{word:feature},note)
        if k in ("SH07A.9@14","SH07A.9@15"):
            out.update(time=dict(op="after",event="一宿",scope="course"),time_role="guard")
        elif k=="JG17B.37@11":
            out.update(time=dict(op="after",event="服",occurrence=1,scope="course"),time_role="guard")
        elif k=="SH05B.14@1":
            out.update(time=dict(op="after",event="服桂枝汤而吐",scope="course"),time_role="result")
        elif k in ("JG10.52@8","JG10.52@9"):
            # 保留即服、复加的原时标，另核前一剂。初服未应不得冒充三合后仍未应。
            event="服乌头桂枝汤二合" if k.endswith("@8") else "服乌头桂枝汤三合"
            out["bind"].setdefault("required_times",[]).append(dict(op="after",event=event,scope="course"))
    return _references(loc,it,out)

# 存档、段号和短引。异读用于对照，不以注改经，电子本的铢数、丸数和止服字样不代入底本。
EVIDENCE={
    "註解傷寒論":{
        576:"身不疼，但重，乍有輕時",709:"溫進一服。得吐者，止後服。",
        876:"晬時，當下血；若不下者，更服。",892:"一宿乃下，如不下更服，取下為效",
        910:"正在心下，按之則痛",947:"若心下滿，而硬痛者",948:"陰邪傳裡者，則留於心下為痞",
        1010:"不吐者，少少加，得快吐乃止。",1127:"吐後心煩，謂之內煩；下後心煩，謂之虛煩。",
        1133:"得下，余勿服。",1529:"小腹滿，按之痛，下焦冷結也。"},
    "醫宗金鑑·訂正仲景全書傷寒論註":{
        287:"不利進熱粥，利過進冷粥。",574:"溫服一升。不下者更服。",
        891:"謂未經吐、下而心煩也",2043:"若未經吐下者，當與小柴胡湯"},
    "傷寒論輯義":{701:"〔汪〕不吐不下者。熱邪上不得越。下不得泄。"},
    "醫宗金鑑·訂正仲景全書金匱要略註":{629:"腹滿而痛便閉者，用厚朴三物湯"},
    "金匱要略心典":{
        76:"分溫再服。得下。余勿服。",121:"身熱疼重而脈微弱",255:"服七合。不知。盡服之。",
        487:"腹滿按之不痛者。",537:"不知。稍增之。以知為度。",569:"不吐者少加之。以快吐為度而止。",
        760:"以小便利。腹中溫為知。",1129:"溫進一服。得吐則愈。"},
}


def verify(g):
    """核四读中实际条件签名，重放明否、换部位、换方、不同剂次及史料未知。"""
    from global_math import freeze
    from global_program import norm,phase
    from global_closure import consequences
    p=g["program"]
    refs=g["citations"]
    laws=p["laws"]
    ids={freeze(a):i for i,a in enumerate(p["atoms"]) if i}
    def read(k):return g["formulae"][refs[k]["formula"]]
    def code(a):
        require(freeze(a) in ids,("所指未进入条件",a))
        return ids[freeze(a)]
    def direct(k):
        return [j for j in refs[k].get("laws",()) if laws[j][2]=="direct" and laws[j][3].get(k)]
    def number(k):
        js=direct(k)
        require(len(js)==1 and laws[js[0]][3][k]==15,k)
        return js[0]
    def body(k):return set(laws[number(k)][0])
    def observed(word):return code(("observed",norm(word)))
    def subject(kind,name,word):return code(("observed_on",(kind,name),norm(word)))
    def moment(event):return code(("time",phase(dict(op="after",event=event,scope="course"))))
    def reaction(name,word):return subject("prescription",name,word)
    def hist(word):return subject("history","同一病程",word)
    def check(k,kind,name,word,to):
        f=read(k);args=f["args"]
        require(args.get("observation_bearers",{}).get(word)==[kind,name],k)
        negative=to.startswith("-")
        feature=to.removeprefix("-")
        require(args.get("observation_negatives",{}).get(word)==(feature if negative else None)
                and args.get("observation_features",{}).get(word)==(None if negative or feature==word else feature),k)
        if kind=="site" and feature in ("痛","重","硬","满"):
            a=observed(name+feature)
        elif kind=="intervention" and feature=="下":a=observed("下之")
        else:a=subject(kind,name,feature)
        wanted=-a if negative else a
        js=direct(k)
        require(js and all(wanted in laws[j][0] for j in js),(k,word,to))
        return wanted

    for k,(place,words,_) in _SITES.items():
        for word,to in words.items():check(k,"site",place,word,to)
    for k,(rx,w,feature,_) in _REACTIONS.items():
        check(k,"prescription",rx,w,feature)
    for k,w in (("SH08B.22@1","不"),("SH09.5@2","未")):
        for action in ("下","吐"):check(k,"history","同一病程",w+action,"-"+action)
    check("JG10.3@4","history","同一病程","此前未下","-下")
    check("JG10.3@4","intervention","本次处置","下之","下")
    for k in ("SH09.3@3","SH09.3@4"):
        f=read(k)
        require(f["when"][-1]==["or","吐","下"] and
                list(f["args"]["observation_bearers"].items())==
                [(w,["intervention","本次处置"]) for w in ("吐","下")],("第264条处置次序与分支",k))
        left,right=direct(k)
        common={code(("scope","少阳中风")),*(observed(w) for w in ("两耳无闻","目赤","胸满","烦"))}
        require(set(laws[left][0])==common|{subject("intervention","本次处置","吐")} and
                set(laws[right][0])==common|{observed("下之")} and laws[left][1]==laws[right][1] and
                laws[left][3][k]==laws[right][3][k]==15,("吐、下两支须分别保留本条全部前提",k))
    for k in ("SH09.6@1","SH01.20@6","SH05B.11@1"):
        branches=[set(laws[j][0]) for j in direct(k)]
        require(all(any(hist(w) in terms for terms in branches) for w in ("吐","下"))
                and not any({hist("吐"),hist("下")}<=terms for terms in branches),k)
    require(all(moment("一宿") in body(k) for k in ("SH07A.9@14","SH07A.9@15"))
            and code(("time",phase(dict(op="at",event="晬",scope="episode")))) in body("SH06D.51@6"),
            "丸方两处观察期")
    require(read("JG10.44@9")["time_role"]=="result" and read("JG10.44@9")["time"]["days"]==1,
            "明日更服是结果时点")
    require(read("SH05B.14@1")["time_role"]=="result" and
            read("SH05B.14@1")["time"]["event"]=="服桂枝汤而吐","其后为吐脓血所指")
    require(read("SH04.11@2")["object"] and refs["SH04.11@2"]["use"]=="variant" and
            refs["SH08E.31@2"]["use"]=="example","保留小便利异读及假令已下设例")
    # 整组实际前件给齐才触发。缺证或只给别处、别方的同字均不能冒充本项。
    probes=[]
    def change(k,term,other):
        inputs=body(k)
        require(term in inputs and other not in inputs,(k,term,other))
        probes.extend([(k,inputs,True),(k,inputs-{term},False),(k,(inputs-{term})|{other},False)])
    change("SH07A.46@6",observed("心下痛"),observed("腹痛"))
    change("SH07A.46@8",-observed("心下痛"),-observed("头痛"))
    change("SH07A.19@1",subject("site","心下","按痛"),subject("site","小腹","按痛"))
    change("JG10.3@2",subject("site","腹","按痛"),observed("腹痛"))
    change("JG10.18@1",observed("腹痛"),observed("心下痛"))
    change("SH08B.22@1",-hist("下"),-reaction("抵当汤","下"))
    change("SH08B.22@1",-hist("吐"),-reaction("瓜蒂散","吐"))
    change("SH06D.46@6",-reaction("抵当汤","下"),-reaction("抵当丸","下血"))
    change("SH07A.9@14",moment("一宿"),code(("time",phase(read("SH06D.51@6")["time"]))))
    change("SH07A.32@9",-reaction("三物白散","利"),reaction("三物白散","利过不止"))
    change("SH06B.58@9",reaction("栀子豉汤","吐"),reaction("栀子甘草豉汤","吐"))
    change("JG09.37@7",-reaction("乌头赤石脂丸","知"),-reaction("乌头汤","知"))
    change("JG10.52@9",moment("服乌头桂枝汤三合"),moment("服乌头桂枝汤二合"))
    js={number(k) for k,_,_ in probes}
    _,hit,bad=consequences(laws,js,[list(s) for _,s,_ in probes])
    require(not bad and all((i in hit[number(k)])==expected for i,(k,_,expected) in enumerate(probes)),
            "换部位、药方和时点")
    for a,b,x in (("SH07B.45@13","JG10.71@6",-reaction("瓜蒂散","吐")),
                  ("SH08C.4@12","JG02A.23@13",reaction("大承气汤","下")),
                  ("SH06B.58@9","JG17B.37@11",reaction("栀子豉汤","吐")),
                  ("SH12B.36@6","JG17B.33@8",-reaction("白头翁汤","愈"))):
        require(x in body(a)&body(b),(a,b))
    for a,b,x in (("SH07A.46@6","SH07A.46@8",observed("心下痛")),
                  ("JG10.3@2","JG10.3@1",subject("site","腹","按痛")),
                  ("JG02B.35@5","SH01.23@4",observed("身痛"))):
        require(x in body(a) and -x in body(b),(a,b))
    _verify_references(g)
    return True


# 同一引方内方本限定主治，所举脉证限定诊断。两处共用肺痈这个判断，
# 不能把只同名的方、出处或引书身份当作病者的症候。
_LUNG={
    "JG07.59":("外台","桔梗白散",["咳","胸满","振寒","脉数","咽干","不渴","时出浊唾腥臭","久久吐脓如米粥"]),
    "JG07.62":("千金","苇茎汤",["咳","微热","烦满","胸中甲错"]),
}
_PRIOR=(1,3,4,5,7,8)
_ROLES=("自缢段","自缢段","首人","首人","次人","第三人")
_LAST="两人以管吹其两耳"


def _references(loc,it,out):
    base=loc["key"]
    if base not in (*_LUNG,"JG23.42","JG25.71"):return out
    k=it["id"]
    n=int(k.split("@")[1])
    a=out.setdefault("bind",{})
    if base in _LUNG and n==4:
        book,rx,terms=_LUNG[base]
        previous=loc["items"][2]
        require(it["speaker"]==book and out["attribution"]=="cited_recipe" and
                out["attributed_to"]==book and it["subject"]=="病者" and it["relation"]=="诊为"
                and previous["subject"]==rx and previous["relation"]=="主治" and
                it["conditions"]==previous["conditions"]==terms and it["object"]==previous["object"]=="肺痈",k)
        a.update(cited_diagnosis=True,speaker=book,subject_variable="patient")
        out.update(quantifier="forall",basis=f"《{book}》所引{rx}条，诊断限同一病者具足该条所举诸候。方本只限定前项主治，不以见方推病。")
    elif base=="JG23.42" and n in (19,20):
        # 只解释原段中“此法”及“若向令”的所指。禁语、变例、预期和可选项均不作已发生事实。
        clause=loc["items"][17]
        require(clause["relation"]=="另法" and "若向令" in it["quote"] and "此法最善" in it["quote"],k)
        a.update(reported_context=it["subject"],method=clause["object"])
        if n==19:
            a.update(appraisal_target=clause["object"])
            out.update(quantifier="instance",basis="此法指同句所举另法。最善是原段的评价，不据此断已经施行或有效。")
        else:
            require(out["conditions"]==["前述施法",_LAST] and a["actual"] is None,k)
            prior=[loc["items"][i-1] for i in _PRIOR]
            require(tuple(t["subject"] for t in prior)==_ROLES and all(t["mode"]=="陈述" for t in prior),k)
            terms=[t["object"] for t in prior]+[_LAST]
            a.update(observation_bearers={t["object"]:["role",t["subject"]] for t in prior},
                     antecedents=[dict(actor=t["subject"],action=t["object"]) for t in prior])
            a["observation_bearers"][_LAST]=["role","两人"]
            out.update(conditions=terms,guard=["and",*terms],strength="expected",quantifier="forall",
                       basis="依原表承前读，若向令回指本段起始、安置和三人分工，另有末句条件。已僵是变例，预期、禁语、须臾可与及后续反应均不补作既成事实。无不活限文中预期。")
    elif base=="JG25.71" and n==2:
        require("春秋二時，龍帶精入芹菜中，人偶食之為病" in it["quote"] and
                it["subject"]=="偶食者" and it["object"]=="蛟龙病",k)
        # 时令修饰入芹，不限制病者发作的季节。两种时令各有一支。
        a.update(scope="episode",observation_bearers={
            "春":["event","龙带精入芹菜"],"秋":["event","龙带精入芹菜"],
            "龙带精入":["food","芹菜"],"偶食":["food","芹菜"]})
        a["parameters"].update(food="芹菜",exposure="龙带精入",consumer="偶食者",same_food=True)
        out.update(guard=["and",["or","春","秋"],"龙带精入","偶食"],quantifier="forall",
                   basis="之承同一芹菜。原文将入芹系于春或秋，另说人偶食之为病。只记该段病因说，不把食芹本身作充分条件，也不把时令移到发作时。")
    elif base=="JG25.71" and n in (3,4,5):
        require(it["relation"]=="发作时表现" and it["subject"]=="蛟龙病方" and "發時" in it["quote"],k)
        disease=loc["items"][1]["object"]
        a.update(scope="episode")
        a["parameters"]["bearer"]=disease
        out.update(subject=disease,quantifier="instance",time=dict(op="phase",phase="发作时",scope="episode"),
                   time_role="guard",basis="发时所见属于原文所说蛟龙病的发作，不属于方剂。仅方后主治项以方为主语。")
    return out

def _verify_references(g):
    """只看本次直达的原句和出处，不把相同诊名当成另一项引文也命中。"""
    from global_math import freeze
    from global_program import TOPIC,sign,norm,phase
    from global_closure import consequences
    p=g["program"];laws=p["laws"];refs=g["citations"]
    ids={freeze(a):i for i,a in enumerate(p["atoms"]) if i}
    def read(k):return g["formulae"][refs[k]["formula"]]
    def atom(a):
        require(freeze(a) in ids,("原述条件缺项",a))
        return ids[freeze(a)]
    def obs(w):
        a,pos=sign(w)
        return atom(a)*(1 if pos else -1)
    def on(kind,name,w):return atom(("observed_on",(kind,name),norm(w)))
    def rules(k):
        return [j for j in refs[k].get("laws",()) if laws[j][2]=="direct" and laws[j][3].get(k)==15]
    def one(k):
        js=rules(k)
        require(len(js)==1,(k,js))
        return js[0]
    def body(k):return set(laws[one(k)][0])
    def head(k):return freeze(p["atoms"][laws[one(k)][1]])
    checks=[]
    def test(j,given):
        require(set(laws[j][0])==given and len(laws[j][0])==len(given),("前件错位",j))
        checks.append((j,given,True))
        checks.extend((j,given-{x},False) for x in given)
    topic=atom(TOPIC)
    for base,(speaker,rx,terms) in _LUNG.items():
        medicine,diagnosis=base+"@3",base+"@4"
        m,f=read(medicine),read(diagnosis)
        require(all(refs[k]["use"]==refs[k]["attribution"]=="cited_recipe" and
                    refs[k]["attributed_to"]==speaker for k in (medicine,diagnosis)),base)
        require(m["subject"][1]==rx and m["predicate"]=="indication" and f["subject"][1]=="$patient" and
                f["args"]["cited_diagnosis"] and f["args"]["speaker"]==speaker and
                f["quantifier"]=="forall" and f["frame"]=="episode" and f["predicate"]=="diagnosis" and
                f["strength"]=="actual" and f["object"][1]==m["object"][1]=="肺痈" and
                f["when"]==m["when"]==["and",*terms] and head(diagnosis)[0]=="actual",base)
        formulation=atom(("formulation",m["recipe"]))
        signs=set(map(obs,terms))
        test(one(diagnosis),{topic,*signs})
        test(one(medicine),{formulation,*signs})
        checks.extend(((one(diagnosis),{formulation,*signs},False),(one(diagnosis),{topic,formulation},False),
                       (one(medicine),{topic,*signs},False)))
    a,b="JG23.42@19","JG23.42@20"
    method=read("JG23.42@18")["object"][1]
    target=read(b);args=target["args"]
    require(read(a)["args"]["appraisal_target"]==method and head(a)[-1]==("of",method) and
            read(a)["predicate"]=="appraisal" and read(a)["strength"]=="actual" and
            target["strength"]=="expected" and args["actual"] is None and args["quantified_result"]=="all"
            and head(b)[0]=="expected" and args["method"]==method and
            all(read(k)["frame"]=="episode" and read(k)["args"]["reported_context"]=="自缢段" for k in (a,b)),
            "原述评价和原述预期")
    ctx=atom(("scope","自缢段"))
    start=[read(f"JG23.42@{i}")["object"][1] for i in _PRIOR]
    require(args["antecedents"]==[dict(actor=w,action=t) for w,t in zip(_ROLES,start)] and
            target["when"]==["and",*start,_LAST],"承前分工")
    test(one(a),{ctx})
    test(one(b),{ctx,on("role","两人",_LAST),*(on("role",w,t) for w,t in zip(_ROLES,start))})
    k="JG25.71@2";f=read(k)
    require(f["subject"][1]=="偶食者" and f["object"][1]=="蛟龙病" and
            f["args"]["parameters"]["same_food"] and f["frame"]=="episode",k)
    core={atom(("scope","偶食者")),on("food","芹菜","偶食"),on("food","芹菜","龙带精入")}
    require(len(rules(k))==2,k)
    for season in ("春","秋"):
        x=on("event","龙带精入芹菜",season)
        js=[j for j in rules(k) if x in laws[j][0]]
        require(len(js)==1,(k,season))
        test(js[0],core|{x})
    event=atom(("time",phase(dict(op="phase",phase="发作时",scope="episode"))))
    for i,val in enumerate(("手青","腹满","痛不可忍"),3):
        k=f"JG25.71@{i}";f=read(k)
        require(f["frame"]=="episode" and f["subject"][1]==f["args"]["parameters"]["bearer"]=="蛟龙病"
                and f["object"][1]==val and f["time_role"]=="guard",k)
        test(one(k),{atom(("scope","蛟龙病")),event})
    rx="JG25.71@6"
    require(read(rx)["predicate"]=="indication" and read(rx)["subject"][1]=="蛟龙病方"
            and body(rx)=={atom(("formulation",read(rx)["recipe"]))},rx)
    _,hit,bad=consequences(laws,{j for j,_,_ in checks},[list(terms) for _,terms,_ in checks])
    require(not bad and all((i in hit[j])==expect for i,(j,_,expect) in enumerate(checks)),"三段引用前件")
    return len(checks)


EVIDENCE["金匱要略心典"].update({401:"外臺桔梗白散　治咳而胸滿振寒。",404:"千金葦莖湯　治咳有微熱。煩滿。胸中甲錯。是為肺癰。"})
EVIDENCE["金匱要略淺註"]={1547:"此法最善",1633:"春秋二時。龍帶精入芹菜中。人偶食之為病。"}
EVIDENCE["醫宗金鑑·訂正仲景全書金匱要略註"].update({1886:"此法最善，無不活者。",2249:"其精焉能入此。"})
