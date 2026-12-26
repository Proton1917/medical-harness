"""仲景两书的同例回指、先后观察与续服。只在有明文的局部展开既有前件。"""
from global_ledger import require

# 方名和剂次参与规则的实际判断。第214条承气汤未明写大小，保留该称。
_DOSES={
    "SH08C.11@12":("大承气汤","stop_repeat","after_first",("一服利",)),
    "SH08C.12@6":("小承气汤","repeat","after_first",("一服","谵语止")),
    "SH08C.13@2":("承气汤","repeat","after_one_sheng",("已服一升","转气")),
    "SH08C.13@3":("承气汤","repeat","after_one_sheng",("已服一升","转气")),
    "SH08C.13@6":("承气汤","repeat","next_day",("明日不大便",)),
}
_MATERNAL=["病解能食","更发热"]
_CHAMBER=["初发热恶寒","经水适来","热除","脉迟","身凉和","胸胁满","如结胸","谵语"]
_JAUNDICE=["小便色不变","欲自利","腹满而喘","已除热"]
_WIND=["一身尽疼","发热","日晡所剧"]
_HEART=["劳倦","头面赤","下重","心中痛","自烦","发热","当脐跳","脉弦"]
_COLD=["伤寒发热","口气出","头痛目黄","衄不可制"]
_WARM=["太阳病","发热","渴","不恶寒"]
# 先后句同属本例。只用病历中的症候作为输入，不能仅由妇人中风生成整组症候。
_CHAMBER_ITEMS=("初发热恶寒","经水适来","热除","脉迟","身凉和",["and","胸胁满","如结胸"],"谵语")
_QING=["多唾","口燥","寸脉沉","尺脉微","手足厥逆","气从小腹上冲胸咽","手足痹","面翕热如醉",
       "复下流阴股","小便难","时复冒"]


def _after(event):
    return dict(time=dict(op="after",event=event,scope="course"),time_role="history")


def bind(loc,it,out):
    key=it["id"]
    if not key.startswith(("SH","JG")):return out
    base,pos=key.split("@")
    pos=int(pos)
    args=out.setdefault("bind",{})
    def guard(terms,why,**fields):
        out.update(conditions=list(terms),guard=["and",*terms],basis=why,**fields)
    if key in ("JG17A.60@11","JG17B.17@18"):
        args.update(repeat_target="repeat",dose_stage="after_dose" if key=="JG17A.60@11" else "after_first")
    elif key in _DOSES:
        rx,action,phase,words=_DOSES[key]
        args.update(prescription=rx,repeat_target=action,dose_stage=phase,
                    observation_bearers=dict.fromkeys(words,rx))
        out["basis"]="同一服程内按本方取服后反应，保留给药、停止或禁续的原语气。"
        if phase=="after_first":
            out.update(**_after("一服"+rx))
        elif phase=="after_one_sheng":
            out.update(**_after("已服承气汤一升"))
    elif base=="SH08C.13" and pos in (4,5):
        args["observation_bearers"]={"明日不大便":"承气汤"}
    elif key=="SH03.16@17":
        require("三日少陽受之" in loc["text"] and "水漿不入，不知人者，六日死" in it["quote"],key)
        args["prior_day"]=3
        out["basis"]="水浆不入、不知人承两感第三日少阳与厥阴俱病；日六是结局所指，不是取证日。"
    elif key=="SH05A.7@2":
        require("此温病" in it["conditions"] and loc["items"][0]["object"]=="温病",key)
        guard([*_WARM,"发汗已","身灼热"],"此温病回指同一病程汗前太阳病发热、渴而不恶寒，汗后另见身灼热。",
              **_after("发汗"))
        args.update(prior_context=list(_WARM),same_course=True)
    elif base=="SH20.24" and 7<=pos<=21:
        # 第21项的“若发汗”是否仍承恶水有歧义，保留旧表未定所指，不补作恶水。
        old=out.get("conditions",it["conditions"])
        rest=[t for t in old if t!="本条伤寒发热"]
        guard(_COLD+rest,"承本段伤寒发热、口中气出、头痛目黄、衄不可制。贪水与恶水各随本支，末句不补恶水。")
        if pos==21:out.update(subject="本条病者")
    elif key in ("JG02B.11@2","JG02B.11@3"):
        require(loc["items"][0]["conditions"]==_WIND,key)
        guard(_WIND,"本条风湿由一身尽疼、发热、日晡所剧命名，病因解释和可用方承该组。",subject="本条病者")
    elif base=="JG05.26" and pos in (17,18):
        # “四属”的部位有异读，沿用底本总称，不将采用读四肢或异读皮肉脂髓写死。
        given=["营气不通","卫不独行","营卫俱微","三焦无所御","四属断绝","身体羸瘦","独足肿大","黄汗出","胫冷"]
        guard(given+(["发热"] if pos==18 else []),"断泄诸证指本段所列症候；假令发热仍是设例，只有另给发热才判历节。")
    elif key=="JG11.14@8":
        guard(_HEART,"此为心脏伤所致承劳倦及前列面赤、下重、心痛自烦、发热、当脐跳和脉弦。",subject="本条病者")
    elif base=="JG12B.53" and 2<=pos<=13:
        # 用既有分项绑定本方前件。口燥和面翕热如醉都不替代后文复渴或胃热上冲。
        out.update(joint=[base+"@"+str(j) for j in range(2,14)],role="premise" if pos<13 else "result",
                   basis="第12.36条各候只供本例。服青龙汤与气从小腹上冲后的下流各有先后，保留原读、采用读。")
        if pos<13:args.update(premise=_QING[pos-2],component=it["object"],polarity=True)
        else:
            require(it["conditions"]==_QING,key)
            args.update(required_times=[dict(op="after",event="上冲",scope="course")])
            out["subject"]="本条病者"
    elif base=="JG12B.61" and pos in (1,4,5,6,7,8,9):
        # JG12.2293.1 分复渴与反止；当遂渴是预期，不能以此主张已渴。
        if pos in (1,4):terms=list(it["conditions"])
        else:
            terms=["渴反止"]
            if pos>=7:terms.append("冒")
            if pos>=8:terms.append("呕")
        guard(terms,"服之指去桂加姜辛方。复渴与渴反止另分，后支由冒、呕再论加半夏，预期渴不作实见。",
              subject="本条病者" if pos!=9 else "加半夏",**_after("服苓甘五味姜辛汤"))
        args.update(prior_prescription="苓甘五味姜辛汤")
    elif base=="JG12B.65" and pos in (1,2,3,4):
        # 复用方后原条件及原有的反事实判断，不把应内与实内合并。
        out.update(**_after("加半夏" if pos<4 else "逆加麻黄"))
        if pos!=2:out.update(subject="本条病者")
        args.update(prior_prescription="桂苓五味甘草去桂加姜辛夏汤")
        out["basis"]="水去呕止而形肿在上段加半夏后判断。遂痹接手足痹，逆而内之另指误加麻黄。"
    elif base=="JG12B.69":
        terms=["面热如醉"]+(["胃热上冲"] if pos>1 else [])
        guard(terms,"加杏仁后面热如醉。胃热上冲是本支所判，不能以前段气冲时面热代入。",**_after("加杏仁"))
        if pos<=2:out["subject"]="本条病者"
    elif base=="JG15.41" and pos in (2,3):
        require(loc["items"][0]["conditions"]==_JAUNDICE[:3],key)
        guard(_JAUNDICE+(["哕"] if pos==3 else []),"承本条小便色不变、欲自利、腹满而喘。热除必哕仍不是已见哕，方支另需本次哕。",
              **_after("除热"))
    elif base=="JG21.4" and pos in (1,2):
        require(loc["items"][0]["conditions"]==["病解能食","七八日更发热"],key)
        guard(_MATERNAL,"本段产妇病解能食，至七八日更发热。此胃实证只回指本句，不从别处胃实推广。",
              time=dict(op="day_in",days=[7,8],scope="course"),time_role="guard")
        args.update(prior_context=["病解能食"],same_course=True)
    elif base=="JG22.4":
        out.update(joint=[base+"@"+str(j) for j in range(1,11)],role="premise" if pos<=7 else "result")
        if pos<=7:
            args.update(premise=_CHAMBER_ITEMS[pos-1],component=it["object"],polarity=True)
            out["basis"]="发热恶寒与经水适来在先，七八日热除等在后；本段所列者为本例前件。"
        else:
            guard(_CHAMBER,"本例妇人中风，七八日转见诸候。诊为热入血室、刺期门及随其实取之共用整组，单给病名不够。",
                  time=dict(op="day_in",days=[7,8],anchor="illness_onset"),time_role="guard")
    return out


def gains(research,read,overrides):
    """方药动作与同一诊察的先后。预期、事实、条件后果继续使用原来的力度。"""
    from outline import FORMAL
    locs={l["key"]:l for l in research["locations"]}
    known={}
    entries={}
    for base,positions,title,line,quote,scopes in (
        ("JG12B.61",range(4,9),"金匱要略心典",714,"不渴而冒與嘔者。則當治其水飲。故內半夏以去其水。",[
            "服之回指去桂加干姜细辛的方。服后当渴是预期，不是已见渴。",
            "服本方却渴反止才合本支。此前的口燥和另支复渴都不等于渴反止。",
            "就上支所诊支饮说法当冒，未把预期升为现见。",
            "冒者必呕须另有冒的实际证据，不因法当冒就触发。",
            "本条据支饮、冒呕一支复纳半夏。给复渴或其他病者的呕都不足以补齐。"]),
        ("JG12B.69",(1,2),"金匱要略心典",724,"與沖氣上逆。其面翕熱如醉者不同。",[
            "承前段加杏仁之后，同一人面热如醉可判为胃热上冲，非第12.36条面翕热。",
            "本支加大黄须同一服程、同次面热如醉及胃热上冲的判断。不能将早先气冲所致面热代入。"]),
        ("SH20.24",(21,),"註解傷寒論",1808,"傷寒發熱，口中勃勃氣出，頭痛，目黃，衄不可制，",[
            "末句若发汗仍限本条伤寒发热、口气出、头痛目黄、衄不止。是否专承恶水未定，保留前表不强补恶水的读法。"])):
        if title not in known:
            known[title]=(FORMAL/".lake"/"tmp"/"library"/(title+".txt")).read_text(encoding="utf-8").splitlines()
        text=known[title][line-1]
        require(quote in text and len(positions)==len(scopes),title)
        loc=locs[base]
        for pos,reason in zip(positions,scopes):
            k=f"{base}@{pos}"
            it=loc["items"][pos-1]
            require(it["id"]==k and loc["text"][it["start"]:it["end"]]==it["quote"] and
                    read(k)["subject"][1]=="$patient",k)
            entries[k]=dict(line=loc["line"],chapter=loc["chapter"],clause=loc["clause"],
                quote=it["quote"],scope=reason,
                evidence=[dict(archive=title,line=line,start=text.index(quote),quote=quote,scope=reason)])
    return entries


def verify(g):
    """直接读回编译后各配置所用的带符号输入和结论，核初服、换方与缺证。"""
    from global_bridges import schema
    from global_math import freeze
    from global_program import norm,sign,phase,TOPIC,circumstances,content
    from global_closure import accepted,consequences
    from global_conflicts import legal
    read=schema(g["formulae"],g["citations"])
    table=g["program"]
    laws=table["laws"]
    ids={freeze(a):n for n,a in enumerate(table["atoms"]) if a}
    def code(atom,yes=True):
        require(freeze(atom) in ids,atom)
        return ids[freeze(atom)]*(1 if yes else -1)
    def obs(x):
        return code(*sign(x))
    def branch(k,bit=4):
        refs=[j for j in g["citations"][k].get("laws",()) if laws[j][2]=="direct" and laws[j][3].get(k,0)&bit]
        require(len(refs)==1,(k,bit,refs))
        return refs[0]
    def body(k,bit=4):
        return set(laws[branch(k,bit)][0])
    def head(k,bit=4):
        return freeze(table["atoms"][abs(laws[branch(k,bit)][1])])
    def time(t):
        return code(("time",phase(t)))
    topic=code(TOPIC)
    # 独立回查实际规则是否带全观察、时点及原有处置义项；兼查原读和采用分支。
    for k in (*_DOSES,"SH03.16@17","SH05A.7@2","JG17A.60@11","JG17B.17@18",
              "JG11.14@8","JG05.26@18","JG12B.53@13",
              *(f"{prefix}@{i}" for prefix,l,h in (
                 ("JG02B.11",2,3),("JG12B.61",4,9),("JG12B.65",1,4),("JG12B.69",1,3),
                 ("JG15.41",2,3),("JG21.4",1,2),("JG22.4",8,10),
                 ("SH20.24",7,21),("SH08C.13",4,5)) for i in range(l,h+1))):
        for bit in (1,2,4,8):
            f=g["parameters"].get(k,{}).get("original" if bit==1 else "selected",read(k))
            clause,=circumstances(k,f)
            j=branch(k,bit)
            require(body(k,bit)=={code(atom,yes) for atom,yes in clause} and
                    laws[j][1]==code(content(k,f),f["mode"]!="否定"),("回指实参",k,bit))
    for k,(rx,target,stage,words) in _DOSES.items():
        f=read(k)
        require(head(k)==(f["strength"],target,norm(rx),stage),k)
        for w in words:
            require(code(("observed_on",rx,norm(w)),w not in f["unless"]) in body(k),k)
    require(head("SH08C.13@2")[1:]==head("SH08C.13@3")[1:] and
            head("SH08C.13@6")!=head("SH08C.13@3"),"转气、明日分次")
    for k,rx,stage in (("JG17A.60@11","生姜半夏汤","after_dose"),("JG17B.17@18","桂枝汤","after_first")):
        require(head(k)==("forbidden","repeat",norm(rx),stage) and
                code(("formulation",read(k)["recipe"])) in body(k),k)
    k="SH03.16@17"
    require(time(dict(op="day_number",value=3)) in body(k) and
            head(k)[-1]==phase(dict(op="day_number",value=6)) and
            {obs("水浆不入"),obs("不知人")}<=body(k),"两感三日取候、六日结局")
    require({code(("history","same_course",x)) for x in _WARM}<=body("SH05A.7@2") and
            {obs(x) for x in _COLD}<=body("SH20.24@21"),"本例温病与伤寒发热")
    require(body("JG02B.11@1")==body("JG02B.11@2")==body("JG02B.11@3")=={topic,*map(obs,_WIND)},"风湿")
    require(body("JG11.14@8")=={topic,*map(obs,_HEART)},"心伤各候")
    require({obs(w) for w in _JAUNDICE}<=body("JG15.41@2") and
            body("JG15.41@2")|{obs("哕")}==body("JG15.41@3"),"第15.20条")
    require({obs("发热"),obs("独足肿大"),obs("四属断绝"),obs("黄汗出"),obs("胫冷")}<=body("JG05.26@18"),"断泄")
    require(body("JG21.4@1")==body("JG21.4@2")=={
        code(("scope","产妇")),code(("history","same_course","病解能食")),obs("更发热"),
        time(dict(op="day_in",days=[7,8],scope="course"))},"产后复发热时点")
    for i in range(4,9):
        k=f"JG12B.61@{i}"
        require({topic,time(_after("服苓甘五味姜辛汤")["time"])}<=body(k),k)
        if i>=5:require(obs("渴反止") in body(k),k)
        if i>=7:require(obs("冒") in body(k),k)
    require(obs("呕") in body("JG12B.61@8") and read("JG12B.61@4")["strength"]=="expected","冒呕")
    for i in (1,2,3):
        k=f"JG12B.65@{i}"
        require(time(_after("加半夏")["time"]) in body(k),k)
    for i in (1,2):
        k=f"JG12B.69@{i}"
        require({topic,time(_after("加杏仁")["time"]),obs("面热如醉")}<=body(k),k)
    require(obs("胃热上冲") in body("JG12B.69@2"),"加大黄须明辨胃热上冲")
    # 两组已转为病例依据的分项必须逐个真正在后件的同一规则中，不在别的病者上另作断言。
    for bit in (1,2,4,8):
        for prefix,count,targets,items in (("JG22.4",7,(8,9,10),_CHAMBER),("JG12B.53",11,(13,),_QING)):
            keys=[f"{prefix}@{i}" for i in targets]
            required={obs(w) for w in items}
            if prefix=="JG22.4":
                required.update([code(("scope","妇人中风")),time(dict(op="day_in",days=[7,8],anchor="illness_onset"))])
            else:
                first="青龙汤下已" if bit==1 else "服小青龙汤"
                required.update([topic,time(_after(first)["time"]),time(_after("上冲")["time"])])
            for k in keys:
                j=branch(k,bit)
                require(body(k,bit)==required and legal(table["atoms"],required),(k,bit))
                for i in range(targets[0]-count,targets[0]):
                    src=f"{prefix}@{i}"
                    require(g["citations"][src]["use"]=="parameter" and laws[j][3].get(src,0)&bit
                            and j in g["citations"][src]["laws"],(src,k,bit))
    # 全部联合规则下检查完整证据及逐项撤证，判断来源按真实规则跟踪。
    test=["JG12B.53@13","JG22.4@8","JG22.4@9","JG22.4@10","JG21.4@1","JG21.4@2",
          "JG15.41@3","SH03.16@17","SH08C.11@12","SH08C.12@6","SH08C.13@2","SH08C.13@3"]
    inputs=[]
    checks=[]
    for k in test:
        complete=body(k)
        for omit in [None,*sorted(complete)]:
            inputs.append(sorted(complete-{omit}))
            checks.append((k,omit))
    active=list(accepted(laws,"joint"))
    _,hits,errors=consequences(laws,active,inputs)
    for col,(k,omitted) in enumerate(checks):
        require((col in hits[branch(k)])==(omitted is None),("回指撤证",k,omitted))
        if omitted is None:require(col not in errors,("完整病例矛盾",k))
    return True
