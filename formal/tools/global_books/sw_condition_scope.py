"""《素问》条件所指、同一病势、脉诊与天地阴阳。只改已辨明的词位，原分项仍供逐字回查。"""
from global_ledger import require
from outline import ROOT

# (受事类型、名称) 只限定本次所见。未从“关门”补小便、下利或特定方服后的结果。
_ON={
    "SW60.21@2":{"不利":("site","胃之关")},
    "SW63.13@2":{"痛":("site","分肉")},
    "SW19.80@3":{"身痛":("site","身")},
    "SW46.55@1":{"身无痛":("site","身")},
    "SW46.55@2":{"身无痛":("site","身")},
    "SW39.8@14":{"按之":("site","膜原之下")},
    "SW39.8@15":{"按之":("site","膜原之下")},
    "SW62.48@8":{"按之":("site","分腠之间")},
    "SW12.61@5":{"不愈":("procedure","胸腹刺")},
    "SW08.33@5":{"非其时":("season","邪气得令")},
    "SW08.33@6":{"当其时":("season","邪气得令")},
    "SW25.50@3":{"非其时":("season","肺虚气逆候所当之时")},
    "SW25.50@4":{"当其时":("season","肺虚气逆候所当之时")},
}
# 同组引文的正反证据。非其时的具体季年异读未决，保留各自语境，不能跨两段合并。
_NEGATIVE={
    "SW46.55@1":{"身无痛":"痛"},"SW46.55@2":{"身无痛":"痛"},
    "SW08.33@5":{"非其时":"当其时"},"SW25.50@3":{"非其时":"当其时"},
    "SW63.13@10":{"不已":"病已"},
}
_POSITIVE={"SW19.80@3":{"身痛":"痛"}}
# 不止/未愈须落在本次所述疾病或本次前法，不能用另一病或另一处刺后未愈作证。
for _j,_name in [(2,"脾咳"),(5,"肝咳"),(7,"肺咳"),(9,"心咳"),(11,"肾咳"),(13,"久咳")]:
    _ON[f"SW35.59@{_j}"]={"不已":("course",_name)}
for _j,_name in enumerate(("骨痹","筋痹","脉痹","肌痹","皮痹"),3):
    _ON[f"SW42.21@{_j}"]={"不已":("course",_name)}
_ON["SW42.23@15"]={"不已":("course","诸痹")}
for _group,_parts,_name in [
    ("8",(6,7),"足少阴络然骨前刺"),("9",(22,),"足太阳络足小指刺"),
    ("11",(8,),"足跗上动脉刺"),("12",(4,),"手阳明络耳聋初刺"),
    ("13",(10,),"往来无定处之痹刺法"),("15",(11,),"足少阳络胁痛刺法"),
    ("22",range(18,23),"尸厥前法")]:
    for _j in _parts:
        _ON[f"SW63.{_group}@{_j}"]={"不已":("procedure",_name)}
_ON["SW63.13@9"]={"病已":("procedure","往来无定处之痹刺法")}
for _key,_name in [
    ("SW63.10@7","手阳明络胸满刺法"),("SW63.10@19","足阳蹻脉目痛刺法"),
    ("SW63.15@10","足少阳络胁痛刺法"),("SW63.18@6","足太阳络脊痛刺法"),
    ("SW63.19@6","足少阳络枢中刺法"),("SW63.22@17","尸厥前法")]:
    _ON[_key]={"刺后":("procedure",_name)}

# 初受病段从日次和受病者向所述症候接续，只限本段。病衰和两感另论。
_DAYS={
    1:("SW31.6@1","傷寒一日，巨陽受之","伤寒","SW31.6",(2,3)),
    2:("SW31.6@4","二日，陽明受之","阳明受病","SW31.6",(7,8,9,10)),
    3:("SW31.6@11","三日，少陽受之","少阳受病","SW31.6",(14,15)),
    4:("SW31.7@1","四日，太陰受之","太阴受病","SW31.7",(3,4)),
    5:("SW31.7@5","五日，少陰受之","少阴受病","SW31.7",(7,8,9)),
    6:("SW31.7@10","六日，厥陰受之","厥阴受病","SW31.7",(12,13)),
}
_COURSE={f"{base}@{j}":day for day,(_,_,_,base,parts) in _DAYS.items() if day>1 for j in parts}

# 同一词的时令所指。截去末尾“时”后只剩“各以其”“非其”“治”“不”等，须回看语境。
_PHASE={
    "SW21.27@12":"辰戌丑未四时","SW19.43@5":"所不胜之时",
    "SW19.46@4":"五脏各自主时",
    "SW35.55@5":"五脏各自主时","SW35.55@6":"非本脏主时",
    "SW35.55@7":"五脏各自主时","SW35.55@8":"五脏各自主时",
    "SW42.21@8":"各痹所应之时",
    "SW70B.16@28":"太阴司天所当之时","SW70B.16@29":"太阴司天所当之时",
    **{f"SW69.22@{j}":"不时" for j in (9,26,27)},
    **{k:organ+"主时" for k,organ in [("SW79.24@6","肺"),("SW79.24@8","肾"),
        ("SW79.24@10","肝"),("SW79.24@12","心"),("SW79.25@2","脾")]},
}
# 病势、四时、脉、脏腑、地势分开。仅当句法所指一致时共用。
_SUBJECT={}
for _block,_numbers,_context in [
    ("03.11",range(1,5),"人身"),("05.4",range(3,11),"天地生化"),
    ("05.6",(3,4),"气味"),("05.26",(2,7),"方位"),
    ("05.39",(7,8),"万物生长"),("05.47",(6,),"三阴三阳经脉"),
    ("05.50",(8,),"脉"),("05.51",(1,4),"脉"),
    ("17.12",range(1,6),"四时"),("29.5",(1,2,3,4,19,20),"太阴阳明表里"),
    ("56.4",(11,12),"皮部内外"),("62.46",(1,2,3),"俞会"),
    ("62.56",(1,2),"上焦所养"),("66.26",(4,5),"人中"),
    ("70B.8",(4,5),"地势高下"),("79.21",(3,4),"气之逆从")]:
    for _n in _numbers:_SUBJECT[f"SW{_block}@{_n}"]=_context
# 加在原支的额外前件，不改原有同段正向链的主语。未以合并词反向推出病史。
_CONDITIONS={
    **{f"SW29.26@{j}":("足阳明脉病",) for j in (1,2,3,4)},
    **{k:("足阳明脉病",) for k in ("SW29.22@2","SW29.22@3","SW29.24@1")},
    "SW31.50@3":("肾风","气至"),
    **{f"SW42.61@{j}":("热厥",) for j in (3,4,5,6)},
}
# “至其所不胜之时则死”“则不时有……之复”均在说后件发生的时机。
_RESULT={"SW19.43@5",*(f"SW69.22@{j}" for j in (9,26,27))}


# 行号和分项号用于回查，不进入谓词。原来作一个条件的“上述”按句法区分：
# 必明……乃可以有明示的共同要求，汗出二例并无分别充分或必须齐见的明文。
_REFERENCES={
    "SW62.50@5":(1,4,"具上述表现"),
    "SW70B.10@10":(5,9,"明上述五项"),
    "SW74A.21@9":(5,8,"明上述各项"),
    **{f"SW73.19@{j}":(13,17,"脾伤会天虚又遇上述汗出") for j in (18,19)},
    **{f"SW75.17@{j}":(3,18,None) for j in (19,20)},
}


def _resolve(loc,it,out):
    k=it["id"]
    first,last,guard=_REFERENCES[k]
    rows=loc["items"][first-1:last]
    require([r["id"] for r in rows]==[f'{loc["key"]}@{j}' for j in range(first,last+1)]
            and rows[-1]["end"]<=it["start"] and "guard" not in out and
            out.get("conditions",it["conditions"])==([guard] if guard else []),k)
    objects=[r["object"] for r in rows]
    a=out.setdefault("bind",{})
    basis=f'承{rows[0]["id"]}至{rows[-1]["id"]}。'
    if k=="SW62.50@5":
        require(all(r["subject"]=="寒湿中人" for r in rows),k)
        out["conditions"]=["具寒湿中人所述四候"]
        a["reference"]=dict(signs=objects,distribution="collective")
        basis+="故曰虚承皮肤不收、肌肉坚紧、荣血泣、卫气去一段。保留整组描述，未以任一候独定虚，也未断缺一候便不虚。"
    elif k.startswith(("SW70B.","SW74A.")):
        require("必明" in rows[0]["quote"] and it["quote"].startswith(("乃可以","迺可以"))
                and all(r["subject"]=="治病者" for r in rows),k)
        words=["已明"+name for name in objects]
        out["conditions"]=words
        a["observation_bearers"]={w:["topic",name] for w,name in zip(words,objects)}
        a["observation_features"]=dict.fromkeys(words,"已明")
        basis+="必明至乃可以，依本条所列各项合读。治病者应明这些事项，仍需另给已明的证据。"
    elif k.startswith("SW73."):
        require(rows[0]["subject"]=="脾" and rows[1]["subject"]=="天虚"
                and all(r["relation"]=="汗出" for r in rows[-2:]),k)
        from global_books.sw import _SKY
        out["conditions"]=["脾已伤",*_SKY["脾"],"又遇脾例所述汗出"]
        a["reference"]=dict(sweat_events=[dict(trigger=r["subject"],organ=r["object"]) for r in rows[-2:]],
                            distribution="unresolved")
        basis+="脾伤同会本例天虚，又遇汗出。饮食饱甚汗出于胃、醉饱行房汗出于脾逐对保留。未定两例须兼具还是可择一，不用一般汗出代入。"
    else:
        require(it["subject"]==("明上述事" if k.endswith("@19") else "不知上述事"),k)
        subject=it["subject"].replace("上述事",objects[-1])
        out["subject"]=a["antecedent"]=subject
        a["reference"]=dict(topics=objects[:-1],summary=objects[-1],distribution="collective")
        basis+="子务明之承人之所生与治之过失，前列事项照录。明与不能知分列，未据一项不明判为全不知。"
    out["basis"]=out.get("basis","")+basis
    return out


def bind(loc,it,out):
    k=it["id"]
    if not k.startswith("SW"):return out
    if k in _REFERENCES:return _resolve(loc,it,out)
    if k not in _ON and k not in _SUBJECT and k not in _CONDITIONS and k not in _COURSE and k not in _PHASE:
        return out
    a=out.setdefault("bind",{})
    notes=[]
    if k in _ON:
        current=a.setdefault("observation_bearers",{})
        for word,bearer in _ON[k].items():
            require(word not in current and word in out.get("conditions",it["conditions"]),k)
            current[word]=list(bearer)
        if k in _POSITIVE:a.setdefault("observation_features",{}).update(_POSITIVE[k])
        if k in _NEGATIVE:a.setdefault("observation_negatives",{}).update(_NEGATIVE[k])
        notes.append("按本次所指限定"+ "、".join(w+"所系的"+v[1] for w,v in _ON[k].items())+"。")
    if k in _COURSE:
        day=_COURSE[k]
        source,phrase,subject,_,_=_DAYS[day]
        require(phrase in loc["text"][:it["start"]] and it["subject"]==subject,k)
        a.setdefault("required_times",[]).append(dict(op="course_day",day=day))
        notes.append(f"承{source}的第{day}日分经受病叙述。本段症候不自动移用于病衰期。")
    if k in _PHASE:
        phase=_PHASE[k]
        out.update(time=dict(op="phase",phase=phase,scope="calendar" if k.startswith(("SW69.","SW70B.")) else "course"),
                   time_role="result" if k in _RESULT else "guard")
        notes.append("据"+it["time"]+"所指，限定"+phase+"，不推具体历日。")
    if k=="SW19.43@5":
        previous=loc["items"][3]
        require(previous["id"]=="SW19.43@4" and previous["conditions"][-1]=="目不见人"
                and it["conditions"]==["同上真脏见","目见人"],k)
        out["conditions"]=[*previous["conditions"][:-1],"目见人"]
        notes.append("其见人者承前九候，改目不见人为目见人，所不胜之时限定死期。")
    if k in _SUBJECT:
        old=out.get("subject",it["subject"])
        new=_SUBJECT[k]+"之"+old
        out["subject"]=new
        for field,value in list(a.items()):
            if value==old:a[field]=new
        a["subject_context"]=_SUBJECT[k]
        notes.append("按"+_SUBJECT[k]+"分读本句"+old+"，不改作其他论域的主语。")
    if k in _CONDITIONS:
        condition=_CONDITIONS[k]
        require("guard" not in out,k)
        out["conditions"]=[*out.get("conditions",it["conditions"]),*condition]
        notes.append("本项承"+"、".join(condition)+"段，不能离开该病情由单项症候推及其他病例。")
    out["basis"]="".join([out.get("basis",""),*notes])
    return out


def verify(g):
    """由底本、导出的有符号规则和日次逐项复核。不给其他病程加日数。"""
    from global_math import freeze
    lines=(ROOT/"corpus"/"黄帝内经.txt").read_text(encoding="utf-8").splitlines()
    c,p=g["citations"],g["program"]
    def form(k):return g["formulae"][c[k]["formula"]]
    def direct(k):
        j,=[i for i in c[k]["laws"] if p["laws"][i][2]=="direct"]
        needs,goal,_,refs=p["laws"][j]
        require(refs[k]==15 and goal and (goal>0)==(form(k)["mode"]!="否定"),k)
        return {(freeze(p["atoms"][abs(n)]),n>0) for n in needs},freeze(p["atoms"][abs(goal)])
    def times(k):return {(a,v) for a,v in direct(k)[0] if a[0]=="time"}
    def day(d):return {"op":"course_day","day":d}
    def dated(d):return (("time",freeze(day(d))),True)
    # 独立列出《热论》两段六日分经和证候范围，避免由编译设置倒推答案。
    days=[
        ("傷寒一日，巨陽受之，故頭項痛，腰脊強。","巨阳",1,2,"头项痛 腰脊强"),
        ("二日，陽明受之，陽明主肉，其脈俠鼻絡於目，故身熱、目疼而鼻乾、不得臥也。","阳明",4,7,"身热 目疼 鼻干 不得卧"),
        ("三日，少陽受之，少陽主膽，其脈循脇，絡於耳，故胸脇痛而耳聾。","少阳",11,14,"胸胁痛 耳聋"),
        ("四日，太陰受之。太陰脈布胃中，絡於嗌，故腹滿而嗌乾。","太阴",1,3,"腹满 嗌干"),
        ("五日，少陰受之，少陰脈貫腎，絡於肺，繫舌本，故口燥舌乾而渴。","少阴",5,7,"口燥 舌干 渴"),
        ("六日，厥陰受之，厥陰脈循陰器而絡於肝，故煩滿而囊縮，","厥阴",10,12,"烦满 囊缩")]
    require(lines[662].startswith("歧伯曰：「"+"".join(row[0] for row in days[:3])) and
            lines[663].startswith("".join(row[0] for row in days[3:])),"《热论》一至六日")
    expected=set()
    for d,(_,channel,start,first,signs) in enumerate(days,1):
        base="SW31.6@" if d<=3 else "SW31.7@"
        k=base+str(start)
        require(form(k)["time_role"]=="guard" and form(k)["time"]==day(d) and
                form(k)["object"][1]==channel and times(k)=={dated(d)},k)
        for n,sign in enumerate(signs.split(),first):
            k=base+str(n)
            f=form(k)
            focus="伤寒" if d==1 else channel+"受病"
            target=("class","SW","伤寒") if d==1 else ("scope",focus)
            body,head=direct(k)
            require(f["subject"][1]==focus and f["object"][1]==sign and
                    body=={(target,True),dated(d)} and
                    head==("actual","表现",focus,{"身热":"body_heat","渴":"thirst"}.get(sign,sign),
                           freeze(day(d)) if d==1 else None),k)
            if d==1:require(f["time"]==day(1) and f["time_role"]=="guard",k)
            else:
                expected.add(k)
                require(f["time"] is None and f["args"].get("required_times")==[day(d)],k)
    require({k for k in c if k.startswith(("SW31.6@","SW31.7@","SW31.17@")) and
             form(k)["args"].get("required_times")}==expected,"受病日次越界")
    for group,positions in ((6,(5,6,12,13,16)),(7,(2,6,11,14))):
        for n in positions:
            k=f"SW31.{group}@{n}"
            require(not times(k),k)
    for d,(lo,hi) in enumerate(((15,16),(17,18),(19,20),(21,22),(23,25),(26,30)),7):
        for n in range(lo,hi+1):
            k=f"SW31.7@{n}"
            require(times(k)=={dated(d)} and (("observed","不两感"),True) in direct(k)[0],k)

    require("腎者，胃之關也。關門不利，故聚水而從其類也。" in lines[1178] and
            "凡痹往來行無常處者，在分肉閒，痛而刺之" in lines[1286],"关门与分肉")
    for k,mapping in _ON.items():
        f=form(k)
        body,_=direct(k)
        for word,bearer in mapping.items():
            positive=k not in _NEGATIVE
            term=_NEGATIVE.get(k,_POSITIVE.get(k,{})).get(word,word)
            point=("observed","身痛") if bearer==("site","身") else ("observed_on",bearer,term)
            require(f["args"]["observation_bearers"].get(word)==list(bearer) and word in f["when"] and
                    (point,positive) in body and (point,not positive) not in body and
                    (point==("observed",word) or not any(a==("observed",word) for a,_ in body)),k)
    for k,t in _PHASE.items():
        scope="calendar" if k.startswith(("SW69.","SW70B.")) else "course"
        v=dict(op="phase",phase=t,scope=scope)
        expected=set() if k in _RESULT else {(("time",freeze(v)),True)}
        require(form(k)["time"]==v and form(k)["time_role"]==("result" if k in _RESULT else "guard")
                and times(k)==expected and direct(k)[1][-1]==freeze(v),k)
    require("目匡陷，真藏見，目不見人，立死，其見人者，至其所不勝之時則死。" in lines[418],"真藏见所承")
    missing=(("observed","目见人"),False)
    seen=(("observed","目见人"),True)
    prior=direct("SW19.43@4")[0]
    require(len(prior)==11 and missing in prior and direct("SW19.43@5")[0]==prior-{missing}|{seen},
            "见人与不见人同承前九候")
    for k,name in _SUBJECT.items():
        f=form(k)
        subject=f["subject"][1]
        body,head=direct(k)
        require(subject.startswith(name+"之") and f["args"]["subject_context"]==name and
                {(a,v) for a,v in body if a[0]=="scope"}=={(("scope",subject),True)}
                and subject in head,k)
    for k,words in _CONDITIONS.items():
        f=form(k)
        subject=("observed","不欲食") if k=="SW29.26@4" else ("scope",f["subject"][1])
        require(direct(k)[0]=={(subject,True)}|
                {(("scope" if word=="肾风" else "observed",word),True) for word in words},k)
    for a,b in (("SW05.8@6","SW35.21@3"),("SW05.8@5","SW35.21@4")):
        require(direct(a)==direct(b) and c[a]["laws"]==c[b]["laws"],(a,b))

    # 逐组核对承接范围、原分项量词与实编前件；不以“应明”推出现已明。
    for line,text in (
        (1250,"寒濕之中人也，皮膚不收。肌肉堅緊，榮血泣，衛氣去，故曰虛。"),
        (1594,"必明天道地理，陰陽更勝，氣之先後，人之壽夭，生化之期，乃可以知人之形氣矣。"),
        (1833,"必明六化，分治五味，五色所生，五藏所宜，迺可以言盈虛病生之緒也。"),
        (2011,"水所從行，此皆人之所生，治之過失。子務明之，可以十全，即不能知，為世所怨。"),
        (2136,"人飲食勞倦即傷脾，又或遇太陰司天，天數不及，即少陽作接閒至，即謂之虛也，此即人氣虛而天氣虛也。"
              "又遇飲食飽甚，汗出於胃，醉飽行房，汗出於脾，因而三虛，脾神失守，")):
        require(text in lines[line-1],("《素问》前文所指改变",line))

    def check(k,subject,quantifier,words,needs,goal):
        f=form(k)
        require(f["subject"][1]==subject and f["quantifier"]==quantifier and
                f["when"]==["and",*words] and f["unless"]==["or"] and
                direct(k)==({(v,True) for v in [("scope",subject),*needs]},goal),k)
    def objects(base,start,end):
        return [form(base+"@"+str(j))["object"][1] for j in range(start,end+1)]
    k="SW62.50@5"
    signs="皮肤不收 肌肉坚紧 荣血泣 卫气去".split()
    require(objects("SW62.50",1,4)==signs and
            form(k)["args"]["reference"]==dict(signs=signs,distribution="collective"),k)
    check(k,"寒湿中人","definition",["具寒湿中人所述四候"],[("observed","具寒湿中人所述四候")],
          ("actual","called","称为","寒湿中人","虚",None))
    for base,topics,goal in [
        ("SW70B.10","天道地理 阴阳更胜 气之先后 人之寿夭 生化之期".split(),("possible","property","察知","治病者","人之形气",None)),
        ("SW74A.21","六化 五味分治 五色所生 五藏所宜".split(),("permitted","论","治病者","盈虚病生之绪",None))]:
        k=base+"@"+str(5+len(topics))
        require(objects(base,5,4+len(topics))==topics and
                all(form(base+"@"+str(j))["args"].get("obligation")=="required"
                    for j in range(5,5+len(topics))),k)
        check(k,"治病者","forall",["已明"+name for name in topics],
              [("observed_on",("topic",name),"已明") for name in topics],goal)
    sky=["太阴司天","天数不及","少阳作接间至"]
    require(form("SW73.19@14")["args"]["all_of"]==sky and
            form("SW73.19@28")["when"]==["and"],"脾例天虚，肾例未补汗出")
    events=[dict(trigger="饮食饱甚",organ="胃"),dict(trigger="醉饱行房",organ="脾")]
    for n,event in enumerate(events,16):
        f=form("SW73.19@"+str(n))
        require([f["subject"][1],f["relation"],f["object"][1]]==[event["trigger"],"汗出",event["organ"]],n)
    for n,result in ((18,"三虚"),(19,"脾神失守")):
        k="SW73.19@"+str(n)
        words=["脾已伤",*sky,"又遇脾例所述汗出"]
        require(form(k)["args"]["reference"]==dict(sweat_events=events,distribution="unresolved"),k)
        check(k,"脾失守","forall",words,[("observed",w) for w in words],("actual","结果","脾失守",result,None))
    topics="五藏六府 胆 胃 大小肠 脾 胞 膀胱 脑髓 涕 唾 哭 泣 悲 哀 水所从行".split()
    summary="人之所生与治之过失"
    require(objects("SW75.17",3,18)==[*topics,summary],"《示从容论》所指")
    for n,verb,quant,strength,result in ((19,"明","forall","possible","十全"),(20,"不知","instance","actual","为世所怨")):
        k="SW75.17@"+str(n)
        require(form(k)["args"]["reference"]==dict(topics=topics,summary=summary,distribution="collective"),k)
        check(k,verb+summary,quant,[],[],(strength,"结果",verb+summary,result,None))
