"""仲景两书中病名可传到何处。通说和本例前件分开试算。"""
from global_ledger import require

_PULSE=["阳浮","阴弱"]
_YANG=["口苦","咽干","腹满","微喘","发热","恶寒","浮紧"]
_BLOOD=["下血","谵语"]
_NEEDLE=[*_BLOOD,"热入血室","但头汗出"]
_DELAYS=["不早治","治不对病","久淹困乃告医"]


def bind(loc,it,out):
    k=it["id"]
    if not k.startswith(("SH","JG")):return out
    base,num=k.split("@")
    n=int(num)
    args=out.setdefault("bind",{})
    def guard(terms,why,**kw):
        out.update(conditions=terms,guard=["and",*terms],basis=why,**kw)
    def premise(term,targets,why):
        out.update(role="premise",joint=[k,*[f"{base}@{z}" for z in targets]],basis=why)
        args.update(premise=term,component=it["object"],polarity=True)
    if base=="SH05B.1" and n<=2:
        require(it["object"]==_PULSE[n-1],k)
        premise(it["object"],[n+2,5],"第12条就阳浮说热自发，就阴弱说汗自出，二脉同入桂枝汤支。第38条另有浮紧，通读另试。")
    elif base=="SH08B.4":
        if n<=7:
            require(it["object"]==_YANG[n-1],k)
            premise(it["object"],[8,9],"第189条所举表里同病七候限定若下之的对象。第190条能食命名不能补足它们。")
        else:
            require(it["conditions"]==["下之"],k)
            guard([*_YANG,"下之"],"前见腹满属下前七候。成注以表邪复入、亡津液释下后腹满、小便难，未据注文加重字。",
                  time=dict(op="after",event="下",scope="course"),time_role="result")
    elif base=="JG22.5" and n in (2,3):
        require(it["object"]==_BLOOD[n-2],k)
        premise(it["object"],[1,4,5,6],"第22.4条下血、谵语限定阳明本例。两项均用于判热入血室和本次刺期门、随实泻法。")
    elif k=="JG22.5@6":
        require(loc["items"][4]["conditions"]==_NEEDLE,k)
        guard(list(_NEEDLE),"随其实而泻之说明本次刺期门的取法，与刺期门共用同一组条件。")
        args.update(action="泻",target="期门")
    elif k in ("JG22.5@7","SH08C.15@4"):
        require("濈然汗出" in it["quote"],k)
        before=[*_BLOOD,"但头汗出"]
        guard([*before,"濈然汗出"],"下血、谵语、但头汗出属本次针前病史。《金匮要略心典》以刺已周身汗出释愈，另试原句不明说刺已。",
              time=dict(op="after",event="刺期门",scope="course"),time_role="history")
        args.update(prior_context=before,same_course=True,outcome_after="刺期门后濈然汗出")
        if k=="SH08C.15@4":args["event"]="濈然汗出"
    elif base=="SH08E.8" and 2<=n<=5:
        pulse="脉实" if n in (2,4) else "脉浮虚"
        require(it["conditions"]==["烦热汗出解","复如疟","日晡发热",pulse],k)
        guard(["汗出则解","又如疟","日晡发热",pulse],"第240条烦热汗出则解在先，又如疟、日晡发热在后。处置与方支承原病程，另辨脉实或脉浮虚。",
              subject="烦热")
    elif k=="SH08E.11@3":
        require(it["conditions"]==["食谷欲呕","已得吴茱萸汤","得汤反剧"],k)
        out.update(time=dict(op="after",event="服吴茱萸汤",scope="course"),time_role="history",
                   basis="第243条食谷欲呕是此前用方所据，得汤反剧时另判上焦。不从服前史推出当下仍见、续用本方或非阳明。")
        args.update(prior_context=["食谷欲呕"],same_course=True)
    elif k=="SH03.11@2":
        require(args["alternatives"]==_DELAYS,k)
        out.update(strength="possible",basis="《伤寒例》今世人或有三种失治经历，没有断言每一病人已经失治。")
    elif k=="SH03.11@3":
        require("醫人又不依次第而治之，則不中病" in it["quote"],k)
        guard([["or",*_DELAYS],"医不依次第"],"又承上文三种失治情形之一，再有医不依次第而治，才说不中病。")
    elif base=="SH12A.8" and n<=2:
        require("始發熱六日，厥反九日而利" in it["quote"],k)
        # 复热日数的解释重举始热和厥期，未重举利。索饼另承凡厥利者。
        if n==1:premise("始热六日",[9,10,12,13],"第332条本发热六日用于复热日数相应和脉数热不罢支。")
        else:premise(["and","厥九日","利"],[12,13],"第332条厥九日而利为本例病程。凡厥利者的预期与索饼支仍按各自条件。")
    return out


def verify(g):
    """读回实际分支。宽读仅在附加规则的副本上试算，不改四组配置。"""
    from global_bridges import schema
    from global_math import freeze
    from global_closure import consequences,accepted
    from global_program import sign,phase,TOPIC,content
    import global_named as named
    read=schema(g["formulae"],g["citations"])
    p=named.program(g,named.rules(g))
    laws=p["laws"]
    codes={freeze(a):i for i,a in enumerate(p["atoms"]) if i}
    def obs(x):
        a,pos=sign(x)
        return codes[a]*(1 if pos else -1)
    def after(event):
        return codes["time",phase(dict(op="after",event=event,scope="course"))]
    def refs(k):
        return [j for j in g["citations"][k]["laws"] if laws[j][2]=="direct" and laws[j][3].get(k)==15]
    def rule(k):
        j,=refs(k)
        return j
    def body(k):return set(laws[rule(k)][0])
    def head(k):return laws[rule(k)][1]
    for base,front,back in (("SH05B.1",_PULSE,[3,4,5]),("SH08B.4",_YANG,[8,9])):
        for i,term in enumerate(front,1):
            k=f"{base}@{i}"
            target=[i+2,5] if base=="SH05B.1" else back
            require(g["citations"][k]["use"]=="parameter" and
                    set(refs(k))=={rule(f"{base}@{t}") for t in target} and
                    all(obs(term) in laws[j][0] for j in refs(k)),k)
    sun=codes["scope","太阳中风"]
    wind=codes["scope","阳明中风"]
    yang=codes["class","SH","阳明"]
    for n,items in ((3,["阳浮"]),(4,["阴弱"]),(5,[*_PULSE,"啬啬恶寒","淅淅恶风","翕翕发热","鼻鸣","干呕"])):
        require(body(f"SH05B.1@{n}")=={sun,*map(obs,items)},"第12条分支")
    for k in ("SH08B.4@8","SH08B.4@9"):
        require(body(k)=={wind,obs("下之"),*map(obs,_YANG)} and read(k)["time_role"]=="result"
                and freeze(p["atoms"][head(k)])[-1]==phase(dict(op="after",event="下",scope="course")),k)
    require(body("JG22.5@1")==body("JG22.5@4")=={yang,*map(obs,_BLOOD)} and
            body("JG22.5@5")==body("JG22.5@6")=={yang,*map(obs,_NEEDLE)},"判热入血室、刺与泻法")
    before={codes["history","same_course",x] for x in (*_BLOOD,"但头汗出")}
    recovery=("JG22.5@7","SH08C.15@4")
    for k in recovery:
        require(body(k)=={yang,*before,after("刺期门"),obs("濈然汗出")},k)
    require(body("SH08E.11@3")=={codes[TOPIC],after("服吴茱萸汤"),codes["history","same_course","食谷欲呕"],
            obs("已得吴茱萸汤"),obs("得汤反剧")},"上焦复诊")
    require(read("SH03.11@2")["strength"]=="possible" and
            {frozenset(laws[j][0]) for j in refs("SH03.11@3")}==
            {frozenset((codes["class","SH","伤寒"],obs(w),obs("医不依次第"))) for w in _DELAYS},"失治分支")
    for i,targets in ((1,(9,10,12,13)),(2,(12,13))):
        k=f"SH12A.8@{i}"
        require(g["citations"][k]["use"]=="parameter" and
                set(refs(k))=={rule(f"SH12A.8@{j}") for j in targets},k)
    for n in (9,10,12,13):
        symptoms=["复热三日","热续在"] if n<=10 else ["利","后三日脉数","热不罢","旦日不愈"]
        require(body(f"SH12A.8@{n}")=={codes["class","SH","伤寒"],obs("始热六日"),obs("厥九日"),
                *map(obs,symptoms)},"第332条各支病程")

    # 只以命名来源实有的证据起算。第187条的系太阴可由同条首项补回。
    cases=[]
    def probe(xs):
        cases.append(list(xs))
        return len(cases)-1
    origins=("SH06C.34@11","SH08B.2@4","SH08E.8@1","SH08E.11@1")
    starts={k:probe(body(k)) for k in (*origins,"SH05A.3@1","SH08B.5@1","SH08E.11@3","SH10.7@1","SH10.9@1")}
    cold=[probe(laws[j][0]) for j in refs("SH05A.4@1")]
    s=starts["SH05A.3@1"]
    y=starts["SH08B.5@1"]
    purge=probe([*cases[y],obs("下之")])
    full=probe([*cases[purge],*map(obs,_YANG)])
    head_sweat=probe([yang,*map(obs,(*_BLOOD,"但头汗出"))])
    prior=probe([yang,*before,obs("濈然汗出")])
    post=probe(body(recovery[0]))
    pulses=[probe(body("SH08E.8@1")|{obs(x)}) for x in ("脉实","脉浮虚")]
    both=probe(body("SH13.5@6")|body("SH13.5@13"))
    active=list(accepted(laws,"joint"))
    live,hits,bad=consequences(laws,active,cases)
    def hit(k,i):return i in hits[rule(k)]
    require(not bad and s in live[sun] and y in live[wind] and
            all(i in live[codes["scope","太阳伤寒"]] and not hit("SH06D.38@1",i) for i in cold),"分经命名")
    require(not any(hit("SH05B.1@"+str(j),s) for j in (3,4,5)) and
            all(hit(k,full) and not hit(k,purge) for k in ("SH08B.4@8","SH08B.4@9")),"本例脉证")
    for k in origins:
        i=starts[k]
        require(i in live[yang] and all(hit(t,i) for t in ("SH08A.4@1","SH08B.8@1",
                *(f"SH08A.8@{n}" for n in range(2,6)))) and not hit("JG22.5@6",i),k)
    for n in range(2,6):
        k=f"SH08E.8@{n}"
        require(body(k)==set(cases[pulses[n%2]]) and not hit(k,starts["SH08E.8@1"]) and
                [hit(k,i) for i in pulses]==[n in (2,4),n in (3,5)],k)
    require(all(hit(k,head_sweat) for k in ("JG22.5@1","JG22.5@5","JG22.5@6")) and
            all(hit(k,post) and not hit(k,prior) and not hit(k,head_sweat) for k in recovery),"针前、针后")
    later=starts["SH08E.11@3"]
    require(hit("SH08E.11@3",later) and later not in live[yang] and not hit("SH08E.11@2",later),"服前史")
    require(hit("SH13.5@6",both) and hit("SH13.5@13",both) and both not in live[yang] and
            both not in live[-yang] and head("SH13.5@6")!=-head("SH13.5@13"),"第384条两诊")
    for k in ("SH10.7@1","SH10.9@1"):
        i=starts[k]
        require(all(hit(f"SH10.3@{n}",i) for n in range(1,6)) and hit("SH10.5@1",i)
                and not hit("SH10.3@6",i) and hit("SH10.9@2",i)==(k=="SH10.9@1"),k)

    # 另试把病名当作本次脉证的充分条件。通说先产生文本判断，另加一步才充当本次实测。
    trial=list(laws)
    def extra(b,h):
        trial.append([list(b),h,"bridge",{"trial":15}])
    def run():
        _,found,err=consequences(trial,[*active,*range(len(laws),len(trial))],cases)
        require(not err,err)
        return found
    links=[]
    for base,terms,label in (("SH05B.1",_PULSE,sun),("SH08B.4",_YANG,wind)):
        for n,term in enumerate(terms,1):
            k=f"{base}@{n}"
            atom=freeze(content(k,read(k)))
            value=codes.setdefault(atom,len(p["atoms"])+len(links))
            extra([label],value)
            links.append((len(trial)-1,value,obs(term),s if label==sun else y))
    for k in recovery:extra(body(k)-{after("刺期门")},head(k))
    wide=run()
    require(all(i in wide[j] for j,_,_,i in links) and
            all(s not in wide[rule(f"SH05B.1@{n}")] for n in (3,4,5)) and
            all(prior in wide[j] for j in (len(trial)-1,len(trial)-2)),"病名通读、未明言已刺")
    for _,value,term,_ in links:extra([value],term)
    measured=run()
    require(all(s in measured[rule(f"SH05B.1@{n}")] for n in (3,4)) and s not in measured[rule("SH05B.1@5")]
            and all(purge in measured[rule(f"SH08B.4@{n}")] for n in (8,9)),"把通说当作本诊实见")
    for x in body("SH05B.1@5")-{sun,*map(obs,_PULSE)}:extra([sun],x)
    require(s in run()[rule("SH05B.1@5")],"第12条全证通读")

