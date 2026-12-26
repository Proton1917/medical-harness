"""仲景两书中主体与条件的同指。只在可复核的诊次、部位和题域内使用。"""
from global_ledger import require

BIND={}
CONDITIONS={}
BASIS={}
CLASS_CONDITIONS={f"SH08C.1@{n}":["阳明病"] for n in (11,12,13)}
for key in CLASS_CONDITIONS:
    BASIS[key]="第208条小承气汤及微和、勿令大泄下承本条阳明病。和同条前段共用六经类属，不另设同名症候。"


def _observed(base,positions,word,note):
    for n in positions:
        k=f"{base}@{n}"
        require(k not in BIND,k)
        BIND[k]=word
        BASIS[k]=note


def _scope(base,positions,words,note):
    for n in positions:
        k=f"{base}@{n}"
        require(k not in CONDITIONS,k)
        CONDITIONS[k]=words.split()
        BASIS[k]=BASIS.get(k,"")+note


_observed("SH20.16",(4,5,6),"脉数","辨不可下篇末句重举脉数者，主读取同次明见脉数，禁下与已行下法后的两果分列。成注1792–1793沿本句，金鉴2449另承久数不止有热，窄读另试。不据他位或前次脉数。")
_observed("SH01.30",(7,),"脉迟","辨脉法脉迟尚未可攻，成注82以硬家脉迟为例，1103又以此句解释阳明篇第195条。取当时所诊迟脉，不扩及迟愈和迟发。")
_observed("SH01.27",(1,2),"寸口浮紧","辨脉法寸口脉浮而紧与第108条同位同组。寸浮与关紧分处，或不明脉位的浮紧，不能据此代入。")
_observed("SH08E.31",(1,),"无表里证","第257条与第252条同说无表里证。取明示无证，未记不算明否。发热七八日仍须给，虽脉浮数不作额外必要条件。")
_observed("SH15.12",range(1,6),"厥","辨可发汗篇原句厥、脉紧并见，成注1724亦两者并取。保留本词厥，不把脉厥、厥逆或一处手足冷自动换成厥。后果另要发汗。")
_observed("SH15.18",(7,),"阳虚","辨可发汗篇阳虚不得重发汗，与同句重发汗支的阳虚例外同指。金鉴2313释前汗已多再汗伤阳，不从一次汗多反推已阳虚，不代入胸痹所论阳虚。")
_observed("JG10.68",(1,2),"宿食","第10.24条宿食在上脘与辨可吐篇同句。可接同次已判宿食，尚须给上脘。成注1761另分中下脘，不能从任一宿食推出上脘。")
_observed("JG17B.3",(3,),"下利","第17.26条承本例下利，与本段前两项同取当前所见。少阴负趺阳仍要另证。")
_observed("JG17B.4",(1,),"下利","第17.27条以下利兼微热、渴、脉弱辨今自愈。下利后、尚未下利及曾行下法均不作当前下利。")
_observed("JG17B.5",(1,),"下利","第17.28条下利之脉数微热汗出支与同段脉紧支取同一次下利，脉候不互代。")
_observed("JG17B.6",(1,2,3),"下利","第17.29条本次下利兼脉数而渴，设例不差与后支同一人。设例不作已见事实。")
_observed("JG12B.65",(2,),"形肿","第12.39条加半夏后，水去、呕止、形肿与另两支同例同次。保留遂痹的例外和逆加的假设。")
_observed("JG13.6",(3,4,5),"脉浮","第13.4条取本次明见脉浮，与《伤寒论》第71条四候对读，不能从浮特征补出脉名。")
_observed("JG13.30",(1,),"脉浮","第13.13条脉浮发热者展开为两项同次观察，仍须渴欲饮水和小便不利。未增第223条阳明限定。")

_scope("SH03.13",(1,2),"两感于寒","伤寒例两感于寒而病另说必死。前两项原例外与后支、下文逐日两感同题，保留例外明否。另有病与日次各按原条。")
_scope("SH06C.28",(3,4,5),"太阳未解","第94条整段共用太阳病未解，末句欲下是另一条件。仅有太阳病不等于本次未解。")
_scope("SH06D.10",(4,5),"太阳未解","第106条太阳病不解与第94条同属本病未解。热结膀胱、外不解仍分别取证，不把随后外解已的时点合入。")
_scope("SH06C.34",(10,),"血弱气尽","第97条方支承同段血弱气尽的病机，另有腠理开等明列条件。同名宿因不作本次实测。")
_scope("SH06D.26",(2,),"形作伤寒","第113条两支都承形作伤寒，保留脉不弦紧而弱与被火。不转为已诊伤寒。")
_scope("SH07A.25",(2,3),"病在阳","第141条水法后各支与段首共用病在阳。病在阳不改作第7条发于阳。")
_scope("SH08E.5",(1,),"阳明证","第237条前后同以阳明证为域。喜忘及久瘀血的作用不同，不从病名反推。")
_scope("SH08E.6",(1,2,3),"阳明下后","第238条四项同从阳明病已下起论，成注1209同。尚未下、欲下或宜下不构成已下，燥屎与其在胃另查。")
_scope("SH07B.45",(15,),"亡血者 虚家","第166条瓜蒂散方后并列亡血者、虚家。分别参金匮第16篇与第330条，仍为两个分支。一次脉虚不是虚家。")
_scope("SH06C.40",(9,10),"呕家","小建中汤方后承呕家这一人群。与金匮呕家同指，非本次仅呕一次。")
_scope("SH12B.33",(1,),"热利","第371条热利下重与金匮第17.43条同文。两书都另须下重，不能把下利与热利直接等同。")
_scope("JG09.2",(6,),"阳虚","第9.1条今阳虚知在上焦，后文胸痹心痛所承阳虚也在本段脉义内。《金匮要略心典》434以阳微、阴弦解释，未说明等同汗后阳虚。共同观察另试。")
_scope("JG17B.3",(3,),"少阴负趺阳","第17.26条与第362条同说少阴负趺阳者为顺，成注1587、心典1087均承下利。只取两脉关系，不当成少阴病。")
_scope("JG12A.10",(2,),"留饮","第12.9条留饮同一例，胁下痛引缺盆及咳嗽后转变另列。原读与异读的肯否不改。")
_scope("JG12B.1",(2,),"悬饮","痰饮篇本支与相邻悬饮条同一病类。脉沉、脉弦各要实据，悬饮不能用支饮替代。")
_scope("JG04.15",(5,6),"温疟","疟病篇蜀漆散方后温疟支用本篇病类；不是吴氏温疟的无条件等价，服前时点仍保留。")
_scope("JG14B.10",(9,),"风水","水气病篇越婢汤方后风水加术，与本篇风水同类。邻句恶风另议，不把恶风本身作为风水。")
_scope("JG14B.26",(11,),"黄汗","第14.28条黄汗问答的病类同指。汗色、入水等前件保留，不从汗出推得黄汗。")
_scope("JG20.8",(5,),"妊娠","第20.4条假令妊娠腹中痛，妊娠取本篇所称病者状态。妇人一名不充分。")

# 留在原域的重点例。不同原句即使同词也不据此给另一个诊次的前件。
RETAINED={
    "SH01.34":"迟为无阳以下与浮迟、面热赤战惕、反发热相承，成注104还说当汗不汗。未据一项脉迟套此三果。",
    "SH20.12":"微字与前段微弦的承接未明。上、下部脉微及通体微脉不能互补。",
    "SH01.33":"脉滑是否承趺阳未明。趺阳浮在金匮第14.8条另与数相搏，不能用第247条浮涩支补数。",
    "SH05B.61":"第30、344条厥逆本已是所见。灵枢等书同字主语是否特指其病证，不能由仲景两条决定。",
    "JG19.14":"第19.6条与外台走马汤条心痛已是所见。与胸痹心痛、心中痛及异书特定心痛不作病类替换。",
    "SH07B.16":"本以下之叙先下后痞，不是当前新施下法。同理发汗后、汗出、发汗许可三者分列。",
    "SH08E.8":"先烦热、汗出则解，后如疟日晡发热。一般现诊烦热不能替代先前所述发作。",
    "SH07A.45":"头汗与全身汗、阳微结语境的沉脉与别处不明脉位沉脉均不互补。",
    "JG10.40":"腹痛脉弦紧为本例，不能从一般腹痛反推出兼脉。心下坚大如盘、转筋入腹同样须保留整组。",
    "JG22.2":"妇人中风经水适断的热入血室有独立病程，不能由其他诊断支一律断血必结。",
    "JG16.25":"远近血涉及便与血的同次先后，妊娠下血或药物功效不足以断定相同部位。",
    "SH07A.6":"结胸已能由诊断接入。下之太早系成因说明，不能把本次诊断直接写成施治史。"
}


BASIS["SH12B.24@3"]="第362条少阴负趺阳承本次下利，见成注1587、心典1087。"


def bind(loc,it,out):
    k=it["id"]
    if k=="JG13.30@1":
        require(it["subject"]=="脉浮发热者" and it["conditions"]==["渴欲饮水","小便不利"] and
                "脈浮發熱，渴欲飲水，小便不利者" in it["quote"],k)
        out.update(subject="脉浮",conditions=["发热",*it["conditions"]],guard=["and","发热",*it["conditions"]])
        out.setdefault("bind",{})["source_subject"]=it["subject"]
    if k=="SH12B.24@3":
        require("下利" in loc["text"] and "少陰負趺陽者" in it["quote"],k)
        out.update(conditions=["下利"],guard=["and","下利"],
                   basis="第362条少阴负趺阳承本次下利。成注1587及《金匮要略心典》1087均明言下利，未另要求先灸。")
    if k in ("JG10.68@1","JG10.68@2"):
        require("宿食在上脘" in loc["text"] and it["conditions"]==["在上脘"],k)
        out.update(conditions=["上脘"],guard=["and","上脘"],basis=BASIS[k])
    return out

def verify(g,research):
    """复核生效分支，补足和逐撤只问指定来源。共用阳虚是另设的转用假设。"""
    from global_math import freeze
    from global_program import norm,sign
    from global_closure import consequences
    p=g["program"];refs=g["citations"];laws=p["laws"]
    codes={freeze(a):i for i,a in enumerate(p["atoms"]) if i}
    def token(a):
        require(a in codes,("未落实的同指",a))
        return codes[a]
    def obs(name):
        a,positive=sign(name)
        require(positive,name)
        return token(a)
    def domain(name):return token(("scope",norm(name)))
    def read(k):return g["formulae"][refs[k]["formula"]]
    def ids(k):
        return [j for j in refs[k].get("laws",()) if laws[j][2]=="direct" and laws[j][3].get(k)]
    def one(k):
        js=ids(k)
        require(len(js)==1 and laws[js[0]][3][k]==15,k)
        return js[0]
    def body(k):return set(laws[one(k)][0])
    locations={l["key"]:l for l in research["locations"]}
    keys=set(BIND)|set(CONDITIONS)|set(CLASS_CONDITIONS)
    require(keys<=set(BASIS) and all(BASIS[k] for k in keys),"仲景同指依据")
    watched=set()
    for k in sorted(keys|{"SH12B.24@3"}):
        base,n=k.split("@")
        l=locations[base]
        it=l["items"][int(n)-1]
        require(it["id"]==k and it["quote"] and l["text"][it["start"]:it["end"]]==it["quote"],k)
        js=ids(k)
        if k=="JG17B.6@2":
            from global_program import selector
            require(not js and refs[k]["use"]=="example" and read(k)["mode"]=="设例" and
                    selector(k,read(k))==("observed","下利"),("下利假设误作断言或另换主体",k))
            continue
        require(js and all(any(laws[j][3][k]&bit for j in js) for bit in (1,2,4,8)),k)
        watched.update(j for j in js if laws[j][3][k]&4)
        if k in BIND:
            w=BIND[k]
            old=read(k)["args"].get("source_subject",w)
            require(w==read(k)["subject"][1] and old==it["subject"] and
                    all(obs(w) in laws[j][0] for j in js),(k,w))
        if k in CLASS_CONDITIONS:
            require("阳明病" in it["conditions"] and token(("class","SH","阳明")) in body(k),k)
        for w in CONDITIONS.get(k,()):
            x=domain(w)
            if k in ("SH03.13@1","SH03.13@2"):x=-x
            if k=="SH07B.45@15":
                require(len(js)==2 and sum(x in laws[j][0] for j in js)==1,(k,w))
            else:require(all(x in laws[j][0] for j in js),(k,w))
    require(body("SH20.16@4")=={obs("脉数")} and
            body("SH20.16@5")==body("SH20.16@6")=={obs("脉数"),obs("下之")},"脉数禁下与下后诸果")
    require(body("SH01.30@7")=={obs("脉迟")} and
            all(obs("脉迟") not in body(f"SH01.34@{n}") for n in (5,6,7)),"迟脉另例")
    require(body("SH08E.31@1")=={obs("无表里证"),obs("发热七八日")},"第257条明示无证")
    common={obs("脉浮"),-obs("小便利")}
    four=common|{obs("微热"),obs("消渴")}
    require(all(body(f"JG13.6@{n}")==four for n in (3,4,5)) and
            body("SH06B.44@3")==four|{token(("class","SH","太阳")),obs("发汗后")} and
            body("JG13.30@1")==common|{obs("发热"),obs("渴欲饮水")},"两书五苓散与猪苓汤所见")
    require(all(refs[f"JG13.6@{n}"]["use"]=="parameter" and set(ids(f"JG13.6@{n}"))==
                {one(f"JG13.6@{j}") for j in (3,4,5)} for n in (1,2)),"方证条件误当成脉浮者的必有表现")
    require(body("SH06C.28@6")=={domain("太阳未解"),obs("欲下")} and
            body("SH08E.6@4")=={domain("阳明下后"),obs("有燥屎")},"欲下与已经下过")
    require(body("SH12B.24@3")==body("JG17B.3@3")=={domain("少阴负趺阳"),obs("下利")},"两处脉的胜负")
    require(body("JG10.68@1")==body("JG10.68@2")=={obs("宿食"),obs("上脘")}<=body("SH17.11@1"),"宿食与上脘")
    require(body("JG17B.30@1")=={domain("热利"),obs("下重")}<=body("SH12B.33@1"),"热利下重")
    require(obs("心痛") in body("JG19.14@5")&body("JG10.62@3") and
            obs("厥逆") in body("SH05B.61@18")&body("SH12A.23@1"),"心痛、厥逆保留原观察")
    checks=[(j,x,[a for a in laws[j][0] if a!=x]) for j in sorted(watched) for x in [None,*laws[j][0]]]
    _,hit,bad=consequences(laws,sorted(watched),[t for _,_,t in checks])
    require(not bad and all((i in hit[j])==(x is None) for i,(j,x,_) in enumerate(checks)),"同指后撤项")
    # 明否不能据缺证补足。区分原两段；再单独试“同人同一时点，两段阳虚同义”。
    y=obs("阳虚");chest=domain("阳虚")
    retry,ban,upper,mechanism=map(one,("SH15.18@5","SH15.18@7","JG09.2@5","JG09.2@6"))
    require(y!=chest and -y in laws[retry][0] and laws[ban][0]==[y] and laws[upper][0]==[chest]
            and chest in laws[mechanism][0],"阳虚两处范围")
    other=set(laws[retry][0])-{-y}
    cases=[[],[y],[chest],[*other,-y],[*other,-y,chest],[*other]]
    rules=[retry,ban,upper,mechanism]
    _,live,errors=consequences(laws,rules,cases)
    require(not errors and live[retry]=={3,4} and live[ban]=={1} and live[upper]=={2,4}
            and not live[mechanism],"无凭不在两种阳虚之间传递")
    trial=[*laws,[[chest],y,"bridge",{}],[[y],chest,"bridge",{}]]
    _,shared,errors=consequences(trial,[*rules,len(laws),len(laws)+1],cases)
    require(shared[ban]==shared[upper]=={1,2,4} and set(errors)=={4} and not shared[mechanism],
            "共同观察须另给同义前提，胸痹心痛仍须独立给出")
    return dict(items=len(keys|{"SH12B.24@3"}),branches=len(watched),omissions=len(checks)-len(watched),
                shared=len(cases))

