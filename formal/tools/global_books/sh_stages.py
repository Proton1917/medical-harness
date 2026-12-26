"""第181条命名的承接范围，第148条排除与第281至283条归属所指诊次。
只替换有来源的局部前件。沿用底本、既有读法和阴性证据，不据沉默排除病类。"""
from itertools import product
from global_ledger import require
from outline import FORMAL
from .sh_limits import _hit

NAME="SH08A.5@5"
NO="SH07A.45@9"
YES="SH11A.4@2"
HISTORY=["亡津液","胃中干燥"]
SIGNS=["不更衣","内实","大便难"]
FINE=["头汗","微恶寒","手足冷","心下满","不欲食","便硬","脉细"]
PULSE=["阴阳俱紧","反汗出"]
TEXTS="""
769 玉314 太陽病發其汗，若下之亡其津液，胃中乾燥，因轉屬陽明 玉函本未列利小便，保留本地所列三种。
769 康414 因轉屬陽明。不更衣。內實大便難者。此名陽明也。 句读不独断三个分名。
769 辑620 千金翼。衣下。有而字。 仅据辑义转引的校记，未当作亲核千金翼原书。
769 成1073 不更衣，則胃中物不得泄，故為內實。胃無津液，加之蓄熱，大便則難 说明内实便难的相承，不据此强令一切内实皆先失津。
769 鉴814 治之誠當，則邪解而愈矣。如其不當，徒亡津液，致令胃中乾燥 治当与否是进一步的注解，不把治疗史单独当成转属已实现。
769 鉴814 曰不更衣，即太陽陽明脾約是也；曰內實，即正陽陽明胃家實是也；曰大便難，即少陽陽明大便難是也。 把三项分别配证是注家分型，非底本逐句重述第179条。
769 鉴814 即未經汗下，而亦入胃成實也。 允许无汗下史的胃实，故不立所有阳明必须汗下的逆命题。
769 鉴816 有不更衣之陽明病，有內實之陽明病，有大便難之陽明病也。 程应旄分列，未明说任一单项即可确诊。
773 成1077 今得之一日，猶不發熱而惡寒者，即邪未全入腑，尚帶表邪 首日与后来外证分阶段。
644 玉278 脈雖沉緊，不得為少陰 保留紧字。
644 康340 〖注〗（汗出為陽微。假令純陰結。不得復有外證。悉入在裏。此為半在裏半在外也。脈雖沈緊。不得為少陰病。所以然者。陰不得有汗。今頭汗出。故知非少陰也。）【經】可與小柴胡湯。 此电子本分层，不移作本地底本的注文标记。
644 成946 若純陰結，則更無頭汗惡寒之表證。 论头汗与外证，不是凡汗出便非少阴。
644 鉴1282 脈細，當是「脈沉細」，觀本條下文，「脈沉亦在裏也」之「亦」字，自知。脈雖沉緊之「緊」字，當是「細」字。 推校上下两处，不能当成传本明文。
644 辑378 此說亦不必矣。 辑义复述金鉴改细说后不同意必改。
644 辑379 頭汗出。自頸以下無汗。 辑义引本事方另案有明确部位限制，未倒填本条。
644 辑379 予診其脈。沉而緊。 另案不能证明本条阴阳俱紧，也不能证明脉细与沉紧同义。
1014 成1319 邪傳少陰，則氣行於陰而不行於陽，故但欲寐。 提纲叙所举病候。
1016 玉416 若其人小便色白者，為少陰病形悉具 小便白另见，不能作上一句自利而渴的必需项。
1016 成1321 自利不渴者，寒在中焦，屬太陰；此自利而渴，為寒在下焦，屬少陰。 自利的渴与不渴在同次释义下相反。
1018 玉417 病人脈陰陽俱緊，而反汗出，為亡陽，此屬少陰 不加诊日，不加无热。
1018 成1323 脈陰陽俱緊，為少陰傷寒，法當無汗；反汗出者，陽虛不固也 反指所见异于预期，非已证无汗。
1018 鉴1477 今脈緊無熱而反汗出，此屬少陰 无热为注释加项，不从未记发热取得。
1018 辑1017 不發熱而汗自出也。 辑义所引周说支持无热读。
"""


def variants(read):
    """供全表另试的式。仅在本读法内替换所列分项，其他分项保持原式。"""
    f=read(NAME)
    require(f["when"]==["and",*SIGNS] and f["unless"]==["or"],NAME)
    context=dict(f,when=["and",*HISTORY,*SIGNS],args=dict(f["args"],
        history_sources=["SH08A.5@2","SH08A.5@3"],prior_context=list(HISTORY),same_course=True))
    types=dict(f,when=["or",["and","不更衣","脾约"],["and","内实","胃家实"],
               ["and","大便难","曾发汗","曾利小便","胃中燥烦实"]],
               args=dict(f["args"],prior_context=["曾发汗","曾利小便"],same_course=True))
    fine={}
    for i in (1,2,3,8,9,10,11,12):
        k=f"SH07A.45@{i}"
        v=read(k)
        require(v["when"][:8]==["and",*FINE] and ("虽见沉紧" in v["when"])==(i in (9,10)),k)
        # 此处只改脉词，后段不重复另要一次相同的沉细。
        fine[k]=dict(v,when=["and",*FINE[:-1],"沉细",*[x for x in v["when"][8:] if x!="虽见沉紧"]])
    p=read(YES)
    require(p["when"]==["and",*PULSE] and p["unless"]==["or"] and not p["time"],YES)
    cold=dict(p,when=[*p["when"],"无热"])
    return dict(ym_context={NAME:context},ym_subtypes={NAME:types},sy_fine=fine,sy_cold={YES:cold})


def _sources(research):
    from .sh_pulse import ARCHIVE
    titles=dict(ARCHIVE,辑="傷寒論輯義")
    pages={}
    quotes=[]
    for row in TEXTS.strip().splitlines():
        n,ref,q,scope=row.split(" ",3)
        title=titles[ref[0]]
        if title not in pages:
            pages[title]=(FORMAL/".lake"/"tmp"/"library"/(title+".txt")).read_text(encoding="utf-8").splitlines()
        pos=int(ref[1:])
        raw=pages[title][pos-1]
        require(q in raw,(title,pos,q))
        quotes.append(dict(line=int(n),archive=title,archive_line=pos,start=raw.index(q),quote=q,
                           scope=scope,url="https://jicheng.tw/tcm/book/"+title.replace("·","/")+"/index.html"))
    nodes={l["key"]:l for l in research["locations"] if l["batch"].startswith("SH")}
    anchors={}
    for k in ("SH08A.3","SH08A.4","SH08A.5","SH08A.6","SH08A.7","SH08A.8","SH13.5",
              "SH07A.45","SH10.7","SH11A.2","SH11A.3","SH11A.4"):
        anchors[k]={n:nodes[k][n] for n in ("chapter","clause","line","text")}
    cases={c["id"]:c["preferred"] for c in research["readings"] if c["id"] in
           ("SH.765.1","SH.765.2","SH.769.1","SH.771.1")}
    require(len(cases)==4 and "亡津" in cases["SH.769.1"],"181校读")
    return dict(passages=anchors,readings=cases,evidence=quotes)


def _yangming(read,alt):
    transition=read("SH08A.5@4")
    actions=["发汗","下","利小便"]
    require(all(read(f"SH08A.5@{j}")["when"]==["or",*actions] for j in (2,3,4))
            and transition["relation"]=="转属" and transition["subject"][1]=="太阳病","181前文")
    require([read(f"SH08A.3@{j}")["object"][1] for j in range(2,8)]==
            ["脾约","胃家实","发汗","利小便","胃中燥烦实","大便难"],"179分名")
    received,linked,typed=read(NAME),alt["ym_context"][NAME],alt["ym_subtypes"][NAME]
    # 已给前情与本次征候分栏输入。空缺为未知，非明否。比较不同读法实际所需的证据。
    inputs=[]
    for flags in product((False,True),repeat=5):
        prior=[x for x,y in zip(HISTORY,flags[:2]) if y]
        observed=[x for x,y in zip(SIGNS,flags[2:]) if y]
        inputs.append(dict(prior=prior,current=observed,final_clause=_hit(received,observed),
                           same_course=_hit(linked,prior+observed)))
    subtype=[]
    for branch in typed["when"][1:]:
        needed=branch[1:]
        require(_hit(typed,needed) and not _hit(received,needed),"分读支持")
        subtype.append(dict(required=needed,omissions=[_hit(typed,needed[:i]+needed[i+1:])
                                                       for i in range(len(needed))]))
    # 旧表转属、当前命名、跨诊延续分开。对已知上次转属的实例，枚举今次归属。
    course=[]
    review=read("SH13.5@13")
    require(review["mode"]=="否定" and review["time"]["phase"]=="历经后复核","384复核")
    for action in actions:
        require(_hit(transition,[action]),action)
        for carry,observe,reviewed in product((False,True),repeat=3):
            sign=_hit(received,SIGNS if observe else [])
            no=_hit(review,["历经后","不愈"] if reviewed else [])
            allowed=[b for b in (False,True) if (not carry or b) and (not sign or b) and (not no or not b)]
            course.append(dict(prior_action=action,assume_persistence=carry,current_triad=sign,
                               same_review_negative=no,models=allowed))
    # 第183条的预期与第184条的已观察自止区分。
    d=read("SH08A.8@6")
    require(read("SH08A.7@1")["mode"]=="设问" and read("SH08A.7@2")["mode"]=="推测" and
            read("SH08A.6@5")["mode"]=="否定" and read("SH08A.6@5")["object"][1]=="恶寒","182至184")
    stops=[]
    for day,stopped in ((1,None),(2,None),(2,False),(2,True)):
        positive=["始恶寒"]+(["二日自止"] if day==2 and stopped is True else [])
        stops.append(dict(day=day,day_two_observation=stopped if day==2 else None,
                          named=_hit(d,positive)))
    return dict(inputs=inputs,subtypes=subtype,continuation=course,stops=stops,
        scope="前文固定曾有太阳病和一次所列处置，按旧式给出前次转属。延续到现在另设；历经后不愈须实指此次复核。三候与前情不互推。分型试验另合第179条，非三项任一即确诊。")


def _shaoyin(read,alt):
    negative,positive=read(NO),read(YES)
    require(negative["time"]["days"]==[5,6] and negative["subject"][1]=="伤寒" and
            negative["mode"]=="否定" and positive["mode"]=="陈述","148与283")
    require(read("SH11A.4@3")["mode"]=="推测" and read("SH11A.4@1")["object"][1]=="亡阳","283预期")
    # 对每种读法，首组已给六候和两支所需脉证。反汗出另给，不由头汗推出。
    comparisons=[]
    for pn,pp in product(("received","sy_fine"),("received","sy_cold")):
        n=alt[pn][NO] if pn in alt else negative
        p=alt[pp][YES] if pp in alt else positive
        combinations=[]
        for day,same,sweat,cold in product((4,5,6,7),(False,True),(False,True),(None,False,True)):
            prior=n["when"][1:]
            current=["阴阳俱紧"]+(["反汗出"] if sweat else [])+(["无热"] if cold is True else [])
            neg=day in n["time"]["days"] and _hit(n,prior)
            pos=_hit(p,current)
            pairs=[[a,b] for a,b in product((False,True),repeat=2)
                   if not (neg and a) and not (pos and not b) and (not same or a==b)]
            combinations.append([day,same,sweat,cold,neg,pos,pairs[0] if pairs else None])
        comparisons.append(dict(negative_reading=pn,positive_reading=pp,
                                left=n["when"][1:],right=p["when"][1:],trials=combinations))
    require(read("SH11A.2@1")["subject"][1]=="少阴病" and
            read("SH11A.2@2")["object"][1]=="但欲寐","提纲方向")
    case=read("SH11A.3@1")
    form=read("SH11A.3@3")
    require(case["subject"][1]=="少阴病" and form["subject"][1]=="少阴"
            and read("SH10.7@1")["when"]==["and","自利","不渴"],"自利渴与不渴")
    # 第282条原有少阴病者为主体。另试把句首作篇内论题、当作外部新诊条件的读法。
    cases=[]
    for prior,exterior,thirst,white in product((False,True),(False,True),(None,False,True),(False,True)):
        signs=["欲吐不吐","心烦","但欲寐"]
        y=signs+["五六日自利"]+(["五六日自利渴","渴"] if thirst is True else [])+(["小便色白"] if white else [])
        entry=(prior or exterior) and _hit(case,y)
        complete=(prior or entry) and _hit(form,y)
        cases.append(dict(previously_classified=prior,allow_initial_diagnosis=exterior,
            thirst=thirst,urine_white_given=white,affirmed=entry,complete=complete,
            taiyin=_hit(read("SH10.7@1"),["自利"]+(["不渴"] if thirst is False else []))))
    # 四种读法用完全相同的输入重放。第148条前六候、伤寒五六日及第283条两项已给。
    # “沉细”若另解作兼脉可以含“细”，本试验也给齐细，使差别只在紧字和无热。
    shared=[]
    for tight,deep_fine,no_heat in product((False,True),repeat=3):
        evidence=FINE+PULSE+(["虽见沉紧"] if tight else [])+(["沉细"] if deep_fine else [])+(["无热"] if no_heat else [])
        active=[]
        for row in comparisons:
            n=alt.get(row["negative_reading"],{}).get(NO,negative)
            p=alt.get(row["positive_reading"],{}).get(YES,positive)
            active.append([_hit(n,evidence),_hit(p,evidence)])
        shared.append(dict(tight=tight,deep_fine=deep_fine,no_heat_given=no_heat,active=active))
    return dict(comparisons=comparisons,shared=shared,
        comparison_scope="同一第五或第六日给齐伤寒、六候、脉细与阴阳俱紧反汗出。各行另给沉紧、沉细或无热证据，两个脉词是否可兼见未先限制。active 按 comparisons 顺序记录排除与归属的支持。",
        columns=["第148条诊日","同一次少阴判断","另给反汗出","无热证据","排除成立","归属成立","两诊少阴归属的一组补全"],
        review_282=cases,heading_281=dict(terms=[read(f"SH11A.2@{j}")["object"][1] for j in (1,2)],
            reverse_models=[False,True]),
        scope="固定同一患者、伤寒病程与少阴义项。第148条限五六日，第283条未指定日数。两支脉象与头汗、反汗能否同见须另证。第282条固定五六日自利、欲吐不吐、心烦、但欲寐，小便白另决定病形悉具。")


def generate(research,read,overrides):
    alternatives=variants(read)
    require(not set(overrides).intersection(k for branch in alternatives.values() for k in branch),
            "读法已有其他替换，应核叠加次序")
    return dict(sources=_sources(research),variants=alternatives,yangming=_yangming(read,alternatives),
                shaoyin=_shaoyin(read,alternatives),
                boundary="同一病程的历史只对相应时点有效。分支试算不改底本，不由病例名称反推征候，亦不把辑义引例或康平本层次替换本地底本。")


def verify(research,read,overrides,data):
    require(data==generate(research,read,overrides),"阳明少阴阶段结果重放")
    ym=data["yangming"]
    require(sum(a["final_clause"] for a in ym["inputs"])==4 and sum(a["same_course"] for a in ym["inputs"])==1,"第181条")
    require(not any(any(b["omissions"]) for b in ym["subtypes"]),"分型撤证")
    for c in ym["continuation"]:
        require((not c["models"])==(c["same_review_negative"] and
               (c["assume_persistence"] or c["current_triad"])),"转属不能无条件延续")
    require([x["named"] for x in ym["stops"]]==[False,False,False,True],"二日自止和预期")
    for b in data["shaoyin"]["comparisons"]:
        for day,same,sweat,cold,neg,pos,witness in b["trials"]:
            require(neg==(day in (5,6)) and pos==(sweat and (b["positive_reading"]=="received" or cold is True))
                    and (witness is None)==(same and neg and pos),"少阴正反诊次")
    for case in data["shaoyin"]["shared"]:
        a,b,c=case["tight"],case["deep_fine"],case["no_heat_given"]
        require(case["active"]==[[a,True],[a,c],[b,True],[b,c]],"同输入脉词与注家限读")
    for c in data["shaoyin"]["review_282"]:
        require(c["affirmed"]==((c["previously_classified"] or c["allow_initial_diagnosis"]) and c["thirst"] is True)
                and c["complete"]==(c["affirmed"] and c["urine_white_given"])
                and c["taiyin"]==(c["thirst"] is False),"自利及明否")
