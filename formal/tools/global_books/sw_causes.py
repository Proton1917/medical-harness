"""《素问》进入条件反证的分项。裁读以原句、问答和注家所限为准，不改主程序。"""
from itertools import product
from global_ledger import require

# 位置、主语、用词、语气、所涉判断、读法。左列只供回指，不生成新谓词。
_ROWS={
 "SW17.39@5":("平人","病","否定","平人",
    "平人者不病也。只否定本次平人所指的现病。下一句以医者不病平息调病人，不可把医者不病移给受诊者。"),
 "SW62.46@4":("人","平人","陈述","平人",
    "阴阳匀平、九候若一，命曰平人。依直解以充形承阴阳匀平。只由本次条件齐备到平人，再用平人者不病，不由某一脉平或未见疾病反推。"),
 "SW03.14@6":("人","必温病","陈述","冬春",
    "生气通天论论四时所伤。冬伤于寒是前件，必字为次春的必要预期。不从春温反推冬伤寒。"),
 "SW05.10@24":("人","必温病","陈述","冬春",
    "阴阳应象大论以故曰复引。与生气通天论同一有向规则，有两处书证，不能据此算两例独立发病。"),
 "SW03.22@2":("人","温病","否定","冬春",
    "金匮真言论承前冬不按蹻，王注以冬藏精、次春无温病释之。原句没有宣告同冬伤寒与藏精不能并见。"),
 "SW21.42@4":("咸","血","陈述","五走",
    "宣明五气以咸走血接血病无多食咸。五味论同向，九针论咸走骨。所走、所入和饮食数量分开。"),
 "SW21.42@6":("苦","骨","陈述","五走",
    "苦走骨接骨病无多食苦。五味论亦从苦入下脘解释走骨，九针论则苦走血。同一味只能走一处是额外限制。"),
 "SW21.51@6":("厥阴","多血少气","陈述","血气常数",
    "血气形志与九针论同作血多气少，五音五味血少气多。只强合厥阴任一分量即可见异，不能用少阴异文消除。"),
 "SW21.51@7":("太阴","多气少血","陈述","血气常数",
    "血气形志太阴血少气多，与本篇末出气恶血相应。灵枢两篇太阴均血多气少。两列顺序依血、气读，保留篇别。"),
 "SW31.21@6":("心热病","头痛","陈述","心热争",
    "头痛在心热争段，与面赤、无汗同列。若用于上焦第三条，头痛只是其中一项，另需身热自汗等。同刻自汗与此段无汗须先核相容。"),
 "SW31.21@7":("心热病","面赤","陈述","心热争",
    "面赤不推出目赤或目白。上焦第七条用面赤尚需大汗、脉浮洪等。只借面赤而忽略同次无汗，会错接一组前提。"),
 "SW31.21@8":("心热病","无汗","陈述","心热争",
    "本项陈述的无汗是对当前汗出的明确否定。丙丁大汗是另有日次的预期。不可把无汗读成禁止发汗。"),
 "SW31.23@10":("肺热病","汗出寒","陈述","汗出所见",
    "肺热争时汗出而寒。只取其中的汗出，未据寒字断恶寒，也不能把热争移作心热争。"),
 "SW31.48@3":("肾风","汗出","陈述","汗出所见",
    "其至何如承肾风例，须已见气至。前句不当刺而刺后五日其气必至是另项预期，未据预期提前记汗出。"),
 "SW42.13@3":("漏风","汗出","陈述","汗出所见",
    "食则汗出限于进食所指当次，未明程度。或多汗、甚则身汗及下文泄风均不可一概并入。"),
 "SW60.21@3":("积水","胕肿","陈述","胕肿",
    "承肾聚水之问，上下溢于皮肤才说胕肿。不能因同见胕肿便改判皮水，或直接推出当发其汗。"),
 "SW19.31@1":("脾脉","可见","否定","诊察",
    "承脾脉孤藏、灌四旁之问。善时不单独显出脾候，不能据此断无脉或未诊。"),
 "SW19.31@2":("脾脉","可见","陈述","诊察",
    "恶时有候可辨，下文举来如水流为太过、如鸟喙为不及。须同一脾候同刻兼善恶才会正反同出。"),
 "SW63.12@6":("手阳明络客邪耳聋","刺","禁","刺",
    "手阳明络客邪，全不闻。上文时不闻音、末句耳中生风是别支。禁此耳病之刺，跨到治痹或下利须证禁令也及彼次刺。"),
 "SW63.13@2":("往来无定处之痹","刺","宜","刺",
    "痹在分肉间，往来无常处，痛时取之。下文随月数、气盛衰、左右及已否而变。与前段耳聋同人也未必同病所。"),
 "SW05.34@1":("病始起","刺","可","刺",
    "承诊色脉、辨病所的问答，取初起可刺。与既盛待衰分时。把一般许可用到有专禁的当下病所，要再认定许可仍然适用。"),
 "SW65.13@3":("病传","刺","可","病传",
    "间一藏而止或间至三四藏，与上文以次相传不可刺相对。须在同一传变路径上辨次序，不凭所涉脏数反推可刺。"),
 "SW60.16@8":("伤食","灸","宜","灸",
    "承灸寒热之法。王注和《类经》联系伤食发寒热，旧分项只列伤食。不已后才另视经、刺俞并用药。"),
 "SW21.53@2":("形乐志苦","灸刺","宜","灸刺",
    "五形志中形乐志苦的一支，病生于脉。以治脉病的灸刺来治息积，须另证两病所与处置同指。"),
 "SW46.36@3":("息积","灸刺","禁","灸刺",
    "问胁下满、气逆二三岁不已，答息积不妨食。王注分论灸、刺之害，合词投影只与同词比较，未穷尽分禁两法的读法。"),
 "SW62.12@2":("神有余","出血","宜","出血",
    "神有余，泻其小络之血，另明勿深斥、无中大经。若与神不足同给，须先查是否把同一神气同刻判成相反盛衰。"),
 "SW62.12@9":("神不足","出血","禁","出血",
    "神不足，视虚络、按而致之、刺而利之而无出血。禁此虚络出血，不能据此禁刺或自动禁另一盛经出血。"),
 "SW62.18@3":("气有余","出血","禁","出血",
    "气有余，泻经隧而无伤经、无出血、无泄气。此支正是泻不等于出血的例子。"),
 "SW62.24@2":("血有余","出血","宜","出血",
    "血有余，泻其盛经而出其血。下文血不足另有留针及无令血泄，不能把血有余改作气有余。"),
 "SW71A.23@57":("阳明司天","汗","宜","汗",
    "阳明司天的岁治总说。汙据校读取汗，与清、散并列，另有寒热轻重、多少及有假反之。司天不标患者的阳明病。"),
 "SW31.6@16":("伤寒","汗","可","汗",
    "三阳经络皆受病，且未入藏。两项各须明给。与《伤寒例第三》未入府有别，不能只凭第三日接入。"),
 "SW31.9@2":("热病","汗","可","汗",
    "答热病各通其藏脉，未满三日可汗。满三日另说可泄，不能倒成禁汗。王注按表里大体解释日数，脉证仍可改变判断。"),
 "SW70B.31@10":("气反","吐","可","列法",
    "气反段六法之一。《类经》举上实宜吐。不能由气反概授吐法，更不能将已有呕吐当作许可。"),
 "SW70B.31@11":("气反","下","可","列法",
    "《类经》举下实宜下。前句病在上取之下是取处，不能用来补本次下法的依据。"),
 "SW70B.31@13":("气反","泻","可","列法",
    "补泻对举，《类经》分正不足和邪有余。久新同法未消去盛虚缓急，与五夺禁泻还须对齐所泻之气与手段。"),
 "SW74D.10@25":("方治","下","可","列法",
    "答方制大小及所治。上之下之等多法以适事为故收束。须证本证适于下，不能拿可制方替代具体适应条件。"),
 "SW03.9@5":("隔者","泻","宜","泻",
    "承阳气畜积。王注以三阳郁结不通释隔，《集注》以隔拒其邪释之。二说所泻对象仍须另辨，均未给同一针法。"),
 "SW19.69@2":("实","泻","宜","泻",
    "三部九候，先度形之肥瘦，以调气之虚实。实指所候之气，另说先去其血而后调，未言凡形肥均实。"),
 "SW42.66@16":("盛","泻","宜","泻",
    "承六经脉之厥状，分盛、虚、不盛不虚。若以《灵枢·脉度》的盛补此盛，须另证同经同候，不可仅凭盛字通用。"),
 "SW12.4@12":("东方痈疡","砭石","宜","砭石",
    "问一病治各不同，答东方地势、饮食及疏理所生痈疡。须证本次膝疵痈也属此例且部位、用石之法相同。"),
 "SW74D.31@9":("盛者","汗或下","可","分治",
    "承病之中外，先别阴阳、定中外，再分微、其次、盛，末言随其攸利。两法并列有据，任一盛证必在二者中择法则未证。"),
}
# 同一类对读的实际另一端。只作举证，完整反证路径由总表给出。
_GROUPS={
 "平人":(["SW17.39@5","SW17.39@6","SW62.46@4","SW19.78@1","LS08.8@21","NJ14.9@2",
        "NJ14.23@9","NJ14.25@9","NJ14.27@9","NJ14.29@9","SH02.7@1","SH02.7@2"],
    "仅在同一受诊者同刻且病字同指当前有病时，才比较不病与有病。形肉已脱虽九候调仍有不良预期。"
    "难经诸脉的明断与伤寒论持脉时欠、呻须各给本条诊察条件，不能用来诊者的身份补齐现病。"),
 "冬春":(["SW03.21","SW03.14@6","SW03.22@2","SW05.10@24","WB00B.4@4","WB00B.7@2","WB00B.8@11"],
    "同人、同一冬春病程，冬伤寒且冬藏精，并将春必温病落实为春病温，才与春不病温相反。吴氏惟藏精者足以避之另为例外读法，不回改素问。"),
 "五走":(["SW21.42@5","SW21.42@7","LS60.18@5","LS60.18@9","LS60.20@13","LS60.22@7","LS78.7@43","LS78.7@44"],
    "仅在三篇所走同义且每味至多走一处的试设下相斥。保留多值关系可同时记录两种去向。九针论五裁也分列血禁苦、骨禁咸。"),
 "血气常数":(["SW21.54","LS64.23@10","LS64.23@12","LS78.8@7","LS78.8@8","LS78.8@9","LS78.8@10"],
    "所比是各篇分别记载的经脉常数，并非同一患者的测量值。全篇同一分量取同值才强合。篇内分列及术语互换不自行产生矛盾。"),
 "心热争":(["SW31.21@6","SW31.21@7","SW31.21@8","SW31.21@10","WB01A.10@1","WB01B.9@1","SH07C.2@1"],
    "同一人、同一次、同一范围所见。若自汗、大汗各自足以判汗出，则两种取用都与本支无汗相斥。伤寒论第170条禁用白虎汤另需伤寒、脉浮、发热、表不解。"),
 "汗出所见":(["SW31.21@8","SW31.23@10","SW31.46@2","SW31.48@3","SW42.13@3","SH08C.1@4","SH06A.20@1"],
    "三处汗出都不能倒推出病名、发汗经过或许可。用于第208条喘还需阳明病、脉迟、不恶寒。第36条不可下另外要求太阳阳明合病、喘及胸满。"),
 "胕肿":(["SW60.20","SW60.21@4","JG14A.2@15","SH07A.33@4"],
    "金匮皮水除胕肿，还需脉浮、按之没指、不恶风、腹如鼓、不渴，另核同篇例外。与第142条慎不可发汗比较，须同次处置且太阳少阳并病等条件也齐。"),
 "诊察":(["SW19.30","SW19.33"],"同一次诊察、同一层面，善恶若按正常与失常分读，前件已不能同给。异时可一善一恶。"),
 "刺":(["LS19.42@3","SH11B.23@1"],"耳痛有脓或干耵聍且耳无闻，与少阴下利便脓血各有病所。同病者可有多处病，须另给同一刺法、同一次所治。"),
 "病传":(["SW65.13@2","LS19.37@90"],"热病九禁中老人或婴儿、热而腹满与间传是不同判断。须证同次病例兼具两边输入且一般许可及于该禁例。"),
 "灸":(["SW60.14","SW60.16@9","SH06D.29@1","LS08.8@34"],"伤食本身未证微数脉或阴阳俱不足。要把灸与禁灸同给，先要同次同法，再给两边完整病候。"),
 "灸刺":(["SW46.35","SW46.36@1","SW46.36@2"],"同一次治同一病所且一般取法在禁例仍成立，才比较宜与禁。导引服药及药不能独治另记。"),
 "出血":(["SW62.10","SW62.16","SW62.22","LS04.8@12","LS04.30@16"],"神、气、血分别辨有余不足。不同方面可并见。大脉、关刺另有限制，须同一经络、同一次刺及同一出血要求才比较。"),
 "汗":(["SH03.14@18","WB01A.13@4"],"《温病条辨》注称忌汗而又说解肌得微汗。须同一患者同一阶段，古籍所许确为此处所禁的发汗法，不能拿自汗或解肌后的微汗作证。"),
 "列法":(["SW70B.31@14","SH09.3@1","SH09.3@2","LS60.9@7"],"久新同法是新久两端均须辨证。少阳中风兼两耳无闻、目赤、胸中满而烦另禁吐下。列为可选治法尚未证明对该例有许可。"),
 "泻":(["LS15.8@33","LS60.7@4","LS60.9@7"],"《五禁》指不可夺者并列五夺。须明给所夺及其先后，同一所泻对象与手段，不把泻一律换成攻下。"),
 "砭石":(["LS81.3@92"],"《痈疽》膝疵痈有形大、色不变、寒热、坚如石的描述，明言勿石。若一般宜砭确及此例且同法才相反，不能反推一切痈疡禁石。"),
 "分治":(["SW74D.30","SW74D.31@2","SW74D.31@8","SW74D.31@11","WB01A.13@4","SH06A.20@1"],"温病忌汗与太阳阳明合病兼喘胸满不可下，须在同一处置时两禁都及于本例，且本例必须至少有一法获许，才使两法皆不可用成为反证。"),
}

# 以下为校案短引之外的注文，必要时区分同一注家复引经句与所举病例。
_WANG="重廣補注黃帝內經素問"
_LEI="類經"
_WITNESSES=[
 ("平人",_LEI,"调经论","九候若一，則陰陽和，血氣勻，身安無病，故曰平人。"),
 ("平人","黃帝素問直解","调经论","陰陽勻平，則血氣調和，以充其形，既充其形，則形身之三部九候，上下若一，命曰平人。"),
 ("冬春",_WANG,"金匮真言论","此正謂冬不按蹻則精氣伏藏，以陽不妄升，故春無溫病。"),
 ("冬春",_WANG,"阴阳应象大论","不即病者，寒毒藏於肌膚，至春變為溫病，至夏變為暑病，故養生者必慎傷於邪也。"),
 ("血气常数",_LEI,"经络类二十·十二经血气表里","又如九針論諸經與此皆同，惟太陰一經云多血少氣，與此相反。"),
 ("心热争",_LEI,"疾病四十四·五脏热病刺法","汗為心液，心熱則液亡，故無汗。"),
 ("汗出所见",_LEI,"疾病四十四·五脏热病刺法","熱邪在肺，則皮毛不斂，故汗出而寒。"),
 ("汗出所见",_LEI,"风论","食入於陰，長氣於陽，故食則汗出。"),
 ("诊察","黃帝素問直解","玉机真藏论","脾脈之善，在於各臟，故善者不可得見，脾脈不濡，則諸臟有太過不及，故惡者可見。"),
 ("刺",_WANG,"阴阳应象大论","病盛取之，毀傷真氣，故其盛者，必可待衰。"),
 ("灸",_WANG,"骨空论","傷食為病亦發寒熱，故灸。"),
 ("灸",_LEI,"骨空论","傷食而發寒熱者，如上法求陽明經穴灸之。"),
 ("灸刺",_LEI,"血气形志","脈病者當治經絡，故當隨其宜而灸刺之。"),
 ("灸刺",_WANG,"奇病论","灸之則火熱內爍，氣化為風，刺之則必寫其經，轉成虛敗，故不可灸刺。"),
 ("出血",_WANG,"调经论","邪入小絡，故可寫其小絡之脈，出其血，勿深推鍼，鍼深則傷肉也，"),
 ("出血",_WANG,"调经论","鍼寫若傷其經，則血出而榮氣泄脫，故不欲出血，泄氣但寫其衛氣而已。"),
 ("汗",_WANG,"热论","由此則雖日過多，但有表證，而脈大浮數，猶宜發汗，日數雖少，即有裏證，而脈沉細數，猶宜下之，正應隨脈證以汗下之。"),
 ("列法",_WANG,"五常政大论","量氣盛虛而行其法，病之新久，無異道也。"),
 ("列法",_LEI,"五常政大论","消以去滯，削以攻堅，上實者宜吐，下實者宜下，補因正之不足，瀉因邪之有餘；但此中用有緩急，治有先後，而病之久新同其法也。"),
 ("列法",_WANG,"至真要大论","量病證候，適事用之。"),
 ("泻",_WANG,"生气通天论","言三陽畜積，怫結不通，不急寫之亦病而死，"),
 ("泻","黃帝內經素問集註","生气通天论","以隔拒其邪。勿使其傳化。隔者當瀉卻其邪。"),
 ("砭石",_LEI,"异法方宜论","東方之民疏理而癰瘍，其病在肌表，故用砭石，砭石者其治在淺。"),
 ("分治",_WANG,"至真要大论","甚寒之氣，則下奪之，奪之不已則逆折之，折之不盡則求其屬以衰之。"),
 ("分治",_WANG,"至真要大论","甚熱之氣，則汗發之，發不盡則逆制之，制之不盡則求其屬以衰之，故曰：『汗之下之。』"),
 ("分治",_LEI,"至真要大论","盛者奪之，謂邪之甚者當攻而取之，如甚於外者汗之，甚於內者下之。"),
 ("分治","黃帝素問直解","至真要大论","邪氣盛者闢奪之，或汗之，或下之，或寒熱溫涼，衰之以屬，逆治從治，各隨其所利而行之，"),
]
_TITLES={_WANG:"重广补注黄帝内经素问",_LEI:"类经","黃帝素問直解":"黄帝素问直解","黃帝內經素問集註":"黄帝内经素问集注"}


def entries():
    for group,src,part,q in _WITNESSES:
        yield dict(scope="sw_causes",group=group,archive=src,title=_TITLES[src],section=part,
                   evidence="注文",quote=q,url="https://jicheng.tw/tcm/book/"+src+"/index.html")
    yield dict(scope="sw_causes",group="五走",archive="黃帝內經太素",title="黄帝内经太素",section="调食",
               quote="此文言苦走血，咸走骨，皆左右異",evidence="注文",
               url="https://jicheng.tw/tcm/book/黃帝內經太素/index.html")


def _sweat(read):
    # 给定同次病者，两条分支的入口均满足。独立切换是否同一汗候与是否接受单向蕴含。
    results=[]
    for source,target,term in [("SW31.21@6","WB01A.10@1","自汗"),("SW31.21@7","WB01B.9@1","大汗")]:
        f=read(target)
        shared=read(source)["object"][1]
        require(term in f["when"] and shared in f["when"],target)
        cases=[]
        for same,transfer in product((False,True),repeat=2):
            models=[[x,y] for x,y in product((False,True),repeat=2)
                    if not x and (not transfer or y) and (not same or x==y)]
            cases.append(dict(same=same,transfer=transfer,models=models))
        results.append(dict(source=source,negative="SW31.21@8",other=target,shared=shared,term=term,
                            other_subject=f["subject"][1],requires=f["when"],unless=f["unless"],trials=cases))
    return dict(cases=results,columns=["心热争时汗出","另一条所指时汗出"],
                reverse=[dict(sweat=True,spontaneous=False,profuse=False)],
                scope="在心热争的无汗与另一条的自汗或大汗都已给定时，若所指汗候同人同刻同范围且单向推出汗出，"
                      "则输入先相斥。未接这一步只表明逻辑中缺少联系。单给汗出时可不属自汗也不是大汗。")


def _comparisons(read):
    # 对齐只说明这两个位置可以比较，不改各篇。另列吴氏例外读法。
    winter=[]
    for common,transfer,exception in product((False,True),repeat=3):
        models=[[a,b] for a,b in product((False,True),repeat=2)
                if (a or (common and exception)) and not b and (not (common and transfer and a) or b)]
        winter.append(dict(same_course_winter=common,transfer=transfer,exception=exception,models=models))
    paths={}
    for taste,refs in [("咸",["SW21.42@4","LS60.18@5","LS78.7@44"]),
                        ("苦",["SW21.42@6","LS60.18@9","LS78.7@43"])]:
        require(all(read(k)["subject"][1]==taste and read(k)["relation"]=="走" for k in refs),taste)
        row=[read(k)["object"][1] for k in refs]
        paths[taste]=dict(sources=refs,values=row,relation=list(dict.fromkeys(row)),single=len(set(row))==1)
    amounts={}
    for ch,a,b,c,d in [("厥阴","SW21.51@6","LS64.23@12","LS78.8@9","LS78.8@10"),
                       ("太阴","SW21.51@7","LS64.23@10","LS78.8@7","LS78.8@8")]:
        require(all(read(k)["args"]["channel"]==ch for k in (a,b,c,d)),ch)
        values=[[read(x)["args"]["blood_high"],read(y)["args"]["qi_high"]] for x,y in ((a,a),(b,b),(c,d))]
        amounts[ch]=dict(sources=[[a],[b],[c,d]],values=values,
                         same_columns=[len(set(col))==1 for col in zip(*values)])
    return dict(winter=winter,paths=paths,amounts=amounts,
        readings=["SWA.82","SW.518.amounts","LSC.2733.1","LSC.2848.3","LSC.2849.1"],
        scope="冬伤寒及冬藏精各给一人次，分别记次春必温病、次春病温。同一人同一冬春病程且采用吴氏所加例外时，才试撤前项必然要求。"
              "五走依宣明五气、五味论、九针论排序。常数依血气形志、五音五味、九针论排序，每对依次为血多、气多。")


def _choice():
    # 给齐各读本身的输入。禁令指已另证可用于同次处置的禁令，第三列只试另有适法。
    readings=[
        ("两法中至少一法获许",["盛者","本次限取汗下两法"],[0,1]),
        ("底本字面",["汗者"],[1]),
        ("王注热例",["甚热"],[0]),("王注寒例",["甚寒"],[1]),
        ("类经外例",["甚于外"],[0]),("类经内例",["甚于内"],[1]),
        ("直解另有适法",["邪气盛","另有适法"],[0,1,2]),
    ]
    trials=[]
    for name,needs,options in readings:
        for sweat,purge in product((False,True),repeat=2):
            models=[list(flags) for flags in product((False,True),repeat=3)
                    if any(flags[n] for n in options)
                    and not (sweat and flags[0] or purge and flags[1])]
            trials.append(dict(reading=name,needs=needs,ban=[sweat,purge],models=models))
    return dict(columns=["汗","下","其他适法"],shared=["已辨阴阳","已定中外"],
                scope="各读分别设例，不把不同注家相加。只比较许可，未选的法可另有根据。禁令以同一次、同义为限。"
                      "若只见盛而未定所利，不能由两法之列要求此次至少许可一法。",trials=trials)


def generate(research,read,overrides):
    from .sw import _TREATMENT_SCOPE
    keys={k.split("@")[0] for k in _ROWS}
    keys.update(k.split("@")[0] for k in _TREATMENT_SCOPE)
    keys.update(k.split("@")[0] for refs,_ in _GROUPS.values() for k in refs)
    loc={p["key"]:p for p in research["locations"] if p["key"] in keys}
    cases={a["id"]:a for a in research["readings"] if a["id"] in
           ("SWB.1286.a","SWB.1327.a","SWB.1649.a","SWB.1988.a","SWA.82","SW.518.amounts")}
    def cite(k):
        base,_,idx=k.partition("@")
        l=loc[base]
        result=dict(book=l["book"],chapter=l["chapter"],clause=l["clause"],line=l["line"])
        if idx:
            i=l["items"][int(idx)-1]
            require(i["id"]==k and i["quote"]==l["text"][i["start"]:i["end"]],k)
            result.update(quote=i["quote"],layer=i["layer"],speaker=i["speaker"])
        else:
            result["quote"]=l["text"]
        return result
    items={}
    for k,(subject,target,mode,group,note) in _ROWS.items():
        f=read(k)
        expected={"否定":"actual","陈述":"actual","宜":"advised","可":"permitted","禁":"forbidden"}[mode]
        if k in ("SW03.14@6","SW05.10@24"):expected="necessary"
        if group=="血气常数":expected="typical"
        require([f["subject"][1],f["object"][1],f["mode"]]==[subject,target,mode] and
                f["unless"]==["or"] and f["strength"]==expected,k)
        items[k]=dict(**cite(k),subject=subject,target=target,mode=mode,group=group,scope=note,
                      predicate=f["predicate"],strength=expected,time_role=f["time_role"],
                      when=f["when"],time=f["time"],readings=[a for a,v in cases.items()
                      if any(k in h["items"] for h in v["anchor_hits"])])
    trials={}
    for k,(extra,basis) in _TREATMENT_SCOPE.items():
        base,n=k.split("@")
        i=loc[base]["items"][int(n)-1]
        f=read(k)
        require(f["when"]==["and",*i["conditions"],*extra],k)
        tests=[]
        for omit in [None,*extra]:
            given=i["conditions"]+[x for x in extra if x!=omit]
            tests.append(dict(omit=omit,prior=set(i["conditions"])<=set(given),
                              adopted=set(f["when"][1:])<=set(given)))
        trials[k]=dict(**cite(k),subject=f["subject"][1],prior=i["conditions"],adopted=f["when"][1:],
                       basis=basis,tests=tests)
    return dict(items=items,scope_trials=trials,sweat=_sweat(read),comparisons=_comparisons(read),
                groups={g:dict(comparison=note,refs={k:cite(k) for k in refs})
                for g,(refs,note) in _GROUPS.items()},sources=list(entries()),choice=_choice(),
                scope="同人可兼多类。先验两套输入是否可并见，再验同一次观察、同一所治与同法。一般许可与具体禁令都及于本例才相斥。"
                      "对读列举代表条文。未列禁忌不视为许可，未证明宜法已实施或有效。")


def verify(research,read,overrides,data):
    require(data==generate(research,read,overrides),"素问条件反证裁读")
    items=data["items"]
    require(len(items)==41 and set(data["groups"])=={i["group"] for i in items.values()},"素问分项")
    require(items["SW62.46@4"]["when"]==["and","阴阳匀平","九候若一"] and
            items["SW17.39@5"]["when"]==["and"] and items["SW17.39@5"]["mode"]=="否定","现病与平人")
    for k,term in [("SW03.14@6","冬伤寒"),("SW05.10@24","冬伤寒"),("SW03.22@2","冬藏精")]:
        x=items[k]
        require(x["time_role"]=="result" and x["when"]==["and",term] and
                x["time"]==dict(op="season",season="spring",allowed=["春"],scope="course",after="winter"),k)
    a=data["comparisons"]
    require([x["models"] for x in a["winter"]][-2:]==[[],[[False,False]]] and
            all(x["models"] for x in a["winter"][:-2]),"同冬与例外")
    require(a["paths"]["咸"]["values"]==["血","血","骨"] and a["paths"]["苦"]["values"]==["骨","骨","血"],"五走")
    high,low=[True,False],[False,True]
    require(a["amounts"]["厥阴"]["values"]==[high,low,high] and
            a["amounts"]["太阴"]["values"]==[low,high,high],"分篇常数")
    for k,term in [("SW31.21@6","热争"),("SW31.21@7","热争"),("SW31.21@8","热争"),("SW31.23@10","热争"),
                   ("SW31.48@3","气至"),("SW42.13@3","食"),("SW60.21@3","上下溢于皮肤")]:
        require(items[k]["when"]==["and",term] and items[k]["time"] is None,k)
    for row in data["sweat"]["cases"]:
        require([len(t["models"]) for t in row["trials"]]==[2,1,1,0],"自汗、大汗与无汗")
    for k,row in data["scope_trials"].items():
        require(len(row["tests"])>1 and all(t["prior"] and t["adopted"]==(t["omit"] is None)
                for t in row["tests"]),k)
    for k,needs in {
        "SW19.31@1":["善"],"SW19.31@2":["恶"],"SW63.12@6":["全不闻"],"SW63.13@2":["痛"],
        "SW65.13@3":[["or","间一藏止","间至三四藏"]],"SW31.6@16":["三阳经络皆受病","未入脏"],
        "SW19.69@2":["已度形之肥瘦","所调为气"],"SW60.16@8":["寒热"],"SW42.66@16":["六经脉之厥"],
        "SW71A.23@57":["岁治","已辨寒热轻重"],"SW74D.10@25":["适事为故"],
        "SW74D.31@9":["已辨阴阳","已定中外","本次限取汗下两法"]}.items():
        require(items[k]["when"]==["and",*needs],k)
    for j,term in enumerate(("滞","坚","上实","下实","正不足","邪有余"),8):
        require(read(f"SW70B.31@{j}")["when"]==["and",term],term)
    require(items["SW31.9@2"]["time"]==dict(op="elapsed",unit="day",comparison="lt",value=3)
            and read("SW31.9@2")["time_role"]=="guard","未满三日")
    require(overrides["SW71A.23@57"]["original"]["predicate"]=="textual_reading","汙")
    k="SW74D.31@9"
    raw=overrides[k]["original"]
    args=read(k)["args"]
    require(items[k]["quote"]=="汗者下之，" and items[k]["readings"]==["SWB.1988.a"]
            and raw["subject"][1]=="汗者" and raw["object"][1]=="下"
            and raw["when"]==["and","已辨阴阳","已定中外"] and "choice_op" not in raw["args"]
            and args["alternatives"]==["汗","下"] and args["choice_op"]=="any" and not args["exclusive"],k)
    rows=data["choice"]["trials"]
    require([len(t["models"]) for t in rows]==[6,2,2,0]+[4,0,2,0]+
            2*[4,2,0,0,4,0,2,0]+[7,3,3,1],"两法与另有适法")
    require(rows[-1]["models"]==[[False,False,True]],"两禁下的第三法")
