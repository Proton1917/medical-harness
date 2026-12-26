"""温病病名接入后的适用范围。区分同类论述、辨证举例、病程阶段与实际所见。"""
from copy import deepcopy

from global_ledger import require
from outline import FORMAL

# 每一行均核原分项切片。另本用同节较完整的句子补主语、转折、节次，不把异本改写成底本。
_NOTES={}


def _note(block,nums,line,quote,text):
    for j in nums:
        k=f"WB{block}@{j}"
        require(k not in _NOTES,k)
        _NOTES[k]=(line,quote,text)


_note("00C.25",[3],66,"蓋溫病必傷金水二臟之津液，尺之脈屬腎，尺之穴屬肺也，",
      "原病篇引平人气象论后，吴氏以肺、肾之津解释尺热。必伤是注中病机判断，不能倒推已诊得呼吸俱三动而躁或尺热。")
_note("01A.3",[5],69,"溫病者，有風溫、有溫熱、有溫疫、有溫毒、有暑溫、有濕溫、有秋燥、有冬溫、有溫瘧。",
      "吴氏上焦第一条把暑温列在九类中。实际从暑温归温病，不能从温病反推暑温；另立暑门说明治法须分，不取消这里的归类。")
_note("01A.7",[1,2],73,"凡病溫者，始於上焦，在手太陰。",
      "凡病温者给出本书总则。始字统摄上焦与手太阴，分别是起始部位与经脉，不能据此确定现在仍在原处。")
_note("01A.8",[22,23,25],74,"溫病由口鼻而入，自上而下，鼻通於肺，始手太陰，",
      "上焦第二条注以伤寒由毛窍入作对照。口鼻为入口，自上而下为所述方向，手太阴为起点；不保证每位病者都按次传完整个三焦。")
_note("01A.8",[30],74,"必從河間三焦定論。",
      "这里说吴氏辨温病所宗的学说。与前说治法以仲景六经为祖法对举，不能读成对一名病者施用名为河间三焦的治法。")
_note("01A.8",[44],74,"陽盛必傷陰，故首鬱遏太陰經中之陰氣，",
      "首郁遏承阳盛伤阴，限温邪初遏太阴之解释。病起手太阴不等于当前仍有这一病机。")
_note("01A.8",[45,46,47,48,49,50],74,"故首鬱遏太陰經中之陰氣，而為咳嗽，自汗口渴，頭痛，身熱尺熱等證。",
      "吴注解释初遏太阴阴气时举出的表现。等证不要求同次全有，第三条还明许或渴或不渴。不可由温病一名补给当前问诊所得。")
_note("01A.13",[4,5],79,"蓋溫病忌汗，最喜解肌，桂枝本為解肌，",
      "第四条吴注以温病忌汗与喜解肌对举。保留一般禁忌和治法倾向，另需初起恶风寒等证才有桂枝汤支；不把解肌后微汗倒作已施强汗。")
_note("01A.20",[1],87,"按溫病忌汗，汗之不惟不解，反生他患。",
      "银翘散方论直接称温病忌汗，正文读保留通则。下文以病在手经、徒发表解释，是否限于此种方法或此阶段另试，不能用方名替代方法同指。")
_note("01A.20",[16],87,"溫病最善傷陰，用藥又復傷陰，",
      "善伤阴是吴氏说明误汗之弊的病性倾向，未据此给每一患者添入阴已伤或已服伤阴药的事实。")
_note("01C.11",[27],144,"溫病多見於春夏發生之候，",
      "论斑疹慎升时举温病多见的时令。多见未给分母，不能据病名推知本次就是春夏。")
_note("01C.2",[1,3],135,"溫病忌汗者，病由口鼻而入，邪不在足太陽之表，故不得傷太陽經也。",
      "太阴温病戒发汗条注沿用全书由口鼻入的解释。不得伤太阳说的是治法限制，未说患者太阳经已伤，也不能由此排除兼病。")
_note("01D.17",[7],198,"溫病亦喜汗解，最忌發汗，只許辛涼解肌，",
      "暑温第二十五条注先说通常温病所期的汗解，另有主动发汗的禁忌。保留喜字的目标义，不推汗已经出或有发汗许可。")
_note("01D.17",[12],198,"自然得汗，不必強責其汗也。若暑溫、濕溫，則又不然，",
      "不必强责汗承辛凉解肌、自然得汗，所否定的是必须强求出汗。暑温、湿温转折另论；不把不必作已经禁用一切汗法。")
_note("01D.17",[18],198,"發汗之後，大汗不止，仍歸白虎法，固不比傷寒、傷風之漏汗不止，而必欲桂附護陽實表，亦不可屢虛其表，",
      "亦字承暑温发汗后大汗不止，禁再三虚表。保留已经发汗与汗仍不止两个条件，不以暑温病名或一次汗出代替。")
_note("01E.3",[3,4],237,"偏於暑之熱者為暑溫，多手太陰證而宜清。",
      "偏热得暑温，原有偏热证据才接多手太阴证和宜清；偏湿得湿温，同样须保留偏湿才能接多足太阴证和宜温。多为典型倾向，不由两病名反推各自偏胜或已见经证。")
_note("02A.5",[20],398,"溫病由口鼻而入，鼻氣通於肺，口氣通於胃，",
      "中焦问答解释温病何以亦涉足经。重提口鼻入口，各有所通，不能据此判肺胃同时受病。")
_note("02A.5",[27],398,"溫病以手經為主，未始不關足經也。",
      "以手经为主没有排除足经。作者在回答阳明何以亦属足经，不给每个温病病例补一条足经诊断。")
_note("02A.5",[31,32],398,"溫病傷人身之陰，故喜辛涼甘寒甘鹹以救其陰。",
      "本段对举伤寒伤阳与温病伤阴，并以所伤解释救阴用味。采用作者的一般原则，不由此选定某方或主张每次必须三者并用。")
_note("03A.8",[1,2,3],915,"溫病無三陽經證，卻有陽明腑證，三陰臟證。",
      "下焦第三条注区分吴氏论温病所用的经证、腑证、脏证。无字仍明否三阳经证，另两项说有此类证。不是该受诊者眼前具足所有腑脏证，也不代仲景体系下诊断。")
_note("03A.8",[5,6],915,"溫病最善傷精，三陰實當其衝，",
      "善伤精是病性倾向，三阴首当其冲说明容易受累，未将少阴、厥阴均已受累作为患者事实。")
_note("03A.8",[10],915,"如陽明結則脾陰傷而不行，脾胃臟腑，切近相連，夫累及妻，理固然也，有急下以存津液一法。",
      "如字举阳明结，急下存津是该病机下列出的一法。非见温病即当急下，也未说明本次已下。")
_note("03A.8",[11,12],915,"土實則水虛，浸假而累及少陰矣，耳聾不臥等證是也。",
      "前提为土实，累及少阴承水虚后渐进。未给进展的诊次不据此推已耳聋，也没有证据说此处土实等于任何阳明病。")
_note("03A.8",[15,16],915,"水虛則木強，浸假而累及厥陰矣，目閉痙厥等證是也。",
      "水虚是这段木强之说的前提，后说渐及厥阴。病名本身不保证已有水虚、木强或目闭痉厥。")
_note("03A.8",[19,20],915,"此由上及下由陽入陰之道路，學者不可不知。",
      "此字收上文阳明结、渐及少阴和厥阴的例示路径。取传变方向，未认作每位患者已经完成各阶段。")
_note("03A.8",[27,28],915,"蓋初則陽火上閉，陰精不得上承，清竅不通，繼則陽亢陰竭，",
      "按温病耳聋另起一段，初则统领上闭、不得上承与清窍不通。不能用于未给耳聋的温病，亦不可与继则阳亢阴竭并作当次所见。")
_note("03C.16",[1],991,"溫病脈法當數，今反不數而濡小者，熱撤裏虛也；",
      "法当数是一般预期，今反不数而濡小是实际辨证支。二者可一并保留，不用常脉代替本次脉诊。")
_note("03C.17",[1,2,3,4,5],992,"溫病之脈本數，因用清熱藥撤其熱，熱撤裏虛，脈見濡小，下焦空虛則寒，",
      "本数承前条法当数。注以已经用清热药解释本次反不数而濡小，继言下焦空虚则寒。不能倒推所有温病均经过清热或已经里虚。")
_note("03C.2",[2],977,"傷寒汗解必在下前，溫病多在下後，",
      "战汗条注把必与多对举。温病一侧只说汗解多在下后，不将下法及汗解当作已发生的事实，不排除别的顺序。")
_note("03E.18",[10,11],1080,"以後夏至為病暑，濕氣大動，不兼濕不得名暑溫，",
      "吴氏解释暑温何以另立一门，夏至后湿气大动是立名的时令依据。不能由病名填入患者本次所处的日期或实际气象。")
_note("04B.7",[7],1289,"非若溫病之不甚頭痛骨痛而渴甚，故名曰寒疫耳。",
      "这里用温病与寒疫作对照。区分不甚头痛骨痛与无头痛骨痛，未据此断言温病每一例都渴甚。")
_note("04B.9",[60],1291,"夫溫病，陽邪也，刮則通陽太急，陰液立見消亡，",
      "吴氏以温病阳邪解释其反对误刮之意。阳邪是归类，误刮及其后果须另有相应证据。")
_note("06B.29",[38],1391,"蓋寒病不足在陽，溫病不足在陰也。",
      "本脏自病痉论以寒温所不足说明误汗后救治有别。原则不能倒推该温病患者是小儿、曾误汗或已发痉。")
_note("06D.2",[6],1406,"治痘明家，古來不下數十，可稱盡善，不比溫病毫無把握，",
      "痘证总论以治痘著述与前人治温之学相较，是吴氏的学术评价。不能把毫无把握当成温病个案的预后。")


_PAIR={"WB01E.3@3":"偏热","WB01E.3@4":"偏热","WB01E.3@6":"偏湿","WB01E.3@7":"偏湿"}


def bind(loc,it,out):
    """不改原引、肯否和既有例外。命名不倒推先前已发生的事件。"""
    k=it["id"]
    if k not in _NOTES and k not in _PAIR and k not in ("WB03A.8@26","WB03A.8@29","WB03A.8@30","WB03A.8@31"):
        return out
    line,n=k.split("@")
    j=int(n)
    args=out.setdefault("bind",{})
    def require_all(*terms):
        tree=out.get("guard",["and",*out.get("conditions",it["conditions"])])
        old=tree[1:] if tree[0]=="and" else [tree]
        out["guard"]=["and",*old,*[t for t in terms if t not in old]]
    def scoped(reason):
        out["basis"]=out.get("basis","")+reason

    if k=="WB01A.8@30":
        out["subject"]="辨温病者"
        args.update(learner="辨温病者",domain_of_study="温病",practice="河间三焦")
    elif line=="WB01A.8" and 44<=j<=50:
        if j==44:
            require_all("阳盛")
            out.update(time=dict(op="phase",phase="始病",scope="course"),time_role="result")
            args.update(time_role="result")
        else:
            require_all("先郁遏太阴阴气")
            out.update(predicate="possible_sign",strength="possible")
            args.update(illustrative=True,observed=None,collectively_required=False)
    elif k=="WB01D.17@18":
        require_all("大汗不止")
        out.update(time=dict(op="after",event="发汗",scope="course"),time_role="guard")
        args.update(time_role="guard")
    elif k in _PAIR:
        require_all(_PAIR[k])
        if j in (3,6):args.update(current_observation=False,frequency="多")
        if j in (6,7):scoped("第三十五条偏湿支，多足太阴证、宜温并承偏湿，不由湿温病名倒推偏湿。")
    elif line=="WB03A.8" and j in (1,2,3):
        out.update(subject="温病证候",predicate="includes",relation="包括")
        for field in ("bearer","theme","sign","feature"):args.pop(field,None)
        args.update(collection="温病证候",member=it["object"],direction="scope_only",
                    system="吴瑭",current_observation=False)
    elif k=="WB03A.8@5":
        out.update(strength="typical")
        args.update(frequency="善",current_observation=False)
    elif line=="WB03A.8" and j in (10,11,12,15,16,19,20):
        if j in (10,19,20):
            require_all("阳明结")
        elif j in (11,12):
            require_all("土实")
        else:
            require_all("水虚")
        if j==10:args.update(method_listed=True,performed=None,exclusive=False)
        if j in (12,16):
            require_all("水虚" if j==12 else "木强")
            args.update(course="渐进",elapsed=None)
        if j in (19,20):args.update(illustrative=True,completed=None)
    elif line=="WB03A.8" and j in (26,27,28,29,30,31):
        require_all("耳聋")
        if j in (27,28):
            out.update(time=dict(op="phase",phase="onset",scope="episode"),time_role="observation")
            args.update(time_role="observation")
        if j in (30,31):require_all("阳亢阴竭")
        scoped("按温病耳聋以下专论本证。初则与继则分段，再以小柴胡汤是另加的用药条件。")
    elif k in ("WB03C.16@1","WB03C.17@1"):
        out.update(predicate="expectation",strength="expected")
        args.update(predicted="数",situation="温病",observed=None)
    elif line=="WB03C.17" and 2<=j<=5:
        if j==5:
            require_all("下焦空虚")
        else:
            require_all("已用清热药")
            if j in (3,4):require_all("脉反不数而濡小")
            args.update(treatment_history="用清热药")
            if j==4:args.update(observation="脉反不数而濡小",commentary_on="原条脉候")
    elif line=="WB03E.18" and j in (10,11):
        out.update(subject="温病条辨",predicate="rationale",relation="定义依据")
        for field in ("theme","mechanism"):args.pop(field,None)
        args.update(claim="暑温另立一门",grounds=it["object"],seasonal_context="夏至后",
                    clinical_date=None)
    elif k=="WB04B.7@7":
        out.update(subject="寒疫与温病",predicate="comparison",relation="比较")
        for field in ("bearer","theme","sign","feature"):args.pop(field,None)
        args.update(compared="温病",analogue="寒疫",contrast="不甚头痛骨痛而渴甚",current_observation=False)
    elif k=="WB06D.2@6":
        out.update(subject="温病治法")
        args.update(compared="温病治法",analogue="古来治痘之法",speaker="吴瑭",
                    appraisal_target="前人治温之学",patient_outcome=False)
    else:return out
    # 加前件会使通用构造器默认置全称，举例与本段机制沿用原量词。
    if (line=="WB01A.8" and 44<=j<=50 or line=="WB03A.8" and j in (10,11,15,27,28)
            or line=="WB03C.17" and 2<=j<=5 or line=="WB01E.3" and j in (3,6)):
        out["quantifier"]="instance"
    if line=="WB03A.8" and j in (12,16,19,20,26,29):
        out["quantifier"]="unspecified"
    if k in _NOTES:scoped(_NOTES[k][2])
    return out


def _contrast(read):
    from global_books.wb_limits import _case_valid
    for n,prefer,other,disease,channel,method in (
        (2,"偏热","偏湿","暑温","手太阴证","清"),
        (5,"偏湿","偏热","湿温","足太阴证","温")):
        name,common,advise=[read(f"WB01E.3@{i}") for i in (n,n+1,n+2)]
        require(name["subject"][1]=="暑" and name["object"][1]==common["subject"][1]==advise["subject"][1]==disease,
                "暑温湿温命名方向")
        require(common["object"][1]==channel and common["strength"]=="typical"
                and common["args"]["current_observation"] is False and
                advise["object"][1]==method and advise["mode"]=="宜","经证常见与治法建议")
        for f in (name,common,advise):
            require(f["when"]==["and",prefer] and f["unless"]==["or"],disease)
            # 固定各自的主体。单给名称、只给另一偏胜均不足，不添互斥条件。
            require([_case_valid(f["when"],set(xs),set()) for xs in
                     ([],[disease],[other],[prefer],[prefer,other])]==[False,False,False,True,True],disease)


def gains(research,read,overrides):
    """保留补限前已核条目，便于对照哪些不再由一般的受诊者身份引出。"""
    locs={v["key"]:v for v in research["locations"] if v["book"]=="温病条辨"}
    archive="溫病條辨_1"
    pages=(FORMAL/".lake"/"tmp"/"library"/(archive+".txt")).read_text(encoding="utf-8").splitlines()
    _contrast(read)
    result={}
    for k,(n,q,why) in _NOTES.items():
        key,no=k.split("@")
        loc=locs[key]
        x=loc["items"][int(no)-1]
        alt=pages[n-1]
        require(x["id"]==k and x["quote"]==loc["text"][x["start"]:x["end"]] and x["quote"]
                and q in alt and x["speaker"]=="吴瑭",k)
        f=read(k)
        require(f["mode"]==x["mode"] and f["object"][1]==x["object"],k)
        for a in overrides.get(k,{}).values():
            require(a["subject"]==f["subject"] and a["mode"]==f["mode"],k)
        evidence=[dict(archive=archive,line=n,start=alt.index(q),quote=q,
                       scope="同条异本对照，限引句所及，不把注文当成病例。")]
        if k in _PAIR:
            wet="偏於暑之濕者為濕溫，多足太陰證而宜溫。"
            require(wet in alt and "偏於暑之濕者為濕溫，多足太陰證而宜溫" in loc["text"],k)
            evidence.append(dict(archive=archive,line=n,start=alt.index(wet),quote=wet,
                                 scope="同条偏湿支与偏热支对举。各自先给偏胜，勿据病名反推。"))
        result[k]=dict(line=loc["line"],chapter=loc["chapter"],clause=loc["clause"],quote=x["quote"],
            scope=why,evidence=evidence,layer=x["layer"],speaker=x["speaker"],subject=f["subject"],
            claim=f["object"],relation=f["relation"],strength=f["strength"],when=f["when"],
            unless=f["unless"],time=f["time"],time_role=f["time_role"])
    return result
