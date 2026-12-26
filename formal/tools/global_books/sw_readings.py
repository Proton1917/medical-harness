"""《素问》校读与实参。原始校案仍是文字、论据和书证的唯一索引。"""
from collections import defaultdict
from copy import deepcopy
from itertools import product
import re

from global_ledger import require
from global_math import normal_forms
from . import sw


def _scope(group, *positions):
    return [f"SW{group}@{n}" for n in positions]


def _interpret(basis, *items, **args):
    return "interpretation",basis,items,args


def _keep(basis, *items, **args):
    return "retained",basis,items,args


def _open(basis, *items, **args):
    return "variable",basis,items,args


# 同一个词的两处解释可有不同角色。此表只加校案特有的限制；
# 主语、语气、条件、时间和出处继续通过 items 读原有命题。
_STABLE = {
    "SWA.49":_interpret("冬至作节候，逆夏气另有秋候。",*_scope("02.3",13,15),
                        time=dict(op="solar_term",term="冬至"),merge_autumn=False),
    "SWA.51":_interpret("无字统领泄肤和所防耗夺，不另发一条命令。",*_scope("02.5",12,13),
                        prohibited="泄皮肤",prevented="气夺",frequency="repeated"),
    "SWA.52":_interpret("天明是自专其明的条件，并非日出。",antecedent="天不藏德而自专其明",solar_event=False),
    "SWA.81":_interpret("同一冬不按蹻条件至冬不病痹厥止。",*_scope("03.21",*range(1,7)),
                        all_require=["冬不按蹻"],polarity=False),
    "SWA.81b":_keep("句末六字存为疑衍，不接续推出飧泄汗出。",attach_to_prior=False,asserted=False),
    "SWA.82":_interpret("冬藏精约束同病程次春，冬伤寒取另一个前件。",*_scope("03.14",6),*_scope("05.10",24),
                        time=dict(op="next_season",first="冬",second="春"),scope="course"),
    "SWA.153":_interpret("隐曲在两个不同条件中取义，两处禁止互换。",*_scope("05.61",5),
                         senses={"SW05.53@2":"隐蔽之事","SW05.61@5":"便泻"}),
    "SWA.292":_interpret("百日病已和百日命尽分属两种前提。",*_scope("12.48",6,7,8,9),
                         elapsed_days=100,outcomes=["病已","命尽"],same_endpoint=False),
    "SWA.355":_interpret("呼吸两段加换息一动，太息未作每次固定加项。",*_scope("17.39",1,2,3,4),
                         unit="脉动",terms=[2,2,1],sum=5,extra_per_sigh=None),
    "SWA.431":_interpret("五实转活的两项条件也限定前条死断。",*_scope("19.51",1),
                         exception=["and","身汗","大便利"],target="五实"),
    "SWA.490b":_interpret("四季限于日内四个土时。",unit="时支",allowed=list("辰戌丑未")),
    "SWA.491":_interpret("所生在愈和持两项分别换向。",*_scope("21.28",2,4),
                         directions={"愈":["我","所生"],"持":["生我者","我"]}),
    "SWA.528":_interpret("三者回指前列三譬，王注病候作对照。",*_scope("25.4",1,2,3,4),
                         antecedents=["盐","弦","木"],role="analogy",clinical_conjunction=False),
    "SWA.547":_interpret("日作曰读，本句的名称为藏虚，减虚是异本。",phase="月生",action="泻",name="脏虚",other_name="减虚"),
    "SWA.554":_interpret("结合下文方、员各自的解释，不作针形。",*_scope("25.28",2,3,4,5,6,11,12,13),
                         senses={"方":"正当其时","员":["行","移"]},shape=None),
    "SWA.604":_keep("按本书两句并列手足，未改为仅足。",*_scope("25.74",2),
                    sites=["手","足"],outcomes={"温":"生","寒":"死"}),
    "SWA.606":_interpret("缓急比较张弛，未给每息动数。",axis="tension",rate=None),
    "SWA.615":_interpret("脉搏大滑归癫疾一层，不承上条肠澼。",*_scope("25.85",2),context="癫疾",requires=["脉搏大滑"]),
    "SWA.619":_keep("经文可治照录，旧注反读另存。",duration="病久",pulse=["实","大"],treatable=True),
    "SWA.621":_keep("四时分治沿帝曰，不改答者。",*_scope("25.91",2,3,4),speaker="黄帝"),
    "SWA.631":_interpret("饮食和起居并见才触发此项，不能分别正推。",requires=["and","饮食不节","起居不时"],recipient="阴"),
    "SWA.687":_interpret("内连肾接太阳厥阴争见，次行少阳少阴另起。",*_scope("31.28",4,6),*_scope("31.29",1,4),
                         simultaneous=["太阳","厥阴"],site="肾",next_pair=["少阳","少阴"]),
    "SWA.741":_interpret("间日、间二日和休数日分开，不把问句当作实际发作。",
                         *_scope("35.10",13,14,15),*_scope("35.26",1),*_scope("35.27",1),
                         skipped_days={"间日":1,"间二日":2,"休数日":None}),
    "SWA.779":_interpret("先发以治疗在发作前读，食顷不换算分钟。",order=["治","发作"],approximate_gap="食顷"),
    "SWA.852":_interpret("无邪脉在怀子问例内，问文另据太素和吴注。",example="怀子",requires=["身有病"],feature="邪脉",present=False),
    "SWA.873":_interpret("两处上热按原次序分证。第二处存异说，不据此合方。",*_scope("39.65",3),
                         context=["腰痛","上热"],primary="足厥阴",disputed="足太阴"),
    "SWA.980":_interpret("两处后饭均取饭在药后，不据此合并两方。",*_scope("39.27",4),order=["服药","饭"],same_prescription=False),
    "SWA.1042":_interpret("季月分配，不以七十二日为首次发病日。",per_season=18,seasons=4,unit="日",total=72),
    "SWA.1079":_open("分片及杨注候读保留。分位和上位组未能全部落实。",*_scope("50.34",*range(17,33)),
                      parameter="partial_correspondence",groups=9,unknown=["分位功能","未定上位组"]),
    "SWA.1083":_interpret("不待诊限善刺者、所诉及头痛情境。",agent="善刺者",requires=["and","头疾痛","病者言在头"]),
    "SWB.1161.a":_interpret("只取榆臂为摇臂，不由此决定所治。",*_scope("60.5",3,4),action="摇动",site="臂",target_from="SWB.1161.b"),
    "SWB.1161.b":_open("所治对象与太素有无除字关联，正文不补字。",*_scope("60.5",2,3,4,5,6),
                        parameter="target",values=["失枕","折臂","季胁牵痛"]),
    "SWB.1166.a":_interpret("立而暑解限站立时的膝骨解处热。",posture="立",site="膝骨解处",feature="热"),
    "SWB.1166.b":_interpret("膝痛所及拇指取足大指，不移小趾。",limb="足",digit=1,feature="痛"),
    "SWB.1220.a":_interpret("革是受针者闻言后之反应，不是处置深度改变。",*_scope("62.20",3),actor="受针者",stimulus="闻将深刺",response="情志改变"),
    "SWB.1236.a":_interpret("据太素杨注释然筋所指，未换到然骨之前。",site="然谷下筋",condition="志有余"),
    "SWB.1286.a":_interpret("时不闻与全不闻有别，只有后者是此禁前件。",*_scope("63.12",1,2),excluded="时不闻",required="全不闻"),
    "SWB.1327.a":_interpret("间传与依次相传分支不同，不单凭总脏数计算。",*_scope("65.13",1,2),
                           route="intermittent",excluded_route="successive"),
    "SWB.1395.a":_keep("藏为底本括补的北方之用，不沿用作北方之令。",role="用",supplement="藏"),
    "SWB.1395.b":_open("括内两字不是唯一补法。",parameter="north_command",values=["霜雪","闭塞","严贞","霰雪"]),
    "SWB.1523.a":_interpret("人气岁气相胜取相当义，病字从上；重感另限甚。",results={"相当":"和","不相当":"病","重感于邪":"甚"}),
    "SWB.1544.a":_interpret("否作痞而非对患病的否定。",feature="痞",present=True),
    "SWB.1552.a":_interpret("判商在委和纪取半义。",fraction=[1,2],tone="商",scope="委和之纪"),
    "SWB.1552.b":_interpret("甘虫读为味甘者易生虫，不另列虫名。",condition="味甘",consequence="生虫",strength="possible"),
    "SWB.1570.a":_interpret("按构件合读原字，不换发陈。",components=["東","攴"],name="启𢽬"),
    "SWB.1586.a":_interpret("前一之读往，下一之属下法，分别保留汗、下对象。",*_scope("70B.2",14,17),
                            travel={"寒凉":"胀","温热":"疮"},intervention={"下":"胀","汗":"疮"}),
    "SWB.1603.a":_keep("静与不成保留作两个属性，未改动虫类。",*_scope("70B.19",9),
                    context="阳明司天",bearer="介虫",states=["静","不成"]),
    "SWB.1609.a":_interpret("非字否定所列原因，不肯定天、地为必要条件。",negates=["or","天不生","地不长"],role="attribution"),
    "SWB.1612.a":_interpret("底本其其两字共指一次，不重复断言热。",tokens=2,referents=1),
    "SWB.1640.a":_interpret("岁法虽接在终气之后，适用期为全年。",*_scope("71A.14",44),period="year",phase=None),
    "SWB.1647.a":_keep("两见辛卯按同一干支年入表。",*_scope("71A.21",9,10),year="辛卯",mentions=2,distinct=1),
    "SWB.1648.a":_interpret("暴字归于令，底本文字未变。",assigned_to="令",other_attachment="蛰虫乃见"),
    "SWB.1676.a":_interpret("同字归于胜复，不把癸巳作为所同对象。",*_scope("71A.50",8),
                          victory="寒",returning="雨",shared=True,years=["癸巳","癸亥"]),
    "SWB.1706.a":_keep("前后文日与度均保留，未设单位换算。",*_scope("71B.37",10,11,12),units=["日","度"],conversion=None),
    "SWB.1743.a":_interpret("土驹借比退水后的土石，不据此判宜牧养。",vehicle="群驹",tenor="土石",time="退水后"),
    "SWB.1745.a":_interpret("二火指君相二火，不据此定第二气。",members=["君火","相火"],fixed_phase=None),
    "SWB.1747.a":_interpret("所指为第四气，不按火类计四。",phase=4,period=6),
    "SWB.1760.a":_interpret("已胜指能胜己者，不把方向倒转。",direction="other_over_self"),
    "SWB.1780.a":_interpret("禁止读闭阻，不是施治禁令。",feature="闭阻不通",modality="stated"),
    "SWB.1802.a":_interpret("重身用毒是文本设问。两句无殒分指母子，不能用作现实安全依据。",
                            *_scope("71C.71",1,2,3),bearers=["母","子"],requires="有故",clinical_safety=None),
    "SWB.1804.a":_interpret("衰其太半作止限，不指明精确分数。",*_scope("71C.71",1,3),bound="太半",fraction=None),
    "SWB.1829.a":_keep("少阴保留居气字样，未改称间气。",*_scope("74A.17",3),channel="少阴",position="居气"),
    "SWB.1838.a":_interpret("先取备物优先，问答不指上一岁。",*_scope("74A.25",1),*_scope("74A.27",1),priority="备岁物",year_offset=None),
    "SWB.1860.a":_interpret("同候只用于余候，不把两组症候表强制相等。",reference="少阴在泉",scope="residual",whole_table=False),
    "SWB.1913.a":_keep("阳明司天只按清复内余，未据相邻句补主客。",*_scope("74C.16",42),requires="清复内余",winner=None),
    "SWB.1914.a":_keep("太阳在泉只按寒复内余，未补主客。",requires="寒复内余",winner=None),
    "SWB.1919.a":_interpret("按补读问旨回答阴阳何以分三，未把补问作原句。",*_scope("74C.23",1),*_scope("74C.24",1),
                          supplied_question="阴阳分三",original_question=False),
    "SWB.1980.a":_interpret("反字回指寒之反热与热之反寒。",*_scope("74D.21",4),*_scope("74D.22",1,2,3),
                          reversed_pairs=[["寒","热"],["热","寒"]],reason="治其王气"),
    "SWB.2005.a":_interpret("用起卧连读；安卧与身重是不同对照。",*_scope("75.13",13),motion="起卧",difficulty=True,at_rest=None),
    "SWB.2007.a":_interpret("日暮是惋惋时点，没有指为死期。",at="日暮",event="惋惋",death_time=None),
    "SWB.2018.a":_interpret("依王注作心肺对肝脾肾，不作经名替换。",first=["心","肺"],second=["肝","脾","肾"],overcomes=False),
    "SWB.2056.a":_interpret("肺、肾两例分别定位手足少阴，肾例还要求皆交至。",*_scope("79.13",8),*_scope("79.14",1),
                          readings=[["肺","手少阴",[]],["肾","足少阴",["皆交至"]]]),
    "SWB.2072.a":_interpret("得字归下一句，与切阴不得阳相对。",*_scope("79.27",9),observations=[["阴","不得阳"],["阳","不得阴"]]),
    "SWB.2106.a":_interpret("地甲子指在泉的下位，不另增甲子年。",*_scope("72.18",18),*_scope("72.19",22),
                           *_scope("72.20",13),role="earth",new_year=False),
    "SWB.2115.a":_interpret("㫔依校释为旨，不另生治疗作用。",role="purpose",glyph="㫔",reading="旨"),
    "SWB.2126.a":_keep("正文两个物候照录，括中一本另存。",*_scope("73.9",20),source_length=8,other_length=6,events=["杀霜乃下","蛰虫未见"]),
    "SWB.2126.d":_keep("取底本䀮䀮，忙忙列对照。",*_scope("73.9",82),preferred="䀮䀮",other="忙忙"),
    "SWB.2130.a":_open("本段只有五组不退位，太阳民病未补。",*_scope("73.13",5,15,22,32),
                       parameter="missing_solar",attested=["厥阴","少阴","太阴","少阳","阳明"],absent_section="太阳"),
    "SWB.2134.a":_interpret("降读为除，据下文除此及三十减六合二十四。",*_scope("73.17",4,6),years=30,excluded=6,remaining=24),
    "SWB.2136.a":_keep("泥丸君照原称，宫字只存括注。",*_scope("73.19",10),name="泥丸君",other="泥丸宫"),
    "SWB.2136.c":_keep("总称五失守，正文仅四例，缺肺不虚补。",*_scope("73.19",6,19,28,39),
                      stated=5,listed=["心","脾","肾","肝"],missing="肺"),
    "SWB.2136.d":_keep("肾段未明列接间、汗出，均按未知。",*_scope("73.19",25,26,27),
                      organ="肾",intervening=None,sweat=None),
    "SW.1325.gastric":_keep("六日不已及夜半后均保留，未以灵枢替换。",*_scope("65.11",9),
                            end_days=6,persists=True,winter="夜半后",summer="日昳"),
    "SW.518.amounts":_keep("太阴、厥阴各取本篇血气常数，刺法另存。",*_scope("21.51",6),*_scope("21.54",4,6),
                           blood_high={"太阴":False,"厥阴":True},qi_high={"太阴":True,"厥阴":False}),
    "SW.1925.order":_keep("近远和汗下在同一方次比较，王注两处同换，不改原引。",*_scope("74C.28",10,11),*_scope("74C.29",1,2),
                          ban={"汗":"奇","下":"偶"},alternative={"汗":"偶","下":"奇"}),
    "SW.191.ref":("reference","分开原答和新校正所指篇目，未把注者当岐伯。",(),
                   dict(cited=["气交变大论","五常政大论"],other=["玉机真藏论"])),
}


# 来源位置相交时，校勘字可能仅控制同一短引中的部分判断。
_FOCUS = {
    "SWB.1161.a":_scope("60.5",3,4),
    "SWB.2126.a":_scope("73.9",17,18,20),
    "SWB.2126.d":_scope("73.9",81,82),
    "SWB.2115.a":_scope("72.26",41),
    "SWB.2005.a":_scope("75.13",10,11,12,13),
}
_DEPENDENCIES = {
    "SWA.1120":_scope("56.33",8),
    "SWA.490a":_scope("31.24",11),
    "SWB.1437.a":_scope("68.40",1,2),
    "SWB.2126.c":_scope("73.9",75),
    "SWB.2128.a":_scope("73.11",29),
    "SWA.1083b":_scope("50.36",7),
    "SW.960.rest":_scope("46.5",1)+_scope("46.6",3),
}
_ORDINAL = {"SWB.1351.a":_scope("66.21",11,12)+_scope("66.25",21,22),
            "SWB.1675.a":_scope("71A.49",1,2)}


def _index(research):
    cases={x["id"]:x for x in research["readings"] if x["id"].startswith("SW")}
    changed=defaultdict(list)
    changed.update({k:list(v) for k,v in _ORDINAL.items()})
    lines={r["key"]:r for r in research["locations"] if r["book"]=="素问"}
    for loc in lines.values():
        for i in loc["items"]:
            ch=sw.original_binding(loc,i)
            if not ch:
                continue
            # 只在本案已登记的关联段落中寻找共同的选择变量，防止相邻校案串改。
            refs=set(re.findall(r"SW(?:A|B)?\.[0-9]+[ab]?(?:\.[a-z]+)?",ch["basis"]))
            require(refs and refs<=set(loc["readings"]),i["id"])
            for ref in refs:
                changed[ref].append(i["id"])
    require(len(cases)==139 and not set(_STABLE)&set(changed) and
            set(cases)==set(_STABLE)|set(changed)|{"SWB.1727.a"},"素问校案范围")
    return cases,lines,changed


def _supplement(research):
    proof=next(f for g in research["studies"] if g["batch"]=="SW71B" for f in g["findings"]
               if f["id"]=="SW71B.restored")
    t=proof["data"]
    added=[q for q in t["adopted"] if q["reading"]=="SWB.1727.a"]
    require(len(t["original"]["逐年"])==28 and len(t["adopted"])==30 and
            [q["years"] for q in added]==[["丙戌","丙辰"],["丁亥","丁巳"]],"后表脱文")
    return dict(items=_scope("71B.47",1,2)+_scope("71B.48",1,2),
                mode="switch",basis="只在乙酉乙卯与戊子戊午之间补入传本两组。原表年组保留，未虚造本地出处。",
                parameter=dict(original_groups=28,adopted_groups=30,insert_after=22,added=added),
                study=proof["id"])


def _differences(keys,read,overrides):
    result={}
    for k in keys:
        options=overrides.get(k,{})
        require("original" in options,k)
        a,b=options["original"],options.get("selected",read(k))
        fields=[f for f in sorted(a.keys()|b.keys()) if a.get(f)!=b.get(f)]
        require(fields,("缺少公式差量",k))
        result[k]=fields
    return result


def generate(research,read,overrides):
    cases,_,changed=_index(research)
    records={}
    for cid,x in cases.items():
        if cid=="SWB.1727.a":
            records[cid]=_supplement(research)
            continue
        if cid in changed:
            keys=changed[cid]
            why=x["rationale"]
            deps=_DEPENDENCIES.get(cid,[])
            records[cid]=dict(mode="switch",basis=why,items=list(dict.fromkeys(keys+deps)),
                              changes=_differences(keys,read,overrides))
            continue
        mode,basis,more,params=_STABLE[cid]
        focus=_FOCUS.get(cid,[k for hit in x["anchor_hits"] for k in hit["items"]])
        records[cid]=dict(mode=mode,basis=basis,items=list(dict.fromkeys([*focus,*more])),parameter=params)
    return deepcopy(records)


def _check_guards(read):
    # 同病程的转活前件同时构成另一条的例外，须明确排除，不从缺项推出相反结果。
    positive=read("SW19.55@2")["when"]
    exclusion=read("SW19.51@1")["unless"]
    require(positive==exclusion==["and","身汗","大便利"],"五实死生")
    required=normal_forms(positive)
    negations=normal_forms(exclusion,True)
    for a,b in product((None,False,True),repeat=2):
        obs={("身汗",a),("大便利",b)}
        yes=any(set(branch)<=obs for branch in required)
        no=any(set(branch)<=obs for branch in negations)
        require(yes==(a is True and b is True) and no==(a is False or b is False),"五实例外")
    require(all(read(k)["when"]==["and","冬不按蹻"] and read(k)["mode"]=="否定"
                for k in _scope("03.21",*range(1,7))) and read("SW03.21@7")["mode"]=="异文","冬不按蹻")
    require(read("SW29.5@8")["subject"][1]=="饮食不节" and
            read("SW29.5@8")["when"]==["and","起居不时"],"食饮起居")
    require(read("SW79.14@1")["when"]==["and","皆交至"] and
            read("SW79.13@7")["object"][1]=="肺" and read("SW79.14@1")["object"][1]=="肾","二阴二阳")
    require(read("SW74C.16@42")["when"]==["and","清复内余","咳不止","白血出"] and
            all(read(k)["when"]==["and","寒复内余"] for k in _scope("74C.17",45,46,47)),"客主未列")
    require(read("SW73.19@28")["when"]==["and"] and read("SW73.19@28")["subject"][1]=="三虚","肾段未补汗出")


def verify(research,read,overrides,data):
    cases,lines,changed=_index(research)
    require(set(data)==set(cases),"素问校读覆盖")
    expected={k for k,x in overrides.items() if k.startswith("SW") and "original" in x}
    require(expected=={k for values in changed.values() for k in values},"素问原读双向回查")
    for cid,record in data.items():
        case=cases[cid]
        keys=record["items"]
        require(keys and len(keys)==len(set(keys)) and
                set(case["keys"])<={k.split("@")[0] for k in keys},(cid,"关联段落"))
        for k in keys:
            head,num=k.split("@")
            loc=lines[head]
            i=loc["items"][int(num)-1]
            require(i["id"]==k and loc["text"][i["start"]:i["end"]]==i["quote"] and
                    read(k)["mode"]==i["mode"],(cid,k))
        require((case["decision"]=="未决")== (record["mode"]=="variable"),cid)
        if cid in changed:
            require(record["mode"]=="switch" and record["basis"]==case["rationale"] and
                    set(record["changes"])==set(changed[cid]) and
                    set(keys)==set(changed[cid])|set(_DEPENDENCIES.get(cid,[])),cid)
            for k,fields in record["changes"].items():
                old=overrides[k]["original"]
                pos,j=k.split("@")
                item=lines[pos]["items"][int(j)-1]
                source=sw.original_binding(lines[pos],item)
                for field in ("subject","object"):
                    if field in source:
                        require(old[field][1]==source[field],(cid,k,field))
                if "conditions" in source:
                    require(old["when"]==["and",*source["conditions"]],(cid,k,"原读前件"))
                if "time" in source:
                    require(old["time"]==source["time"],(cid,k,"原读时间"))
                new=overrides[k].get("selected",read(k))
                require(fields and set(fields)=={p for p in old.keys()|new.keys() if old.get(p)!=new.get(p)},(cid,k))
        elif cid=="SWB.1727.a":
            require(record==_supplement(research),cid)
        else:
            mode,basis,more,params=_STABLE[cid]
            anchors={k for hit in case["anchor_hits"] for k in hit["items"]}
            require(record["mode"]==mode and record["basis"]==basis and
                    record["parameter"]==params and set(keys)==set(_FOCUS.get(cid,anchors))|set(more),cid)
    require(len(changed["SWB.2124.a"])==32 and len(changed["SWB.2134.f"])==11,"失守例共用读法")
    for k in ("SW21.26@9","SW21.27@8","SW31.24@13"):
        require(read(k)["time"]["stems"]==["戊","己"] and
                overrides[k]["original"]["time"]["unknown"]==["已"],k)
    require(read("SW31.24@11")["time"]["stems"]==["戊","己"] and "SW31.24@11" not in overrides,"戊己本字")
    require(read("SW71C.10@11")["object"][1]=="时雨" and
            "雨" not in overrides["SW71C.10@11"]["original"]["object"][1],"补时雨")
    require(read("SW75.34@7")["object"][1]=="五藏菀热" and
            overrides["SW75.34@7"]["original"]["object"][1]=="五藏菀熟","菀熟两处作用域")
    require(all(read(k)["time"]==dict(op="recurring",period="season",month="last",
                 duration_days=18,repetitions=4,total_days=72) for k in data["SWA.1042"]["items"]),"季月日数")
    require(read("SW70B.19@7")["object"][1]=="静" and read("SW70B.19@9")["object"][1]=="不成" and
            all(read(k)["when"]==["and","阳明司天"] and read(k)["subject"][1]=="介虫"
                for k in data["SWB.1603.a"]["items"]),"介虫两项")
    require(read("SW05.53@2")["subject"][1]=="二阳病" and
            "不得便泻" in read("SW05.61@5")["when"],"隐曲异义")
    _check_guards(read)
