"""《温病条辨》余下二元、复合关系的论元与方向。旧切片和补正锚点分存。"""
from copy import deepcopy
from global_ledger import require

CORRECTIONS={
    "WB03D.43@27":("又不可固執養陰之說，而滅其陽火。","不可固执养阴的后果至灭其阳火为止，后句另列中焦方。"),
    **{f"WB03D.43@{j}":("故本論中焦篇列益胃、增液、清燥等湯，","中焦篇三方同列，旧引只到前一句灭其阳火。") for j in (28,29,30)},
    **{f"WB03D.43@{j}":("下焦篇列復脈、三甲、五汁等復陰之法，","下焦篇复阴三法承后句，旧引错指中焦三方。") for j in (31,32,33)},
    "WB03D.43@34":("下焦篇列復脈、三甲、五汁等復陰之法，乃熱病調理之常理也；","常理二字与前列复阴法共读。"),
    "WB04C.12@44":("陽竅用成數，七、八成數也。","补足阳窍所用的两个成数。"),
    "WB04C.12@59":("十一者，一也；","者字领下，补足所归的一。"),
    "WB04C.12@60":("九為老，","旧引仍在解释十一，本项说九。"),
    "WB04C.12@61":("一為少，","旧引说九，本项说一。"),
    "WB04C.12@62":("老成而少生也。","旧引只到一为少，本项对举老成、少生。"),
    "WB04C.12@63":("九為陽數之終，","旧引只到老成少生，本项说九为终。"),
    "WB04C.12@64":("一為陽數之始，","旧引说九为终，本项说一为始。"),
}

# 所有关系共用两端有名角色。必要时复原前后倒装、分列的对象、部位和话语归属。
# 显式限定只作用于各自列出的句子；不按同字推广。
_SLOTS={}


def _tag(block,op,pair,**details):
    left,right=pair.split()
    for part in block.split():
        code,indices=part.split("@")
        for i in indices.split(","):
            key=f"WB{code}@{i}"
            require(key not in _SLOTS,key)
            _SLOTS[key]=(op,left,right,details)


_tag("00B.6@58,59","includes","collection member",members=["伏气为病","时令现气为病"],distributes=True,excluded="戾气之变")
_tag("00B.33@30","site","sign target",bearer="邪",site="肾部",depth="至深")
_tag("00B.33@31","site","sign target",bearer="邪",site="肝部",depth="至深",observations=["热","痉"])
_tag("00C.5@1","trajectory","channel path",motion="络",site="阴器")
_tag("00C.8@2","located","bearer site",reference="心",position="下")
_tag("00C.14@5","trajectory","channel path",motion="下贯",site="腨内")
_tag("00C.15@7","called","practice name",requires=["病未发","见赤色"],action="刺",speaker="刺热篇经文")
_tag("01A.8@15","correspondence","part counterpart",domain="三才",speaker="经文")
_tag("01A.8@17","origin","cycle first",domain="地支",position=1)
_tag("01A.9@9,10,11,12,13","correspondence","orientation counterpart",origin="东",domain="五行六气")
_tag("01A.9@17,18,19,20","correspondence","orientation counterpart",origin="西",domain="五行六气")
_tag("01A.9@14 04C.12@32","located","element position",position="中",domain="方位")
_tag("01A.9@16,21","correspondence","element direction",domain="方位")
_tag("01A.12@4,5,6,7","includes","collection member",use="exclude",applies_to=["WB01A.12@1","WB01A.12@2"],is_prohibition=False)
_tag("01A.20@41,42,43","material","procedure material",speaker="吴又可",operation="加",domain="三阳经加法",endorsed=False)
_tag("01B.10@1","site","sign target",context="太阴温病",bearer="邪",channel="肺经",division="气分")
_tag("01C.2@2","located","bearer site",channel="足太阳",division="表",negated_scope="location")
_tag("01C.6@27","site","sign target",division="气分",negated_scope="exclusive",does_not_exclude="气分")
_tag("01C.11@6,12 02C.21@3 02J.5@3","site","presentation site",bearer="病邪")
_tag("01C.33@10","trajectory","region path",channel="肝经",motion="经过",sites=["肾囊前","肾囊后"],distributes=True)
_tag("01C.36@7","called","presentation name",speaker="经文")
_tag("01C.36@8","trajectory","channels path",channels=["少阴","少阳"],site="喉咙",motion="循",distributes=True)
_tag("01C.36@15","trajectory","channels path",channels=["手少阳","足少阳"],site="耳中",motion="入",distributes=True)
_tag("01D.11@20","site","material part",role="药用部位")
_tag("01D.50@3","site","presentation site",groups=["寒热","舌白不渴"],distributes=True,additional="兼吐血另论血分")
_tag("01E.3@1","cooccurs","condition companion",components=["湿","热"],predominance=None)
_tag("01E.4@37","cooccurs","condition companion",scope="吴氏反驳中热纯无阴")
_tag("01E.4@40,41","correspondence","cited_term local_term",from_system="洁古",to_system="本论",interpreter="吴瑭",domain="暑温湿温之辨")
_tag("01G.12@1","site","subtype depth",parent="疟",degree="至浅",outlook="易解",later="稍缓则深")
_tag("01I.2@6","correspondence","stems counterpart",members=["丙","丁"],site="手",speaker="吴瑭引灵枢")
_tag("01I.2@7","correspondence","branches counterpart",members=["辰","巳"],site="足",speaker="吴瑭引灵枢")
_tag("01I.4@12","cooccurs","condition companion",modality="必",context="寒与燥之气化")
_tag("01I.8@8","called","phenomenon name",speaker="古人",domain="燥与小寒")
_tag("01I.21@4,5","correspondence","pulse element",domain="脉长短")
_tag("01I.21@6,7","correspondence","pulse quality",domain="脉滑涩")
_tag("01I.56@52","listed_member","chapters topic",chapters=["天元纪","气交变","五运行","五常政","六微旨"],count=6,counted="气")
_tag("02A.4@9","correspondence","sign tendency",later_sign="喘",already_present=None)
_tag("02A.4@18","correspondence","sign counterpart",part="苔",colour="黑",element="水")
_tag("02A.4@19","correspondence","sign counterpart",part="苔",dominant="水",subordinate="火")
_tag("02A.5@4","correspondence","element counterpart",source="万物",destination="土")
_tag("02A.5@5","transmission","condition path",via="阳明",scope="吴氏论胃为十二经之海",current_site=None)
_tag("02A.28@10","site","presentation site",sign="哕",course="断续",reference="治属")
_tag("02C.2@6","correspondence","context claim",intervention="误下",may_injure="阴",this_case="伤胸中阳气")
_tag("02D.9@3","trajectory","flavour path",first="心",transformation="燥")
_tag("02D.13@13","correspondence","duration counterpart",duration={"value":3,"unit":"月"},exact_days=None)
_tag("02D.19@1,2","located","organ position",reference="膈")
_tag("02F.3@5,6","correspondence","medium form",domain="水湿同源")
_tag("02F.32@10","reference","topic direction",antecedent="WB02F.32@9",scope="后凡言痛",sign_report=False)
_tag("02F.36@20","correspondence","animal counterpart",element="水",organ="肾")
_tag("02F.42@2,3","possible_sign","condition alternative",choice="WB.669.scope",sufficient_for_prescription=None)
_tag("02G.28@13","material","material role",role="佐",prescription="走马汤",speaker="沈目南",targets=["肺气","大肠之气"])
_tag("02G.31@5,6","correspondence","presentation mechanism",domain="寒痛与呕")
_tag("02G.35@2","correspondence","animal counterpart",origin="土精",correlate="月魄",attributes=["浊","灵"])
_tag("02G.39@3 06D.2@22","correspondence","bearer trigram",domain="易象")
_tag("02H.20@7","site","part position",whole="柿",function="归束")
_tag("02H.31@2","site","presentation site",observations=["脘闷","便溏"])
_tag("02H.52@5,6","site","condition site",context="湿温内外湿合")
_tag("02I.2@16","site","presentation site",observations=["寒战","热炽"])
_tag("02I.17@1","correspondence","prescription role",indication="痹",role="祖方")
_tag("02I.17@5","called","presentation name",speaker="吴瑭引经",site="四肢",motion="游走")
_tag("02I.22@15,16,17","listed_member","topic example",context="吴氏概述金匮黄疸论",cooccurrence_required=False)
_tag("02I.29@2,3","correspondence","organ counterpart",speaker="沈目南",domain="水谷与营卫")
_tag("02I.40@14","correspondence","context counterpart",organ="肺",element="金",governs="气",polarity_of_qi="阳")
_tag("02I.40@15","correspondence","context counterpart",organ="脾",element="土",generates="金")
_tag("02J.47@1","located","channel reference",proximity="切近")
_tag("02K.2@9","site","pathogen location",site="中",distribution="弥漫")
_tag("02K.6@1","site","condition site",organs=["脾","胃"],priority="首当其冲")
_tag("02K.54@1","site","pathogen location",site="经",frequency="多",relative_depth="浅")
_tag("02K.54@2","site","pathogen location",comparison="疟邪在经")
_tag("02K.64@2","site","condition location",division="气分",degree="偏")
_tag("02K.69@31","trajectory","materials destination",members=["黄连","黄柏"],regions=["中焦","下焦"],distributes=True)
_tag("02K.69@32","trajectory","material destination",regions=["中焦","上焦"])
_tag("03A.4@1 03B.20@1","site","condition site",bearer="温邪",duration="久")
_tag("03A.8@6","site","condition location",site="三阴",priority="首当其冲")
_tag("03A.21@17,19","called","material name",preparation="晒干",rebuked_by="吴瑭",endorsed=False)
_tag("03B.7@13 03G.27@7","trajectory","material destination",channel="肝经",motion="入")
_tag("03B.20@29","correspondence","trigram organ",domain="易象")
_tag("03C.4@1","site","condition site",bearer="邪")
_tag("03C.28@7","trajectory","channel path",site="喉咙",motion="循",speaker="柯氏")
_tag("03C.28@15","site","animal location",bearer="津液",site="肤",speaker="柯氏")
_tag("03C.41@12 03E.16@6","naming_rationale","prescription rationale",speaker="王晋三")
_tag("03D.43@28,29,30,31,32,33","listed_member","chapter example",phase="热病调理",use="复阴常法",joint_use=False)
_tag("03D.43@35,36,37","listed_member","chapter example",phase="热病调理",use="变法",when=["or","阳气素虚","误伤凉药"],joint_use=False)
_tag("03E.16@2","correspondence","channel counterpart",speaker="王晋三",context="一阳来复")
_tag("03E.24@2","site","context position",alternatives=["伏暑","湿温"],bearer="积留支饮",site="胁下",frequency="甚多")
_tag("03E.29@14","site","bearer position",site="肾",relation="藏")
_tag("03F.6@1","site","condition site",bearer="湿",context="湿久不治")
_tag("03F.6@8","trajectory","material destination",count=12,counted="经",motion="通行")
_tag("03F.6@15","trajectory","material_class destination",site="下焦",motion="达",example="草果",domain="子类药物")
_tag("03F.26@16","called","month name",speaker="俗说",month=4)
_tag("03F.42@51","trajectory","channel path",motion="入",site="心")
_tag("03F.55@1","site","condition site",bearer="邪")
_tag("03F.61@15","explanation","speaker claim",topic="疝瘕之证",count=None)
_tag("03G.3@30","trajectory","material destination",motion="入",sites=["肺","大肠"])
_tag("03G.3@34","trajectory","material destination",part="子",site="下焦",motion="直达")
_tag("03G.10@12","called","material name",speaker="仙家")
_tag("03G.10@26 06C.6@54","habitat","material origin",precision="地域")
_tag("03G.23@7","trajectory","region path",channels=["少阳","厥阴"],motion="经过",site="胁下")
_tag("03G.23@9","site","condition location",organs=["肝","胆"])
_tag("03G.23@13","site","condition site",bearer="所结积块",antecedent="WB03G.23@7")
_tag("03G.23@19","called","condition name",presentation="疟结为癥瘕",speaker="金匮")
_tag("03G.23@22","correspondence","bearer counterpart",components=["气","血"])
_tag("03G.23@23","correspondence","bearer counterpart",aspects=["盈缩","进退"],correlate="天地",modality="必")
_tag("03H.2@2","site","condition site",requires=["and","无他证","饮食如故"])
_tag("03H.35@4","correspondence","region counterpart",point="环跳",channel="胆")
_tag("03H.35@5","site","region position",channels=["太阳","督脉"],configuration="太阳夹督脉")
_tag("03H.41@19","site","treatment target",channel="厥阴",negated_scope="exclusive",does_not_exclude="厥阴")
_tag("03H.41@20","trajectory","channel path",motion="络",site="胸")
_tag("03H.61@19","trajectory","material destination",motion="下达",site="膀胱")
_tag("03I.3@10","dosage_form","prescriptions formulation",members=["三甲复脉汤","定风珠"],distributes=True,excluded="专翕大生膏")
_tag("03I.3@26 04C.6@5","trajectory","flavour path",first="心")
_tag("04A.5@20,21,22,23,24","correspondence","context counterpart",domain="五行四时")
_tag("04A.7@29","action","agent account",patient="喻氏",actions=["历数","评议"],speaker="吴瑭")
_tag("04A.7@32,33,34","action","agent account",speaker="吴瑭",domain="评伤寒注家")
_tag("04A.9@26","correspondence","phenomenon counterpart",feature="风的方位",seasons=4,divisions=8)
_tag("04A.11@3,4,5,6,7,8","listed_member","collection work",context="吴氏所列医经")
_tag("04A.11@9,10,11,12,13","listed_member","collection genre",exhaustive=False)
_tag("04B.9@24","trajectory","region path",channel="肝经",site="前阴",motion="蟠结")
_tag("04B.9@27,41,42","called","presentation name",speaker="俗说",endorsed=False)
_tag("04B.11@26,27","located","opening position",motion="开")
_tag("04C.10@5,6,8,9","correspondence","lines counterpart",domain="卦爻")
_tag("04C.12@62","correspondence","categories counterpart",domain="九窍生成之数",pairs=[["老","成"],["少","生"]],human_age=False)
_tag("04C.15@31,32,33,34","action","agent conduct",domain="伦理",purpose="不负天地付畀")
_tag("05B.12@1","site","condition site",phase="产后",bearer="虚",count=8,counted="脉")
_tag("06A.5@2","called","discipline name",speaker="古人")
_tag("06A.7@16","called","body_part name",speaker="俗称",refers_to="WB06A.7@15",context_age={"value":24,"unit":"岁"},population="男子",age_restricts_name=False)
_tag("06A.9@6,7,8","correspondence","population counterpart",domain="时令方位五行",is_birth_season=False)
_tag("06A.9@14","correspondence","function flavour",domain="胃气")
_tag("06A.15@8","called","condition name",speaker="俗说",endorsed=False)
_tag("06C.4@26,28","correspondence","later_term earlier_term",domain="吴氏比较古今痉瘛名义")
_tag("06D.8@80","prescription_name","work name",method=["大汗","大下"],context="治痘",general_indication=False)
_tag("06D.14@6","action","agent response",context="痘顶初浑误作浆足",source="医者")
_tag("06E.4@27","site","pathogen site",speaker="沈目南")
_tag("06E.4@46","trajectory","channel path",motion="下络",site="阴器")
_tag("06E.4@56","trajectory","channel path",motion="注",site="胸中",branch=True)
_tag("06E.6@4","also_indicated","unspecified_prescription reported_indication",speaker="方书",endorsed=False,
     context="吴氏驳某方统治之说",segmentation="内伤产妇连读或分读未定")


# 同一主体的预期、诊断、命名与方后声称并不互推。所有补记只进入 application。
_PRIOR=set(_SLOTS)
_tag("00A.3@28","clinical_example","speaker attitude",action="轻率诊治",negated_scope="敢于",elapsed={"value":10,"unit":"年"},not_claimed="未曾治人")
_tag("00A.13@4","consequence","mismatch outcome",disease="重",treatment="轻",sequence=["病不愈","生疑"])
_tag("00A.13@5","consequence","mismatch outcome",disease="轻",treatment="重",affected="无辜")
_tag("01A.4@15","consequence","author criticism",speaker="吴瑭",compared="叔和",affected="后学",reason="仍守伤寒框架")
_tag("01E.4@47","consequence","context outcome",speaker="吴瑭",actor="时医",domain="对医道不明的批评")
_tag("00B.19@1","located","condition site",bearer="热",speaker="热病篇经文",separate="死不可治")
_tag("01B.48@2","located","condition judgment",bearer="热",site="营中",observed=["反不渴"],contrasts="WB01B.48@1")
_tag("01D.2@2","disease_site","presentation channel",condition="暑温",limb="手",channel_name="太阴",compared="伤寒",identity=False)
_tag("02A.27@2,3","located","symptom site",domain="哕声辨焦",diagnostic=True)
_tag("02C.13@1","located","condition site",bearer="邪",division="血分",observed=["不渴"],contrasts="WB02C.14@1")
_tag("02C.21@9","located","organ site",context="受升提摧迫",separate="昏痉")
_tag("02E.3@1","located","presentation site",bearer="病",negated_scope="当前所在",alternative_site=None)
_tag("02H.31@3","located","presentation site",observations=["身痛","舌白","脉模糊"],diagnostic=True)
_tag("03F.32@6","located","condition site",evidence="息促",diagnostic=True)
_tag("02A.3@1","transmission","condition destination",phase="current",scope="同次温病诊察",
     starting_site=None,exclusive=False,parallel_diagnosis="WB02A.3@2",direction_of_evidence="observation_to_site")
_tag("01A.8@34,43","injury","factor affected",domain="阴阳偏盛",modality="必",converse=False)
_tag("01A.20@10,11","injury","intervention affected",domain="误汗",cumulative=True,exclusive=False)
_tag("01D.16@3","injury","factor affected",domain="暑",modality="必",separate="表虚")
_tag("01I.56@14,15","injury","factor region",speaker="经文",domain="上下分部",region_is_agent=False)
_tag("04A.5@29","injury","season factor",affected="人",season="正秋",factor="燥",contrasts="初秋伤湿")
_tag("01A.13@26","cooccurs","condition companion",negated_scope="兼寒风",observed=["不恶风寒"])
_tag("01C.12@22","avoidance","condition action",negated_scope="忌泻",positive_advice=False,
     separate={"requires":"里结","action":"微通","excluded":"大泄"})
_tag("01D.42@11","avoidance","condition material_class",context="手厥阴暑温舌白滑",target_type="柔润药")
_tag("01H.22@19","avoidance","condition material_class",speaker="喻嘉言",context="肺燥阴气所存甚少")
_tag("02C.23@3","avoidance","condition action",target_type="治法")
_tag("02C.23@4","avoidance","condition risk",target_type="病势",is_action=False)
_tag("01C.19@7","also_indicated","prescription presentation",groups=["飞尸卒厥","五痫中恶"],separate="大人小儿痉厥之因于热者")
_tag("02G.26@1","also_indicated","prescription presentation",episode="卒中恶",listed=["腹胀痛","口不能言"])
_tag("02G.26@2,3,4","also_indicated","prescription presentation",context="九痛丸方后",joint_evidence_required=None)
_tag("02G.26@5","also_indicated","prescription presentation",listed=["落马","坠车","血病"],exhaustive=False)
_tag("02G.30@5","also_indicated","prescription presentation",speaker="外台转引",context="走马汤方后")
_tag("02G.34@7","also_indicated","prescription claimed_use",context="立生丹方后",indication="死胎",claimed_result="下",evidence="方文声称")
_tag("02G.34@9","reported_view","prescription claimed_result",operation="调涂",route="外用",indication="蝎蜂螫",
     context="立生丹方后",timing="立",not_name=True,following_caution="孕妇忌之")
_tag("01D.33@1","prescription_heading","base_formula heading",base="清络饮",layer="方题",substitution=False,
     ingredients_from="WB01D.34")
_tag("01I.2@9","change","initial final",speaker="前人",process="化",result="火")
_tag("03G.23@36","change","phase trend",cycle=["亏","满"],yin="盈",yang="缩",domain="月相")
_tag("03G.23@37","change","phase trend",cycle=["满","亏"],yin="消",yang="长",domain="月相")
_tag("06A.3@47","change","topic trend",covariate="医者愈多",domain="吴氏论儿难",measured_rate=None)
_tag("06E.4@68","change","patient trend",condition="咳嗽",course="年重一年",initial_age={"values":[8,9],"unit":"岁"},
     current_age="将五十岁",speaker="吴瑭",generalizable=False)

# 预期的对象细分到具体事件。预期不提供实际发生的证据，事件内明否不反转整条命题。
_tag("00C.2@4","expectation","condition prediction",speaker="岐伯",event="能食",positive=True,phase="得汗后")
_tag("00C.2@5","expectation","condition prediction",speaker="岐伯",event="复热",positive=False,phase="得汗后")
_tag("01B.48@1","expectation","condition prediction",event="渴",positive=True,observed_contrast="WB01B.48@2")
_tag("01F.28@3","expectation","intervention prediction",event="暑湿俱解",then="清阳复辟",instrument="瓜蒂",context="热少湿多阳郁")
_tag("02A.12@5","expectation","presentation prediction",event="愈",method="辛凉透表重剂",after="逐邪外出")
_tag("02A.21@5","expectation","prescription prediction",event="排便",after="服牛黄丸",condition="内窍开",actual_outcome=None)
_tag("02A.28@2","expectation","presentation prediction",event="愈",speaker="吴瑭引金匮",after="察前后不利处并利之",site=None)
_tag("02B.39@3","expectation","condition prediction",event="死",context="阳明温病应下失下正虚不运药")
_tag("02B.40@1","expectation","condition prediction",event="死",speaker="吴瑭引经",context="下而不通")
_tag("02B.40@9","expectation","method prediction",event="生",after="邪退正存一线继用大队补阴",modality="可以")
_tag("02B.40@25","expectation","condition prediction",event="肾液消亡",modality="有虞",risk=True)
_tag("02B.40@32","expectation","course prediction",event="自下",prescription="增液汤",after_doses=2,actual_outcome=None)
_tag("02C.2@9","expectation","intervention prediction",event="胃气降",then="呕止",ingredient="姜汁")
_tag("02C.14@1","expectation","course prediction",event="渴甚",observed_contrast="WB02C.13@1")
_tag("02G.28@16","expectation","prescription prediction",event="愈",after="邪从后阴尽除",speaker="沈目南")
_tag("02G.28@17","expectation","delay prediction",event="死",speaker="沈目南",context="中恶实证")
_tag("02G.30@3","expectation","prescription prediction",event="下",after="饮白汁",speaker="外台转引",is_order=False)
_tag("02I.2@12,13","expectation","condition prediction",event="治疗难易",result_is_cure=False)

# 名称、命名的理由和病证的辨名分列。特别保留“不兼湿不得名暑温”的否定范围。
_tag("00C.8@1 03G.3@14 03G.13@4","called","body_part name",domain="本段解名")
_tag("01A.6@3","called","work name",basis="首揭诸温之大纲")
_tag("01A.9@4","called","referent name",domain="少阳少阴生成万物之说",optional=True)
_tag("01A.10@1","called","presentation diagnosis",system="吴氏上焦",unfixed=["渴","不渴"],alternatives=["脉不缓不紧而动数","两寸独大"])
_tag("01A.11@4","called","pulse name",domain="动数脉候",reading="经谓之")
_tag("01A.13@2","called","presentation diagnosis",speaker="吴瑭引仲景",system="所引太阳病",prescription_inferred=False)
_tag("01D.53@1","called","condition diagnosis",population="小儿",onset="卒然",event="痉厥")
_tag("01E.3@2,5","called","condition diagnosis",context="暑兼湿热",exclusive=False)
_tag("01E.5@1","called","history diagnosis",exposure="长夏受暑",onset="过夏而发",same_course=True)
_tag("01F.2@1","called","presentation diagnosis",context="上焦第四十三条",season_is_exclusive=False)
_tag("01I.56@25","called","presentation diagnosis",context="阴邪上逼而阳不能降")
_tag("02A.10@18","called","base_formula name",remove=["芒硝"],add=[],domain="方名对比")
_tag("02A.10@19","called","base_formula name",remove=["枳实","厚朴"],add=["甘草"],domain="方名对比")
_tag("02F.3@21","called","course name",source="古称",process=["湿久","生热"])
_tag("02I.29@4","called","presentation diagnosis",speaker="沈目南",context="风入胃家气分")
_tag("02K.1@6","called","topic diagnosis",antecedent=["舌白脘闷","寒起四末","渴喜热饮"],mechanism="湿蕴")
_tag("02K.7@6","called","condition name",source="俗名",context="湿温内蕴饮食停滞")
_tag("02K.19@8","called","base_formula name",add=["陈仓米"],amount="各等分",context="热毒冲胃噤口")
_tag("03A.4@21","called","topic name",base="复脉汤",remove=["参","桂","姜","枣"],add=["白芍"])
_tag("03E.18@12","called","candidate name",necessary_for_name="兼湿",negated_scope="得名暑温",sufficiency=None)
_tag("03F.2@5","called","topic name",medium="土中",domain="水湿异出同源")
_tag("03G.10@28","called","material name",context="石黄来自舶上",origin="外洋")
_tag("03G.17@3","called","topic diagnosis",course=["疟邪久羁","因疟成劳"])
_tag("03G.22@3","called","topic diagnosis",antecedent=["疟久不解","胁下成块"])
_tag("04A.9@28","called","phenomenon name",season="立春",orientation="艮",status="常")
_tag("04A.9@31","called","phenomenon name",season="立春",orientation="坤",status="变")
_tag("04B.9@43","called","presentation name",source="相传",context="吴氏列举痧证俗名",diagnosis_inferred=False)
_tag("04C.15@15","called","referent name",basis="无鳞介毛羽")
_tag("05C.6@11","called","context method_name",method="补肾阴以配心阳",context="产后肾液虚")
_tag("06B.29@12","called","presentation diagnosis",context="过暖汗多亡血",organ="肝")
_tag("06C.4@20","called","work name",negated_scope="书中名目",excluded_inference="未见此病")
_tag("06C.8@29","called","referent name",basis="循太阳外出捍卫外侮")
_tag("06D.10@1","called","presentation name",speaker="相传",alternatives=["数十粒","百余粒"],common="根颗圆绽")

_tag("02A.10@9","naming_rationale","prescription rationale",named_element="承气",organ="胃",direction_of_qi="降")
_tag("02A.10@16","naming_rationale","prescription rationale",named_element="大",members=["大黄","芒硝","枳实","厚朴"],collective=True)
_tag("02B.11@23","naming_rationale","prescription rationale",members=["元参","麦冬","生地"],collective=True)
_tag("02B.15@7","naming_rationale","prescription rationale",organ="胃",target="用",body="阳",function="阴")
_tag("02G.2@35","naming_rationale","prescription rationale",named_element="四逆",action="救逆")
_tag("02G.19@13","naming_rationale","name rationale",basis="刮处血点",colour="红紫",analogue="沙")
_tag("02G.19@17","naming_rationale","name rationale",season="夏月",analogue="火",actual_fire_diagnosis=False)
_tag("02G.19@26","naming_rationale","prescription rationale",action="驱浊阴",target="中焦真阳")
_tag("03B.2@17,18","naming_rationale","prescription rationale",complementary=["刚御外侮","柔护内主"])
_tag("03B.20@21","naming_rationale","prescription rationale",ingredient="鸡子黄",analogue="珠形")
_tag("03F.4@5","naming_rationale","works practice",title_element="伤寒",context="宋元以来",not_diagnosis=True)
_tag("03F.11@8","naming_rationale","prescription rationale",organ="肾",sequence=["体立","用安"])
_tag("03G.23@14","naming_rationale","name rationale",components=["由疟而成","无已时"])
_tag("03G.27@3","naming_rationale","prescription rationale",principal="鳖甲",method="煎成丸")
_tag("03G.34@29","naming_rationale","prescription rationale",context="少阴三疟",action="扶阳")
_tag("03H.10@10","naming_rationale","prescription rationale",emphasis="护阴",exclusive=False)
_tag("03H.46@34","naming_rationale","prescription rationale",targets=["阴","阳"],action="固")
_tag("03H.63@13","naming_rationale","material rationale",quality="温润平和",association="从容")
_tag("04B.7@8","naming_rationale","name rationale",components=["寒象","时行病状相类"])
_tag("02I.35@9","named_as","formula name",named_after=["杏仁","石膏"],focus="上焦",scope="通宣三焦",substitution=False)
_tag("02I.22@35","explanation","condition explanation",method="辛热",prescription=None,source="吴氏论前人成法")
_tag("02J.14@10","action","subject action",context="前贤制方示法度",object_of_action="绝伦巧思",excludes="传授规矩")
_tag("03F.26@29","action","agent action",target="经文",domain="吴氏评论")
_tag("04A.7@26","action","agent action",target="方氏",domain="吴氏评论")
_tag("04C.15@13","action","agent action",domain="伦理")
_tag("06B.29@19","action","agent action",affected="小儿",sequence=["过暖","汗多","亡血"])
_tag("06B.3@12,13","naming_basis","prescription material",negated_scope="以此立名",absent_from_formula=None)
_tag("06B.22@2,3,4,5","subtype","condition subtype",context="先由吐泻",requires_all_subtypes=False,exhaustive=None)
_tag("06C.4@54,55","concurrent_sign","primary possible_concomitant",relation_scope="可兼",identity=False,required=False)
_tag("06D.8@90","attributed_to","speaker cause",effects=["轻者重","重者死"],interpretation="吴氏批评偏执",observed_frequency=None)
_tag("06E.2@4,5,6,7","material","condition material",operation="禁用",context="疹治误表",distributes=True)
_tag("06E.4@26","material","prescription material",operation="勿取",speaker="仲景（吴瑭转引）",scope="风寒")
_ADDITIONS=set(_SLOTS)-_PRIOR


def describe(key,f):
    spec=_SLOTS.get(key)
    if spec is None:return None
    op,left,right,details=spec
    s,v=f["subject"][1],f["object"][1]
    row=dict(operator=op,roles={left:s,right:v},direction=[left,right],
             mode=f["mode"],strength=f["strength"],quantifier=f["quantifier"],**deepcopy(details))
    if op in ("called","correspondence"):
        row["substitution"]=False
    if key in _ADDITIONS:
        row.update(when=deepcopy(f["when"]),unless=deepcopy(f["unless"]),
                   time=deepcopy(f["time"]),time_role=f["time_role"])
        if op=="expectation":
            row.update(observed=None,establishes_observation=False)
        if op=="also_indicated":
            row.update(clinical_instance=False,establishes_efficacy=False)
        if op in ("naming_rationale","naming_basis","called","named_as"):
            row.update(equivalence=False,establishes_efficacy=False)
        if op=="injury":
            if key!="WB04A.5@29":row.update(factor=s,affected=v)
            row.update(causal_direction=["factor","affected"])
        if op=="concurrent_sign":row["companion"]=v.removeprefix("可兼")
        if f["mode"]=="否定":require("negated_scope" in row,key)
    if key in ("WB03A.21@17","WB03A.21@19"):
        row["speaker"]=f["args"]["source_speaker"]
    if key.startswith("WB04A.5@") and op=="correspondence":
        season=next(season for season in ("春","夏","长夏","秋","冬") if v.startswith(season))
        row.update(season=season,feature=v[len(season):])
    if key.startswith("WB04A.7@") and s=="高氏":
        row.update(verb=v[:2],patient=v[2:])
    if key.startswith("WB04C.10@"):
        row.update(trigram=s[0],positions=["上","下"] if "上下" in s else ["中"],
                   polarity="阴" if "阴" in s else "阳")
        if key=="WB04C.10@9":row["by_position"]={"上":"君","下":"师"}
    if key in ("WB02D.19@1","WB02D.19@2","WB04B.11@26","WB04B.11@27"):
        row["position"]=v[-1]
    if key=="WB02F.42@3":row["components"]=["酒客","湿聚"]
    return row


def _anchors(block):
    out={}
    for row in block.strip().splitlines():
        part,q,why=row.split(maxsplit=2)
        code,nums=part.split("@")
        for n in nums.split(","):
            k=f"WB{code}@{n}"
            require(k not in out and k not in CORRECTIONS,k)
            out[k]=(q,why)
    return out


CORRECTIONS.update(_anchors("""
02D.1@2 小便不利者，甘苦合化，冬地三黃湯主之。 旧片只有前件，补足治法和所用方。
02J.49@9,10 故於小柴胡湯內，加乾薑、陳皮溫中， 旧片到方名为止，后接两味。
02K.6@9 脾，陰臟也 旧片只见脾，归类在下句。
03C.22@1 上條以脈不數而濡小，下利稀水，定其為虛寒而用溫澀。 原句连续给脉证和虚寒判断。
03D.43@17 或本虛邪不能張，須隨清隨補之類 旧片到病情为止，须字领治法。
03E.29@28 亦有治水之有餘、火之不足者，如介屬芒硝並能行水，水行則火復，乃從治也。 从治在例后点明。
03F.4@5 遂至人著一書，而悉以傷寒名書。 本项说以伤寒命名。
03F.4@6 陶氏則以一人而屢著傷寒書， 旧片仍谈命名，陶氏在下一句。
03F.4@7 且多立妄誕不經名色， 旧片仍谈著书次数。
03F.4@14 得其要領，效如反掌。 效果承得其要领。
03F.4@23 瑭所以三致意者，乃在濕溫一證。 所致意者在后句。
03F.4@24 蓋土為雜氣， 旧片只说湿温。
03F.4@25 寄旺四時， 本项说寄旺时间。
03F.4@26 藏垢納汙， 本项说容纳。
03F.4@27 無所不受， 本项说无所不受。
03F.30@6 去滓，溫服一碗。 旧片只含去滓，温服一碗在后。
04C.2@3 而人之受病，即從此而來。 此指上文六气变化。
04C.2@4 近人止知六氣太過曰六淫之邪， 六淫一名在后句。
04C.2@5 《內經》亦未窮極其變。 未穷其变指内经。
04C.2@7 以六乘六，蓋三十六病也。 补足乘积。
05A.9@12,13 余每用三甲復脈，大小定風珠及專翕大生膏而愈 吴氏列举所用诸方，旧片只到三甲复脉。
05B.2@7,8,9 或血下多而暈，或神昏煩亂，芎歸湯加人參、澤蘭、童便， 补引张石顽所举两支共同加味，不作吴氏主张。
06B.22@12,13,14,15,16 虛寒甚者，理中加丁香、肉桂、肉果、訶子之類， 病情后即接方和所加诸味。
06B.25@26,27,28 汗多神不寧有恐懼之象者，加龍骨、整琥珀、整硃砂塊 三味同承汗多、神不宁、有恐惧之象。
06C.8@16 日復一日，脾因鬱而水穀之氣不化。 旧片只有日复一日。
06C.8@17 水穀之氣不化而脾愈郁， 水谷之气不化为本句前件。
06C.8@18 水穀之氣不化而脾愈郁，不為胃行津液， 不为胃行津液是本项明否。
06C.8@19 不為胃行津液，濕斯停矣。 湿停在后句。
06C.8@20 土惡濕， 与上文湿停有别。
06C.8@21 濕停而脾胃俱病矣。 湿停后俱病在后句。
06C.8@41 猶敢恣用苦寒，峻傷其胃氣，重泄其脾氣哉！ 设问至哉字止。
06C.8@42,43,44,45,46,47 治法允推東垣、錢氏、陳氏、薛氏、葉氏，誠得仲景之心法者也。 五家与吴氏所评共在后句，前句仍属反问。
06C.8@66 考潔古、東垣，每用丸藥緩運脾陽， 补足常用剂型。
06D.2@27 故北口外寒水凝結之所，永不發痘。 旧片只列地点，补足否定。
06D.2@28 蓋人生之胎毒如火藥， 本项为胎毒之喻。
06D.2@29 歲氣之君火如火線， 此项喻岁气君火，旧片仍喻胎毒。
06D.2@30 歲氣之君火如火線，非此引之不發。 此字承岁气君火，补足否定。
06D.2@31 以是知痘證與溫病之發同一類也。 同类之断在后句。
"""))

SUPPLEMENT=_anchors("""
00B.6@58,59 瑭按伏氣為病，如春溫、冬咳、溫瘧，《內經》已明言之矣。亦有不因伏氣，乃司天時令現行之氣， 此二者分别承伏气与时令现气。
01A.13@11 桂枝湯主之。蓋溫病忌汗，最喜解肌， 原可用之指桂枝汤，仍要看后文初起恶风寒之辨。
01B.15@4 白虎加人參湯主之； 急用之指前方，倍人参另列。
01C.16@17,18 元參味苦屬水，補離中之虛；犀角靈異味鹹，闢穢解毒，所謂靈犀一點通。 二物指元参、犀角。
01D.41@3 手厥陰暑溫，清營湯主之； 不可与承前列清营汤。
01G.8@10,11 此喻氏甘寒之論，其超卓無比倫也。 两个宗之共指喻氏甘寒之论。
01I.8@19 按杏蘇散，減小青龍一等。 本段先明方名。
02C.13@3 邪在血分，清營湯主之。 不可与的对象为清营汤。
02C.21@1,2 心位正陽，受升提之摧迫則昏痙，至若壅補，使邪無出路， 此治斑疹之禁的两种治法在同段后文明言。
02K.7@28,29 老年陽虛積濕者難治。 上年伏暑、酒客积热与末项共承难治。
02K.19@11 名倉廩散， 勿用之承仓廪散。
03A.21@1 生地者，鮮地黃未曬乾者也， 地黄三种用法第一项。
03A.21@2 乾地黃者，乃生地曬乾， 地黄三种用法第二项。
03A.21@3 熟地制以酒與砂仁，九蒸九曬而成， 地黄三种用法第三项。
03C.17@7 下焦空虛則寒，即不下利，亦當溫補， 况字承上文温补。
03D.5@12 上焦用玉女煎去牛膝者，以牛膝為下焦藥， 仍用之指牛膝。
03E.22@1 熱入血室，與溫熱同法。 两项均承同法。
03G.23@13 脅下乃少陽厥陰所過之地， 所部之分依前文胁下解释。
05B.12@7 產後虛在八脈， 全赖乎此回指八脉。
06A.17@2,3,4,5 瘡家發汗者，虛痙也。 前列各项分承虚痉。
06A.17@8 熱痙也（按此皆瘛證屬火，後世統謂之痙矣，後另有論）。 兼存热痉旧称与注文辨瘛。
06D.6@25 務於七日前先清其所感之外邪，七日後只有胎毒， 不夹杂之所指为外邪。
06E.2@17 繼用甘涼加旋覆草以救之； 咳大减者去之所指为旋覆。
06E.4@29 桑根下降， 勿取之的近指。
""")


def _tests(read):
    from global_books.wb_limits import _case_valid
    def accepts(k,p):
        return _case_valid(read(k)["when"],set(p),set())
    child=read("WB06B.25@14")["when"][1:]
    return dict(
        intestine=[accepts("WB03H.2@2",facts) for facts in
                   ([],["无他证"],["饮食如故"],["无他证","饮食如故"])],
        warming=[[accepts(k,facts) for k in ("WB03C.17@6","WB03C.17@7")] for facts in
                 (["下焦虚寒","不下利"],["下焦虚寒","下利稀水"],["下焦虚寒","便脓血"],["便脓血"],["下焦虚寒"])],
        decoction=[accepts("WB02F.42@1",facts) for facts in (["脘中痞闷"],["酒客湿聚"],["寒热","不饥","吞酸","形寒"])],
        additional=[accepts("WB06B.25@26",facts) for facts in
                    ([*child,"汗多","神不宁","有恐惧之象"],[*child,"汗多","神不宁"],
                     [*child[:-1],"汗多","神不宁","有恐惧之象"])],
        cited=[accepts("WB05B.2@7",facts) for facts in (["血下多","晕"],["神昏","烦乱"],["血下多","烦乱"])],
        age={str(n):read("WB06A.7@"+str(n))["time"] for n in (9,10,11,15,16,23,24,25,29,31)})


def generate(research,read,overrides):
    locs={v["key"]:v for v in research["locations"] if v["book"]=="温病条辨"}
    anchors={}
    for key,(quote,basis) in {**CORRECTIONS,**SUPPLEMENT}.items():
        line,index=key.split("@")
        loc=locs[line]
        x=loc["items"][int(index)-1]
        require(x["id"]==key and x["quote"]==loc["text"][x["start"]:x["end"]]
                and loc["text"].count(quote)==1 and quote!=x["quote"],key)
        anchors[key]=dict(line=loc["line"],chapter=loc["chapter"],clause=loc["clause"],
                          prior=x["quote"],quote=quote,basis=basis,
                          role="corrected" if key in CORRECTIONS else "additional")
    return dict(items={k:describe(k,read(k)) for k in _SLOTS},
                alternatives={k:{tag:describe(k,f) for tag,f in overrides[k].items()}
                              for k in _SLOTS if overrides.get(k)},
                anchors=anchors,tests=_tests(read),
                limit="角色次序只给关系的读取方向，不给逆向蕴含。名称、对应与引说不能单独生成同义。补引不改原分项，也不增加处方的适用人群。")


def verify(research,read,overrides,data):
    require(data==generate(research,read,overrides),"温病实参读回")
    rows=data["items"]
    require(len(_PRIOR)==206 and len(_ADDITIONS)==141 and set(rows)==_PRIOR|_ADDITIONS,"温病实参范围")
    for k,a in rows.items():
        f=read(k)
        x,y=a["direction"]
        require(x!=y and a["roles"]=={x:f["subject"][1],y:f["object"][1]} and
                a["quantifier"]==f["quantifier"] and a["mode"]==f["mode"],k)
        if a["operator"] in ("called","correspondence"):
            require(not a["substitution"],k)
    require(rows["WB02G.28@13"]["roles"]==dict(material="杏仁",role="佐") and
            rows["WB02G.28@13"]["prescription"]=="走马汤","杏仁为佐")
    require(rows["WB01C.6@27"]["negated_scope"]==rows["WB03H.41@19"]["negated_scope"]=="exclusive"
            and rows["WB01C.2@2"]["negated_scope"]=="location","非独在与不在")
    require([rows["WB04A.5@"+str(j)]["season"] for j in range(20,25)]==["春","夏","长夏","秋","冬"],
            "季节对应")
    require(rows["WB01C.36@8"]["channels"]==["少阴","少阳"] and
            rows["WB01C.36@15"]["channels"]==["手少阳","足少阳"],"两种皆的分配")
    require(all(rows[k]["strength"]=="possible" and rows[k]["sufficient_for_prescription"] is None
                for k in ("WB02F.42@2","WB02F.42@3")),"两个或分支")
    require(all(rows[k]["endorsed"] is False and rows[k]["speaker"]==speaker
                for k,speaker in (("WB03A.21@17","今人"),("WB03A.21@19","北人"),("WB06E.6@4","方书"))),
            "被批评的他人说法")
    for tag,a in data["alternatives"].get("WB04B.9@42",{}).items():
        require(a["roles"]["name"]==("绞肠瘀" if tag=="original" else "绞肠痧"),tag)
    t=data["tests"]
    require(t["intestine"]==[False,False,False,True] and t["warming"]==[
        [True,False],[False,True],[False,True],[False,False],[False,False]],"久痢与虚寒")
    require(t["decoction"]==[False,False,True] and t["additional"]==[True,False,False]
            and t["cited"]==[True,True,False],"方证前件与或支")
    ages=t["age"]
    for j,n,unit in ((9,8,"月"),(10,8,"月"),(11,8,"岁"),(15,24,"岁"),(23,7,"月"),(24,7,"月"),
                     (25,7,"岁"),(29,21,"岁")):
        require(ages[str(j)]==dict(op="age",value=n,unit=unit,scope="person"),j)
    require(ages["16"] is None and ages["31"] is None and not rows["WB04C.12@62"]["human_age"],
            "俗名和数术不作临床年龄")
    require(read("WB00C.8@7")["quantifier"]==read("WB03F.6@15")["quantifier"]=="forall" and
            read("WB00C.8@7")["subject"][1]=="实痛" and read("WB00C.8@7")["object"][1]=="邪正相争",
            "凡实痛与凡子各限其类")
    require(read("WB06B.25@26")["args"]["prescription"]=="复脉汤" and
            read("WB03F.30@6")["args"]["quantity"]==dict(dimension="vessel",unit="碗",numerator=1,denominator=1),
            "加味与服法")
    require(not read("WB06B.25@14")["args"]["sweat_required"] and
            all(read(f"WB06B.25@{j}")["args"]["sweat_required"] for j in (26,27,28)),"汗可有无与汗多加味")
    require(read("WB02J.49@9")["when"]==read("WB02J.49@10")["when"]==["and","少阳疟","如伤寒少阳证","脉弦迟"]
            and all(read(f"WB02J.{line}@{j}")["args"]["prescription"]=="小柴胡汤"
                    for line in (48,49) for j in (3,4)),"少阳疟方名、脉证与加减")
    # 校验附加说明不会把预期改写成事实，或从方名反推适应证和成分。
    for k in _ADDITIONS:
        f,row=read(k),rows[k]
        require(all(row[a]==f[a] for a in ("when","unless","time","time_role","strength")),k)
        if f["predicate"]=="expectation":
            require(row["event"] and not row["establishes_observation"] and row["observed"] is None,k)
        if f["mode"]=="否定":require(row["negated_scope"],k)
    require(rows["WB00C.2@5"]["event"]=="复热" and rows["WB00C.2@5"]["positive"] is False,
            "精胜后预期不再发热")
    require(rows["WB01B.48@1"]["event"]=="渴" and rows["WB01B.48@2"]["observed"]==["反不渴"]
            and rows["WB02B.40@32"]["after_doses"]==2,"所期与所见分别记录")
    require(rows["WB01C.12@22"]["positive_advice"] is False and
            rows["WB03E.18@12"]["sufficiency"] is None,"不忌泻不推出应泻，兼湿不是充分条件")
    require(rows["WB02A.3@1"]["phase"]=="current" and rows["WB02A.3@1"]["exclusive"] is False
            and rows["WB02A.3@1"]["unless"]==["or","暑温","湿温","温疟"],"中焦首条病位与例外")
    require(rows["WB02A.10@18"]["remove"]==["芒硝"] and rows["WB02A.10@19"]["add"]==["甘草"]
            and rows["WB02G.34@9"]["route"]=="外用" and rows["WB02G.34@9"]["not_name"],"方名变体和方后立效")
    require(rows["WB04A.5@29"]["season"]=="正秋" and rows["WB04A.5@29"]["factor"]=="燥" and
            rows["WB04A.5@29"]["affected"]=="人","正秋为时，燥为所伤之气")
    for k,term in (("WB01A.11@4","燥"),("WB01D.33@1","清络饮加甘桔甜杏仁麦冬汤知母"),
                   ("WB01H.22@19","病寒降火正治药")):
        if "original" in overrides.get(k,{}):
            alternative=data["alternatives"][k]["original"]
            require(alternative["roles"][alternative["direction"][1]]==term!=read(k)["object"][1],k)
