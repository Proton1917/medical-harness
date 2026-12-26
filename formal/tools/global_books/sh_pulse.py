"""浮数、浮紧及但浮的局部书证。只登记候选，不修改分书公式或启用跨条对应。"""
import re
from itertools import product
from global_ledger import require
from outline import FORMAL

LEAN="MedicalHarness.Global.Books.SH.Pulse."
# 列出原句切片、分项、读法依据、脉位、可比较的分量。- 为原文未指定，不充当任意部位。
# analytic 原句分说各分量，linked 明有连接词，compact 连书须释义，contrast 为局部对举。
# context 和 control 单列判病、部位和时序边界，不能由同一行出现两个字生成兼脉。
PASSAGES="""
25|凡脈大、浮、數、動、滑|2-6|control|-|-|列举阳脉名，不要求五者同见。
26|其脈浮而數|2-4|linked|-|浮數|能食、不大便仍是全句所及，不能由浮数单独诊阳结。
37|脈浮而緊者，名曰弦也|1-4|linked|-|浮緊|称弦是命名判断，按之不移与转索无常另列，不反推所有弦脉都浮紧。
39|脈浮而緊，按之反芤|2-5|linked|-|浮緊|按诊另有反芤，不把按之所得替代前面两项。
40|若脈浮而數，按之不芤|1-3|linked|-|浮數|按之不芤为明确否定，未按不算不芤。
41|脈大而浮數|2,3|compact|-|大浮數|大另在主体，不因取浮数而删除大。
43|脈浮數而微|1-6|analytic|-|浮數微|后文分别讲浮、数、微而解。须分别保留问中身凉和及答中解时。
44|寸口、關上、尺中三處，大小、浮沈、遲數同等|2,3|control|-|-|比较三处，不把对举的六个字作脉象同时出现。
47|寸口脈浮為在表|1-4|context|寸口|浮|表是本句判断，不能将浮与表作全书双向定义。
49|寸口脈浮而緊，浮則為風，緊則為寒|1-5|analytic|寸口|浮緊|浮、紧的释词分别及风寒。发汗另需营卫俱病、骨节烦疼。
50|趺陽脈浮而數，浮則傷胃，數則動脾|2-5|analytic|趺阳|浮數|浮伤胃、数动脾。此前迟缓及其后数改微分时。
50|其數先微，脈反但浮|6-17|contrast|趺阳|浮|数先微、数改微限定变化，未说所有其他特征都消失。
56|諸脈浮數|1,2|compact|-|浮數|发热是预期。痛处与饮食如常仍保留，后段浮迟另论。
61|脈浮而數，浮為風，數為虛|1-5|analytic|-|浮數|本句释风与虚，不交换趺阳伤胃、动脾的判断。
62|浮滑之脈數疾|1-5|context|-|浮滑數疾|由浮滑相搏到数疾，再与发热汗出同判。不可丢掉滑而套用浮数。
79|脈有弦、緊、浮、滑、沈、濇|2-7|control|-|-|此为六名列举。
88|滑者緊之浮名也|6|control|少阴|-|浮名所在是命名句，不直接抽取紧浮。
99|趺陽脈緊而浮|1-4|analytic|趺阳|緊浮|原序紧而浮，随文分别释气寒和腹满绞痛。
99|浮緊相摶|5-7|context|趺阳|浮緊|同段次序相反，相搏另为关系，不能用两个观察代替相搏。
112|諸陽浮數為乘府|2|compact|诸阳|浮數|保留诸阳限定，乘府是所属判断。
207|脈浮緊，發熱汗不出者|7,8|compact|-|浮緊|禁桂枝尚须发热且汗不出，不径改为禁止发汗。
257|脈浮，自汗出，小便數|1|control|-|浮|数属小便频次。
301|脈浮細而嗜臥者|1|context|-|浮細|浮细且嗜卧为前支。
301|脈但浮者|3|contrast|-|浮|就浮细一支对读，成注排细，玉函无但字。
303|脈浮緊|1-5|compact|-|浮緊|大青龙汤另需发热恶寒等。微弱有汗是另一分支。
327|先發汗不解，而復下之，脈浮者不愈|1-5|context|-|浮|此处先汗又下，不能把已行处置当作许可。
329|脈浮緊|1-7|compact|-|浮緊|第46条须无汗、发热、身疼、八九日不解、表证仍在；服后另看。
331|脈浮緊|1|compact|-|浮緊|自衄者愈，不据此推出当发汗。
335|脈浮數者|1-6|compact|-|浮數|误下后身重心悸禁汗，尺中微作解释。原文未说明下后仍浮数或已不浮数。
337|脈浮緊者|1-6|compact|-|浮緊|尺中迟限制一般汗解。金鉴解寸关浮紧、尺迟，部位不可抹平。
339|脈浮者，病在表|1-3|context|-|浮|可发汗与宜麻黄汤是两种语气，其他脉象未定。
341|脈浮而數者|1,2|linked|-|浮數|成注分别释浮、数，不据此统一全部可汗条件。
347|傷寒脈浮緊|1|compact|-|浮緊|另有不发汗、因致衄的病史。
351|脈浮數|1,2|compact|-|浮數|已发汗解后半日许复烦，另取更汗与桂枝汤。
411|脈浮數|1|compact|-|浮數|发汗已、烦渴不可省去。
454|咽喉乾燥者，不可發汗|1|control|-|-|禁汗条未以某脉为条件。一般指征能否压过禁令须另论。
523|寸口脈浮而緊|1-3|linked|寸口|浮緊|伤寒腹满谵语同见，肝乘脾、纵、刺处均不只是脉名。
542|微數之脈，慎不可灸|1-7|context|-|微數|禁灸段不补浮字。
542|脈浮，宜以汗解|8-16|context|-|浮|后句另起脉浮，汗解与汗出解分开。此句未说兼微数。
582|寸脈浮，關脈沈|2|different_sites|寸|浮|关沉另记。按之痛是所见，不能由寸浮推关沉。
584|寸脈浮，關脈小細沈緊|2,3|different_sites|寸|浮|紧在关，寸浮与关紧不组成同位浮紧。难治另有舌上白胎滑。
597|脈浮而動數|1-6,14-16|analytic|-|浮動數|浮、动、数各有释义；动数变迟在误下后，不能保留原时标。
615|脈浮者，必結胸；脈緊者，必咽痛|2-8|control|-|-|下后按不同脉分句，不保证同见或互斥。
653|脈浮而緊，而復下之，緊反入裏|1-3|linked|-|浮緊|复下后紧入里的判断不说明原位仍浮紧。
785|脈浮而緊|7-9|linked|-|浮緊|同条阳明中风，若下之另设后续条件。
809|脈浮而緊者|1,2|linked|-|浮緊|潮热有时保留阳明病限定。
809|但浮者|3|contrast|-|浮|成注与金鉴均用不紧解本处，但未由此排细或数。
855|脈浮而緊|1-17|linked|-|浮緊|咽燥、口苦、腹满而喘等属于本例；汗、温针、下各为假定处置。
880|脈但浮，無餘證者|1|contrast|-|浮|无余证另需。成注不弦大承第231条，连词范围另检验。
923|趺陽脈浮而濇|1-5|control|趺阳|浮濇|小便数不作脉数。
946|雖脈浮數者|1-4|compact|-|浮數|虽浮数是明列让步，许可还需无表里证、发热七八日。已下数不解另验。
1240|寸脈反浮數，尺中自濇|1|compact|寸|浮數|下利及尺涩均保留，清脓血是原句结果。
1395|浮反在上，數反在下|3-11|different_sites|上|浮|原文浮、数分列上下。旧主体浮数脉不可作同部位同见证明。
1700|弦緊者可發汗、鍼灸也，浮大者可吐之|6-8|control|-|-|弦紧与浮大是分支，浮大不可串为浮紧。
1734|寸口脈浮而緊，緊則為寒，浮則為虛|1-7|analytic|寸口|浮緊|与伤寒辨脉同有寸口浮紧，本处释浮为虚，另有血虚。
2032|脈浮而數|1|linked|-|浮數|腹满、发热十日、饮食如故均需，未因浮数改作第52条。
2089|其脈數而緊，乃弦|1-4|variant|-|數緊|据JGA3.2089.1首数取浮，后文数弦不改；弦是命名结论。
2148|趺陽脈浮而澀|1-7|control|趺阳|浮澀|小便数是涩的解释结果，未并入脉候。
2315|趺陽脈浮而數，浮即為氣，數即消穀而大堅|1-9|analytic|趺阳|浮數|紧代坚为字词异说，溲数不同于脉数。
2365|脈浮而緊|1-8|linked|-|浮緊|骨节疼痛属法当，本案反不痛、身重而酸、不渴。汗出即愈不等于主动发汗。
2377|寸口脈浮而遲|1-5|different_sites|寸口|浮遲|与趺阳分处，名曰沉是判断。
2377|趺陽脈浮而數，浮脈即熱，數脈即止|6-11|analytic|趺阳|浮數|热止相搏名伏，不把伏、沉补成原观察分量。
2462|尺脈浮為傷腎，趺陽脈緊為傷脾|1-7|different_sites|尺|浮|趺阳紧数与尺浮不可合为同位浮紧数。
2689|寸脈反浮數，尺中自澀|1|compact|寸|浮數|与伤寒363对读，仍留尺涩及下利范围。
2754|諸浮數脈|1-3|compact|-|浮數|发热为应当，原文另述反恶寒、有痛处。与伤寒论的饮食条件分开。
"""

ARCHIVE={
    "成":"註解傷寒論", "玉":"金匱玉函經", "康":"古本康平傷寒論",
    "鉴":"醫宗金鑑·訂正仲景全書傷寒論註", "心":"金匱要略心典",
    "辑":"金匱玉函要略輯義", "脉":"脈經"
}
# 第一栏为底本行。第二栏存档和存档行号，后两栏分别为原句切片和证据用途。
EVIDENCE="""
25 成18 凡脈大、浮、數、動、滑，此名陽也 诸名列举。
44 成64 尺中三處，大小、浮沉、遲數同等 分三处比较。
47 成69 寸口脈浮為在表，沉為在裡 原句限寸口。
79 成180 脈有弦、緊、浮、滑、沉、澀 六者分列。
88 成202 滑者緊之浮名也 这是名称解释。
257 成519 自汗出，小便數 数限定小便。
327 成598 先發汗不解，而復下之，脈浮者不愈 当下脉浮已有汗、下两项前情。
615 玉270 其脈浮者，必結胸。其脈緊者，必咽痛。 接续列支而非连书。
923 玉379 趺陽脈浮而澀，浮則胃氣強，澀則小便數 数是小便频次。
1395 玉642 浮反在上，數反在下，浮則為陽虛，數則為無血 上、下不可自行视作同部位。
1395 成1786 浮反在上，數反在下。 同样分处。
1700 心187 弦緊者可發汗針灸也。浮大者可吐之。 处置有所不同。
2148 心588 趺陽脈浮而澀。浮則胃氣強。澀則小便數。 小便数与脉数不同。
2462 心874 尺脈浮為傷腎。趺陽脈緊為傷脾。 浮、紧分属两部。
26 成20 其脈浮而數，能食，不大便者，此為實，名曰陽結也。 阳结须另有能食等。
37 玉86 脈浮而緊者，名曰弦也。弦者狀如弓弦，按之不移也。 命名与按之不移相连。
39 成55 浮為陽，緊為陰，芤為虛。 按诊反芤不与浮紧混成三个同层读数。
40 成57 浮、數，陽也。 两字分别列出。
41 玉89 其脈大而浮數，故知不戰汗出而解也。 保留大。
43 玉91 其脈浮數而微，病人身自涼和者，何也？ 浮数之外又有微。
43 成63 若身涼和，脈浮數而微者，則邪氣不傳而欲解也。 对照浮数而大。
49 玉97 寸口脈浮而緊，浮即為風，緊即為寒。 分释寸口两项。
50 玉98 營衛內陷，其數先微，脈反但浮 但浮承数先微。
50 成76 榮衛內陷，數復改微，是脈因前後度數如法 不将前后并为一次。
56 玉104 若有痛處，食飲如常者，畜積有膿也。 饮食条件只在本段对读。
61 成115 脈浮而數，浮為風，數為虛 与前文趺阳所释分开。
62 成117 浮滑之脈數疾，發熱汗出者 保留滑与数疾原词。
99 成240 趺陽脈緊而浮，浮為氣，緊為寒。浮為腹滿，緊為絞痛。浮緊相搏 同义分量的倒序不保证同一解释。
99 脉1150 趺陽脈緊而浮，緊則為痛，浮則為虛 浮与紧分释，所指另异。
112 成266 諸陽浮數為乘腑，諸陰遲澀為乘臟也。 乘腑是此句所断。
207 玉141 其人脈浮緊，發熱無汗，不可與也。 禁方有发热无汗前件。
301 玉160 與小柴胡湯，脈浮者，與麻黃湯。（37） 本处无但字。
301 康138 脈但浮者。與麻黃湯。 康平本有但。
301 成569 若脈但浮而不細者，則邪氣但在表也 排细限本处。
303 玉161 太陽中風，脈浮緊，發熱惡寒，身體疼痛，不汗出 另见头痛。
329 玉169 太陽病，脈浮緊，無汗而發熱，其身疼痛，八九日不解，其表候仍在 仍有完整方证限制。
329 成601 雖至八九日而表證仍在，亦當發其汗 不能只取浮紧。
331 玉170 太陽病，脈浮緊，發熱，其身無汗，自衄者愈。 反核自衄。
335 玉172 脈浮數，法當汗出而愈，若下之，身體重心悸者，不可發汗 预期与禁令分开。
335 成607 今尺脈微，身重心悸者，知下后里虛 尺微是此处解释。
335 鉴425 脈雖浮數不改，亟宜發汗者，亦必當諦其尺脈 喻昌讨论复诊仍浮数。
335 鉴426 誤下身重心悸，縱脈仍浮數，亦不可復發其汗。 张璐明设仍浮数仍禁复汗。
337 玉173 脈浮而緊，法當身疼頭痛，宜以汗解之 连书在此传本有而字。
337 康159 脈浮緊者。法當身疼痛。宜以汗解之。假令尺中遲者。不可發汗。 无而且保留例外。
337 鉴387 設若寸關脈浮緊，惟尺中遲者，則又不可發汗。 寸关、尺中分部是注家明释。
339 玉174 脈浮者，病在表，可發汗，宜麻黃湯。一云：桂枝湯。 同一许可另有异方。
339 脉823 脈浮者，病在表，可發其汗，屬桂枝湯證。 此处作桂枝汤证。
339 成611 浮為輕手得之，以候皮膚之氣。 轻手所得与按诊分层。
339 鉴359 然視其病皆傷寒無汗之表實 金鉴为第51、52条补入证候限定。
341 玉175 脈浮而數者，可發汗，宜麻黃湯。 传本亦有而字。
341 成613 浮則傷衛，數則傷榮 第52条成注分别释之。
341 鉴362 脈數何以知其未入裏也？以脈兼浮故可汗也。 刘宏璧以兼浮为据，同段另论无汗。
347 玉178 傷寒，脈浮緊，不發汗，因致衄者 另须病史。
351 玉180 傷寒，發汗已解，半日許，復煩，其脈浮數 已解又烦。
411 玉194 發汗後，脈浮而數，煩渴者，五苓散主之。 第72条连书对应有而字。
454 鉴2104 人雖有可汗之證，亦不可發汗也。 金鉴对咽喉干燥例的明文。
523 玉233 寸口脈浮而緊者，此為肝乘脾 仅此处寸口脉合并本条症候。
542 玉241 微數之脈，慎不可灸 分段一。
542 玉242 脈浮，當以汗解，而反灸之 分段二，不兼写微数。
542 玉243 脈浮故知汗出而解 分段三，以浮解释汗出。
582 玉257 按之痛，其脈寸口浮，關上自沉 关与寸口各有部位。
584 玉258 陽脈浮，關上細，沉而緊 正文寸、关与此阳、关不同，未自动统一。
584 成881 寸脈浮，關脈小細沉緊，名曰臟結。 逐部对照。
597 玉264 脈浮而動數，浮則為風，數則為熱，動則為痛，數則為虛 数释热、虚两项均存。
653 玉281 脈浮而緊，而反下之，緊反入里 复与反另见异读。
785 玉322 發熱惡寒，脈浮緊，若下之 与底本浮而紧对读。
809 玉332 陽明病，脈浮而緊，其熱必潮，發作有時，但浮者，必盜汗出。 两支直接对举。
809 成1115 若脈但浮而不緊者，止是表熱也 排紧限本处。
809 鉴823 而脈但浮不緊，是陽明病而見太陽中風脈也 金鉴也取不紧，其他病位解释另立。
855 玉356 陽明病，其脈浮緊，咽乾口苦 玉函省而。
855 成1165 脈浮發熱，為邪在表 成注据浮发热释表。
855 成1165 脈緊腹滿而喘，汗出，不惡寒，反惡熱，身重，為邪在裡 成注据紧腹满等释里。
880 成1190 若其脈但浮而不弦大，無諸里證者 对举弦大，未裁定不字所辖。
880 康469 脈但浮。無餘症者。與麻黃湯。 无余症明列。
946 成1258 若下後，數脈去而脈但浮 与浮脉去而数不解同段对读。
1240 玉500 下利，寸脈反浮數，尺中自澀者 分清尺涩。
1734 心220 寸口脈浮而緊。緊則為寒。浮則為虛。 这里释虚。
2032 心501 發熱脈浮數。表有邪也。 与原文浮而数对读。
2089 辑1143 其脈數。脈經。作其脈浮。 校记异文。
2089 辑1145 案辨脈法云。脈浮而緊者。名曰弦也。 限这段据辨脉法改读。
2089 心552 其脈數而緊乃弦。 心典保留数。
2315 心735 診寸口而知營衛之並虛。診趺陽而知胃氣之獨盛。 同篇两部不可串接。
2365 心788 脈浮而緊。法當骨節疼痛。反不疼。 预期和所见不同。
2365 辑1614 今得傷寒脈。而骨節不疼。身體反重而痠。即非傷寒。乃風水外勝也。 所得脉名不直接成为病名。
2377 心795 趺陽脈浮而數。浮脈即熱。數脈即止。 只及趺阳段。
2377 辑1623 案此條文義不屬。不釋。 这是辑义所引金鉴的保留态度。
2689 心1094 寸浮數者。陽邪強也。尺中澀者。陰氣弱也。 不跨部组脉。
2754 辑2304 辨脈法。無反字。處下。有飲食如常者 记录两段条件的差别。
"""

# 直接连书及有“而”者，再查整书含浮的上下文以纳入三分量和部位反例。
DIRECT=re.compile(r"浮而?[數緊]|[數緊]而?浮|但浮|浮而動數|浮滑之脈數疾")
EVIDENCE_TYPES={"analytic":"本句分说","linked":"明文连接","compact":"连书候选",
    "contrast":"局部对举","context":"语境限制","control":"误接对照","different_sites":"分部",
    "variant":"异读"}
# 这些限定只有在列明的解释下才参与计算。不是查得“浮”即可自动否定其他分量。
CONTRAST={
    50:dict(contrast="數",before="浮數",later="數先微",denies=None),
    301:dict(contrast="細",denies=["細"],authority="成569",variant="玉160"),
    809:dict(contrast="緊",denies=["緊"],authority="成1115"),
    880:dict(contrast="弦大",alternatives=[["not",["and","弦","大"]],["and",["not","弦"],["not","大"]]],
             requires=["无余证"],authority="成1190"),
}
SITES={
    582:[["寸","浮"],["关","沉"]],
    584:[["寸","浮"],["关","小细沉紧"]],
    1240:[["寸","反浮数"],["尺","涩"]],
    1395:[["上","浮"],["下","数"]],
    2377:[["寸口","浮迟"],["趺阳","浮数"]],
    2462:[["趺阳","紧数"],["尺","浮"]],
    2689:[["寸","反浮数"],["尺","涩"]],
}
CHANGES={
    50:["迟缓","医下后浮数","数先微而反但浮"],
    335:["浮数","若下后身重心悸","表里实津液和乃自汗出"],
    351:["发汗已解","半日许复烦脉浮数"],
    411:["发汗已","脉浮数烦渴"],
    597:["浮动数","误下后动数变迟"],
    653:["浮紧","复下","紧入里"],
    946:["虽浮数","已下脉数不解"],
}
# 注本所录原句与注家解释分层，不能把注者之语归入原文。
PARALLEL={"成18","成20","成64","成69","成115","成117","成180","成202","成240","成266","成519","成598","成881","成1786",
          "心187","心220","心552","心588","心788","心795","心874"}


def _evidence():
    lines={}
    witnesses=[]
    for raw in EVIDENCE.strip().splitlines():
        loc,short,quote,reading=raw.split(" ",3)
        name=ARCHIVE[short[0]]
        if name not in lines:
            path=FORMAL/".lake"/"tmp"/("SH" if short[0]=="脉" else "library")/(name+".txt")
            lines[name]=path.read_text(encoding="utf-8").splitlines()
        pos=int(short[1:])
        line=lines[name][pos-1]
        require(quote in line,short)
        start=line.index(quote)
        witnesses.append(dict(source=int(loc),archive=name,line=pos,start=start,end=start+len(quote),
                         quote=quote,reading=reading,kind="传本" if short[0] in "玉康脉" else
                         "注本原句" if short in PARALLEL else "校记" if short in ("辑1143","辑1145","辑2304") else "注释",
                         url="https://jicheng.tw/tcm/book/"+name.replace("·","/")+"/index.html"))
    return witnesses


def _parts(s):
    for x in s.split(","):
        a,*b=map(int,x.split("-"))
        yield from range(a,(b[0] if b else a)+1)


def _record(loc,quote,indices,level,where,terms,interpretation,read):
    n=loc["line"]
    start=loc["text"].index(quote)
    end=start+len(quote)
    linked=[]
    for j in _parts(indices):
        it=loc["items"][j-1]
        k=it["id"]
        require(k==loc["key"]+f"@{j}" and it["quote"]==loc["text"][it["start"]:it["end"]],k)
        formula=read(k)
        linked.append(dict(item=k,role="overlap" if it["start"]<end and it["end"]>start else "context",
                           mode=formula["mode"],predicate=formula["predicate"]))
    record=dict(key=loc["key"],book=loc["book"],chapter=loc["chapter"],clause=loc["clause"],line=n,
                quote=quote,start=start,end=end,links=linked,level=level,site=None if where=="-" else where,
                interpretation=interpretation)
    if level in ("analytic","linked","compact","variant"):
        record.update(projection=dict(op="all_at",scope=["person","course","episode","event","site","palpation"],
                      qualities=list(terms),direction="phrase_to_features",activation="candidate"),
                      proof=LEAN+("three" if len(terms)>2 else "pair"))
    elif level=="contrast":
        record.update(floating=True,contrast=CONTRAST[n],proof=LEAN+"contrast_local")
    elif terms!="-":
        record["mentioned"]=list(terms)
    if n in SITES:record["by_site"]=SITES[n]
    if n in CHANGES:record["stages"]=CHANGES[n]
    return record


def _examples(read):
    scope=["SH06A.40@1","SH06A.43@2","SH06A.44@3","SH06A.45@2",
           "SH06A.46@1","SH06C.16@1","SH06D.29@8","SH08B.16@3","SH08D.15@1",
           "SH07A.3@2","SH07A.4@2","JG14A.5@2","JG14A.5@7"]
    forms={k:read(k) for k in scope}
    require(forms["SH06A.40@1"]["mode"]=="宜" and
            forms["SH06A.43@2"]["mode"]==forms["SH06A.44@3"]["mode"]==forms["SH06C.16@1"]["mode"]=="禁" and
            forms["SH06A.45@2"]["mode"]==forms["SH06A.46@1"]["mode"]=="可","可汗与禁汗")
    require(forms["SH06D.29@8"]["object"][1]=="汗解" and
            forms["SH08B.16@3"]["object"][1]=="盗汗" and
            "无余证" in forms["SH08D.15@1"]["when"],"动作和结果")
    require("寸浮" in forms["SH07A.3@2"]["when"] and
            "关小细沉紧" in forms["SH07A.4@2"]["when"],"寸关")
    # 明确测试能同时保留两组肯定、明示否定和未知。先后、不同按诊、不同部位均不拼接。
    observations=[
        [["寸",0,"原诊","浮"],["关",0,"原诊","紧"]],
        [["寸口",0,"原诊","浮"],["寸口",1,"原诊","紧"]],
        [["趺阳",0,"原诊","浮"],["趺阳",0,"按诊","紧"]],
        [["寸口",0,"原诊","浮"],["寸口",0,"原诊","紧"]],
        [["趺阳",0,"原诊","紧"],["趺阳",0,"原诊","浮"]],
    ]
    controls=[]
    for rows in observations:
        joined=any(a[:3]==b[:3] and a[3]=="浮" and b[3]=="紧" for a in rows for b in rows)
        controls.append(dict(readings=rows,both=joined))
    # 不把未明说的存续当成否定。每个模型均检验原许可及原禁令，另查一般许可是否须落实。
    trials=[]
    for retain,match,settle in product((False,True),repeat=3):
        model=None
        for seen,qualifies,indicated,permitted,forbidden in product((False,True),repeat=5):
            if retain and not seen or match and not qualifies:
                continue
            if seen and qualifies and not indicated or settle and indicated and not permitted:
                continue
            if forbidden and not permitted:
                model=dict(seen=seen,qualifies=qualifies,indicated=indicated,
                           permitted=permitted,forbidden=forbidden)
                break
        require((model is None)==(retain and match and settle),"误下后复诊转用")
        trials.append(dict(retain=retain,match=match,settle=settle,model=model))
    return dict(items=scope,observations=controls,
                columns=["部位","同次观察标识","按诊层次","分量"],
                # 可检验的额外假说，并非受试者事实。
                persistence=dict(first="SH06A.43@1",after="SH06A.43@2",general="SH06A.46@1",
                    fixed=["已下","身重心悸","第49条禁汗","同次最终许可与禁止互斥"],
                    switches=["复诊仍见浮数","复诊之脉与语境符合第52条","一般可汗须落实为本次最终许可"],
                    paths=trials,coverage=LEAN+"reviewed_iff",
                    limited_model=dict(initial_permitted=True,later_permitted=False,later_forbidden=True),
                    proof=LEAN+"layered_same_visit"),
                allocation=dict(source="SH06A.44@3",authority="鉴387",sites=[["寸关","浮紧"],["尺中","迟"]]),
                wind_water=dict(sources=["JG14A.5@1","JG14A.5@2","JG14A.5@3","JG14A.5@4","JG14A.5@5","JG14A.5@7"],
                     expected="骨节疼痛",observation=["骨节反不痛","身重酸","不渴"],proof=LEAN+"wind_water_iff"))


def generate(research,read,overrides):
    rows={l["line"]:l for l in research["locations"] if l["batch"][:2] in ("SH","JG")}
    evidence=_evidence()
    records=[]
    for raw in PASSAGES.strip().splitlines():
        n,quote,indices,level,site,terms,reason=raw.split("|")
        n=int(n)
        rec=_record(rows[n],quote,indices,level,site,terms,reason,read)
        rec["evidence"]=[j for j,w in enumerate(evidence) if w["source"]==n]
        if level=="variant":
            item="JG10.56@1"
            source=overrides[item]["original"]
            require("数而紧" in source["when"] and "浮而紧" in read(item)["when"],item)
            rec.update(reading="JGA3.2089.1",adopted=dict(qualities=["浮","緊"],scope="first_clause"))
        records.append(rec)
    matches=[(n,m.start(),m.end()) for n,l in rows.items() for m in DIRECT.finditer(l["text"])]
    for n,a,b in matches:
        require(any(r["line"]==n and r["start"]<=a and b<=r["end"] for r in records),("漏查",n))
    return dict(records=records,evidence=evidence,tests=_examples(read),
                levels=EVIDENCE_TYPES,direct_occurrences=len(matches),direct_lines=len({n for n,_,_ in matches}),
                assumptions=["只比较给定原句同一观察的分量，未指明的脉位保持未知。",
                             "即便采用正向释义，不能直接反推原称、病位、病因或处置。",
                             "连书和但浮依局部附加读法核对，不在本表启用联合规则。",
                             "反例表的观察号只标识同次与否，并非原句日期。"],
                proofs=[LEAN+x for x in ("minimal_extension","pair","reorder","three","third_open","converse_open",
                    "no_splice","contrast_local","specific_contrasts","negative_scope","without_decoding",
                    "separate_sites","after_purge","wind_water_iff","reviewed_iff","layered_same_visit","shared_sign_open")])


def verify(research,read,overrides,data):
    require(data==generate(research,read,overrides),"脉象条文、作用域或书证与原表不符")
    trials=data["tests"]["persistence"]["paths"]
    require(len(trials)==8 and sum(x["model"] is None for x in trials)==1,"转用假设范围")
    for row in trials:
        witness=row["model"]
        if witness is not None:
            require(witness["forbidden"] and not witness["permitted"] and
                    (not row["retain"] or witness["seen"]) and
                    (not row["match"] or witness["qualifies"]) and
                    (not witness["seen"] or not witness["qualifies"] or witness["indicated"]) and
                    (not row["settle"] or not witness["indicated"]),row)
    controls=data["tests"]["observations"]
    require([r["both"] for r in controls]==[False,False,False,True,True],"误并脉位、时点或按诊层次")
    by_item={r["key"]:r for r in data["records"] if r["level"]=="contrast"}
    require(len(by_item)==4 and by_item["SH06A.21"]["contrast"]["denies"]==["細"] and
            by_item["SH08B.16"]["contrast"]["denies"]==["緊"] and
            by_item["SH08D.15"]["contrast"]["requires"]==["无余证"],"但浮范围")
    require(all(r["level"] in EVIDENCE_TYPES and r["links"] and r["evidence"] and
                any(ref["role"]=="overlap" for ref in r["links"]) for r in data["records"]),"分项或对读依据缺失")
    require(all(r["projection"]["activation"]=="candidate" for r in data["records"] if "projection" in r),
            "证据表不得自行生效")
