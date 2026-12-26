"""按新题的每笔外证、专章的每个外链和另列的转引反查传本。离线重建，不下载。"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
import csv
import json
from pathlib import Path
import re
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[2]
DOCS = ROOT / "docs" / "统一理论"
TABLE = DOCS / "外部书证.tsv"
CHAPTER = DOCS / "传本源流与外部书目.md"
RECORDS = ROOT / "formal" / "unified"
BOOK = "https://jicheng.tw/tcm/book/"
MIRROR = "https://www.kanripo.org/text/KR3e0003/004"
JIN = "醫宗金鑑/訂正仲景全書傷寒論註"
LINK = re.compile(r"\[([^\]]+)\]\((https?://[^)]+)\)")
URL = re.compile(r"https?://[^\s<>`]+")
DOI = re.compile(r"\b10\.\d{4,9}/[A-Za-z0-9._/-]+")
COLUMNS = ["检索键", "总目标识", "类别", "题目或节次", "章名", "原位置", "文献或电子页",
           "书名或报告", "版本与载体", "篇段索引", "文献层次", "来源与重叠", "证据局限",
           "核查位置", "书证原记或链接题", "地址或文献号"]

# 逐页著录。第二列只供同书检索。相同第二列、同一丛书、同一网址均不生成独立性判定。
# 本书的所据篇段是本轮取用范围。每一题的原始来源文字原样保留，不向别题扩张。
ENTRIES = """
https://jicheng.tw/tcm/book/|中医笈成典籍列表|2026年12月26日核对原站典籍目录|医经类至丛书，完整列次见书目范围表|总目录|同一路径在专科、丛书重出时保留两处列次|仅计为目录页，不计为一部医书，不推定各页均有正文
經絡彙編|经络汇编|页署翟良，明崇祯元年，未列底本|经络统序首段|序中论说|与《灵枢·脉度》对读经络之别|不从共同字词推定对称等价
素問六氣玄珠密語|素问六气玄珠密语|页署王冰，《正统道藏》涵芬楼版|卷之三天元定化纪篇，凡左右者从司以下|正文设例|与《素问·五运行大论》对读六组左右，保留南正与北正|未校著者，不据本地《本病论》转引作独立证据，未定绝对方位同指
臨症驗舌法|临症验舌法|页署杨云峰，同列清与公元1917年，未列底本|上卷验舌分脏腑配主方法青舌段，验舌决生死法|正文辨候与例外|同页可跨四诊、病机、预后，青滑润与《温病条辨》白滑分查|非即句分两读，不据危候断死亡或由诊断推处方
諸病源候論|诸病源候论|页署巢元方，日本影钞宋本、正保二年木村源兵卫刊本及文渊阁本|卷之一风病诸候第七风痉候|正文|本页与 CM062 的作者栏有异，宋绶序与正文分开|不从题名推出两本逐字相同，不以痉状反推病因
推拿抉微|推拿抉微|页署徐学修，1928年，自序署涂蔚生，未列底本|自序、凡例及节录夏英白先生推拿凡例|节录|凡例明记推拿法摘录夏英白，儿热症条按本书所录|不定著作权属，不把处置许可当实施
太平惠民和劑局方|太平惠民和剂局方|太平惠民和剂局，元大德八年余志安勤有堂本、多伦多大学藏本及文渊阁本|卷之一治诸风灵宝丹题下|方名附记|与 CM064 同题，后者仅核题头和目录开头|附注中的命名条件不可倒置，不核具体施用
秘傳眼科龍木論|秘传眼科龙木论|页署葆光道人，日本传钞狩谷望之跻寿馆藏应永年钞本及大文堂本|卷之一龙木总论二眼叙论、四五轮歌|正文与歌诀|与《灵枢·大惑论》骨、筋所精对读，眼叙论与五轮歌并存|黑眼、黑睛，瞳子、瞳人等所指待核
重廣補注黃帝內經素問|重广补注黄帝内经素问|王冰编注、林亿等校正。顾从德复宋、四部丛刊景顾本、1936中华本等，电子页据永诸藏书修订|六微旨大论“六十度而有奇”下注，刺热篇及金匮真言论|王冰注|与本地《素问》同页，项目正文提取时去掉注疏|王注释岁步及刺热汗日，不能把注语当作经文
黃帝素問直解|黄帝素问直解|高士宗，北大扫描本|六元正纪大论后表两组岁名、风论漏风|注本所录正文|与《素问吴注》同见两组，项目用作 SWB.1727.a 的补读|两本相合不定抄承关系
素問吳註|素问吴注|北大扫描本，页题“素問吳注”，署“吳崐”，专题写吴昆|六元正纪大论后表两组岁名、刺热篇|注本所录正文|与《黄帝素问直解》对读同一岁表|不以书名或字形裁定是否独立传本
類經|类经|张介宾，天启四年会稽张氏原刊本与文渊阁本|运气类甲子之岁，疾病类风证及五脏热病刺法，另对藏精|类编与注解|分步加刻解释《素问》六微旨，比较王注|相合的重算不能充作新实测
黃帝內經太素|黄帝内经太素|杨上善，日本钞本与北大扫描本|卷十三肠度、正灸脊中相关段、卷二十五五脏热病与卷二十八诸风数类|平行文与杨注|注中大半、少半与《难经集注》对读，另分平按|分数释义不决定他处断句或灸法宾语
難經集註|难经集注|王九思名下，中华书局据守山阁本校刊本、庆安五年武村本、北大扫描本及四部丛刊文字本|十六难丁氏心例，四十二难杨注与另附按语，五十难丁注|汇注本|书页明列四部丛刊本，不能与该本对应文字计作两条独立证言|总量 19/24 合按语未署名，不归杨氏
KR3e0003|难经集注|汉籍电子文献《四部丛刊》本 KR3e0003，卷四|四十二难 3b–4a 署杨注，另查 4b|丛刊正文与署名注|中医笈成同书列此本为参校来源。两处均见“三分有二為太半”|4b 未见 19/24 合重算按语，不证明据此传本可以署名
難經本義|难经本义|滑寿，日本宽永十年刊本与文渊阁本|十三难“若”、十六难按诊、三十四难肾味、四十二难水量、五十难微邪|注本与所录经文|分别对 NJ.63.1、NJ.206.1、NJ.250.1 等旧校案|某处或读、字形及量值均只及该处
難經經釋|难经经释|徐大椿，浙大扫描本及光绪十八年重刊《徐氏医书八种》|十六难肝例、四十二难大半、五十难微邪|注释与所录经文|与丁氏心例分开看，水量另与滑本对读|肝例的否定不能定部分符合阈值
難經古義|难经古义|丁锦，1936年上海世界书局《珍本医书集成》第一册|四十二难小肠谷量|注家疑读|“予私疑”是对原数的调整提议，项目经算术校勘文献转录|一斗九升强未指定唯一值
古本康平傷寒論|古本康平伤寒论|页面列大塚敬节校正，叶橘泉重校、王孝义重排，中医书局重排本|太阳篇及阳明篇，宋本第51、152、208、223条等对读|平行传文|重排电子本对读宋本，脉浮发热的版面归属、下少异文各看本处|非直接核读原写卷，不能由夹注反推相反条件
註解傷寒論|注解伤寒论|成无己注，四部丛刊景明本、广州大文堂本、日本覆元刊本、四库本|太阳、阳明、少阴、厥阴及汗吐下篇，逐条号见原记|注释与所录条文|“下少”对读另两本。首诊、复诊、病程先后等据成注解释|不可将注文增加的条件写回宋本
醫宗金鑑/訂正仲景全書傷寒論註|医宗金鉴·订正仲景全书伤寒论注|吴谦等，光绪十八年上海五彩书局石印本及四库本卷一至十七|卷一太阳上、卷二太阳中、卷四阳明、少阴、卷十一坏病、卷十五不可下|合注及辑引|合注、所引刘宏璧及张璐分别列。释宋本第83条在卷十一辨坏病篇第2104段|宋本原条位置与重排注本篇次不同
醫宗金鑑/訂正仲景全書金匱要略註|医宗金鉴·订正仲景全书金匮要略注|吴谦等，光绪十八年上海五彩书局本及四库本，全书卷十八至二十五|分书卷五呕吐哕下利第十七，注第1470段|注家解释|与金鉴伤寒注属同一合编不同分书，先查“設不瘥者”的条下|第1473段也有相同短句，须依上文辨明
傷寒論輯義|伤寒论辑义|丹波元简，1936年上海世界书局《皇汉医学丛书》第六册及早稻田本|阳明篇第633、791–792、925段|正文、辑注与按语|第791段作三阳并病，所辑成氏与柯氏说仍及太阳、阳明|未核影印，不据此增加少阳。脉滑以下另条属按语判断
傷寒論條辨|伤寒论条辨|方有执，文渊阁四库本|辨太阳病脉证并治上篇第五十六、五十七条，中篇第二（五）（六）|编次与注文|“不緊而浮”是方注，与宋本第51、52条及金鉴合注对看|不可把该限制补给宋本文字
傷寒來蘇集|伤寒来苏集|柯琴，乾隆二十年文聚堂本，电子整理 CM082|卷二麻黄汤证上，脉浮及浮数联文|编次与注文|提出有力、热在表等限制，不能与金鉴的无汗解释合并为同一前提|仅及所引两句评释
金匱玉函經|金匮玉函经|清康熙年间刻本，北大扫描本|辨太阳病形证治第三与第四、阳明第五及第十、十五至十七、十九，另查十枣汤|平行传文|对宋本同句的分段、所属篇、方名及下少异文分别核对|书名近《金匮要略》，不视为同一部书
仲景傷寒補亡論|仲景伤寒补亡论|郭雍，北大扫描本|卷九汗后第698–729段，卷十一发汗吐下后第859–928段，卷十三三阳合病|具名引述与分证|以“仲景曰”“又曰”界定引述，另记郭书自述《脉经》分合|连续三十一段不证明作者意在补足宋本三十一证
金匱懸解|金匮悬解|光绪乙巳经元书室《黄氏医书八种》。网页作者栏“黃玉璐”，序末署“黃元御撰”|卷一脏腑经络一、水气二十八、杂病六|注家拟补|原方缺载，麻杏石甘汤系取《伤寒》补。与胶姜两味读法按书配对|保留网页署名差异，不能据拟补认定佚方
高註金匱要略|高注金匮要略|高学山，中国中医药出版社2015年本，ISBN 9787513221856|水气第727–728段、妇人杂病第1136段|注家列方与疑读|三味方后仍疑后补，另一处疑姜即艾|疑辞不能作早本定文
金匱方歌括|金匮方歌括|陈念祖，光绪三十一年商务印书馆《陈修园医书五十种》|卷四第781段、卷六第1239段|拟方与案语|三味杏子汤及两味胶姜汤皆有疑辞，另案加大枣|编歌、拟补及案中实列不互换
曹氏傷寒金匱發微合刊|曹氏伤寒金匮发微合刊|曹颖甫，1956年再版本，永诸藏书修订电子本|太阳篇第204段、水气第2013段、妇人杂病第2512段，另查2397段|拟补与转引|“見《千金方》”未指哪一胶艾汤。与《经方实验录》曹评有同一医者|未定单方及干姜剂量
金匱玉函要略輯義|金匮玉函要略辑义|丹波元简，日本文化八年聿修堂本、1993年校勘翻印《皇汉医学丛书》第七册|妇人杂病胶姜汤第2701段及妊娠胶艾汤第2452段|汇注转引|“一云”与曹氏引《千金方》来源分列|不能确定失载原方
脈經|脉经|王叔和，影钞宋嘉定刊小字本、四部丛刊景元本及1935年商务本|卷一脉形、卷五扁鹊阴阳脉法、卷七汗吐下诸篇|编录及异说|一曰各自记录。与《玉函》《补亡论》平行分段，另查《脉诀刊误》所引|冠“脈經曰”不能单定今本出处
三指禪|三指禅|周学霆，道光七年初刻本|卷一九候解、卷二心气痛脉论|原论|“其脈浮緊而數”与周学海所说分列|未指逐侧、逐位、手法及实测至数
脈簡補義|脉简补义|周学海，《周氏医学丛书》本|卷上总说、紧脉、沉脉，卷下说浮沉、再论痹数之义|原论与转引|“若緊脈浮數”另有按之内减。紧脉引元氏后另申内外皆寒|不把轻手之浮等同位置浅，不并作周学霆同一例
脈義簡摩|脉义简摩|周学海，中医笈成电子页。所据纸本未核|卷二布指、卷四弦脉、卷六新病旧病相杂脉|转引|布指引《脈如》，卷六引张石顽，与《诊宗三昧》同段合看|未另核《脈如》原本，取位和时点仍须辨
診宗三昧|诊宗三昧|张璐，京都大学扫描本|师传三十二则，弦、数|原论|弦条与周学海引张石顽核对。数条与《脉理求真》署张璐处有别|六至以上不能直接改读为五至六至
脈理求真|脉理求真|黄宫绣，网页标1769年，未列底本|卷一浮脉、数脉|原论与署名转述|数脉段标“語出張璐”，字面“五至六至”与《诊宗三昧》有异|不能据署名统一数量界，未换算每分钟
脈訣|脉诀|崔嘉彦，明万历癸未金陵周氏仁寿堂本|正文辨迟数、浮沉及六部|歌诀|先辨迟数再问部位。另书批评所称《脉诀》未据同名并入|未核同题他书的版本身份
脈訣刊誤|脉诀刊误|戴起宗撰、汪机补订，明嘉靖新安汪氏本|卷上七表紧条|评语及署名引述|迟紧与数紧见评语。“輕手得之為浮緊”冠“脈經曰”|所核《脉经》未见该句逐字相合
診家正眼|诊家正眼|李中梓，北大扫描本|卷二紧脉按语、浮脉兼脉|按语与分目|纵有挺急、横有转侧与丹波元简所录紧义对看|分列兼脉不保证分量充分
脈學輯要|脉学辑要|丹波元简，聿修堂刊本及《皇汉医学丛书》本|卷中紧|记录父说|“蓋緊。即不散也。”是所记父说，另对周学海所引元氏|未证此处每项引文的直传路径
瀕湖脈學|濒湖脉学|李时珍，明万历刊本与文渊阁本参校|浮条评《脉诀》|评语|“乃浮兼洪緊之象，非浮脈也。”为李氏评断|不能凭简称认定所评即所列崔本，未判单称排除的范围
診家樞要|诊家枢要|滑寿，《周氏医学丛书》本|诊脉之道|原论|取脉轻重、用己呼吸分别给据|辑于同一丛书不能当作同一作者
針灸甲乙經|针灸甲乙经|皇甫谧，文渊阁四库本|卷二骨度肠度肠胃所受、卷三第二十七及三十三、卷五针灸禁忌、卷七热病、卷十风病|汇编传文与附注|林序列《素问》《针经》《明堂》。与 CM042 对读，冲阳“上去陷骨三寸”存疑|同文非独立实测，长度异文保留
針灸甲乙經_1|针灸甲乙经|行政院中医药委员会94年文本 CM042|卷三第二十七及三十三、卷五针灸禁忌第一（下）、卷七热病、卷十风病|同书异本|“去陷谷三寸”供定位，足阳明各穴次序与文渊阁本分记|同指须另据经、邻穴与角色，不以同书自动确定
神應經|神应经|陈会撰、刘瑾补辑，早稻田大学扫描本|折量法、背部、百穴法歌、卯手阳明与辰足阳明|正文与歌诀|本书曲池至手三里三寸、陷谷至冲阳二寸，与杨氏所引对读|只在书中明定的部位使用同身寸
針灸大成|针灸大成|杨继洲，清康熙李月桂德邻轩本、北大扫描本，电子文本修订自永诸藏书|卷三百穴法歌、胜玉歌注|明引前书及自注|百穴法歌署《神应经》，手三里改作二寸，冲阳仍二寸。家传灸法另列|异文可定位，不能算独立测量
類經圖翼|类经图翼|张介宾，明天启四年会稽张氏原刊本与文渊阁本|卷三骨度、同身寸说、中指同身寸法、古今尺寸不同说|经文与校量意见|张氏明分古数和定位折数。与《类经》同一作者，另对《神应经》折量法|两部位相合不能推出通身的精确换算
"""
ENTRIES += """
素問玄機原病式|素问玄机原病式|刘完素，万历二十九年吴勉学本、日本延宝五年本、文渊阁本|六气为病热类，酒隔、淋后段|原论与转引|酒郁过程对照 CM019。转引仲景三候时增少阴热极，原句见本地辨脉法|区分刘氏的病机与引文
素問玄機原病式_1|素问玄机原病式|刘完素，CM019|六气为病热类酒隔段|同书异本|酒力散后次序仍在，“苦飲冷酒”异于“若飲冷酒”|冷饮条件未定，不增独立实例
儒門事親|儒门事亲|张从正，大东书局、吴勉学、邵辅、日本正德元年及文渊阁本|卷二第十四至十六式、卷三五积六聚、卷四酒食不消散、卷十二导饮丸|引述、论说与自述案例|引仲景宿食在上脘，可对《伤寒论》可吐篇及《金匮》10.24。宿饮与酒积另说|不能确定所据哪一仲景传文，张氏自述酒案另计
儒門事親_1|儒门事亲|张从正，CM026|宿饮在中脘、五积六聚及导饮丸|同书异本|与大东书局等本对读，导饮丸“廣茂”与“廣朮”不同|共有大黄、黑牵牛不足证明全方相同
內外傷辨惑論|内外伤辨惑论|李杲，万历十一年金陵周氏仁寿堂本|卷上辨寒热、卷下论酒客病及前篇|原论与具名引书|寒热句另对 CM027。酒疸转归明引《金匮》，戒语属李氏，与《脾胃论》重见|不得按两处禁戒计成两次观察
內外傷辨惑論_1|内外伤辨惑论|李杲，行政院中医药委员会94年文本 CM027|卷上辩寒热|同书异本|“並／併”不改同时性，“項強／項痛”有别|不能互换项强与项痛
脾胃論|脾胃论|李杲，明嘉靖辽藩梅南书屋《东垣十书》本及文渊阁本|卷下论饮酒过伤|作者论说与同文|“酒疸下之，久久為黑疸”同《内外伤辨惑论》具名引句，此处未具名|同一医者，未定两书先后或各疗法全部适用范围
脾胃論_1|脾胃论|李杲，CM028|卷下论饮酒过伤|同书异本|同见酒疸戒，方名“葛花解醒湯”与“葛花解酲湯”分列|相同警戒不决定方名可换
格致餘論|格致余论|朱震亨，日本钞本及文渊阁本|病邪虽实胃气伤者勿使攻击论、张子和攻击注论、形色论及痎疟论|医案、批评与转引|吕案与 CM033 对读。另有郑案与詹案。评论张氏及所述仲景各自归属|未核得尺涩先补整句的仲景出处，勿拼合不同原条
格致餘論_1|格致余论|朱震亨，CM033|病邪虽实胃气伤者勿使攻击论，吕案|同书异本|“遂作酒熱，內鬱不得外泄”断句异，汗出至次早安仍同序|同一书面案不累加
景岳全書|景岳全书|张介宾，文渊阁四库本|卷一传忠录上，六变辨、表证篇、里证篇|原论|六变对读《医学心悟》八字|不能把“多”读为必然，不按类数定传承
醫學心悟|医学心悟|程国彭，经纶堂本，香港中文大学扫描本|卷一寒热虚实表里阴阳辨、伤寒主治四字论|原论|表寒与里热等配对，太阳例取本段条件|八字与张氏六变没有已证逐名等价
臨證指南醫案|临证指南医案|网页署叶桂，列乾隆丙戌三十一年刊本、香港中文大学扫描本，另标1746年|卷五风温、温热、暑、湿，另查卷十春温风温与暑热|医案与辑评|叶氏与王书引述相关，另见旧校案。复诊归组，邵新甫、华岫云及徐评等另计|年份字段不定个案年，同一诊的先后不能补作相邻两诊
濕熱條辨|湿热条辨|页面署薛雪，北大扫描本，页标1770年|正文首条提纲与后续分条，自注与释语另查|所录条文与注文|与《湿热病篇》及《温热经纬》卷四同题材料对读。王氏述钞本列四十六条|所见电子页是否王氏所称钞本未定，署名不能裁定作者
濕熱病篇_1|湿热病篇|页面署薛雪，本页未见另列底本|第一条及自注，另查后续分条|平行传文|首条与《湿热条辨》相近，自注有少阳三焦两句。王氏自述从吴本补入|不能据两句相合认定本页即吴本，或当独立病例
溫熱論|温热论|署叶桂口述、门人顾景文等录，页面明记节自《温热经纬》并参周氏医学丛书|篇首受邪、卫后言气与营后言血|明载节录|《温热经纬》卷三叶文为本页所本，不能按两页计两份叶说|传本之外的口述原貌未决
溫熱經緯|温热经纬|王士雄，北大扫描本|卷三叶香岩外感温热篇，篇首、辨舌、再论气病等|所录叶文、章释与王按|分记华岫云说、叶文、章虚谷释和雄按。唐本异文只据此页转述|节录本不能再作独立见证，注者所加顺逆之解不回填叶文
溫熱論箋正|温热论笺正|1936年上海世界书局《珍本医书集成》第七册，台大扫描本|序、序例与辨舌段|笺正本与传本说明|作者栏列叶桂，曹序述陈根儒笺正，自述重排删字。录者“願景文”异于“顧景文”|所述华、唐传本未亲校，“中間”与“中兼”对读
溫病條辨|温病条辨|粤东惠济仓重刊本。网页作者栏“吳塘”，原序署“淮陰吳瑭自序。”|原序、凡例、上焦第35条与分注|本地同底本|原注明言细绎叶案，卷二首条另有引吴又可。医案同作者|同一底本回查，未核吴氏所据各本
溫病條辨_1|温病条辨|行政院中医药委员会94年文本 CM069|中焦第1、13、16条、卷六六气当汗不当汗论|同书异本|与粤东重刊本对读。兼风自汗的段落归属、吴氏引吴又可分看|只证明本页所载，不能据此认定吴有性原话
溫疫論|温疫论|吴有性，国图旧钞本电子整理|上卷原病、温疫初起、表里分传、注意逐邪勿拘结粪、下后脉复沉，下卷应下诸证等|正文及引经|与 CM070 对读，另有秋吉质所载正文、王氏歌括、柳氏摘述与吴瑭转引|本页303段未见吴瑭所引整句，不能排除他本
溫疫論_1|温疫论|行政院中医药委员会94年文本 CM070|温疫初起、注意逐邪勿拘结粪、肢体浮肿及补遗附辨舌法|同书正文与附文|与旧钞本对读。第333段起首“偶齋云”须分归偶斋|本页334段的检索不覆盖吴瑭所据本
溫疫論私評|温疫论私评|秋吉质，1936年上海世界书局《皇汉医学丛书》第八册|卷上温疫初起、表里分传、注意逐邪勿拘结粪|所载正文及评语|所录正文与吴有性文本对读，区别“質按”|重录不增独立证言
吳又可溫疫論歌括|吴又可温疫论歌括|王旭高，电子页未列底本|急证急攻、表里分传第7、8段|歌括转述|据吴氏学说入歌，里证烦满与加大黄相关|不可据歌括补写原书条件
溫熱逢源|温热逢源|柳宝诒，北大扫描本|卷中辨正吴又可温疫论各条、卷下伏温热结胃腑证治|摘述与批评|卷中摘述舌根至中央，卷下驳见大黄即承气|引文与柳氏评断分记
廣瘟疫論|广瘟疫论|戴天章，北大扫描本|卷二发热、卷三舌燥与舌卷短、卷四下法|原论与援引|“此吳氏名白砂苔”另对吴有性所言，及本书 CM072|吴氏另有乾硬如砂皮，白燥不能无条件等同
廣瘟疫論_1|广瘟疫论|戴天章，CM072|卷二发热、卷三舌燥第28、76段|同书异本|并存“皆屬裏症”“白胎而燥，疫邪在表”|异本重见不排除夹杂病位
本草經集註|本草经集注|陶弘景，中医笈成页面未列所据纸本|序录上下，甘草、海藻、甘遂|引旧说及作者论述|引相反勿用，另记旧方并用。本草药对与汪昂书相传|同列禁配不等于两次独立毒理观察
本草備要|本草备要|汪昂，1947年广益书局《增批本草备要》|药性总义及草部甘草、海藻、甘遂|本草论述及转引|传述胡洽及东垣并用。另查《兰室秘藏》散肿溃坚汤|未据汪氏摘要认定所指唯一方或实用效果
外科正宗|外科正宗|陈实功，万历四十五年崇川陈氏刊本|卷二瘿瘤论第二十三、卷四制炒诸药第一百五十三|方文与方歌|同方歌中甘草与主列甘草节分开，通气散坚丸系同篇补查|不把事后补查当预选验方，未核临床使用
備急千金要方|备急千金要方|孙思邈。电子页列元刊黑口十二行、明嘉靖乔世宁、正统道藏及文渊阁本|卷二妊娠诸病、卷十八咳嗽与痰饮、卷二十五诸般伤损|所录方文|《外台》引千金，曹氏另称千金方。胶艾汤、大胶艾汤各看主列|电子页并列多本，不能据首列版本独占某字或剂量
千金翼方|千金翼方|孙思邈，清同治七年扫叶山房藏板，香港中文大学扫描本|卷十忌下、发汗吐下后病状第五、卷二十从高堕下第四|所录条文与方文|卷十对读郭书分段，卷二十胶艾汤经《外台》明引|与《备急千金要方》不同书，不能以“千金”简称合方
外臺秘要|外台秘要|王焘。电子整理 CM092，列崇祯十三年程氏本、日本嘉永六年影钞宋本及文渊阁本|卷八悬饮与留饮、卷九十咳、卷二十九从高堕下|汇编与具名转引|卷八引千金并追述仲景，卷二十九明引千金翼胶艾汤|转引不另增病例，各本炮制、次日字样仍可不同
蘭室秘藏|兰室秘藏|李杲，明初叶刊巾箱本|卷下疮疡门散肿溃坚汤|所录方文|与汪昂“东垣”说对照，主列昆布，海藻是或加|同人所著不能定汪氏所据唯一方
小兒藥證直訣|小儿药证直诀|页面署钱乙，原序署阎季忠，宋刊大字配补本及清武英殿聚珍《小儿药证真诀》|卷上脉证治法变蒸、杂病证|编录儿科论说|两种纸本题名并列于同一整理页，十变后齿生与齿久不生分看|未见个体观察日期及齿类全录
傅青主女科|傅青主女科|页面署傅山，列同治八年湖北崇文书局等本，电子整理 CM102|上卷年老经水复行十九、年未老经水断二十八及赤带下五|正文与引经|“經云”不能另计独立验证，首句似行经须连下文否定看|未裁作者与成书争议
丹溪心法|丹溪心法|页面署朱震亨、戴思恭，嘉靖十八年重订本和万历二十九年吴勉学本|卷一中风一、中寒二附录|正文、述前说及附录|引内经以下诸说为概括。“极少”与“甚多”分母不同|未据署名把附录全部归给同一人
張聿青醫案|张聿青医案|《张聿青先生医案》戊午江阴吴氏刊行本|卷一风温 Z1–157，另有全页舌候补检|编录医案|例言兼收冬温等，末段记遗佚。病史分析、舌候检索复用案文|门名非逐诊判断，续诊不另起患者
王旭高臨證醫案|王旭高临证医案|1936年上海世界书局《珍本医书集成》第十二册|卷之一温邪门 W1–206，另有全页舌候补检|编选医案|方序明言去重删整。第13段引叶氏，第206段为编者论|网页年份不定个案年代，续诊与后按不增患者
吳鞠通醫案|吴鞠通医案|1936年上海大东书局《中国医学大成》，吴庆坻序述手稿分类编次|卷一风温 F1–62、温疫门，卷五伤寒 C1–123|编次医案|与《温病条辨》同作者。病史与舌候重复取材，门内与全书段号不同|卷五残段78、80的承接未定，门类不代患者身份
傷寒九十論|伤寒九十论|许叔微，北大扫描本|麻黄汤证四、先汗后下证四十九、衄血证六十三等|案例与引经|当诊判断与复诊分开。第4及63案跨脉诊专题重复使用，另有经文重见|不能把引用的禁令无条件当作医者本诊判断
經方實驗錄|经方实验录|页面作者曹颖甫，姜佐景编按，永诸藏书修订电子本，页注校至三五案|第一集，第四、十四、十五、十八案等，另查第472段|自案、编按与转引|第四案姜氏自案与曹评同案，第十五案一段三人。第472段陈赤堂令正与《回春录》第23段重见|同案异评不增患者，未定他录间直接抄承
洄溪醫案|洄溪医案|徐大椿，咸丰七年海昌蒋氏本、光绪十八年重刊《徐氏医书八种》|含序及附札58题，131段|检索对照|书内序札和正文分开，按脉证医案章所列范围筛查|未中本轮条件不能判无相关病例
寓意草|寓意草|喻昌，文渊阁本及日刊本|含序、议病及议病式67题，164段|检索对照|第72段与《程杏轩医案》第248段同见议论|共文未证同案或抄承方向
丁甘仁醫案|丁甘仁医案|网页标1927年，未列纸本，夏序述遗案收辑|卷一伤寒案、风温案，卷二痢疾案、卷五黄疸案及痿痹案等|遗案编订|王左寸关浮紧而数 D25 跨专题复用。王妪和褚左分别回查|合记不保证逐侧逐部均具，尺弱非尺迟
孫文垣醫案|孙文垣医案|孙一奎，1936年上海大东书局《中国医学大成》|卷三新都治验侄孙君实案，另查吴心逸先生之使案等|编录医案|侄孙案 M230 在脉证对照与合读试验共用|六脉合记不提供逐位手法
程杏軒醫案|程杏轩医案|程文囿，1936年上海世界书局《珍本医书集成》第十二册|初集至辑录末312段，含第248段|原录与门人编次|181段初集及续录、8段夹序、123段辑录。第248段与《寓意草》重见议论|门人辑录不增作者独立观察，同册异书不判同案
回春錄|回春录|网页署“王士維”，标1843年，未列纸本。周鑅序述孟英事迹|内科至五官科，另查第23段|他录|陈赤堂令正与《经方实验录》引《王孟英醫案》重见|能识别同一病案，未定《王孟英醫案》与此页的版本关系
"""
ENTRIES += """
金匱要略心典|金匮要略心典|尤怡，遂初堂藏板，早稻田大学扫描本|第一篇治未病段|注释|以肝实、肝虚分论，另对李彣广注|不能把一支未言的处置解为禁止
金匱要略廣註|金匮要略广注|李彣，国图旧钞本|第一篇治未病段|注释|“通節皆治肝虛之法也”与尤怡所解不同|两种注解不可作为两处经文
素問識|素问识|丹波元简，1936年世界书局《皇汉医学丛书》第一册及日本天保八年聿修堂本|刺热篇|引述与裁读|“簡按今從高說。而存下文。”分开高说与丹波所取|重出与否仍须分读
醫旨緒餘|医旨绪余|孙一奎，明万历新安孙氏家刊本与文渊阁本|上卷命门图说、第九《〈难经正义〉三焦评》|论说与转引|孙氏三焦评首句具名马玄台，不能与清叶霖同名书混作一部。转述肾有二另对校本|未由命门穴即定器官，未核马氏所据原本
醫貫|医贯|赵献可，明薛三才刊本，美国国会图书馆藏本|卷一内经十二官论|作者异说|明驳以右为命门，另与孙一奎及张介宾对读|网页年度不据以断定该版刊年或各说先后
黃帝內經靈樞註證發微|黄帝内经灵枢注证发微|马莳，日本宽永五年与明天宝堂本|卷六本脏第四十七、卷一邪气脏腑病形第四|注释与批评|述三焦厚薄，批评《难经》。孙一奎所评马氏《难经正义》另有篇名|区分所注原句与马氏前后三焦之分
難經正義|难经正义|叶霖，1936年世界书局《珍本医书集成》第一册及北大扫描本|卷二二十五难、卷三三十六、三十八、三十九难|注本与所录正文|叶霖本所录“故知腎有二也。”与孙一奎转述相似。孙氏三焦评另指马玄台同名书|同名异书，晚本和转述不能作两份独立早本
WHO-2022|WHO international standard terminologies on traditional Chinese medicine|WHO 2022，电子版 ISBN 978-92-4-004232-2|第2章 WGM2。病、证、症、脉候条号见原记，另查导言|官方术语正文|题录和文件为同一版，病证章与经验检验共用，早期研究未按此版回编|术语号无 ICD 编码效力，不能据此认定古今同义
NHC-2023-4|新型冠状病毒感染诊疗方案（试行第十版）|国家卫生健康委办公厅、国家中医药局综合司，国卫办医急函〔2023〕4号|第五、六节及第十一节（八）1.2–2.2|官方发文与附件|同文号，原方案15条有单独临床表现，2.2另作参照|未核后续版本，研究者匹配不等于临床诊断阈值
GB-46939|中医体质分类与判定|推荐性国标 GB/T 46939—2025，2025-12-31发布，2026-04-01实施|国家标准信息公共服务平台元数据|官方题录|与学会发布记录指向同一标准|未取得正文，不能把早期研究阈值写成国标
CACM-46939|中医体质分类与判定|中华中医药学会2026年发布记录|国标 GB/T 46939—2025 发布消息|学会发布说明|与标准信息平台同一发布事项|未核国标全文，非另一份独立测量规程
ZZYXH-157|中医体质分类与判定|中华中医药学会 ZZYXH/T 157—2009，按 Wu 等文中所引|杭州研究方法部分|据论文转述|杭州作者引用的早期标准，与 GB/T 46939—2025 分开|未据此称已核独立标准全文
10.1089/acm.2011.0612|Ko 等，Interobserver Reliability of Pulse Diagnosis Using Traditional Korean Medicine for Stroke Patients|2013，PMC3546413|Methods、图1及表1|原始研究汇总|SOPI-Stroke，2010年2–12月，9院，658人中628人可配对。表2系同证亚组|与 Lee 研究同项目不同时期，医院及医者或重合，逐项分母未核
10.1155/2014/465471|Lee 等，Interobserver Reliability of Four Diagnostic Methods Using Traditional Korean Medicine for Stroke Patients|2014，PMC4276114|第2.1、2.2节，表1、2|原始研究汇总|SOPI-Stroke，2012年6月至2013年1月，4院168人。与 Ko 同项目，分期报告|人员重合待核，不相加。细脉讨论段与表2不同，取表2
10.1089/acu.2024.0054|Chinese Pulse Diagnosis in the Evaluation of the Acutely Hospitalized Adult Patient|论文 DOI，见原地址|讨论中单一研究者说明|排除对照|未满足跨评定者配对前提|不作为一致率样本
10.1016/j.mex.2023.102212|Vach 与 Gerke 的一致性系数比较|2023，方法论文|κ 与 AC1 的定义和二分类比较|统计方法|同一配对资料上采用不同偶然一致基准|系数数目不增加观测次数
10.1002/14651858.cd003317.pub3|Xu、Li、Zhang，Acupuncture for acute stroke|2018，PMC6956658，综述第 pub3 版|Methods 和 Summary of findings 1、2|系统综述|33项试验3946人，各结局分母不同。假针刺比较与全部对照有重叠|并非所引脉诊配对研究，也未按本题脉象分配发汗
10.1155/2013/481491|Wong 等，Validation of the Constitution in Chinese Medicine Questionnaire: Does the Traditional Chinese Medicine Concept of Body Constitution Exist?|2013，PMC3655622，香港门诊2010年7–10月|方法、第4节及表4、10、11、13|原始研究汇总|同一研究1084人。表11医师对照、10两周重测、13三至六个月随访。气虚有效数1048、222、403|两期人员交集未给，九个分项不能作为九批人，亦不能与杭州直接合并
10.1186/s13020-025-01268-x|Wu 等，Prevalence of traditional Chinese medicine body constitutions in a large community-based study in Hangzhou, China|2025，PMC12661724，WELL China 杭州2016–2019|Methods、Exclusions、表2|原始研究汇总|10268人中8665人入分析，4500人判入偏颇。兼夹与倾向可属同一人|计分依该研究2016版问卷，未核原始个体或跨研究人员重合
10.1073/pnas.32.12.331|F. A. Behrend 无三项等差构造|PNAS，DOI 见原地址|经《An exponential bound for sunflowers》指向的构造|方法转引|方法来源与借用该法的后文分开|本表未单独核原文
379-1|Euclidean geometry in the asymptotic spectrum of tensors|OpenAI 2026-11-24，ATG 379-1|build/prices.tex 第8–33行及 ew.tex 第121–138行|数学预印本|局部映射与对差值的筛选分别取用|只供构造和对照，不推定医学观测满足其代数前提
379-2|Paths, trees and grids separate Valiant’s hierarchy|OpenAI 2026-11-24，ATG 379-2|build/cuts.tex 第1–20行和 path.tex 所引路径段|数学预印本|切割两侧共用标记，病史及次序专项复用|原作的电路结论不转作医学论证
379-7|An exponential bound for sunflowers|OpenAI 2026-11-24，ATG 379-7|build/filter.tex 第38–65行|数学预印本|同范数取等，原文指向 Behrend|本题另给无进位证明
382-1|Arithmetic tensor geometry|OpenAI ATG 382-1，目录2026-12-11，build/main.tex 第32行稿面2026-12-09|共享指标、等秩反例、切割比较、附录A，各题行号见原记|数学预印本|同一收录件的目录日和署稿日。PDF、TeX、不同定位均分列|未比较网址 main 的后续变动，方法借鉴不增医学证据
385-3|Simultaneous adelic comparison and arithmetic tensor geometry|OpenAI 2026-12-14，ATG 385-3|定理1.3、同时限制、第四节联合增量与供给|数学预印本|各章共用方法，先前读数参与后续增量的背景|数学原作的范数和谱值假设未直接用于医学
"""

# 本地既有电子摘本。格式是目录、题名、底本栏中的辨认字、实查行及原字。
# 仅 --archives 打开这些文件。摘本清理后，正常重建仍从题目、正文和本表的校记出发。
WITNESSES = """
library 重廣補注黃帝內經素問 顧從德 611氣王日為所勝 1283奇，謂八十七刻又十分刻之五也
library 黃帝素問直解 北京大學 2570食則汗出者，言身若無汗 5478丙戌丙辰歲 5480丁亥丁巳歲
library 素問吳註 北京大學 324肝當王也，故大汗 869丙戌丙辰 871丁亥丁巳
library 素問識 聿修堂 1370今從高說
library 類經 會稽 870漏風之病，因於飲酒 927熱與心氣分爭 930氣王之日，即所勝也 1681又加二氣之六十日餘八十七刻半
library 黃帝內經太素 日本鈔本 176正灸脊中 219一二為三，則二為大半 425頭痛面赤無汗 503眠寒飲酒中風，則為漏風 506二曰因食汗甚，病甚無汗
library 難經集註 守山閣 342有其證者。心之病。無其證者。即非也。 481三焦有位而無形 605蓋同名而異義也 651三分有二為太半 656二十四分合之十九 853心病肺脈來乘
library 難經本義 日本寛永 138若之為言或也 276腎色黑，其臭腐，其味鹹 288故知腎有一也 301外有經而內無形 303其氣相通，實皆腎而已 308水六升三合合之大半 343傷寒為微邪，從所勝而來 391里病表和，下之可也
library 難經經釋 徐氏醫書八種 69如無此病證，則雖見肝脈 137命門氣雖通於腎，而實則非腎 172臟氣既受制於我 192汗出，謂發其汗也。
library 難經古義 珍本醫書集成 135予私疑小腸二斗四升當是一斗九升強
library 古本康平傷寒論 重排本 157大陽病證不罷者 346下少。病不除者 436〖注〗（當問其小便日幾行。 441其身必重。短氣腹滿 461二陽併病。大陽證罷。 462口乾舌燥者。小便不利者 486食穀欲嘔。屬陽明也
library 註解傷寒論 廣州大文堂 479嗇嗇者，不足也，惡寒之貌 548二經俱受邪，相合病者 605續自微汗出不惡寒者 823若不愈而腹滿者 962若下少病不除者 1115若脈但浮而不緊者 1129身重、短氣、腹滿而喘 1147脈弦為陰有餘，澀為陰不足 1163本太陽病並於陽明 1258雖脈浮數，亦可與大承氣湯 1430服湯脈暴出者 1599若手足不溫，脈不還者 1712心內證，臍上有動氣 1773動氣在上，心之動也
library 醫宗金鑑/訂正仲景全書傷寒論註 五彩書局 121倘與之飲，胃仍不和 359皆傷寒無汗之表實 362必然無汗始可發也 387寸關脈浮緊 426縱脈仍浮數 916若其人身重，熱困於體也 937若本一日三四行，今日只再行 1037若屎硬可下之 1157若脈不短 1158脈短則陰陽不附。脈和則陰陽未離 1577少陰四肢逆冷 1584四逆，謂四肢逆冷 1915一經未罷又傳一經 1917不歸併一經者 1964上條初入陽明 1967兩陽歸併未定 2032卷十一 2033辨壞病脈證并治篇 2104人雖有可汗之證 2340臍之上下左右，四藏之位也 2449久數不止，有熱之人也 2454動氣在上，心失治矣
library 醫宗金鑑/訂正仲景全書金匱要略註 五彩書局 1303嘔吐噦下利病脈證并治第十七 1470病當自愈而不愈之義也。設不瘥者 1473病當自愈而不愈之義也。下利裏病
library 傷寒論輯義 皇漢醫學叢書 633正與此條同義 791三陽並病。太陽證罷。 792先揭二陽並病者 925脈滑以下。正是別條
SH 傷寒論條辨 文淵閣 186輕重齊。多少等 188彼此相兼合而有輕重多寡之不同 227脈浮者。病在表 228不緊而浮
resumeWBB 傷寒來蘇集 CM082 709脈浮者，病在表，可發汗 710是浮而有力也
library 金匱玉函經 清康熙 193令胃中和則愈，若脈浮 303太陽與少陽並病 336若本日三四行，今日再行者 342其身必重，短氣腹滿 375食谷欲嘔者，屬陽明 623不可吐之 654不可下之 731若本日三兩行，今日再行者 1138若下少病不除
library 黃帝內經靈樞註證發微 天寶堂 1337分明有形者也
mainResume 難經正義 珍本醫書集成 332故知腎有二也 333然實指右腎為命門，恐未盡是 350三焦之形質可考 355三焦不附於臟
mainResume 仲景傷寒補亡論 北京大學 697汗後四十四條 698仲景曰 718仍二證通為一 858發汗吐下後七十三條 1066凡三陰無合病 1070凡轉屬之法 1073朱氏曰。脈浮大而長 1076尚未可吐下
library 金匱懸解 經元書室 22黃元御撰 40克其所勝，故以病傳之 800取《傷寒》麻杏石甘湯補 1912阿膠　乾薑
library 金匱要略廣註 舊鈔本 20通節皆治肝虛之法也
library 金匱要略心典 遂初堂 15治肝實者。先實脾土 729本無嘔病。因渴飲水。水多不下而反上逆也。 995因熱飲水過多。熱雖解而飲旋積也。 1087灸之所以引既絕之陽 1100是必俟其晬時經氣一周
library 高註金匱要略 9787513221856 728或後賢之所綴補者乎 1136今從之
mainResume 金匱方歌括 陳修園醫書五十種 781麻黃、杏仁、甘草三味 1239生薑、阿膠二味
mainResume 曹氏傷寒金匱發微合刊 再版本 204二陽並病，與上太陽陽明合病 2013麻杏甘薏湯 2512即膠艾湯加乾薑
library 金匱玉函要略輯義 聿修堂 2452一方加乾薑一兩 2701一云。加乾薑一兩
SH 脈經 宋嘉定 16一曰一息六七至 554並浮緊而數，如沉 823屬桂枝湯證 869不可吐之 885不可下之
library 針灸甲乙經 文淵閣 8取黃帝 292長三丈二尺（一作三尺） 606上去陷骨三寸 897頭痛面赤，無汗。 1045飲酒中風，則為漏風 1053食則汗，甚則身汗
library 針灸甲乙經_1 CM042 1750去陷谷三寸 3292頭痛，面赤，無汗。 4666飲酒中風則為漏風， 4682食則汗出，甚則身汗
library 溫熱論 節錄自《溫熱經緯》 8溫邪上受，首先犯肺，逆傳心包。
resumeWBB 臨證指南醫案 乾隆丙戌31年刊本 2579風溫 2601溫熱 2698暮熱微汗 2703暑 2807從無汗泄 2809身體捫之。熱甚於早間。 2840濕 2906汗出熱解。繼而復熱。
library 溫熱經緯 北京大學 346溫邪上受，首先犯肺，逆傳心包。 347非必上受之邪也 349不標姓氏者，皆章氏原釋 349火本剋金，而肺邪反傳於心 350章氏引為逆傳心包解 350是由上焦氣分以及中、下二焦者為順傳 371再論氣病有不傳血分 376凡溫病初感 379若伏氣溫病 389其臍以上為大腹 389或老黃色或中有斷紋 391上第五章，唐本移作第六章 395初傳，絳色中兼黃白色 399舌心干，四邊色紅 443四邊色紫絳 444舌本紫絳 628薛生白濕熱病篇 630言人人殊，無從覈實，姑存疑以質博雅。 632吳本下有「或黃」二字 634病在二經之表者，多兼少陽三焦。 635此二句從吳本補入 858而四十六條全列
library 溫熱逢源 北京大學 329舌根先黃漸至中央 384見方中有大黃一味，即謂之
library 溫病條辨 粤東惠濟倉 8淮陰吳瑭自序
library 溫病條辨_1 CM069 397舌苔邊白，但見中微黃者 398始上焦，終下焦 461脈不甚沉，或沉而無力 1399且傷寒門中，兼風而自汗者
library 本草備要 增批本草備要 69反大戟、芫花、甘遂、海藻
mainResume 備急千金要方 元刊黑口十二行本 8706平旦服而不下者 8870若下後不可與也 8894甘草（一枚如指大
SH 千金翼方 掃葉山房 4102太陽與少陽合病 4181發汗吐下後病狀第五 4222虛煩不得眠
mainResume 外臺秘要 CM092 3156平旦不下者，益藥半錢 3201千金療病者脈伏 3203此本仲景傷寒論方出第十八卷中 13246千金翼膠艾湯
resumeWBB 小兒藥證直訣 武英殿 17三百二十日十變生胃
"""

# 只承认核过的异址。不同 PMC 表号要保留原网址，同一项目的不同论文也不能共用一个 DOI。
PMC = {
    "PMC3546413": "10.1089/acm.2011.0612", "PMC4276114": "10.1155/2014/465471",
    "PMC6956658": "10.1002/14651858.cd003317.pub3", "PMC3655622": "10.1155/2013/481491",
    "PMC12661724": "10.1186/s13020-025-01268-x",
}
SITES = {
    "https://iris.who.int/handle/10665/352306": "WHO-2022",
    "https://iris.who.int/server/api/core/bitstreams/7a5fcc3e-c312-4e56-b68d-8eac5b1d09d5/content": "WHO-2022",
    "https://www.gov.cn/zhengce/zhengceku/2023-01/06/content_5735343.htm": "NHC-2023-4",
    "https://www.gov.cn/zhengce/zhengceku/2023-01/06/5735343/files/5844ce04246b431dbd322d8ba10afb48.pdf": "NHC-2023-4",
    "https://std.samr.gov.cn/gb/search/gbDetailed?id=473EBB99D729455EE06397BE0A0ABB9A": "GB-46939",
    "https://www.cacm.org.cn/2026/01/26/34155/": "CACM-46939",
    MIRROR: "KR3e0003",
}
METHODS = {
    "385-3": "Simultaneous adelic comparison and arithmetic tensor geometry",
    "382-1": "Arithmetic tensor geometry",
    "379-1": "Euclidean geometry in the asymptotic spectrum of tensors",
    "379-2": "Paths, trees and grids separate Valiant’s hierarchy",
    "379-7": "An exponential bound for sunflowers",
}

# 明写具体书名但没有外链的对读。某些题在一笔中连举数书，分开定位并保留原序号。
MORE = [
    ("形量与容量", "将杨注与《太素》小肠容量", ["黃帝內經太素", "難經集註"]),
    ("异读与共同参数", "未据《太素》补字", ["黃帝內經太素"]),
    ("针灸经脉与计量", "与《太素》相关注相合", ["難經集註", "黃帝內經太素"]),
    ("针灸经脉与计量", "《难经集注》按语", ["難經集註"]),
    ("缺文与回指", "《金匮玉函要略辑义》所引", ["金匱玉函要略輯義"]),
    ("方药配伍与剂次", "三处异文", ["註解傷寒論", "古本康平傷寒論", "金匱玉函經"]),
    ("治则与禁忌", "项目保存的传本和注文短引", ["古本康平傷寒論", "金匱玉函經", "脈經", JIN]),
    ("脉名与特征", "《医宗金鉴》引张璐", [JIN]),
    ("脉名与特征", "引刘宏璧", [JIN]),
    ("治未病与实际预后", "王注与《类经》", ["重廣補注黃帝內經素問", "類經"]),
    ("处置次序与病程保持", "校读 SH.469.1", ["註解傷寒論", "金匱玉函經"]),
    ("跨人群与量表", "ZZYXH/T 157—2009", ["ZZYXH-157"]),
    ("脉证医案的独立对照", "J472/Q23", ["經方實驗錄", "回春錄", "寓意草", "程杏軒醫案"]),
    ("理论与文献总目", "方有执《伤寒论条辨》", ["傷寒論條辨", "傷寒來蘇集"]),
]


def require(ok, msg):
    if not ok:
        raise ValueError(f"外部书证核对未过　{msg}")


def metadata():
    entries = {}
    for line in ENTRIES.splitlines():
        if line:
            key, *fields = line.split("|")
            require(key not in entries and len(fields) == 6 and all(fields), key)
            entries[key] = fields
    require(set(PMC.values()) | set(SITES.values()) | METHODS.keys() <= entries.keys(), "异址登记")
    return entries


def witnesses(check, quotes):
    refs = {}
    total = 0
    extra = 0
    for line in WITNESSES.strip().splitlines():
        folder, key, marker, *positions = line.split(" ")
        path = Path(folder) / (key.replace("/", "·") + ".txt")
        if check:
            text = (ROOT / "formal/.lake/tmp" / path).read_text(encoding="utf8").splitlines()
            title = {"黃帝內經靈樞註證發微": "黃帝內經靈樞注證發微", "素問吳註": "素問吳注", "針灸甲乙經_1": "針灸甲乙經", "溫病條辨_1": "溫病條辨"}.get(key, path.stem)
            require(title in text[:4] and any(
                s.startswith("底本") and marker in s for s in text[:8]), path)
        nums = []
        for pos in positions:
            idx, phrase = re.fullmatch(r"(\d+)(\D.*)", pos).groups()
            if check:
                require(phrase in text[int(idx)-1], (path, pos))
            if idx not in nums:
                nums.append(idx)
            total += 1
        if check:
            for phrase in quotes[key]:
                if not any(phrase in text[int(n)-1] for n in nums):
                    require(any(phrase in line for line in text), (path, phrase, "未找到此句"))
                    extra += 1
        require(key not in refs and nums, path)
        refs[key] = f"留存摘本 {path} 题头及第{'、'.join(nums)}行"
    if check:
        print("已核留存电子摘本题头", len(refs), "处，定位短串", total, "处")
        print("其中逐题原记所加双引号的不同书页与引句组合", sum(len(quotes[k]) for k in refs), "另在所列行外核得", extra)
    return refs


def method_ids(s):
    # 较长标题含较短标题，应先扣除长标题的命中。两篇确实并引时仍保留两篇。
    text = s.casefold().replace("’", "").replace("'", "").replace("-", " ").replace(",", "")
    for key, title in METHODS.items():
        needle = title.casefold().replace("’", "").replace(",", "")
        if needle in text:
            yield key
            text = text.replace(needle, "")


def from_url(url):
    bare = unquote(url.split("#")[0])
    if bare in SITES:
        return SITES[bare]
    if bare.startswith(BOOK) and bare.endswith("/index.html"):
        return bare[len(BOOK):-len("/index.html")]
    if hit := re.fullmatch(r"https://pmc\.ncbi\.nlm\.nih\.gov/articles/(PMC\d+)/?", bare):
        return PMC.get(hit[1], bare)
    if bare.startswith("https://doi.org/"):
        return bare[len("https://doi.org/"):].lower()
    if bare.startswith("https://github.com/openai/math/") and "/preprints/" in bare:
        return next(method_ids(bare), bare)
    return bare


def sources(s):
    urls = URL.findall(s)
    if urls:
        return [(from_url(u), u) for u in urls]
    if dois := DOI.findall(s):
        return [(d.rstrip(".").lower(), d.rstrip(".")) for d in dois]
    if methods := list(method_ids(s)):
        return [(m, "ATG " + m) for m in methods]
    if "医宗金鉴" in s and "sh_" in s:
        return [(JIN, BOOK + JIN + "/index.html")]
    if "《註解傷寒論》" in s and "sh_causes.py" in s and "康平与玉函" in s:
        return [(k, BOOK + k + "/index.html") for k in ("註解傷寒論", "古本康平傷寒論", "金匱玉函經")]
    return [("待核", "")]


def roles(key, raw, where, role, lineage, limit):
    """只有下列核过的段落才按特定说话者细分。保留出现在同一笔中的不同层次。"""
    if key in ("註解傷寒論", "古本康平傷寒論", "金匱玉函經") and ("sh_causes.py" in raw or "三处异文" in raw):
        role = "十枣汤传文"
        where = {"註解傷寒論": "太阳篇第962段“若下少病不除者”", "古本康平傷寒論": "第346段“若下少。病不除者。”",
                 "金匱玉函經": "第1138段“若下少病不除”"}[key]
        lineage = "同为宋本第152条对读。三本分别定位，原记中引号内文字仅属成注本"
        limit = "共同字样下少未规定数量界，不得改作未下"
    elif key in ("難經集註", "難經本義", "難經經釋") and "五十难" in raw:
        where = "五十难微邪"
        role = {"難經集註": "所辑丁氏说", "難經本義": "滑寿注", "難經經釋": "徐大椿注"}[key]
        lineage = "同解从所胜来，分论脉来乘、病因和深入程度"
        limit = "三者不是同一句释文，不能按同一观察累加"
    elif key == "溫熱經緯":
        if any(t in raw for t in ("薛生白", "濕熱病篇", "湿热病篇", "湿热条辨", "濕熱條辨")):
            where, role = "卷四薛生白湿热病篇", "王书所录正文及自注、释文和按语"
            lineage = "王按明言作者存疑，另记江本、吴本及四十六条本的次序和补语"
            limit = "王书引吴本的补语、现存电子页与所称钞本的关系未定"
        elif "其臍以上為大腹" in raw:
            where, role = "卷三王氏所分第五章，接第四章按语", "正文与按语相接"
            lineage = "第389段连按语与正文，第391段标明王氏第五章，唐本移作第六章"
            limit = "保留章界，未据网页段首的雄按推定整段说话者"
        elif "章释" in raw and "叶文" in raw:
            role = "章虚谷释与叶文分记"
        elif "王按" in raw and "溫邪上受" in raw:
            role = "篇首叶文与王按分记"
        elif "火本剋金" in raw and "章氏引為" in raw:
            role = "同段分列叶文、章虚谷释及王士雄批评"
        elif "伏氣溫病" in raw or "雄按" in raw or "章氏引為" in raw:
            role = "王士雄按语"
        elif "火本剋金" in raw or "凡溫病初感" in raw:
            role = "章虚谷释，王书所录"
        elif "四邊色紫絳" in raw:
            role = "叶文与章释"
            lineage = "四边色紫绛见叶文，舌本紫绛见章释。两组部位不能互换"
        elif any(q in raw for q in ("初傳，絳色", "再論氣病", "舌心干")):
            role = "王书所录叶文"
    elif key == "溫疫論_1" and ("偶齋" in raw or "偶斋" in raw):
        role, where = "附文转引偶斋", "补遗附辨舌法第333段"
    elif key == "溫病條辨_1" and "即加大黃" in raw:
        role = "吴瑭转述吴有性"
        limit = "两本《温疫论》未见所引整句，不定吴瑭所据本"
    elif key == "溫熱逢源" and "零命中" in raw:
        where, role = "电子本全书，限五脏与五行两组字式", "限定检索"
        limit = "不能据零命中判定全书没有相关理论"
    elif key == "金匱懸解" and "克其所勝" in raw:
        where, role, lineage = "卷一脏腑经络一", "注家解释", "传所胜与未病早医同见一注，段末另标引《难经》"
        limit = "注语不能直接作为所注经文"
    elif key in ("難經集註", "難經本義", "難經經釋") and any(
            w in raw for w in ("命門", "三焦有位", "腎有一", "三十六难", "三十八难", "三十九难", "二十五难")):
        if key == "難經集註":
            where = "卷三二十五难杨注及三十六难丁注"
            role = "丁氏说" if "丁" in raw else "杨氏说"
        else:
            where, role = "三十六、三十八、三十九难对照", "注书与所录经文"
        lineage = "同看三焦与命门，命门名、肾的枚数及肾气相通分别查"
        limit = "同名、同一功用或数目相同不能推出部位相同"
    elif key in ("難經本義", "難經經釋") and any(q in raw for q in ("五十八难", "里病表和", "謂發其汗")):
        where, role = "五十八难", "注家解释"
        lineage, limit = "滑寿与徐大椿就汗法对读", "不能从汗出推断曾施汗法"
    elif key == "金匱要略心典" and any(q in raw for q in ("本無嘔病", "因熱飲水", "先渴")):
        where, role = "痰饮咳嗽第十二、呕吐哕下利第十七", "尤怡注"
        lineage, limit = "同一作者在两篇中解释饮水与呕的先后", "不得由先后自动确立同一病程"
    elif key == "金匱要略心典" and any(q in raw for q in ("晬時", "晬时", "厥不回")):
        where, role = "下利第1087、1100段", "尤怡注"
        lineage, limit = "先分灸后及晬时两处", "不从注语推定具体小时数"
    elif key == "傷寒論條辨" and ("輕重" in raw or "多少等" in raw):
        where, role = "卷一太阳上篇第五十六、五十七条", "方氏释合与并"
        lineage, limit = "从轻重、多少区分合并", "无量表可直接计算"
    elif key == "仲景傷寒補亡論" and ("卷十三" in raw or "凡轉屬" in raw):
        where, role = "卷十三三阳合病十五条", "郭雍说及庞氏、朱氏等说"
        lineage, limit = "转属与合病微不同见郭说，三阴无合病见庞说", "不能以引语替郭氏自说"
    elif key == "曹氏傷寒金匱發微合刊" and ("204" in raw or "不惡寒" in raw):
        where, role = "太阳篇第204段", "曹氏注解"
        lineage, limit = "与成注对读太阳证已罢及未罢", "不能由原句确定与后诊同一病程"
    elif key == "註解傷寒論" and "動氣" in raw:
        where, role = "卷七不可发汗、卷九不可下", "成注援引《难经》并申论"
        lineage, limit = "保留成注“臍”与十六难“齊”", "禁汗与禁下分取两条，诊位对应不扩大禁令"
    elif key == "難經集註" and "丁" in raw:
        role = "汇注所载丁氏说"
        where = "五十难微邪" if "五十难" in raw else "十六难心例"
    elif key == JIN:
        if "一經未罷" in raw or "兩陽歸併" in raw:
            where, role = "辨合病并病篇第1915、1917、1964、1967段", "注释及所辑喻昌说"
            lineage, limit = "喻昌区分两条所处时点，合病与归并结局另查", "病状未定不证明最终不能归并"
        elif "若脈不短" in raw or "陰陽不附" in raw:
            where, role = "阳明篇第1157–1159段", "正文注及所辑喻昌、汪琥说"
            if "四逆" in raw:
                where += "，另见少阴篇第1577、1584段"
                role = "阳明篇喻昌说及少阴篇四逆释文"
            lineage, limit = "同条所辑不同注者", "不把一切不短换为自和"
        elif "動氣" in raw and "四藏" in raw:
            role, where = "金鉴注语", "卷十五不可汗、不可下"
            lineage, limit = "两篇分言动气与心位", "不直接移作温疫适用条件"
        elif "人雖有可汗" in raw:
            role, where = "注家解释", "卷十一辨坏病脉证并治篇第2104段，释宋本第83条"
        elif "刘宏璧" in raw:
            role = "卷二合注并辑刘宏璧说" if "合注" in raw else "金鉴所辑刘宏璧说"
        elif "张璐" in raw:
            role = "金鉴所辑张璐说"
    elif key == "脈訣刊誤" and "輕手得之" in raw:
        role = "刊误本冠以“脈經曰”的文字"
    elif key == "內外傷辨惑論" and "酒疸" in raw:
        role = "引《金匮》并加戒语"
    elif key == "儒門事親" and "宿食" in raw:
        role = "具名引仲景，另说宿饮"
    elif key == "格致餘論" and ("張子和" in raw or "张子和" in raw):
        role = "朱氏评论及转述"
    elif key == "外臺秘要" and "二十九" in raw:
        role, where = "明引《千金翼方》", "卷二十九从高堕下方三首第13246–13248段"
    elif key == "NHC-2023-4":
        role = "印发通知" if "content_5735343" in raw else "正式附件"
    elif key == "WHO-2022":
        role = "WHO 题录与出版信息" if "/handle/" in raw and not raw.startswith(("World Health", "WHO international")) else "官方术语正文"
    return where, role, lineage, limit


def collect(check_archives=False):
    entries = metadata()
    quotes = defaultdict(set)
    chapters = {p.stem: p.read_text(encoding="utf8").splitlines()
                for p in sorted(DOCS.glob("*.md"))}
    table, evidence = [], defaultdict(dict)
    counts = Counter()
    missing = set()

    def add(ref, category, label, topic, origin, key, raw, url, context):
        row = (ref, category, label, topic, origin, key, raw, url, context)
        table.append(row)
        if key not in entries:
            missing.add(key)
        if category != "逐题书证":
            evidence[key].setdefault(topic, origin)
        counts[category] += 1

    selected = defaultdict(list)
    for topic, cue, keys in MORE:
        selected[topic].append((cue, keys))
    for topic, lines in chapters.items():
        section = topic
        for n, line in enumerate(lines, 1):
            if line.startswith("#"):
                section = line.lstrip("# ")
            origin = f"docs/统一理论/{topic}.md#L{n}"
            ref = f"章/{topic}"
            linked = set()
            for j, (title, url) in enumerate(LINK.findall(line), 1):
                key = from_url(url)
                linked.add(key)
                # 总目自身不是总目的逐行收录对象，故该章仅给文件位置。
                cross = f"{ref}/{n}/{j}" if topic != "理论与文献总目" else ""
                add(cross, "原章外链", section, topic, origin, key, title, url, LINK.sub(r"\1", line) + " " + url)
            for key in method_ids(line):
                if key not in linked:
                    add(ref, "正文方法题名", section, topic, origin, key, METHODS[key], "ATG " + key, line)
            for cue, keys in selected[topic]:
                if cue in line:
                    for key in keys:
                        if key not in linked:
                            target = "" if key == "ZZYXH-157" else BOOK + key + "/index.html"
                            add(ref if topic != "理论与文献总目" else "", "正文补查", section, topic,
                                origin, key, cue, target, line)
    registered = []
    for path in sorted(RECORDS.glob("*.json")):
        for n, x in enumerate(json.loads(path.read_text(encoding="utf8")), 1):
            topic = Path(x["chapter"]).stem
            require(topic in chapters and isinstance(x["sources"], list), (path.name, n, topic))
            ref = f"新题/{path.stem}/{n}"
            counts["新题"] += 1
            if x["sources"]:
                counts["有外证新题"] += 1
            for j, raw in enumerate(x["sources"]):
                require(isinstance(raw, str) and raw.strip(), (path, n, j))
                origin = f"formal/unified/{path.name}[{n - 1}].sources[{j}]"
                registered.append((origin, raw))
                for i, (key, url) in enumerate(sources(raw)):
                    if i == 0 or "sh_causes.py" not in raw:
                        quotes[key].update(re.findall("“([^”]+)”", raw))
                    add(ref, "逐题书证", x["question"], topic, origin, key, raw, url, raw)

    archives = witnesses(check_archives, quotes)
    require(archives.keys() <= entries.keys(), "摘本无著录")
    require(registered and chapters, "输入为空")
    counts["原始外证笔数"] = len(registered)
    counts["原记字面种数"] = len(set(raw for _, raw in registered))
    require(dict.fromkeys(registered) == dict.fromkeys((origin, raw) for _, kind, _, _, origin, _,
            raw, _, _ in table if kind == "逐题书证"), "逐题外证原记未完整保留")
    records = []
    seq = Counter()
    for ref, category, label, topic, origin, key, raw, url, context in table:
        if key in entries:
            title, edition, where, role, lineage, limit = entries[key]
            if key == "類經圖翼" and ("附翼" in context or "三焦包络命门辨" in context):
                title, where = "类经附翼", "卷三求正录三焦包络命门辨"
                role, lineage = "作者论说", "同在《类经图翼》电子页，页内另题《類經附翼卷三》，按分书引用"
                limit = "命门所主与所在分开，子宫不能据今义代入"
            where, role, lineage, limit = roles(key, context, where, role, lineage, limit)
        else:
            title, edition, where, role = "待核", "版本未核", "见原记", "待辨"
            lineage, limit = "源流未核", "只供定位，不作独立证据"
        support = []
        if category == "逐题书证":
            # 同章内若明列引句，优先给出该句所在行。多处命中不据此判定传承方向。
            phrases = re.findall("“([^”]{5,})”", raw)
            if key != "註解傷寒論" and "sh_causes.py" in raw:
                phrases = []
            if phrases:
                hit = next((i for i, line in enumerate(chapters[topic], 1)
                            if any(phrase in line for phrase in phrases)), None)
                if hit:
                    support.append(f"docs/统一理论/{topic}.md#L{hit}")
            if "sh_causes.py" in raw:
                support.append("formal/tools/global_books/sh_causes.py#L238-L240")
            if "sh_pulse.py" in raw:
                support.append("formal/tools/global_books/sh_pulse.py#L127-L134")
            if "sh_patient.py" in raw:
                support.append("formal/tools/global_books/sh_patient.py#L59-L66")
            if key == "KR3e0003":
                support.append("docs/算术校勘文献.md#大半取三分之二")
            else:
                place = evidence[key].get(topic) or next(iter(evidence[key].values()), None)
                if not support:
                    support.append(place or f"docs/统一理论/{topic}.md")
        else:
            support.append(origin)
        if key in archives:
            support.append(archives[key])
        seq[origin] += 1
        ident = f"{origin}/{seq[origin]}"
        record = [ident, ref, category, label, topic, origin, key, title, edition, where,
                  role, lineage, limit, " ｜ ".join(support), raw, url]
        require(len(record) == len(COLUMNS) and all(not re.search(r"[\r\n\t]", v) for v in record), ident)
        records.append(record)
    require(len(records) == len(set(r[0] for r in records)), "重复检索键")
    counts["有外链章"] = len({r[4] for r in records if r[2] == "原章外链"})
    counts["中医笈成页"] = len({r[6] for r in records if r[15].startswith(BOOK)})
    counts["书页及报告检索键"] = len({r[6] for r in records})
    counts["表行数"] = len(records)
    return records, counts, missing


def summary(counts, missing, write):
    start, end = "<!-- bibliography-counts -->", "<!-- bibliography-end -->"
    old = CHAPTER.read_text(encoding="utf8")
    require(old.count(start) == old.count(end) == 1 and old.index(start) < old.index(end), "统计段")
    note = (
        f"本次读取 {counts['新题']} 道新题，其中 {counts['有外证新题']} 题登记外证，"
        f"共 {counts['原始外证笔数']} 笔。按每笔涉及的书页或报告展开为 {counts['逐题书证']} 行。"
        f"另从 {counts['有外链章']} 篇正文登记 {counts['原章外链']} 个外链位置，"
        f"补录 {counts['正文方法题名']} 处方法题名及 {counts['正文补查']} 处书证，"
        f"全表共 {counts['表行数']} 行。中医笈成涉及 {counts['中医笈成页']} 个电子页。"
        + (f"尚待补录的文献键有 {len(missing)} 个。" if missing else "所有已登记书证均有版本说明或记明未核范围。")
    )
    new = old.split(start)[0] + start + "\n" + note + "\n" + end + old.split(end)[1]
    if write and new != old:
        CHAPTER.write_text(new, encoding="utf8")
    require(CHAPTER.read_text(encoding="utf8") == new, "正文统计与书目不同")


def compare(records):
    with TABLE.open("r", encoding="utf8", newline="") as f:
        rows = csv.reader(f, delimiter="\t")
        require(next(rows, None) == COLUMNS, "表头")
        for n, row in enumerate(records, 2):
            require(next(rows, None) == row, f"第{n}行 {row[0]}")
        require(next(rows, None) is None, "表尾")
    print("外部书证逐栏核对通过", len(records), "行")


def main():
    parser = ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--check", action="store_true", help="与已交付的 TSV 逐栏核对")
    group.add_argument("--write", action="store_true", help="重建外部书证.tsv、刷新本篇统计并重读")
    parser.add_argument("--archives", action="store_true", help="回查原项目留存电子摘本的题头和指定短引")
    parser.add_argument("--find", help="全栏按原字检索")
    parser.add_argument("--book", help="按书名或报告题名片段检索，可跨同书异本")
    parser.add_argument("--edition", help="精确文献键，如 溫疫論_1 或 DOI")
    parser.add_argument("--ref", help="总目标识，如 新题/empirical/1")
    parser.add_argument("--kind", choices=["逐题书证", "原章外链", "正文补查", "正文方法题名"])
    parser.add_argument("--limit", type=int, default=10, help="最多显示行数，0 表示全部")
    args = parser.parse_args()
    if args.limit < 0:
        parser.error("显示行数须非负")
    records, counts, missing = collect(args.archives)
    if args.write:
        with TABLE.open("w", encoding="utf8", newline="") as f:
            writer = csv.writer(f, delimiter="\t", lineterminator="\n")
            writer.writerow(COLUMNS)
            writer.writerows(records)
    if args.write or args.check:
        compare(records)
        summary(counts, missing, args.write)
    if missing:
        print("新来源尚待人工考证，原记已保留", *sorted(missing))
    if not any([args.find, args.book, args.edition, args.ref, args.kind]):
        print("　".join(f"{k} {v}" for k, v in counts.items()), "　未核新键", len(missing))
        return
    shown = 0
    for row in records:
        if args.find and args.find not in "\t".join(row) or args.book and args.book not in row[7]:
            continue
        if args.edition and args.edition.casefold() != row[6].casefold():
            continue
        if args.ref and args.ref != row[1] or args.kind and args.kind != row[2]:
            continue
        shown += 1
        if args.limit == 0 or shown <= args.limit:
            print("\t".join(row))
    print("命中", shown, "显示", min(shown, args.limit or shown))


if __name__ == "__main__":
    main()
