"""两书校读的作用域。按原案 keys 的顺序分栏，数字定位行内分项。
相交原句、受读法影响的项、与判断有关的平行出处分开处理。"""
from itertools import product
from global_ledger import require

# 每案分别指定。原分项的序号只在核对原句、偏移与版次后用于连接。
MODE={"S":"switch","I":"interpretation","R":"retained","V":"variable","C":"reference"}
DECISIONS="""
SH.27.1 R 10,11 阳脉浮与阴脉弱合看，微另列。
SH.28.1 R 1,2;1,2 两句分别取阳结、阴结，不作两季的常脉。
SH.31.1 R 1,2 如蜘蛛丝者照正文言阳气衰。
SH.33.1 R 2,3 名促，纵只属一作。
SH.45.1 R 1,2,7 洪大是立夏所取时脉。
SH.48.1 R 8-10 弦而浮支保留才见之限。
SH.48.2 R 11,12 屎脓与玉函作溺分存。
SH.98.1 R 5,6 填膈上与膈下不互代。
SH.130.1 I 21-37 病衰时序同时需要非两感、不传经、不加异气。
SH.130.2 R 44,45 温疫与温疟分支分录。
SH.153.1 I 1;1;1;1;1;2;7 痓保留原字，痉义只用于列出的强直、挛急语境。
SH.154.1 R 1,2 汗出且不恶寒为正文，病源异说须另取。
SH.158.1 R 1,2 沉与细合见，缓只可替换细。
SH.158.2 I 1,3-6 湿痹之候承前，另名中湿不能跨段套用。
SH.160.1 I 4-7 下早所致的哕和随后的寒热口燥分别定位。
SH.161.1 R 1,2 正文小便利，另有小便不利之说。
SH.177.1 I 2,3 欲吐和躁烦任选，脉数急仍需。
SH.181.1 I 12-16 先被火，再熏为再逆，两个阶段不合一。
SH.202.1 R 17-19;1,3;16-18;1,3 两主列均有麻黄并计七味。
SH.217.1 R 6-8;1-7 主列甘草三两。卷末加附子不重述甘草量。
SH.247.1 S 1-3 康平与玉函提示禁汗的程度与再行限制。
SH.252.1 I 1;1-15;7-10;1-4 去桂留芍药与本方主列、前法加减互证。
SH.271.1 S 1-6,15 原句比拟，采用成注作本段的桂枝汤别名。
SH.286.1 R 14-19;1-3 本条生姜二两，卷尾另有加半夏计量。
SH.314.1 C 1-17 末段校疑不否定前文确有加减法。
SH.349.1 I 1-6 小便清另入表证支，前句承气汤须排除此支。
SH.406.1 I 1-3 汗后脉浮、小便不利、微热消渴支另判。
SH.464.1 C 4;1 丸名可见，方阙另存。
SH.469.1 I 1-4 原定次序和相反的实际次序分栏计算。
SH.481.1 I 1-12;1,2 伤寒五六日与中风两种语境都须查后续方证。
SH.497.1 I 1,2;1-12 限于已有柴胡证的语境，逐支观察而非悉具。
SH.504.1 R 1,8,9;1-18 大黄另方和疑语不计入七味。
SH.508.1 R 20,21;2 两处各照明列二两和六两。
SH.617.1 S 4,5;1-4;1 正文三物小陷胸汤与三物白散按版本切换。
SH.617.2 S 6 序号六有据，所用编号体系另据平行文判断。
SH.646.1 I 1-10 下后仍有柴胡证、结胸与痞各守前件。
SH.723.1 I 1,2 加半夏生姜支承前自下利，另须呕。
SH.728.1 R 14-17;3 前后两处同为一两半，三两作一方异量。
SH.749.1 S 1-3 表热与里寒原字同存，里邪热限所引解释。
SH.759.1 I 4-6 得此脉近指不能自还而因而复动者。
SH.765.1 I 4-7 两项处置均已行，未指定相互先后。
SH.765.2 I 3;1;2-5 胃家实在正阳阳明分型和阳明提纲中分别取义。
SH.769.1 I 2-5 不更衣等承亡津、胃燥，保留转属关系。
SH.771.1 I 2-5;1-4;1,6 首日恶寒、随后自止与外证读法须分时。
SH.823.1 S 9-13 未可与承气汤的大小之别改变用方限制。
SH.843.1 I 1-3 大承气汤只承反不能食且有燥屎者。
SH.859.1 I 1;1-3 前支水蓄与汗多胃燥小便少分开。
SH.882.1 I 3-5;1;1 两种导法均可择用，缺方不据他处补。
SH.895.1 S 1-5 前支汗出在采用读法限身汗，后支明言身无汗。
SH.934.1 S 1-4 小承气汤按前方承接，六日一升同受方名影响。
SH.976.1 I 1,2 两个上字保留，脉浮大上及关部。
SH.1007.1 R 4,5;4,5 第279条与卷末大黄各从本处明载量。
SH.1059.1 S 1,2 二三日无证在采用分支限里证。
SH.1108.1 I 5-16 正文散法、不能散服时的煎法与末注分层。
SH.1145.1 I 1-6 欲吐不能吐与膈上寒饮干呕不混为同一次实吐。
SH.1159.1 S 1,2;5 虚寒四逆厥禁下与热厥应下使用不同附加条件。
SH.1163.1 I 5-13 旦日夜半期愈，若不愈再看后三日脉热。
SH.1210.1 I 1;1,2;1;1,2 题首当归有无不消除两处三两、二两差别。
SH.1224.1 S 8-11 两处十八株同按铢校读。
SH.1307.1 I 1;1-14;1;1-4 重列简题与另卷药单回接，不自动继承量。
SH.1349.1 S 2,3 吐与血气、吐血与气的断句改变两个宾语。
SH.1370.1 V 1-3 三十一证有合数，逐证回指未定。
SH.1370.2 C 1-3;1-3;1-3 三处旧目回指，不据标题增补证文。
SH.1373.1 V 1-3;1-12;1,2;4-6;1,2 太阳篇的四证明细不能由其他传本越篇补齐。
SH.1373.2 C 1-3;1-12;1,2;4-6;1,2 对读脉经四段，保留本书第330条禁下的差别。
SH.1380.1 R 1;1 可吐篇乍结与厥阴篇乍紧各存本字。
SH.1390.1 S 1-6 咽中闭寒校为闭塞，禁下及其后果共用主体。
SH.1425.1 V 1-3 四十八证条号和证候分组未定。
"""
DECISIONS+="""
JGA.1502.1 S 2-4 季末月限制同一脾旺例外，实脾和勿补两端同时取值。
JGA.1503.1 I 1-3,14-16 此法近指三项调补，不限制首段一般建议。
JGA.1504.1 I 1-5 以补不足损有余解虚虚实实为所戒。
JGA.1509.1 R 2-5 青主痛，苦冷另加。底本一云交换两词。
JGA.1509.2 S 15 便难仅在此按小便难读。
JGA.1521.1 S 1-6 前后按关前关后，症候和表里位置随之。
JGA.1529.1 I 8-17 阴病所举九候不补成十八条。
JGA.1529.2 S 12-14 咽独立列在哕和肠鸣之间，采用哽塞义。
JGA.1529.3 I 18-22 六微按六腑，与五脏分别乘十八。
JGA.1530.1 S 5 熟食之邪须从口入。
JGA.1530.2 S 7,8 前与暮对举取早间。
JGA.1554.1 I 2-6 如蛇按伏而曲，浛字另存。
JGA.1556.1 R 1,2 欲解保留预期，脉反伏弦另支。
JGA.1562.1 S 1,2 重文描述颈背俯仰不利，诊断和所用方共用。
JGA.1572.1 R 1-4 保留痉上位原称和牙紧等条件。
JGA3.1577.1 R 1-4 细缓异读只及脉象第二项。
JGA3.1581.1 R 5-8 胸满与小便不利均为或见，小便利另存。
JGA3.1583.1 R 1,2 主读便利，不与利不止混同。
JGA3.1604.1 I 1,2 大便坚和小便自利承前证，作为方剂选择条件。
JGA3.1615.1 I 8-11 微汗解能食，复烦后服量另列。
JGA3.1664.1 R 1 保留变发热，不加寒。
JGA3.1669.1 I 1-4 阴阳两支与追加汗下的逆治分开。
JGA3.1671.1 S 12-14 声嗄释喝，相关方证取同一声音条件。
JGA3.1686.1 R 6-10 初赤后黑分别按日序，黄字只属一本。
JGA3.1700.1 R 1,4-8 浮大支不从篇首添弦。
JGA3.1702.1 I 1-7 初一发，十五日不差再至月尽。
JGA3.1714.1 R 1,2;1,2 牝字与外台同病名互证。
JGA3.1732.1 I 1-5 只臂不遂另为痹，微数归中风支。
JGA3.1737.1 I 13-16 防风十分与人参三分分作两味。
JGA3.1741.1 S 2,3 取除热、治癫痫的读法。
JGA3.1751.1 I 7-10 历节痛与黄汗出为两项。
JGA3.1759.1 S 1 魁羸取尪羸，保留同条其他条件。
JGA3.1764.1 S 11 四属限此条取四肢。
JGA3.1787.1 S 7 千金方的厉风气仅在肉极语境按脾风。
JGA3.1793.1 I 5-7 寸口关上合读用作小紧脉位。
JGA3.1810.1 R 3,4 主文目眩，另读目眶痛。
JGA3.1810.2 I 9-13 清谷亡血分为可能见到的不同表现。
JGA3.1820.1 I 1-5 马刀与侠瘿分列。
JGA3.1831.1 I 8-10 补气治意与加半夏用量分开。
JGA3.1845.1 R 1-11 生姜仅属深师加法。
JGA3.1854.1 I 4-6 所引脉结、悸分别核对。
JGA3.1880.1 R 1-3,18-22 射干十三枚和半夏大者八枚不与一法折算。
JGA3.1893.1 I 1 沉脉支承咳。
JGA3.1895.1 R 3-5 紫参照录，紫菀为异说。
JGA3.1898.1 S 1-3 大逆取火逆，三项共用。
JGA3.1924.1 S 1 温温液液释恶心，仍需涎唾多。
JGA3.1945.1 I 1-5;1,2;1,2 四病皆从惊发不自动成为后两条的前提。
JGA3.1968.1 I 1 寸口与关上两脉分别定位。
JGA3.1978.1 I 1,2 心中痞和留气结胸分列。
JGA3.1994.1 S 1 缓急取胸痛时缓时急。
JGA3.2006.1 I 10 一分只作附子异量。
JGA3.2028.1 R 1-3 主文寒，痛另存。
JGA3.2052.1 I 1,2 稍减不足言仍在原条范围。
JGA3.2067.1 R 6-12 主列用半夏细辛，桂和人参仅分支对读。
JGA3.2071.1 R 1-4 不改白汗，保留痛发时序。
JGA3.2076.1 I 1 腹痛、胁痛、里急并需。
JGA3.2081.1 S 1 抵当不另立方，承下方题。
JGA3.2083.1 R 1 本地未给乌头枚数，另本数量不写入。
JGA3.2084.1 R 2-6 蜜二斤与另煎桂枝汤分开。
JGA3.2089.1 S 1-4 首数校浮，后文数弦仍从底本。
JGA3.2092.1 C 1,2 外台方见上仅比对方剂结构。
JGA3.2113.1 S 1 头痛似风寒不推出风寒病因。
JGA3.2117.1 S 3 身运而重就动作释义。
JGA3.2129.1 S 1 蹈按以手按摩读。
JGA3.2129.2 R 3,4 旋覆花汤仍属肝著。
JGA3.2142.1 I 1-3 邪哭按无故而哭释。
JGA3.2142.2 R 9,10 阴衰癫与阳衰狂依原序。
JGA3.2144.1 S 4 皮目据千金取皮肉。
JGA3.2146.1 S 1 洁洁取覆杯中空。
JGA3.2153.1 R 9-11 衣里冷湿与表字异本分列。
JGA3.2160.1 I 5-9 不须治近指下焦，久愈有时限。
JGA3.2164.1 I 8-10 䅽气以谷气解，保留按之与复发。
JG12.2168.1 I 2-6;2;1 四饮列名中的痰饮与治则通称不互换。
JG12.2172.1 I 1 坚筑保留部位、悸动及力度。
JG12.2182.1 I 1,2 如手大比局部范围，非全背。
JG12.2184.1 S 2-4 辄已与转甚分支相反。
JG12.2188.1 R 1 满喘咳吐和目泣同列，保留正文。
JG12.2191.1 I 1,3 双弦和偏弦限两手与一手的区别。
JG12.2191.2 I 1,2 大下后易虚承双弦。
JG12.2193.1 R 1-3;1-4 肺饮不弦不推出支饮之脉平。
JG12.2197.1 R 1 从和字，不替换作补益。
JG12.2204.1 I 2-5 两方并列，呼吸分配另为解释。
JG12.2208.1 R 11-15 主列表含甘草，一本无另列。
JG12.2213.1 R 1 弦数依原文，不因寒饮而改脉。
JG12.2220.1 S 5,6 初取六合校为八合。
JG12.2220.2 S 9,10 限强人量，钱匕不折重量。
JG12.2222.1 I 1-3 大小青龙两方并列，未要求同用。
JG12.2224.1 S 4-7 三两与二两按版本取一，桂枝仍同一主列位置。
JG12.2227.1 I 10-14 甘草炙，细辛另为三两。
JG12.2230.1 I 1-4 复发后重与木防己汤仍不愈才转方。
JG12.2232.1 I 3-5 十二枚为数，鸡子大为规格。
JG12.2232.2 R 6,7 本处桂枝保留三两。
JG12.2235.1 I 1-4 各二两只分配给木防己和桂枝。
JG12.2250.1 R 1-5 本文小半夏汤与千金所引加茯苓分层。
JG12.2258.1 I 9,10 津液为服后所见，加药只以渴为条件。
JG12.2262.1 R 5-7 茯苓三两，四两只属一法。
JG12.2265.1 S 1,2 癫眩在本证取头眩。
JG12.2268.1 S 3,4 送服用白米饮，原词白饮。
JG12.2271.1 R 2;1-12;1-5 延年方另存剂量差异。
JG12.2277.1 I 1,2 咳烦胸痛未卒死可久延，百日、一岁分列。
JG12.2279.1 R 3 弱可治不代替虚苦冒。
JG12.2281.1 I 1 倚物而息与不得卧分别核。
JG12.2283.1 S 1-14 青龙汤下已按服小青龙汤后定位，事件先后共用。
JG12.2283.2 I 13,14;1 本处药名与紧接方题对应。
JG12.2283.3 I 3,13 口燥不推出复渴。
JG12.2293.1 I 1,4-9;1;1-12 复渴与渴反止分支，后者冒呕时再入半夏。
JG12.2295.1 R 3-8 甘草、细辛、干姜分别二两。
JG12.2296.1 S 7 日三补作每日三服。
JG12.2298.1 I 2-4 遂痹回接前段手足痹，逆加另判。
JG12.2303.1 I 1-3;7,9 面热如醉的病机与前段气冲分开。
JG12.2308.1 I 3,4;1 方见上只回接第12.30条后方题。
"""
DECISIONS+="""
JG.2312.reading S 5,6 食即吐与下后利不止分支。
JG.2315.reading S 4-9;3,4 大坚取大便坚，另条明文互证。
JG.2319.reading I 5,6;3,4 同见五苓散，不互补两处适用条件。
JG.2339.reading I 1-3 并主之分列三方，未要求合用。
JG.2348.reading R 1;1-7 本地只据三味，不添旁本方后。
JG.2371.reading I 3-8 自利是设例，用方承病水兼小便不利支。
JG.2383.reading I 5,6 沉绝只在腹大、小便不利下取深伏难见。
JG.2397.reading I 1-3 诸水病皆在论域，仍分腰上下。
JG.2404.reading S 29-33 先攻冲气，止后治咳，原水病在后。
JG.2418.reading R 1,2;1-4 里水照录，皮水不代入。
JG.2419.reading I 1-3;9 只对照越婢汤加术，脚气另参。
JG.2428.reading V 1-3 杏子汤缺方，所引候选不进入主列。
JG.2432.reading R 1,8,10-12 身体肿为正文，师答承此证，重另列。
JG.2445.reading R 2-5;1-4 旋杯与旋盘比喻近似，方名不合并。
JG.2480.reading S 1,2 舌痿黄与身萎黄随版本选取。
JG.2482.reading I 1-3 十八日病期与治疗十日以上分开。
JG.2484.reading S 3-5 阴阳部位按里脏腑、表躯壳释。
JG.2491.reading R 1 保留日晡发热而反恶寒两个表现。
JG.2518.reading I 2-4 小半夏汤限该段哕。
JG.2520.reading I 1-3 只有本处括注明指小柴胡汤。
JG.2569.reading I 1,2;1,2 远近据便血先后，未另判脏腑。
JG.2576.reading R 1 心气不足不改有余。
JG.2585.reading I 1-3;1-4 却为随后，与本渴今不渴分开。
JG.2601.reading I 1-4 吴茱萸一升与人参三两分列。
JG.2618.reading S 1-3 两次思水分支，仍呕且有饮限采用释义。
JG.2663.reading I 1 干呕、哕、手足厥并读，分读只放宽前两项。
JG.2677.reading I 3 少阴负于趺阳，顺另起一支。
JG.2723.reading I 3-6 黄连黄柏各三两，分列两项。
JG.2736.reading R 1 肺痛照录，腹痛未决为校疑而非本条正文。
JG.2741.reading S 1,2 气利采用气与便俱失，原文无释义。
JG.2749.reading I 3-6 人参与干姜各三两。
JG.2763.reading I 7-12;8-10 方治通承，脉别、成脓与下法仍分支。
JG.2772.reading I 12-17;1,2 黄芩另计，不挪前三物烧灰的范围。
JG.2783.reading C 1,2;1-4 以病程回查缺方，不据伤口方向补药。
JG.2789.reading I 1;1 手指臂肿、动分读，另存缺方。
JG.2792.reading I 4;1;1 鸡屎白与鸡矢白仅此处回接。
JG.2802.reading I 2,3 所期脉沉或弦，反见洪大另判。
JG.2818.reading S 9-12 绝之所止的对象据注家取前述误治。
JG.2820.reading I 2,3 前段辨胎，后段所下归衃。
JG.2827.reading I 3-6 假令腹痛承妊娠下血，不从腹痛单独反推。
JG.2880.reading R 9 依原字新血，骤结只作解释。
JG.2884.reading I 8-11 阳旦汤依本条括注与桂枝汤对应。
JG.2891.reading S 1-5 乳中虚释为蓐中虚，改读只及本条主体。
JG.2932.reading R 12-15;1-7 未多照录，承前文经候不匀。
JG.2935.reading S 1-13 下利校下血，问例及其师答共取同一读法。
JG.2941.reading S 1 靏据校读取㿗，仅限本方兼主。
JG.2947.reading V 1-4 胶姜汤缺方，胶艾汤仅校者推测。
JG.2959.reading S 2,5;5 前文脏坚癖取子脏，后文给药部位另释。
JG.2975.reading S 5-9 胞系了戾取缭戾不顺义。
JG.2985.reading S 4,5 筋校箸，缠如茧仍为形比。
JG.2987.reading S 1-4 暄取连续声义，不改所用方。
JG.2996.reading I 1-16;1-8 各季独立相对冬方增减，服法承上。
JG.3034.reading R 3 保留恐字，阴气盛仍为推测。
JG.3040.reading C 6 非此遇热之暍仅作本段辨名。
JG.3064.reading R 1,2 白虫和血蛊属于两读。
JG.3083.reading I 1,2 豚肉原词异写，另须共食、醉饱卧条件。
JG.3116.reading I 1,2 麋脂与梅李子合食，男女后果分列。
JG.3120.reading S 1;1 鞄疮采用瘘疮，后条另有致瘘。
JG.3123.reading S 5 方读片，原字是否另起方名不强定。
JG.3131.reading R 1-3 鸡为正文，鸡子为异说。
JG.3150.reading R 1,2 猪肝只属一云。
JG.3152.reading S 1-3 麦中校作麦酱，其他配项不变。
JG.3156.reading I 1,2;1,2 其肉承鳖，鸡子、鸭子分列。
JG.3162.reading R 3 小升照录，不把注说折算写回。
JG.3166.reading S 1,2,4 两种烦乱校为面肿、烦乱，原读不加面肿。
JG.3177.reading I 1,2 熟取节候，霜降前后分列。
JG.3186.reading S 1-3 今校令，关联前句食桃后入水浴。
JG.3203.reading S 1;1 枫柱、哭与枫树、笑同案切换，两条均回指前方。
JG.3212.reading I 1-4 四月和八月独立，不取连续五个月。
JG.3219.reading I 1-6 四季保留原词，食中与药中各有禁令。
JG.3228.reading S 1 蒜与韭分支，糖蜜后四日内的限制不变。
JG.3232.reading S 1 病字校作食，只在采用读法下以多食为前件。
JG.3245.reading S 1 式校或，仅变方题，不据此拆出病候。
JG.3247.reading V 1,5 括注相似物未定，不改前句芹菜。
JG.3262.reading S 1 荍读荞麦，仍是面食。
JG.3275.reading S 1-3 犀角嶐取箸义，其他征象仍需。
JG.3286.reading S 1 药成与药气依版本取值。
JG.3287.reading S 1,2 吐为出，水银作主语。
JG.3288.reading S 1 练据楝读，保留无子限制。
JG.3289.reading I 1,2 不知有毒与不明何毒并存，承投毒语境。
JG.1848.causes I 4-10 各伤因列举，经络营卫气伤为所致。
"""

# 文献另有行间承接。所列均用既有分项键回指，不把原句相交当成实际受影响。
RELATED={
    "JGA.1554.1":["JG02A.9@2"],
    "JGA3.1737.1":["JG05.7@1"],
    "JGA3.1893.1":["JG07.20@1"],
    "JGA3.2081.1":["JG10.50@1","JG10.51@1","JG10.52@5"],
    "JGA3.2083.1":["JG10.52@1"],
    "JGA3.2092.1":["JG10.50@1","JG10.52@5"],
    "JG12.2208.1":["JG12A.26@1"],
    "JG12.2227.1":["JG12B.12@1"],
    "JG12.2230.1":["JG12B.17@1"],
    "JG12.2295.1":["JG12B.64@1"],
    "JG.2601.reading":["JG17A.14@1"],
    "JG.2723.reading":["JG17B.33@1"],
    "JG.2749.reading":["JG17B.54@1"],
    "JG.2947.reading":["JG20.8@6"],
    "JG.3203.reading":["JG25.20@1","JG25.21@1"],
    "JGA.1503.1":["JG01A.2@3","JG01A.2@4"],
    "SH.617.2":["SH07A.25@4","SH07A.25@5"],
    "JG12.2283.3":["JG12B.61@1","JG12B.61@4","JG12B.61@5"],
    "JG12.2298.1":["JG12B.53@8"],
    "JG12.2308.1":["JG17A.3@2","JG17A.3@3"],
    "JG.2585.reading":["JG12B.73@1","JG12B.73@2"],
    "JG12.2220.1":["SH07B.6@6"],
    "JG12.2220.2":["SH07B.6@9"],
    "JG12.2250.1":["JG12B.73@3","JG12B.73@4"],
}
# 这里两案直接切换在主表录入的分项，另有带原读覆盖的单项在 overrides 读取。
SELECTION={
    "JG12.2224.1":dict(original=["JG12B.8@5"],selected=["JG12B.8@7"]),
    "JG.3166.reading":dict(original=["JG24.121@2"],selected=["JG24.121@1","JG24.121@2"]),
}


def _positions(code):
    for entry in code.split(","):
        lo,*hi=map(int,entry.split("-"))
        yield from range(lo,hi[0]+1 if hi else lo+1)


def _scopes(research):
    rows={l["key"]:l for l in research["locations"] if l["batch"].startswith(("SH","JG"))}
    cases={r["id"]:r for r in research["readings"] if r["id"].startswith(("SH","JG"))}
    seen=set()
    for line in DECISIONS.strip().splitlines():
        if not line:continue
        k,code,scope,basis=line.split(" ",3)
        require(k in cases and k not in seen,k)
        seen.add(k)
        c=cases[k]
        require(len(c["keys"])==len(scope.split(";")) and c["sources"] and c["rationale"] and
                (code=="V")== (c["decision"]=="未决"),k)
        affected=[]
        for key,group in zip(c["keys"],scope.split(";")):
            loc=rows[key]
            require(k in loc["readings"],key)
            for n in _positions(group):
                it=loc["items"][n-1]
                require(it["id"]==key+"@"+str(n) and loc["text"][it["start"]:it["end"]]==it["quote"],k)
                affected.append(it["id"])
        first=rows[c["keys"][0]]
        require(all(first["text"][h["start"]:h["end"]]==c["anchor"] for h in c["anchor_hits"]),k)
        yield k,MODE[code],basis,affected
    require(seen==set(cases) and len(seen)==260,"伤寒金匮校读案范围")


def _exception(read,overrides):
    s,t="JG01A.2@3","JG01A.2@4"
    a,b=read(s),read(t)
    require(a["unless"]==b["when"]==["and","四季","脾旺","不受邪"] and
            a["when"]==["and","见肝之病","知肝传脾"] and
            (a["mode"],b["mode"])==("宜","禁"),"实脾与勿补")
    months=a["args"]["season_months"]
    require(months==b["args"]["season_months"]==[3,6,9,12] and
            all(overrides[k]["original"]["args"]["season_months"] is None for k in (s,t)),"四季")
    # 同一上工已见肝病并知将传脾。全季试读与原文未定域分开。
    rows=[]
    for month,strong,resistant in product(range(1,13),(False,True),(False,True)):
        adopted=month in months and strong and resistant
        broad=strong and resistant
        rows.append(dict(month=month,strong=strong,resistant=resistant,
                         adopted=t if adopted else s,all_months=t if broad else s))
    return dict(months=months,original_months=None,experiment="全年",
                assumptions=["见肝之病","知肝传脾","月份、脾旺及不受邪均已明示真假"],
                consequences=rows,proof="MedicalHarness.Global.Books.JG.exception_rules")


def _method(read):
    steps=["JG01A.3@"+str(j) for j in (1,2,3)]
    yes,no=read("JG01A.3@15"),read("JG01A.3@16")
    method=[[read(k)["relation"][0],read(k)["object"][1]] for k in steps]
    require(method==[["补","酸"],["助","焦苦"],["益","甘味之药调之"]] and
            all(f["args"]["method_parts"]==method and f["args"]["reference_scope"]=="near" and
                f["args"]["includes_prior_fortification"] is False for f in (yes,no)) and
            yes["when"]==["and","肝虚"] and no["when"]==["and","肝实"] and
            no["mode"]=="否定" and yes["mode"]=="宜","此法范围")
    return dict(parts=method,included=steps,excluded=["JG01A.2@3","JG01A.2@4"],
                comparison="X01.fixed",counterexample=["肝实","例外不成立","远指并禁止实脾","前段要求不变"],
                proof="MedicalHarness.Studies.JG01A.scope_conflict")


def generate(research,read,overrides):
    output={}
    for k,mode,basis,scope in _scopes(research):
        others=RELATED.get(k,[])
        result=dict(items=scope+others,mode=mode,basis=basis)
        if others:result["dependencies"]=others
        if k in SELECTION:result["activation"]=dict(SELECTION[k])
        if mode=="switch":
            switches=[i for i in scope if i in overrides and "original" in overrides[i]]
            require(switches or k in SELECTION,(k,"无对应分支"))
            if switches:result["overrides"]=switches
        if k=="JGA.1502.1":result["parameter"]=_exception(read,overrides)
        if k=="JGA.1503.1":result["parameter"]=_method(read)
        if k=="JG12.2250.1":
            a,b="JG12B.29@4","JG12B.29@5"
            require(a not in overrides and read(a)["object"][1]=="小半夏汤" and
                    read(b)["mode"]=="异文" and read(b)["object"][1]=="小半夏加茯苓汤",k)
            result["parameter"]=dict(main=a,quoted=b,replace_main=False)
        if k=="SH.130.1":
            needs=read(scope[0])["when"]
            require(all(read(i)["when"]==needs for i in scope) and needs==["and","非两感","不传","不加异气"],k)
            result["parameter"]=dict(shared_guard=needs)
        if k=="JG12.2168.1":
            require([read(i)["args"]["sense"] for i in (scope[0],scope[-2],scope[-1])]==
                    ["named_type","named_type","collective"],k)
            result["parameter"]=dict(specific=[scope[0],scope[-2]],collective=[scope[-1]])
        if k=="JG12.2191.1":
            result["parameter"]=dict(hand_count=[read(i)["args"]["hand_count"] for i in scope])
        if k=="JG12.2283.3":
            result["parameter"]=dict(initial=scope[0],later=others,implies_later=False)
        if k=="JG.3212.reading":
            result["parameter"]=dict(months=sorted({read(i)["time"]["value"] for i in scope}),continuous=False)
        if k=="JG.3219.reading":
            require(all("season_months" not in read(i)["args"] for i in scope),k)
            result["parameter"]=dict(months=None,domains=["食中","药中"])
        if k=="JG.2663.reading":
            f=read(scope[0])
            result["parameter"]=dict(adopted=f["when"],alternate=f["args"]["alternate_guard"])
        output[k]=result
    return output


def verify(research,read,overrides,data):
    require(data==generate(research,read,overrides),"校读作用域偏移")
    changes=set()
    for k,d in data.items():
        require(len(d["items"])==len(set(d["items"])) and
                all(read(i)["predicate"] and read(i)["relation"] for i in d["items"]),k)
        for key in d.get("overrides",[]):
            require(overrides[key]["original"]!=read(key),key)
            changes.add(key)
    require(data["JG12.2191.1"]["parameter"]["hand_count"]==[2,1],"脉双弦、偏弦")
    require(data["JG.3212.reading"]["parameter"]["months"]==[4,8],"四月、八月")
    require(data["JG.2663.reading"]["parameter"]==dict(adopted=["and","干呕","哕","手足厥"],
            alternate=["and",["or","干呕","哕"],"手足厥"]),"橘皮汤的并读与分读")
    affected={k for k,v in overrides.items() if k.startswith(("SH","JG")) and "original" in v}
    require(changes==affected,("未关联的原读变更",sorted(affected-changes)))
    seasonal=data["JGA.1502.1"]["parameter"]["consequences"]
    require(len(seasonal)==48 and sum(r["adopted"]!=r["all_months"] for r in seasonal)==8 and
            all((r["adopted"]=="JG01A.2@4")==(
                r["month"]%3==0 and r["strong"] and r["resistant"]) for r in seasonal),"季月例外复核")
    require(read("JG12B.8@5")["object"][1]=="桂枝" and
            read("JG12B.8@5")["args"]["quantity"]["terms"][0]["numerator"]==3 and
            read("JG12B.8@7")["args"]["quantity"]["terms"][0]["numerator"]==2 and
            all(read(k)["predicate"]=="ingredient" and read(k)["args"]["material"]=="桂枝" and
                read(k)["args"]["position"]==2 for k in ("JG12B.8@5","JG12B.8@7")),"桂枝两量")
    require(read("JG24.121@1")["object"][1]=="面肿" and
            read("JG24.121@2")["object"][1]=="烦乱","食鱼方题")
