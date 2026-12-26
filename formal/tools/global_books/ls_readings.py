"""《灵枢》《难经》的逐案应用范围。定位只用于回指，读法按案共享。
首列为原校读案，分号依次对应本案 keys 中的各处。短引相交不能替代判定作用域。
"""
from global_ledger import require

_MODELS={"S":"switch","R":"retained","I":"interpretation","V":"variable","C":"reference"}

_DECISIONS="""
LSA.2145.a I 5-6;5-6 小针解把徐疾分配到入、出两步。两种先后各有其结果。
LSA.2148.a I 31-37;8-20 两处反取均属气绝后的误治举例，内外两支不能互换。
LSA.2148.b S 38-39;17,19 害中与不中对读，只切本项去针条件，寒热病的平行句作依据。
LSA.2168.a I 10;76-77 常存读仍存，对照得汗而脉尚躁盛的持续义。
LSA.2179.a I 40-43 微急脾脉先食饮还出，后吐沫。另一说的便下冷沫不并入。
LSA.2189.a R 15 手太阳所注保留少海，未因同名换穴。
LSA.2190.a I 1 曰作日，一日一夜为整段时长。
LSA.2205.a I 7,9,11 九刺顺序中日作曰，第三至第五不是经过的日数。
LSA.2206.a I 17-21 齐刺的直一、傍二为同次计数，三刺是别名。
LSA.2208.a I 18-19 渊刺和岂刺只记为关刺的别称候选。
LSA.2215.a S 24 恕改怒，仍须不止。
LSA.2215.b S 25-26 前言属忘，腰脊俯仰是另一个判断。
LSA.2221.a I 1-6,9-14;1-6;1-6 将一至三盛按各自脉位对读倍数，躁与明确不躁分支分开。
LSA.2221.b R 18,63-65 阴阳俱溢三倍以上，关格四倍以上。不得由两者有重合便作同一阈值。
LSA.2221.c I 25-26,32-33,39-40,46-47,53-54,60-61 上字属取，止以气和为条件。
LSA.2238.a I 2 胃足阳明在頞中交，之与括上不另算一站。
LSA.2238.b S 3-4 旁纳与旁约分读，连带后一段的前站引用。
LSA.2238.c R 33 主文中指内间不与括内次指外间拼成两条支路。
LSA.2239.a S 5-6 括内腨释踹，仍在脾足太阴同一循行段。
LSA.2245.a S 10-11 散落与散络分读，下一段的承接同改。
LSA.2247.a R 29 妇人限定下保留肿，痛为括内异说。
LSA.2262.a I 7 仅本条以疣释肬，发于支正虚的条件不变。
LSA.2281.a S 4 十四与定位对象分列，括外颧不能直接换算为椎。
LSA.2283.a S 5 括外一与括内二只改变本对的合次。
LSA.2342.a I 3 宛读腕，四寸的起处随该字定位。
LSA.2347.a I 4;10-12,23-25 一昼夜的日行分度与气行周身分别计周。
LSA.2348.a S 8-9,13-14,17-18,21-22 四个日行数共用一昼夜一千零八分及等速假设。
LSA.2401.a I 5-6 入頄偏齿按遍齿解，鼻与頄前另属上齿龋所取部位。
LSA.2401.b I 16 益依平行本释为加甚，保留反治条件。
LSA.2416.a S 27-28 仅此先身涩倚热一支取皮改取脉，烦悗和唇口嗌干仍同需。
LSA.2416.b I 61 组字保留原形，释为目边脉抽掣，善衄仍须同时见。
LSA.2416.c I 61-65 寒热痔归第三针，第四针另起热病体重一支。
LSA.2416.d I 91-92 第五项呕与下血并见，预后和禁刺分别立项。
LSA.2416.e I 95-96 第七项咳衄同需，汗不出或出不至足两支择一。
LSA.2416.f S 103-105,113-114 足承指间八痏，前后发际各一与底本一痏分读。
LSA.2422.a R 7-8 保留然谷、太溪同列。
LSA.2422.b I 17-22 形中上承前文腹满懊痛，取形自中渐上。
LSA.2427.a I 6-8 先泄后生他病先调泄，后治须已调泄。
LSA.2427.b I 19-20 间与甚界定兼治、专治，并行不必为同一时点。
LSA.2442.a I 14-15 九指九针，巽训具，十二经脉是所应范围。
LSA.2451.a I 5-7;6;21-23 噫与嚏分别追溯分答和总答，噫补眉本是另一说。
LSA.2455.a I 6-8;27-29 太息两段均分别列三经，留针随三项。
LSA.2458.a C 1-6 问止于何气使然，答者据同段书证补岐伯。
LSA.2459.a S 15-19;10-11;6-7 足少阴在总答中的归属变动，不在分答中交换补泻。
LSA.2459.b R 35-36 痿厥心悗总答两途，足外踝下留之保留一曰层。
LSA.2479.a S 6-7;3 肠胃篇小肠三丈三尺与校读三丈二尺并列，平人绝谷作对照。
LSA.2490.a I 16;5-6;7-12 仅四海语境以冲脉应血海，未据此将两词在全书互代。
LSA.2498.a I 7-8 气在心时手少阴输和心主输并列。
LSA.2498.b I 14-17 头部前取天柱、大杼未应后，才取足太阳荥输。
LSA.2502.a I 8-10;17-18 三者为血脉、脏、腑，后文三合承其数。
LSA.2502.b C 27-28 依问答分工，黄帝再问，岐伯以胸腹作答。
LSA.2502.c S 41-44;42-43;20-26,35-36 疾泻限三里及所列命中条件，不外推至一切虚实。
LSA.2503.a S 42-43 泻虚补实的粗工之败，天命与夭命分读。
LSA.2504.a S 24,26 盲与肓在正面必要条件和不陷的否定分支同换。
LSA.2504.b I 34 组字依诊义解释，所审为诊候。
LSA.2508.a I 4-5;17-18 天寒衣薄下溺与气并列，后气据下段分辨。
"""
_DECISIONS+="""
LSA.2509.a I 9 液内流而不散行于外，不释为完全停留。
LSA.2515.a I 17-21 两问安字读安然，答辞说明虽平常仍可危殆。
LSA.2520.a I 18-20 肉形瘦削见骨、薄唇与轻声分别取证。
LSA.2521.a S 2-3 疾泻同一结果，底本气浊改读气滑。
LSA.2521.b I 11-14,18-25 问中的独下行由答辞归冲脉下行支，不据此合并冲脉与少阴。
LSA.2521.c I 37-39 应动处经切验有动与不动分别判顺、逆，未验不作逆。
LSA.2525.a S 5-6;5-7 少和出影响所问，血黑浊与不能射为答辞对应。
LSA.2526.a I 10,13 身有水而久肿与刺处肿的对象和时段分开。
LSA.2526.b S 17-19 底本另需血出多，采用支据第七问与异本只保留色不变而烦悗。
LSA.2533.a R 4-7 阴深留、阳浅疾各守原句次序。
LSA.2541.a I 10,14-15 甲配左手少阳限天地阴阳分配，不改甲乙木的五行常例。
LSA.2546.a S 42-44 肾起病夏时早晡与晏晡分读，不改冬时与历日。
LSA.2546.b I 53-54 依次相传另列，间一至四脏为许可的析取条件。
LSA.2552.a I 2-3 飞扬与金铁奇物同承厥气客肺。
LSA.2552.b R 20 胞植保留合项，未单拆两个所客对象。
LSA.2556.a I 1 题中居然按居处释，保留在病因列举内。
LSA.2556.b I 37-38 所胜时起为病势好转，所不胜仍甚。
LSA.2558.a C 1-2 五输问止于奈何，藏主冬归岐伯答。
LSA.2558.b I 13-15 原不另应一时，合于经以应六输数。
LSA.2558.c I 26-29 取合三项分别成立，不由经满而血推必在胃。取经为异读。
LSA.2569.a I 4,8 形质柔弱、心性刚强分属两轴。
LSA.2573.a I 4-6 时高则起取好转，因形而起另作发病。
LSA.2577.a R 57;17 二十五是原称，两处均不反推每组列举须重分。
LSA.2583.a S 6-7 心下坚与心坚只在此长者之候分读。
LSA.2588.a I 20-21 平属上句，反复言语另列。
LSA.2592.a I 3 肉䐃么取细薄义，本项所候为胃薄。
LSA.2600.a I 11 以邪血已尽限定无危殆，不能扩大到一切失血。
LSA.2603.a I 10 乍问读乍间，保留人迎代条件。
LSA.2605.a I 11-12 以承接前后两种脉性，读大而弱。
LSA.2609.a R 29-30;11-12 黄赤在两处各提示热、风，不强排他。
LSA.2611.a S 2-3 色粗而明的缓候据异本补，沉夭为甚仍保留。
LSA.2614.a S 17-18 血痛连读时下一句甚未明主语。采用支以痛甚为挛。
LSA.2614.b S 30-31 不明不泽分支的沉夭例外取自注文。
LSA.2614.c S 63-64 不日改不月，并从女子条取主语。
LSA.2614.d I 49 有润如膏承女子面王，暴食不洁指所食之物。
LSA.2614.e I 23-25,46 搏按抟聚取义，与散相对，远近仍限所列色候。
LSC.2619.1 S 33 怯士目大不减与不缄分别比较大小和目神是否固。
LSC.2624.1 S 3-8 六处共用焦与椎的计数对象选择，间距不随之改动。
LSC.2629.1 I 16 手太阳之本的外踝据本经限手。
LSC.2629.2 I 17 命门在本段释目，标在目上一寸。
LSC.2629.3 I 27 重出的下字不增加距离，取腋下三寸。
LSC.2630.1 I 13-14 久按先于施刺，另需气应于手。
LSC.2641.1 I 4 三里隆起为本段面部条件，未移作足部。
LSC.2642.1 S 21 五十岁一处胆汁始灭与始减分读。
LSC.2662.1 S 9 久者离藏依集注试作部位，采用离岁释经年。
LSC.2674.1 S 23-24 两个益同案分辨。采用读法首作液，后作溢脑髓。
LSC.2675.1 R 2-5 四个已上各自给下界，不补互斥上界。
LSC.2675.2 I 11-12,17-19,25,32-34 肥与后文脂仅按本组体形对应，另保留膏人。
"""
_DECISIONS+="""
LSC.2681.1 S 30 一时的单位留变量，采用支取一日，不改前组十五日。
LSC.2694.1 I 8-10 上下往还在问语中，不以十、八增造两项行度。
LSC.2710.1 C 2-3 天地不离五、人应五的发言者依底本为伯高。
LSC.2714.1 R 21,24 右商比左手、左商比右手，保留相对方向。
LSC.2716.1 R 7-13 仅七个所列年龄，不向上或下外推。
LSC.2719.1 I 4 面多少理作多细纹，限血多气少时。
LSC.2728.1 R 7 保留所调右手太阳下，与上篇所比经脉分开。
LSC.2732.1 R 6-7 浮外支循腹右再上会咽喉，右不改左。
LSC.2733.1 R 12;9-10 厥阴在五音五味与九针论取不同配比，读法各有篇别。
LSC.2739.1 I 3,8 手经所属孙络与积移行肠胃之间是不同关系。
LSC.2755.1 I 4 晬时作一周时，限下膈一支。
LSC.2755.2 S 17-18 即改沉，内痈痛深和外痈痛浮分别判别。
LSC.2760.1 S 2 题问的出行改不行，问句不转入断言。
LSC.2769.1 I 1,27 题问目不瞑不卧，出字不另作出行病候。
LSC.2769.2 S 25,27;5 本段阳跷陷与满同时切换后句条件，大惑论盛不随改。
LSC.2769.3 I 46-49,52-57 秫米一升和半夏五合为药量，一升半为徐炊后所得。
LSC.2770.1 R 16 三百六十节对应三百六十五日，不要求数值相等。
LSC.2773.1 I 21 果依裹释，保留持针时的否定范围。
LSC.2780.1 R 22 太阳人易狂仍以阳重脱为条件，不换阴。
LSC.2780.2 S 28-31 强属上或属下影响身强是否独断，气脱后续条件须联动。
LSC.2781.1 I 9 膝腘有屈势而尚未偻，两个限定并存。
LSC.2785.1 I 26 害依审义解释，所察为本末寒热。
LSC.2786.1 I 30-31 不知所苦是总条件，男取阴跷、女取阳跷均为禁。
LSC.2787.1 R 29,37 本篇泻圆补方，不能据另一篇互改。
LSC.2792.1 I 5 眼窠微痈按轻微壅肿解，不推有脓。
LSC.2792.2 I 21 久大之按久持按察，先寒而后热。
LSC.2792.3 I 31 尺炬热和人迎大并见时推测将失血，非实际发生。
LSC.2795.1 I 4 耳间青脉起承前婴儿，掣痛不外推至成人。
LSC.2795.2 I 5-6 赤办按成瓣释，脉小为手足寒的条件，难已再承手足寒。
LSC.2801.1 I 16 一里作行一里所需时长，未折成固定现代单位。
LSC.2802.1 I 9-10 取听宫，目只记其相应处。
LSC.2807.1 I 1 陇作壅盛，保留勿迎的禁令。
LSC.2807.2 I 3 脆道更行承不得脓，按柔脆溃坚释。
LSC.2816.1 I 10-11 昔瘤按宿瘤释，保留成因与按之坚两项。
LSC.2820.1 R 42-44 从足下行阴分后复合于目，以此计周。
LSC.2822.1 I 11-13 日夜十分之四包括夜行余二，不再相加。
LSC.2823.1 I 7-8,46 百刻为一昼夜，二十五刻在两处都取白昼之半。
LSC.2823.2 R 50 每舍三刻又七分之四，保留原分数。
LSC.2837.1 I 5;4-6;5-8 天宫在两图凭夏至、离宫对上天，只作本段对应。
LSC.2837.2 I 1-13 居日和日游分别计数，不补两循环的衔接规则。
LSC.2838.1 S 13-14 病风改读疾风，折树和扬沙同一选择。
LSC.2838.2 I 1-7 以换宫之日为先后基点，区分当日、先至和后至。
LSC.2838.3 I 13-15 五宫取四正及中宫，不任取五处。
LSC.2839.1 R 41 已病时用两实一虚，不倒作两虚一实。
LSC.2839.2 R 18-19 脉绝则溢，脉闭则结，两支分列。
LSC.2844.1 I 10-11 禁止深入，阳气出记作目的。
LSC.2844.2 I 16-17 伤肉分是气竭之前件，不能据形制断定损伤。
LSC.2844.3 S 27-28 四时八风客于经络时，瘤病与痼病分读。
LSC.2844.4 I 60-63 出针而养按养正气释，针出与所养对象分列。
LSC.2845.1 S 4-5 全长一寸六分保持不变，距末寸半校半寸。
LSC.2845.2 R 37,39 毫针长依本篇一寸六分。
"""
_DECISIONS+="""
LSC.2845.3 R 36;46 圆利针长短段所主为痈痹，取象段暴痹不改。
LSC.2846.1 R 2,7 左足立春与左手立夏分列。
LSC.2846.2 R 17-18 右手所值戊申、己未保持原组。
LSC.2846.3 I 30-31 六腑与膈下三脏均应中州，分两项并列。
LSC.2846.4 I 32-33 大禁重言不增条，太一所在日与诸戊己日分别保存。
LSC.2847.1 I 10-11 喝释喘声，病生于咽喝是下项所承条件。
LSC.2848.1 R 13-19 五味为题名，列入淡入胃后仍保留六项。
LSC.2848.2 S 20,22 肺并作忧或悲；肝并仍忧。
LSC.2848.3 R 43-44 只取九针论苦走血、咸走骨，不对调本篇去向。
LSC.2848.4 I 46-53 五个病位分别列禁，嗜欲再限多食及裁量。
LSC.2848.5 R 54-56 阴病发于肉照原字，不因另项发于骨而删除。
LSC.2848.6 R 59,61 入阳后转才记癫疾，不能只据入阳。
LSC.2848.7 I 64 阴出阳的喜怒取易怒义，不拆成喜与怒。
LSC.2849.1 R 7-8 太阴血多气少取本篇，血与气两项同查。
LSC.2853.1 S 18-20 至字属下读病势渐重，采用分支取病发日渐早。
LSC.2853.2 R 13-15 尾底和入脊各有一日序，不合并二十一、二十二日。
LSC.2854.1 I 8-13 深入须开，闭时仍可浅留；时令本身非唯一前提。
LSC.2854.2 I 26,28-29 月满时郄读闭，对照遇贼风入浅而不深。
LSC.2854.3 I 44,46-49;39-42 年衰、月空、失时三个要件，遇贼风另列。九宫八风的虚实计数只对读。
LSC.2855.1 R 31 平旦北风与十有三限正月朔日占候，未换算病死率。
LSC.2855.2 I 37-38 白骨是西风名，将字属国有殃。
LSC.2855.3 S 49 已与巳日分读，改变多瘅病的时间条件。
LSC.2855.4 I 51-55 本段五个特征限定占岁异常风候。
LSC.2859.1 S 9-10 独博读独转，眩另列。
LSC.2859.2 S 14 上读止只改题问的事件，不据此添病候事实。
LSC.2859.3 I 20-21 血精与络、气精与白眼各属于一组。
LSC.2859.4 I 31-34 邪中目精后失和、精散而视歧；后项不倒推出起因。
LSC.2859.5 I 63-64 间为程度轻，迷与惑分别计名。
LSC.2861.1 S 7-8 胃脘寒改塞，后文不嗜食的条件随同切换。
LSC.2864.1 S 2-4,6-7,13 同一多卧实例与迟行条件的湿、涩选择共用。
LSC.2864.2 I 24-25 食后或饮汤后并列，不要求两者同有。
LSC.2865.1 I 3-9 察脏腑、去小过、调气有先后，最后取治另需形志苦乐已定。
LSC.2869.1 S 23 补法去虚前的从虚与从实分读。
LSC.2869.2 S 36 萓读蓂仅指本项地经失纪例，不据此认两物同种。
LSC.2869.3 I 55-61 不当骨空承痈肿，泄泻不得至脏伤死亡逐项追踪。
LSC.2870.1 R 8-10 猛疽化脓已排脓后合豕膏冷食，异本毋字不混用。
LSC.2870.2 I 31 逞训速，发后四五日保留两个候选日。
LSC.2870.3 I 36-38 米疽先疏砭再涂豕膏，已读以。
LSC.2870.4 S 51-54 十年死与去寒热的接续或未急治条件分读。
LSC.2870.5 I 61-66 两味草根分别一升并锉，部位不省。
LSC.2870.6 S 75-76 变字归上或归下决定外形变化的限定。
LSC.2870.7 I 85-86 两股俱病的一支另取十日，不同于一般赤施六十日。
LSC.2870.8 I 92-95 坚时勿石，待柔方石与其结果各有条件。
LSC.2870.9 R 96-98 发于节且相应在阴取三十日，阳支另记。
LSC.2870.10 R 100 兔啮赤至骨依本文。
LSC.2870.11 S 111-112 急治后或未限条件均为原句候选，校读才明限未急治。
LSC.2870.12 S 115 如作大小之比，从读仅指厉痈起处。
LSC.2870.13 I 121-125 赤黑与否先辨，不赤黑后另核不衰和未斩两条件。
LSC.2870.14 I 49 谷实栝蒌只说明甘疽形状，不是组成药味。
LSC.2871.1 I 7-10 本段痈候以不陷骨髓、不焦枯、五脏未伤分列。
LSC.2871.2 S 22-23 疽上皮大读夭，坚不随之改变。
LS.2733.shaoyin R 13-14 少阴保留多气少血，另一传本数值另作试验。
LS.2421.local I 12-14 前述头痛伤候共用，限就近与不得远取。
LS.2746.early I 9;1-2,7-8 本组神气相随之解只联通两问，仍区分原主语和例外。
NJ.17.1 S 5 脾受谷气改谷味，限呼吸之间。
NJ.27.1 R 5 举指来实取有力，不以疾释为速。
NJ.41.1 I 11 寸口外观似平与内绝并存，不扩成全身平安。
NJ.57.1 S 3-4 外绝框架下心肺气和心肺脉分读，医反补的对象不变。
NJ.63.1 I 8-11 若字另举一例，每项只用一种脉与所配色。
NJ.68.1 S 11 乎保留未定计数单位，采用呼以后才作四呼一至。
NJ.68.2 S 4,6,10,12;12-16 首问两处困改死，后问各五至不随之改。
NJ.70.1 I 1,4,7,11,13,15-16 至脉病势与五损方向相反，至于收病另存异读。
NJ.70.2 R 9-10 饮食不为肌肤是结果，未增不能的能力判断。
NJ.73.1 S 7-10;4 再呼再吸的至数分底本与校读，注文所述两息一至另存。
NJ.74.1 I 3-6 前后为同次脉来始末，两种次序分别取证。
NJ.96.1 I 9-10 雀啄与水下漏各为一种异常脉形，不要求同见。
NJ.102.1 R 8,11-13 闭癃按原词进入肝脉设例，淋只作异读。
NJ.126.1 S 7,9 本例伏结读浮结，末句不浮结不随改。
NJ.157.1 R 2-4 足少阴归肾脉，冬字为异读。
NJ.167.1 I 1-2,7 手少阴、心主各计一脉，心主与三焦另记表里。
NJ.193.1 R 17-19 气街为正文，气冲和校注层次各存候选。
NJ.205.1 R 1-2;5,10,15,20,25-27 题中液字与五脏答项分列，题异文不删答案。
NJ.206.1 S 23 肾味按碱与咸分支，其余所列不变。
NJ.223.1 R 1,4,13,15 七窍两处对应，异本九字亦共用。
NJ.224.1 S 7-12,14 阴阳盛的关格两字同步对换，俱盛时关格不动。
NJ.244.1 S 7;2-4 两叶按大分读，四十二难左右细分仍为七。
NJ.249.1 V 1,6 肝重有两种候选，四两余数共用。五脏合重是试算。
NJ.250.1 S 16-17 小肠后段水的基量为一合或三合，与前段同单位对照。
NJ.251.1 R 8,11 咽门十两依正文，十二两为另本。
NJ.291.1 R 3-10 肾主液，入五脏各有所配，湿字为异读。
NJ.309.1 S 1,4;1-2,5-10 经文心起设例止于返心，计七位需注家所补再传肺。
NJ.331.1 I 7-8,19 后重就近作大瘕泄别名，不作五泄总名。
NJ.336.1 R 3-5 湿温阳脉濡弱依正文。浮为另一读法，阴小急不动。
NJ.336.2 S 7-9,11-15 浮滑沉散涩改归热病，温病另承行在诸经。
NJ.392.1 I 2-10 春夏与秋冬的引推动作方向分列，另本对换两字。
NJ.410.1 R 1-7 肝病例给五种外现，色为替字，不限为色。
NJ.414.1 S 4,13-14,22-23 目的随不字存删而异，不由目的直接断实际平木。
NJ.426.1 I 12-13 初候不得气后分候，仍不得气才可用末句。
NJ.106.signs R 2-3,10,12-13 肾脉假例分善恐、善欠两证，异本合项另存。
"""

# 书证主表给出的 keys 以题引为主，以下另加同条问句、平行句及实际受约束的后项。
_RELATED = {
    "LSA.2504.a":["LS33.10@44"],
    "LSA.2526.b":["LS37.9@10"],
    "LSA.2479.a":["LS30.9@1","LS30.13@1"],
    "LSA.2611.a":["LS47.35@30","LS47.35@31"],
    "LSC.2848.3":["LS60.18@5","LS60.18@9"],
    "LS.2733.shaoyin":["LS78.8@11","LS78.8@12"],
    "NJ.70.1":["NJ14.3@14","NJ14.3@15"],
    "NJ.244.1":["NJ36.22@1"],
    "NJ.249.1":["NJ42.4@7","NJ42.4@12","NJ42.4@19","NJ42.4@25"],
    "NJ.250.1":["NJ42.3@20","NJ42.3@21","LS30.12@5"],
    "NJ.251.1":["LS30.6@10"],
    "NJ.336.1":["NJ57.6@4"],
    "NJ.336.2":["NJ57.6@5","NJ57.6@6"],
}
# 同一处可以作另一案上下文；只有本案控制的字段差异才写入 changes。
_CONTEXT_ONLY = {
    "LSA.2502.c":{"LS33.12@24","LS33.12@26","LS33.11@42"},
    "LSA.2504.a":{"LS33.10@44"},
    "LSA.2611.a":{"LS47.35@31"},
}


def _positions(spec):
    for part in spec.split(","):
        pair=part.split("-")
        lo,hi=int(pair[0]),int(pair[-1])
        require(0<lo<=hi and len(pair)<=2,spec)
        yield from range(lo,hi+1)


def _mapping(research):
    records={x["id"]:x for x in research["readings"] if x["id"].startswith(("NJ.","LS.","LSA.","LSC."))}
    seen=set()
    for line in _DECISIONS.splitlines():
        if not line:
            continue
        case,code,segments,basis=line.split(maxsplit=3)
        require(case not in seen and case in records,case)
        seen.add(case)
        rec=records[case]
        groups=segments.split(";")
        require(len(groups)==len(rec["keys"]) and rec["sources"] and rec["rationale"],case)
        ids=[f"{key}@{p}" for j,key in enumerate(rec["keys"]) for p in _positions(groups[j])]
        anchors={k for x in rec["anchor_hits"] for k in x["items"]}
        require(anchors.intersection(ids) and (rec["decision"]=="未决")== (code=="V"),case)
        ids.extend(_RELATED.get(case,[]))
        require(len(ids)==len(set(ids)),case)
        yield case,_MODELS[code],basis,ids
    require(seen==set(records) and len(seen)==244,"灵枢与难经校读数")


def _parameters(case,read):
    if case=="LSA.2145.a":
        return dict(orders=[dict(enter=a,exit=b,outcome=read("LS01.5@"+str(n))["object"][1])
                            for a,b,n in (("徐","疾",5),("疾","徐",6))])
    if case=="LSA.2455.a":
        return dict(method="补并留针",targets=[read(f"LS26.22@{n}")["object"][1] for n in range(6,9)])
    if case=="LSC.2848.3":
        return dict(chapter_78=[read(f"LS78.7@{n}")["object"][1] for n in (43,44)],
                    chapter_63=[read(f"LS60.18@{n}")["object"][1] for n in (9,5)],
                    tastes=["苦","咸"],compare_only=True)
    if case=="NJ.249.1":
        a=read("NJ42.4@1")["args"]
        return dict(variable=case,unit="铢",weights=[x["numerator"] for x in a["alternatives"]],
                    selected=a["selected"],sum_scope="五脏")
    if case=="LSA.2221.a":
        return dict(by_level=[dict(source=read(f"LS08.9@{n}")["subject"][1],
                    foot=read(f"LS08.9@{n}")["object"][1],hand=read(f"LS08.9@{n+1}")["object"][1],
                    requires="躁",exclude_foot="躁") for n in (1,3,5,9,11,13)])
    if case=="LSA.2416.e":
        return dict(forbidden_when=read("LS19.37@96")["when"])
    if case=="LSA.2546.b":
        return dict(skipped=read("LS42.3@54")["args"]["skipped"],successive=read("LS42.3@53")["mode"])
    if case=="LSC.2675.1":
        return dict(minimum_age={read(f"LS56.19@{n}")["object"][1]:
            read(f"LS56.19@{n}")["args"]["minimum_age"] for n in range(2,6)},exclusive=False)
    if case=="LSC.2769.3":
        return dict(grain=read("LS71.2@53")["args"]["quantity"],
                    pinellia=read("LS71.2@55")["args"]["quantity"],
                    yield_volume=read("LS71.2@57")["args"]["quantity"])
    if case=="LSC.2822.1":
        return dict(tenths=[4,2,2],equation="day + night = combined",joint_unit_required=True)
    if case=="LSC.2823.1":
        return dict(all_day_night=100,daylight=50,half_daylight=25,unit="刻")
    if case=="LSC.2837.2":
        return dict(periods=[read(f"LS77.9@{p}")["args"]["quantity"]["numerator"]
                              for p in range(1,9)],daily_cycle=9,phase_offset=None)
    if case=="LSC.2848.1":
        return dict(listed=[read(f"LS78.7@{n}")["subject"][1] for n in range(13,19)],named_number=5)
    if case=="LS.2733.shaoyin":
        return dict(preferred=read("LS64.23@13")["object"][1],
                    alternative=read("LS64.23@14")["object"][1],context="五音五味")
    if case=="NJ.309.1":
        return dict(label=7,explicit=read("NJ53.3@1")["args"]["example"],
                    continued=read("NJ53.3@2")["args"]["transitions"])
    if case=="NJ.426.1":
        return dict(first=read("NJ78.3@12")["when"],second=read("NJ78.3@13")["when"])
    return None


def _changes(ids,ignore,read,overrides):
    result={}
    for k in ids:
        if k in ignore or k not in overrides or "original" not in overrides[k]:
            continue
        old=overrides[k]["original"]
        new=overrides[k].get("selected",read(k))
        fields=sorted(f for f in old.keys()|new.keys() if old.get(f)!=new.get(f))
        require(fields,(k,"无实际读法差量"))
        result[k]=fields
    return result


def generate(research,read,overrides):
    result={}
    for case,mode,basis,ids in _mapping(research):
        row=dict(items=ids,mode=mode,basis=basis)
        if case in _RELATED:
            row["dependencies"]=list(_RELATED[case])
        if mode=="switch":
            row["changes"]=_changes(ids,_CONTEXT_ONLY.get(case,set()),read,overrides)
            require(row["changes"],case)
        param=_parameters(case,read)
        if param:
            row["parameter"]=param
        result[case]=row
    return result


def verify(research,read,overrides,data):
    # 从版本三分项、现行分书编译与公共切换独立核实字段，不能只比较一份案号清单。
    from global_choices import variants
    from global_math import BOOKS, contextualize, original, proposition

    lines={x["key"]:x for x in research["locations"] if x["batch"][:2] in ("LS","NJ")}
    all_changes={k for k,v in overrides.items() if k.startswith(("LS","NJ")) and "original" in v}
    seen=set()
    expected=set()
    for case,mode,basis,ids in _mapping(research):
        expected.add(case)
        require(case in data,("缺校读映射",case))
        entry=data[case]
        require((entry["mode"],entry["basis"],entry["items"])==(mode,basis,ids),case)
        require(entry.get("dependencies",[])==_RELATED.get(case,[]) and
                entry.get("parameter")==_parameters(case,read),case)
        changed={}
        for k in ids:
            key,pos=k.split("@")
            loc=lines[key]
            it=loc["items"][int(pos)-1]
            require(k==it["id"] and loc["text"][it["start"]:it["end"]]==it["quote"],(case,k))
            meta=BOOKS[k[:2]].classify(loc,it)
            bindings=contextualize(loc,it,{})
            main=proposition(loc,it,meta,bindings)
            require(read(k)==main,(case,k,"分项参数"))
            alt=original(loc,it,meta,bindings)
            before=alt["form"] if alt else variants(k,it,main,read).get("original")
            require(before==overrides.get(k,{}).get("original"),(case,k,"原读参数"))
            if before and mode=="switch" and k not in _CONTEXT_ONLY.get(case,set()):
                changed[k]=sorted(f for f in main.keys()|before.keys() if main.get(f)!=before.get(f))
                require(changed[k],(case,k))
        require(entry.get("changes",{})==changed and bool(changed)==(mode=="switch"),case)
        seen.update(changed)
    # 《贼风》是原语义表的分句选择，不以新增异文字案充数。
    from .ls_binding import WIND,evidence
    v=lines["LS56.14"]
    first=v["items"][6]
    require(first["id"]==WIND and WIND not in seen and
            "卒然喜怒不節，飲食不適，寒溫不時，腠理閉而不通" in first["quote"] and
            first["subject"]=="喜怒不节或饮食不适或寒温失时" and
            read(WIND)["when"]==["and","寒温失时"] and
            overrides[WIND]["original"]["when"]==["or","卒然喜怒不节","饮食不适","寒温失时"] and
            len(evidence()[WIND])>=3,"《贼风》额外的解释分支或引证丢失")
    seen.add(WIND)
    require(set(data)==expected and seen==all_changes,("校读分支未回指",sorted(all_changes-seen)))
    require(data["LSC.2848.3"]["parameter"]==dict(chapter_78=["血","骨"],
            chapter_63=["骨","血"],tastes=["苦","咸"],compare_only=True),"苦咸所走")
    require([read(k)["subject"][1] for k in ("LS78.7@43","LS78.7@44","LS60.18@9","LS60.18@5")]
            ==["苦","咸","苦","咸"],"所走之味")
    for ident,relation in (("LS56.10@9","离于"),("LS56.18@24","益"),
                           ("LS78.10@19","变化"),("LS81.3@115","大小比喻")):
        require(overrides[ident]["original"]["relation"]==relation,ident)
    require(data["NJ.249.1"]["parameter"]["weights"]==[1632,864] and
            data["NJ.249.1"]["parameter"]["selected"]=="unresolved","肝重")
    require(data["LSC.2675.1"]["parameter"]["minimum_age"]=={"老":50,"壮":20,"少":18,"小":6},
            "年龄下限")
    require(sum(data["LSC.2837.2"]["parameter"]["periods"])==366,"居日合计")
    for j in (8,9):
        key=f"NJ57.7@{j}"
        require(read(key)["subject"][1]=="热病" and
                overrides[key]["original"]["subject"][1]=="温病",key)
    require(read("LS78.16@8")["when"]==["and","胃脘塞"] and
            overrides["LS78.16@8"]["original"]["when"]==["and","胃脘寒"],"同案胃脘读法")
