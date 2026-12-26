# WB03D　《温病条辨》第 27–35 条

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB03D.lean) · [统一数据](../../data/medical-harness.json)

本批 6 个研究问题，已证明 5 项，前提不足 1 项。

[底本第 1081–1123 行](../../corpus/温病条辨.txt#L1081-L1123)共 43 个非标题行，本批直接引用其中 42 行。引用行数只供查漏。

本批有分项的正文行 43/43。共 347 个分项，其中 341 项在条件齐备时保留原语气，6 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [WBB.chamber](../校读/温病条辨.md#case-wbb-chamber) | 《金匱》有五法 | 前四按金匮四条对照，化痰后清热先按邵氏申说 |
| [WBB.rest](../校读/温病条辨.md#case-wbb-rest) | 胃不和則臥不安 | 胃不和句据素问，半夏汤与覆杯句按灵枢对读 |
| [WBB.sleep](../校读/温病条辨.md#case-wbb-sleep) | 致命陽氣 | 致令阳气难以下交 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb03d-branches"></a>

## 热入血室邪去其半与去八九是否同一阶段？愈后条文可以提前到初病吗？

**已证明**　两阶段最低证据与方剂均不同。五个恢复期分支只将恢复条件换成初病就都失据。第三十三条桂枝量与芍药等，不沿用上焦方量。

**读法和前提**

- 邪去其半、去八九作为原文阶段词，不转成测量百分比。第二十八条保留已两清的历史。
- 只对直接写出愈后、解后或病后的五支撤去时间条件，第三十二条另依饮退则寐。

**原文依据**

- [《温病条辨》卷三·下焦篇 第 27 条 · 第 1081 行](../../corpus/温病条辨.txt#L1081)　二十七、婦女溫病，經水適來，脈數耳聾，乾嘔煩渴，辛涼退熱，兼清血分，甚至十數日不解，邪陷發痙者，竹葉玉女煎主之。
- [《温病条辨》卷三·下焦篇 第 28 条 · 第 1086 行](../../corpus/温病条辨.txt#L1086)　二十八、熱入血室，醫與兩清氣血，邪去其半，脈數，餘邪不解者，護陽和陰湯主之。
- [《温病条辨》卷三·下焦篇 第 28 条 · 第 1087 行](../../corpus/温病条辨.txt#L1087)　此係承上條而言之也。大凡體質素虛之人，驅邪及半，必兼護養元氣，仍佐清邪，故以參、甘護元陽，而以白芍、麥冬、生地，…

其余引文　[《温病条辨》1091 行](../../corpus/温病条辨.txt#L1091)、[《温病条辨》1094–1095 行](../../corpus/温病条辨.txt#L1094-L1095)、[《温病条辨》1100–1101 行](../../corpus/温病条辨.txt#L1100-L1101)、[《温病条辨》1106 行](../../corpus/温病条辨.txt#L1106)、[《温病条辨》1111 行](../../corpus/温病条辨.txt#L1111)、[《温病条辨》1113–1114 行](../../corpus/温病条辨.txt#L1113-L1114)、[《温病条辨》1119 行](../../corpus/温病条辨.txt#L1119)、[《温病条辨》1121 行](../../corpus/温病条辨.txt#L1121)、[《温病条辨》1123 行](../../corpus/温病条辨.txt#L1123)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB03D.lean#L22)、[`trials`](../../formal/MedicalHarness/Studies/WB03D.lean#L24)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`not_initial`](../../formal/MedicalHarness/Studies/WB03D.lean#L30)、[`progression`](../../formal/MedicalHarness/Studies/WB03D.lean#L34)

完整引文、假设和计算结果可按 `WB03D.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb03d-recipes"></a>

## 本批逐味列出的方剂有几项药材或复方原料，哪些分量有明文？

**已证明**　核录 6 方、32 项主列原料。明确分量 32 项，其余 0 项无确定数值。按方逐项核验药名不重、量值有无及分量分子分母为正。方后有另加、移除或复引时以原句为限，未证明临床效果。

**读法和前提**

- 按方题与药行逐味登记。括注内炮制、代用、按语与另加的辅料不重复计为主列。按各味所注古单位分项，不折算今量。
- 竹叶玉女煎实列牛膝，保留方后与上焦的比较。桂枝汤回指未复制上焦剂量。

**原文依据**

- [《温病条辨》卷三·下焦篇 第 27 条 · 第 1083 行](../../corpus/温病条辨.txt#L1083)　竹葉玉女煎方（辛涼合甘寒微苦法）
- [《温病条辨》卷三·下焦篇 第 27 条 · 第 1084 行](../../corpus/温病条辨.txt#L1084)　生石膏（六錢）　乾地黃（四錢）　麥冬（四錢）　知母（二錢）　牛膝（二錢）　竹葉（三錢）
- [《温病条辨》卷三·下焦篇 第 27 条 · 第 1085 行](../../corpus/温病条辨.txt#L1085)　水八杯，先煮石膏、地黃得五杯，再入餘四味，煮成二杯，先服一杯，候六時復之，病解停後服，不解再服（上焦用玉女煎去牛…

其余引文　[《温病条辨》1088–1090 行](../../corpus/温病条辨.txt#L1088-L1090)、[《温病条辨》1097–1099 行](../../corpus/温病条辨.txt#L1097-L1099)、[《温病条辨》1103–1105 行](../../corpus/温病条辨.txt#L1103-L1105)、[《温病条辨》1108–1110 行](../../corpus/温病条辨.txt#L1108-L1110)、[《温病条辨》1116–1118 行](../../corpus/温病条辨.txt#L1116-L1118)

**Lean 证据**　[`check03D`](../../formal/MedicalHarness/Studies/WBMoreRecipes3.lean#L170)、[`each_recipe`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L45)、[`no_invented_amount`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L51)、[`kept_iff`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L59)、[`missing_one`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L64)

完整引文、假设和计算结果可按 `WB03D.recipes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb03d-changes"></a>

## 本批方后增删逐项对照所指底方，能否按原名直接处理？

**已证明**　仍用参暂回指加减复脉汤。不自动加入其余加味。

**读法和前提**

- 只比对主列原词。去药只移走同名项，新增同名项不重复计数。计算结果是文字差异，不能据此拼制完整处方。

**原文依据**

- [《温病条辨》卷三·下焦篇 第 8 条 · 第 989 行](../../corpus/温病条辨.txt#L989)　加減復脈湯方（甘潤存津法）
- [《温病条辨》卷三·下焦篇 第 8 条 · 第 990 行](../../corpus/温病条辨.txt#L990)　炙甘草（六錢）　乾地黃（六錢）
- [《温病条辨》卷三·下焦篇 第 8 条 · 第 992 行](../../corpus/温病条辨.txt#L992)　生白芍（六錢）　麥冬（不去心，五錢）　阿膠（三錢）　麻仁（三錢，按柯韻伯謂：舊傳麻仁者誤，當系棗仁。彼從心悸動三…
- [《温病条辨》卷三·下焦篇 第 29 条 · 第 1093 行](../../corpus/温病条辨.txt#L1093)　加減復脈湯仍用參方
- [《温病条辨》卷三·下焦篇 第 29 条 · 第 1094 行](../../corpus/温病条辨.txt#L1094)　即於前復脈湯內，加人參三錢。

**Lean 证据**　[`compare03D`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L105)、[`membership`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L22)、[`absent_iff`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L26)、[`duplicate_iff`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L29)

完整引文、假设和计算结果可按 `WB03D.changes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb03d-commentary"></a>

## 就经水适来、血室与病后调养，撤去“外热未除里热又急”后还能单凭所选解释推出“竹叶玉女煎两清表里热”吗？

**前提不足**　本组 13 项分别有相容模型。指定分支撤去该前件后，同一组剩余证据允许判断成立或不成立。未核实所述病机、疗效或其余未拆分的说明。

**读法和前提**

- 按每一段的说话人与局部语境列单向解释。表内前件齐备时接受本行判断，未明项不按否定处理，其他条文不补入。
- 仅在第 1082 行所选读法中撤去“外热未除里热又急”，保留同支其他证据。

**原文依据**

- [《温病条辨》卷三·下焦篇 第 27 条 · 第 1082 行](../../corpus/温病条辨.txt#L1082)　此與兩感證同法。辛涼解肌，兼清血分者，所以補上中焦之未備；甚至十數日不解，邪陷發痙，外熱未除，裡熱又急，故以玉女…
- [《温病条辨》卷三·下焦篇 第 27 条 · 第 1085 行](../../corpus/温病条辨.txt#L1085)　水八杯，先煮石膏、地黃得五杯，再入餘四味，煮成二杯，先服一杯，候六時復之，病解停後服，不解再服（上焦用玉女煎去牛…
- [《温病条辨》卷三·下焦篇 第 29 条 · 第 1092 行](../../corpus/温病条辨.txt#L1092)　此熱入血室之邪少虛多。亦以復脈為主法。脈右虛數，是邪不獨在血分，故仍用參以補氣。暮微寒熱，不可認作邪實，乃氣血俱…

其余引文　[《温病条辨》1096 行](../../corpus/温病条辨.txt#L1096)、[《温病条辨》1099 行](../../corpus/温病条辨.txt#L1099)、[《温病条辨》1102 行](../../corpus/温病条辨.txt#L1102)、[《温病条辨》1107 行](../../corpus/温病条辨.txt#L1107)、[《温病条辨》1112 行](../../corpus/温病条辨.txt#L1112)、[《温病条辨》1115 行](../../corpus/温病条辨.txt#L1115)、[《温病条辨》1120 行](../../corpus/温病条辨.txt#L1120)

**Lean 证据**　[`ok03D`](../../formal/MedicalHarness/Studies/WBMoreNotes3.lean#L114)、[`applies03D`](../../formal/MedicalHarness/Studies/WBMoreNotes3.lean#L116)、[`border03D`](../../formal/MedicalHarness/Studies/WBMoreNotes3.lean#L121)、[`aligned`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L11)、[`outcomes`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L24)、[`checked_row`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L36)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)

完整引文、假设和计算结果可按 `WB03D.commentary` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb03d-fivemethods"></a>

## 邵新甫所述血室五法是否都在用小柴胡汤？

**已证明**　五法各自给齐最小证据时分别引出不同文句，只有第一法明言小柴胡。第五法有先后次序。仅凭热入血室不自动援引第一法。

**读法和前提**

- 五法限本段所引邵氏之分法，不作为校定《金匮》条次的依据。经水适断与适来分开，第三与第四虽同指期门，取证不同。
- 另举热甚血瘀、血舍空而热与叶案，不加入前五法的数目。引用结束处无清楚引号，后段只按本段所述。

**原文依据**

- [《温病条辨》卷三·下焦篇 第 28 条 · 第 1086 行](../../corpus/温病条辨.txt#L1086)　二十八、熱入血室，醫與兩清氣血，邪去其半，脈數，餘邪不解者，護陽和陰湯主之。
- [《温病条辨》卷三·下焦篇 第 29 条 · 第 1091 行](../../corpus/温病条辨.txt#L1091)　二十九、熱入血室，邪去八、九，右脈虛數，暮微寒熱者，加減復脈湯，仍用參主之。
- [《温病条辨》卷三·下焦篇 第 30 条 · 第 1095 行](../../corpus/温病条辨.txt#L1095)　三十、熱病經水適至，十餘日不解，舌萎飲冷，心煩熱，神氣忽清忽亂，脈右長左沉，瘀熱在裡也，加減桃仁承氣湯主之。
- [《温病条辨》卷三·下焦篇 第 30 条 · 第 1100 行](../../corpus/温病条辨.txt#L1100)　按邵新甫云：考熱入血室，《金匱》有五法：第一條主小柴胡，因寒熱而用，雖經水適斷，急提少陽之邪，勿令下陷為最。第二…

**Lean 证据**　[`fiveMethodsChecked`](../../formal/MedicalHarness/Studies/WBPassagesLower.lean#L102)、[`fiveMethodsModels`](../../formal/MedicalHarness/Studies/WBPassagesLower.lean#L104)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)、[`separate_methods`](../../formal/MedicalHarness/Studies/WBPassagesLower.lean#L111)、[`phlegm_first`](../../formal/MedicalHarness/Studies/WBPassagesLower.lean#L116)、[`progression`](../../formal/MedicalHarness/Studies/WB03D.lean#L34)

完整引文、假设和计算结果可按 `WB03D.fiveMethods` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb03d-convalescence"></a>

## 吴又可静以待动与吴瑭食养足矣，是否都允许一概不调理？

**已证明**　无余邪本身不足以进入食养足矣一支。即使不再用药，仍可有饮食调理。阳素虚有反例，不能把常以养阴读成无例外。

**读法和前提**

- 吴又可的话是有调理不善这一比较对象的引述。可不必以药与完全不调理分开。初治得法、无余邪、未受大伤均保留。
- 轻三五日重七八日仅随原叙述，不设无条件期限。下焦恢复期原有各方另核其适用条件。

**原文依据**

- [《温病条辨》卷三·下焦篇 第 31 条 · 第 1101 行](../../corpus/温病条辨.txt#L1101)　三十一、溫病愈後，嗽稀痰而不咳，徹夜不寐者，半夏湯主之。
- [《温病条辨》卷三·下焦篇 第 33 条 · 第 1111 行](../../corpus/温病条辨.txt#L1111)　三十三、溫病解後，脈遲，身涼如水，冷汗自出者，桂枝湯主之。
- [《温病条辨》卷三·下焦篇 第 34 条 · 第 1114 行](../../corpus/温病条辨.txt#L1114)　三十四、溫病愈後，面色萎黃，舌淡，不欲飲水，脈遲而弦，不食者，小建中湯主之。
- [《温病条辨》卷三·下焦篇 第 35 条 · 第 1119 行](../../corpus/温病条辨.txt#L1119)　三十五、溫病愈後，或一月，至一年，面微赤，脈數，暮熱，常思飲不欲食者，五汁飲主之，牛乳飲亦主之。病後肌膚枯燥，小…
- [《温病条辨》卷三·下焦篇 第 35 条 · 第 1123 行](../../corpus/温病条辨.txt#L1123)　按吳又可云：病後與其調理不善，莫若靜以待動。是不知要領之言也。夫病後調理，較易於治病，豈有能治病，反不能調理之理…

**Lean 证据**　[`convalescenceChecked`](../../formal/MedicalHarness/Studies/WBPassagesLower.lean#L129)、[`convalescenceModels`](../../formal/MedicalHarness/Studies/WBPassagesLower.lean#L131)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)、[`food_after`](../../formal/MedicalHarness/Studies/WBPassagesLower.lean#L136)、[`diet_not_none`](../../formal/MedicalHarness/Studies/WBPassagesLower.lean#L141)、[`not_initial`](../../formal/MedicalHarness/Studies/WB03D.lean#L30)

完整引文、假设和计算结果可按 `WB03D.convalescence` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 29 个不同的定理，其中 10 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 45 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB03E　《温病条辨》暑温、伏暑第 36–41 条](WB03E.md)。
