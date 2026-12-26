# WB03B　《温病条辨》第 11–18 条

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB03B.lean) · [统一数据](../../data/medical-harness.json)

本批 5 个研究问题，已证明 3 项，已反驳 1 项，前提不足 1 项。

[底本第 1005–1036 行](../../corpus/温病条辨.txt#L1005-L1036)共 32 个非标题行，本批直接引用其中 32 行。引用行数只供查漏。

本批有分项的正文行 32/32。共 322 个分项，其中 317 项在条件齐备时保留原语气，5 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [WBB.heart](../校读/温病条辨.md#case-wbb-heart) | 陰邪挾心陽 | 阳邪挟心阳 |
| [WBBEnd.shell](../校读/温病条辨.md#case-wbbend-shell) | 淡菜生一鹹水 | 生于咸水，形翕阖 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb03b-branches"></a>

## 第十七条三禁是否要同时具备？第十八条开窍与存阴次序能否倒转？

**已证明**　三项各能独立触发对应禁令。先开窍后存阴有相容时间实例，倒置不能同时满足该读法。方名定风珠所指范围仍保留原称。

**读法和前提**

- 三禁分别指向对应方法。欲痉、防痉和已发痉厥分开。误表或妄攻作为可能病史。
- 先与、再与按严格时间先后，不补间隔，也不要求牛黄紫雪同用。

**原文依据**

- [《温病条辨》卷三·下焦篇 第 11 条 · 第 1005 行](../../corpus/温病条辨.txt#L1005)　十一、少陰溫病，真陰欲竭，壯火復熾，心中煩，不得臥者，黃連阿膠湯主之。
- [《温病条辨》卷三·下焦篇 第 12 条 · 第 1010 行](../../corpus/温病条辨.txt#L1010)　十二、夜熱早涼，熱退無汗，熱自陰來者，青蒿鱉甲湯主之。
- [《温病条辨》卷三·下焦篇 第 13 条 · 第 1015 行](../../corpus/温病条辨.txt#L1015)　十三、熱邪深入下焦，脈沉數，舌乾齒黑，手指但覺蠕動，急防痙厥，二甲復脈湯主之。

其余引文　[《温病条辨》1018–1019 行](../../corpus/温病条辨.txt#L1018-L1019)、[《温病条辨》1022–1023 行](../../corpus/温病条辨.txt#L1022-L1023)、[《温病条辨》1028 行](../../corpus/温病条辨.txt#L1028)、[《温病条辨》1033–1036 行](../../corpus/温病条辨.txt#L1033-L1036)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB03B.lean#L21)、[`trials`](../../formal/MedicalHarness/Studies/WB03B.lean#L23)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`independent`](../../formal/MedicalHarness/Studies/WB03B.lean#L29)、[`stages`](../../formal/MedicalHarness/Studies/WB03B.lean#L35)

完整引文、假设和计算结果可按 `WB03B.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb03b-recipes"></a>

## 本批逐味列出的方剂有几项药材或复方原料，哪些分量有明文？

**已证明**　核录 4 方、26 项主列原料。明确分量 26 项，其余 0 项无确定数值。按方逐项核验药名不重、量值有无及分量分子分母为正。方后有另加、移除或复引时以原句为限，未证明临床效果。

**读法和前提**

- 按方题与药行逐味登记。括注内炮制、代用、按语与另加的辅料不重复计为主列。按各味所注古单位分项，不折算今量。
- 二甲、三甲复脉汤只给出加法，另立改动，黄连阿胶汤与定风珠各自计列。

**原文依据**

- [《温病条辨》卷三·下焦篇 第 11 条 · 第 1007 行](../../corpus/温病条辨.txt#L1007)　黃連阿膠湯方（苦甘鹹寒法）
- [《温病条辨》卷三·下焦篇 第 11 条 · 第 1008 行](../../corpus/温病条辨.txt#L1008)　黃連（四錢）　黃芩（一錢）　阿膠（三錢）　白芍（一錢）　雞子黃（二枚）
- [《温病条辨》卷三·下焦篇 第 11 条 · 第 1009 行](../../corpus/温病条辨.txt#L1009)　水八杯，先煮三物，取三杯，去滓，納膠烊盡，再納雞子黃，攪令相得，日三服。

其余引文　[《温病条辨》1012–1014 行](../../corpus/温病条辨.txt#L1012-L1014)、[《温病条辨》1025–1027 行](../../corpus/温病条辨.txt#L1025-L1027)、[《温病条辨》1030–1032 行](../../corpus/温病条辨.txt#L1030-L1032)

**Lean 证据**　[`check03B`](../../formal/MedicalHarness/Studies/WBMoreRecipes3.lean#L63)、[`each_recipe`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L45)、[`no_invented_amount`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L51)、[`kept_iff`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L59)、[`missing_one`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L64)

完整引文、假设和计算结果可按 `WB03B.recipes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb03b-changes"></a>

## 本批方后增删逐项对照所指底方，能否按原名直接处理？

**已证明**　二甲以加减复脉汤为底，三甲再从二甲加生龟板。

**读法和前提**

- 只比对主列原词。去药只移走同名项，新增同名项不重复计数。计算结果是文字差异，不能据此拼制完整处方。

**原文依据**

- [《温病条辨》卷三·下焦篇 第 8 条 · 第 989 行](../../corpus/温病条辨.txt#L989)　加減復脈湯方（甘潤存津法）
- [《温病条辨》卷三·下焦篇 第 8 条 · 第 990 行](../../corpus/温病条辨.txt#L990)　炙甘草（六錢）　乾地黃（六錢）
- [《温病条辨》卷三·下焦篇 第 8 条 · 第 992 行](../../corpus/温病条辨.txt#L992)　生白芍（六錢）　麥冬（不去心，五錢）　阿膠（三錢）　麻仁（三錢，按柯韻伯謂：舊傳麻仁者誤，當系棗仁。彼從心悸動三…

其余引文　[《温病条辨》1017–1018 行](../../corpus/温病条辨.txt#L1017-L1018)、[《温病条辨》1021–1022 行](../../corpus/温病条辨.txt#L1021-L1022)

**Lean 证据**　[`compare03B`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L101)、[`membership`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L22)、[`absent_iff`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L26)、[`duplicate_iff`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L29)

完整引文、假设和计算结果可按 `WB03B.changes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb03b-commentary"></a>

## 就痉厥初渐、已发与大定风珠加味，撤去“实邪正盛”后还能单凭所选解释推出“甘草不合”吗？

**前提不足**　本组 14 项分别有相容模型。指定分支撤去该前件后，同一组剩余证据允许判断成立或不成立。未核实所述病机、疗效或其余未拆分的说明。

**读法和前提**

- 按每一段的说话人与局部语境列单向解释。表内前件齐备时接受本行判断，未明项不按否定处理，其他条文不补入。
- 仅在第 1006 行所选读法中撤去“实邪正盛”，保留同支其他证据。

**原文依据**

- [《温病条辨》卷三·下焦篇 第 11 条 · 第 1006 行](../../corpus/温病条辨.txt#L1006)　按前復脈法為邪少虛多之治。其有陰既虧而實邪正盛，甘草即不合拍。心中煩，陰邪挾心陽獨亢於上，心體之陰，無容留之地，…
- [《温病条辨》卷三·下焦篇 第 11 条 · 第 1009 行](../../corpus/温病条辨.txt#L1009)　水八杯，先煮三物，取三杯，去滓，納膠烊盡，再納雞子黃，攪令相得，日三服。
- [《温病条辨》卷三·下焦篇 第 12 条 · 第 1011 行](../../corpus/温病条辨.txt#L1011)　夜行陰分而熱，日行陽分而涼，邪氣深伏陰分可知，熱退無汗，邪不出表而仍歸陰分，更可知矣，故曰熱自陰分而來，非上中焦…

其余引文　[《温病条辨》1016 行](../../corpus/温病条辨.txt#L1016)、[《温病条辨》1020 行](../../corpus/温病条辨.txt#L1020)、[《温病条辨》1024 行](../../corpus/温病条辨.txt#L1024)、[《温病条辨》1027 行](../../corpus/温病条辨.txt#L1027)、[《温病条辨》1029 行](../../corpus/温病条辨.txt#L1029)、[《温病条辨》1032 行](../../corpus/温病条辨.txt#L1032)

**Lean 证据**　[`ok03B`](../../formal/MedicalHarness/Studies/WBMoreNotes3.lean#L51)、[`applies03B`](../../formal/MedicalHarness/Studies/WBMoreNotes3.lean#L53)、[`border03B`](../../formal/MedicalHarness/Studies/WBMoreNotes3.lean#L58)、[`aligned`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L11)、[`outcomes`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L24)、[`checked_row`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L36)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)

完整引文、假设和计算结果可按 `WB03B.commentary` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb03b-priority"></a>

## 下焦以存阴为主是否意味着存阴永远排在搜邪之前？

**已反驳**　下焦存阴为主与先搜邪后存阴可以同真。若尚有余邪，把存阴提前反而违反本段先后约束。未见余邪不能据此单句另立反向次序。

**读法和前提**

- 为主记录治法重心。先、继记录顺序。邪尚有余是下焦先搜邪的独立条件。未给该条件时只表示此句不定先后。
- 如字之后只作例举，不设寸脉、口气、颧色、眼色等全部同时具备。

**原文依据**

- [《温病条辨》卷三·下焦篇 第 18 条 · 第 1035 行](../../corpus/温病条辨.txt#L1035)　十八、痙厥神昏，舌短，煩躁，手少陰證未罷者，先與牛黃紫雪輩，開竅搜邪；再與復脈湯存陰，三甲潛陽，臨證細參，勿致倒…
- [《温病条辨》卷三·下焦篇 第 18 条 · 第 1036 行](../../corpus/温病条辨.txt#L1036)　痙厥神昏，舌蹇煩躁，統而言之為厥陰證。然有手經足經之分，在上焦以清邪為主，清邪之後必繼以存陰；在下焦以存陰為主，…

**Lean 证据**　[`priorityChecked`](../../formal/MedicalHarness/Studies/WBPassagesLower.lean#L49)、[`priorityModels`](../../formal/MedicalHarness/Studies/WBPassagesLower.lean#L51)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)、[`priority`](../../formal/MedicalHarness/Studies/WBPassagesLower.lean#L58)、[`stages`](../../formal/MedicalHarness/Studies/WB03B.lean#L35)

完整引文、假设和计算结果可按 `WB03B.priority` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 24 个不同的定理，其中 6 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 35 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB03C　《温病条辨》第 19–26 条](WB03C.md)。
