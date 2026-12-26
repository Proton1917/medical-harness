# WB02C　《温病条辨》第 18–28 条

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB02C.lean) · [统一数据](../../data/medical-harness.json)

本批 4 个研究问题，已证明 3 项，前提不足 1 项。

[底本第 534–573 行](../../corpus/温病条辨.txt#L534-L573)共 40 个非标题行，本批直接引用其中 35 行。引用行数只供查漏。

本批有分项的正文行 40/40。共 170 个分项，其中 163 项在条件齐备时保留原语气，7 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [WBC.wood](../校读/温病条辨.md#case-wbc-wood) | 木來乘之 | 依底本读木乘胃 |
| [WB.546.slip](../校读/温病条辨.md#case-wb-546-slip) | 若滑者，不可與也 | 吴氏自注列舌苔滑且不渴，从该分支读 |
| [WBC.thirst](../校读/温病条辨.md#case-wbc-thirst) | 口不甚渴 | 口渴不甚 |
| [WBC.gardenia](../校读/温病条辨.md#case-wbc-gardenia) | 生甘草（二錢） | 底本生甘草二钱 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb02c-branches"></a>

## 第二十八条只知头汗出够不够？第十九条只知舌滑能否判湿温？

**已证明**　头汗出仍要核实身无汗。两种汗况都可满足本项，身汗未知或同出均不满足。舌滑单独或与渴同见都不满足第十九条后句。

**读法和前提**

- 无汗按头身皆无，但头汗出按头有身无，未录与明无分开。第二十八条其余症候仍需齐备。
- 第十九条后句按不渴与舌滑同见读，不把不甚渴改为不渴。

**原文依据**

- [《温病条辨》卷二·中焦篇 第 18 条 · 第 534 行](../../corpus/温病条辨.txt#L534)　十八、下後虛煩不眠，心中懊憹，甚至反復顛倒，梔子豉湯主之；若少氣者，加甘草；若嘔者，加薑汁。
- [《温病条辨》卷二·中焦篇 第 19 条 · 第 541 行](../../corpus/温病条辨.txt#L541)　十九、陽明溫病，乾嘔口苦而渴，尚未可下者，黃連黃芩湯主之。不渴而舌滑者屬濕溫。
- [《温病条辨》卷二·中焦篇 第 20 条 · 第 546 行](../../corpus/温病条辨.txt#L546)　二十、陽明溫病，舌黃燥，肉色絳，不渴者，邪在血分，清營湯主之。若滑者，不可與也，當於濕溫中求之。

其余引文　[《温病条辨》549 行](../../corpus/温病条辨.txt#L549)、[《温病条辨》551 行](../../corpus/温病条辨.txt#L551)、[《温病条辨》553 行](../../corpus/温病条辨.txt#L553)、[《温病条辨》555 行](../../corpus/温病条辨.txt#L555)、[《温病条辨》558 行](../../corpus/温病条辨.txt#L558)、[《温病条辨》560 行](../../corpus/温病条辨.txt#L560)、[《温病条辨》562 行](../../corpus/温病条辨.txt#L562)、[《温病条辨》568–569 行](../../corpus/温病条辨.txt#L568-L569)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB02C.lean#L30)、[`trials`](../../formal/MedicalHarness/Studies/WB02C.lean#L32)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`locations`](../../formal/MedicalHarness/Studies/WB02C.lean#L39)、[`examples`](../../formal/MedicalHarness/Studies/WB02C.lean#L43)

完整引文、假设和计算结果可按 `WB02C.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02c-recipes"></a>

## 本批逐味列出的方剂有几项药材或复方原料，哪些分量有明文？

**已证明**　核录 3 方、10 项主列原料。明确分量 10 项，其余 0 项无确定数值。按方逐项核验药名不重、量值有无及分量分子分母为正。方后有另加、移除或复引时以原句为限，未证明临床效果。

**读法和前提**

- 按方题与药行逐味登记。括注内炮制、代用、按语与另加的辅料不重复计为主列。按各味所注古单位分项，不折算今量。
- 栀子柏皮汤以实列黄柏为准。两首栀子豉加味沿前方，只作改动另记。

**原文依据**

- [《温病条辨》卷二·中焦篇 第 19 条 · 第 543 行](../../corpus/温病条辨.txt#L543)　黃連黃芩湯方（苦寒微辛法）
- [《温病条辨》卷二·中焦篇 第 19 条 · 第 544 行](../../corpus/温病条辨.txt#L544)　黃連（二錢）　黃芩（二錢）　鬱金（一錢五分）　香豆豉（二錢）
- [《温病条辨》卷二·中焦篇 第 19 条 · 第 545 行](../../corpus/温病条辨.txt#L545)　水五杯，煮取二杯，分二次服。

其余引文　[《温病条辨》564–566 行](../../corpus/温病条辨.txt#L564-L566)、[《温病条辨》570–572 行](../../corpus/温病条辨.txt#L570-L572)

**Lean 证据**　[`check02C`](../../formal/MedicalHarness/Studies/WBMoreRecipes2.lean#L138)、[`each_recipe`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L45)、[`no_invented_amount`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L51)、[`kept_iff`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L59)、[`missing_one`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L64)

完整引文、假设和计算结果可按 `WB02C.recipes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02c-changes"></a>

## 本批方后增删逐项对照所指底方，能否按原名直接处理？

**已证明**　明列的新增名目与底方主列没有同名项，未把原方外的兼证加味一并加入。

**读法和前提**

- 只比对主列原词。去药只移走同名项，新增同名项不重复计数。计算结果是文字差异，不能据此拼制完整处方。

**原文依据**

- [《温病条辨》卷一·上焦篇 第 13 条 · 第 145 行](../../corpus/温病条辨.txt#L145)　梔子豉湯方（酸苦法）
- [《温病条辨》卷一·上焦篇 第 13 条 · 第 146 行](../../corpus/温病条辨.txt#L146)　梔子（搗碎，五枚）　香豆豉（六錢）
- [《温病条辨》卷二·中焦篇 第 18 条 · 第 537 行](../../corpus/温病条辨.txt#L537)　梔子豉加甘草湯

其余引文　[《温病条辨》538–540 行](../../corpus/温病条辨.txt#L538-L540)

**Lean 证据**　[`compare02C`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L80)、[`membership`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L22)、[`absent_iff`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L26)、[`duplicate_iff`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L29)

完整引文、假设和计算结果可按 `WB02C.changes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02c-commentary"></a>

## 就温毒、疹及发黄病机，撤去“已下”后还能单凭所选解释推出“可余膈间邪而懊憹虚烦”吗？

**前提不足**　本组 18 项分别有相容模型。指定分支撤去该前件后，同一组剩余证据允许判断成立或不成立。未核实所述病机、疗效或其余未拆分的说明。

**读法和前提**

- 按每一段的说话人与局部语境列单向解释。表内前件齐备时接受本行判断，未明项不按否定处理，其他条文不补入。
- 仅在第 535 行所选读法中撤去“已下”，保留同支其他证据。

**原文依据**

- [《温病条辨》卷二·中焦篇 第 18 条 · 第 535 行](../../corpus/温病条辨.txt#L535)　邪氣半至陽明，半猶在膈，下法能除陽明之邪，不能除膈間之邪，故證現懊憹虛煩，梔子豉湯，湧越其在上之邪也。少氣加甘草…
- [《温病条辨》卷二·中焦篇 第 19 条 · 第 542 行](../../corpus/温病条辨.txt#L542)　溫熱，燥病也，其嘔由於邪熱夾穢，擾亂中宮而然，故以黃連、黃芩徹其熱，以芳香蒸變化其濁也。
- [《温病条辨》卷二·中焦篇 第 20 条 · 第 547 行](../../corpus/温病条辨.txt#L547)　溫病傳裡，理當渴甚，今反不渴者，以邪氣深入血分，格陰於外，上潮於口，故反不渴也。曾過氣分，故苔黃而燥。邪居血分，…

其余引文　[《温病条辨》554 行](../../corpus/温病条辨.txt#L554)、[《温病条辨》556 行](../../corpus/温病条辨.txt#L556)、[《温病条辨》559 行](../../corpus/温病条辨.txt#L559)、[《温病条辨》561 行](../../corpus/温病条辨.txt#L561)、[《温病条辨》563 行](../../corpus/温病条辨.txt#L563)、[《温病条辨》567 行](../../corpus/温病条辨.txt#L567)、[《温病条辨》572–573 行](../../corpus/温病条辨.txt#L572-L573)

**Lean 证据**　[`ok02C`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L101)、[`applies02C`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L103)、[`border02C`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L108)、[`aligned`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L11)、[`outcomes`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L24)、[`checked_row`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L36)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)

完整引文、假设和计算结果可按 `WB02C.commentary` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 21 个不同的定理，其中 3 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 37 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB02D　《温病条辨》第 29–37 条](WB02D.md)。
