# WB05C　《温病条辨》下死胎不可拘执论至保胎论二及附方

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB05C.lean) · [统一数据](../../data/medical-harness.json)

本批 3 个研究问题，已证明 2 项，已反驳 1 项。

[底本第 1466–1495 行](../../corpus/温病条辨.txt#L1466-L1495)共 13 个非标题行，本批直接引用其中 13 行。引用行数只供查漏。

本批有分项的正文行 13/13。共 311 个分项，其中 305 项在条件齐备时保留原语气，6 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [WBBEnd.pass](../校读/温病条辨.md#case-wbbend-pass) | 悉用通法 | 禁拘方一概疏通 |
| [WBBEnd.cup](../校读/温病条辨.md#case-wbbend-cup) | 亦未曾服第三杯 | 服两杯生，第三杯次日服 |
| [WBBEnd.mass](../校读/温病条辨.md#case-wbbend-mass) | 茲下其一 | 按本案底本二枚中下一枚 |
| [WBBEnd.nine](../校读/温病条辨.md#case-wbbend-nine) | 十有九虛 | 十有九虚，表示多见 |
| [WBB.six](../校读/温病条辨.md#case-wbb-six) | 此六方 | 三甲复脉合指三方，另加大小定风珠两方与专翕膏一方为六，再加增液汤为七 |
| [WBBEnd.months](../校读/温病条辨.md#case-wbbend-months) | 五、六月 | 五或六月 |
| [WBBEnd.antler](../校读/温病条辨.md#case-wbbend-antler) | 後加鹿茸 | 鹿茸 |
| [WBBEnd.berries](../校读/温病条辨.md#case-wbbend-berries) | 枸杞子四兩） | 枸杞子四两 |
| [WBBEnd.burr](../校读/温病条辨.md#case-wbbend-burr) | 沙苑蒺黎 | 读沙苑蒺藜 |
| [WBBEnd.leak](../校读/温病条辨.md#case-wbbend-leak) | 淋帶者 | 淋带 |
| [WBBEnd.taste](../校读/温病条辨.md#case-wbbend-taste) | 酸苦鹹微辛法 | 依底本记录酸苦咸微辛 |
| [WBBEnd.gou](../校读/温病条辨.md#case-wbbend-gou) | 拘杞子 | 本方校读枸杞子，主列原词仍存 |
| [WBBEnd.oyster](../校读/温病条辨.md#case-wbbend-oyster) | 牡蠣（二斤） | 依底本二斤 |
| [WBBEnd.powder](../校读/温病条辨.md#case-wbbend-powder) | 上三十二味 | 取方内八味另研 |
| [WBBEnd.onlyYin](../校读/温病条辨.md#case-wbbend-onlyyin) | 有單屬下焦陰虛者 | 单属下焦阴虚另宜专翕膏，不宜天根月窟膏 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb05c-branches"></a>

## 后文能否解释产后六方、七方的计数？保胎与产后原方有何区别？

**已证明**　两次计数同时成立恰要求第一组取三方，后文明确支持这一读法。三月殒胎与产后原设证据不通用。附方天根月窟膏三十二味，另研八味均在原列。个案未推成通则，未核疗效。

**读法和前提**

- 依本篇三甲复脉三方的明确说法，大小定风珠二方、专翕膏一方，另增增液汤一方，回看 WB05A。
- 保胎两论按所述月份区分，二十四味专翕膏与产后二十一味原设分开。天根月窟膏依原列药名计，拘杞子照录。

**原文依据**

- [《温病条辨》下死胎不可拘执论 · 第 1466 行](../../corpus/温病条辨.txt#L1466)　下死胎不可拘執論
- [《温病条辨》下死胎不可拘执论 · 第 1468 行](../../corpus/温病条辨.txt#L1468)　死胎不下，不可拘執成方而悉用通法，當求其不下之故，參之臨時所現之證若何，補偏救弊，而胎自下也。余治一婦，死胎不下…
- [《温病条辨》催生不可拘执论 · 第 1470 行](../../corpus/温病条辨.txt#L1470)　催生不可拘執論

其余引文　[《温病条辨》1472 行](../../corpus/温病条辨.txt#L1472)、[《温病条辨》1474–1476 行](../../corpus/温病条辨.txt#L1474-L1476)、[《温病条辨》1478–1480 行](../../corpus/温病条辨.txt#L1478-L1480)、[《温病条辨》1482–1484 行](../../corpus/温病条辨.txt#L1482-L1484)、[《温病条辨》1486–1495 行](../../corpus/温病条辨.txt#L1486-L1495)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB05C.lean#L32)、[`trials`](../../formal/MedicalHarness/Studies/WB05C.lean#L34)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`counts`](../../formal/MedicalHarness/Studies/WB05C.lean#L44)、[`seven`](../../formal/MedicalHarness/Studies/WB05C.lean#L41)、[`powder_subset`](../../formal/MedicalHarness/Studies/WB05C.lean#L53)

完整引文、假设和计算结果可按 `WB05C.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb05c-recipes"></a>

## 本批逐味列出的方剂有几项药材或复方原料，哪些分量有明文？

**已证明**　核录 2 方、44 项主列原料。明确分量 44 项，其余 0 项无确定数值。按方逐项核验药名不重、量值有无及分量分子分母为正。方后有另加、移除或复引时以原句为限，未证明临床效果。

**读法和前提**

- 按方题与药行逐味登记。括注内炮制、代用、按语与另加的辅料不重复计为主列。按各味所注古单位分项，不折算今量。
- 通补奇经丸枸杞子四两处左括号缺失，保留原句。人参与代用洋参分开，天根月窟膏方后另研八味不重计。

**原文依据**

- [《温病条辨》保胎论二 · 第 1489 行](../../corpus/温病条辨.txt#L1489)　通補奇經丸方（甘鹹微辛法）
- [《温病条辨》保胎论二 · 第 1490 行](../../corpus/温病条辨.txt#L1490)　鹿茸（八兩，力不能者以嫩毛角代之）　紫石英（生研極細，二兩）　龜板（炙，四兩）　枸杞子四兩）　當歸（炒黑，四兩）…
- [《温病条辨》保胎论二 · 第 1491 行](../../corpus/温病条辨.txt#L1491)　上為極細末，煉蜜為丸，小梧子大，每服二錢漸加至三錢。大便溏者加蓮子、芡實、牡蠣各四兩，以蒺藜、洋參熬膏法丸。淋帶…

其余引文　[《温病条辨》1492–1495 行](../../corpus/温病条辨.txt#L1492-L1495)

**Lean 证据**　[`check05C`](../../formal/MedicalHarness/Studies/WBMoreRecipes3.lean#L629)、[`each_recipe`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L45)、[`no_invented_amount`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L51)、[`kept_iff`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L59)、[`missing_one`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L64)

完整引文、假设和计算结果可按 `WB05C.recipes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb05c-thirdcup"></a>

## 两例皆有第三杯未服，是否都没有后续第三杯医嘱？

**已反驳**　催生例次日脉涩、腹痛拒按后又令服第三杯。死胎不下例没有这条医嘱记录。两段不能混接。

**读法和前提**

- 以胎下或生产为分界。次日令服为医嘱，未直接断言已经服下。

**原文依据**

- [《温病条辨》下死胎不可拘执论 · 第 1468 行](../../corpus/温病条辨.txt#L1468)　死胎不下，不可拘執成方而悉用通法，當求其不下之故，參之臨時所現之證若何，補偏救弊，而胎自下也。余治一婦，死胎不下…
- [《温病条辨》催生不可拘执论 · 第 1472 行](../../corpus/温病条辨.txt#L1472)　催生亦不可拘執一轍，陽虛者補陽，陰損者翕陰，血滯者通血。余治一婦素日脈遲，而有癥瘕寒積厥痛，余用通補八脈大劑丸料…

**Lean 证据**　[`no_exchange`](../../formal/MedicalHarness/Studies/WBMoreCases.lean#L73)、[`order`](../../formal/MedicalHarness/Studies/WBMoreCases.lean#L30)

完整引文、假设和计算结果可按 `WB05C.thirdCup` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 13 个不同的定理，其中 4 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 19 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB06A　《温病条辨》题词至痉有寒热虚实四大纲论](WB06A.md)。
