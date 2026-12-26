# WB02D　《温病条辨》第 29–37 条

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB02D.lean) · [统一数据](../../data/medical-harness.json)

本批 3 个研究问题，已证明 1 项，前提不足 2 项。

[底本第 574–595 行](../../corpus/温病条辨.txt#L574-L595)共 22 个非标题行，本批直接引用其中 20 行。引用行数只供查漏。

本批有分项的正文行 22/22。共 114 个分项，其中 112 项在条件齐备时保留原语气，2 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [WBC.double](../校读/温病条辨.md#case-wbc-double) | 倍用麥、地 | 依底本并举麦冬、生地，倍用不折算为两味等量 |
| [WBC.borrow](../校读/温病条辨.md#case-wbc-borrow) | 借乎其未通甘寒一法也 | 前读惜乎，后读借有形质 |
| [WBC.yellow](../校读/温病条辨.md#case-wbc-yellow) | 發黃、神昏譫語者 | 本段按底本标点将发黄、神昏谵语置于前列病类之后作为条件 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb02d-branches"></a>

## 第三十七条居多是否足以推出人人如此？

**前提不足**　居多的同一前提允许其余人数为零或为正。任一正数都能构造有例外而仍居多的模型。原文没有人数或样本，不能得到实测比例。

**读法和前提**

- 阳明病与其余暂按两组计数，居多暂取前组严格较多。人数均为形式变量。各半只列原说。
- 第三十六条按底本句读，发黄、神昏谵语同作所列病类的条件。

**原文依据**

- [《温病条辨》卷二·中焦篇 第 29 条 · 第 574 行](../../corpus/温病条辨.txt#L574)　二九、陽明溫病，無汗，實證未劇，不可下，小便不利者，甘苦合化，冬地三黃湯主之。
- [《温病条辨》卷二·中焦篇 第 29 条 · 第 578 行](../../corpus/温病条辨.txt#L578)　水八杯，煮取三杯，分三次服，以小便得利為度。
- [《温病条辨》卷二·中焦篇 第 30 条 · 第 579 行](../../corpus/温病条辨.txt#L579)　三十、溫病小便不利者，淡滲不可與也，忌五苓、八正輩。

其余引文　[《温病条辨》581 行](../../corpus/温病条辨.txt#L581)、[《温病条辨》583 行](../../corpus/温病条辨.txt#L583)、[《温病条辨》585 行](../../corpus/温病条辨.txt#L585)、[《温病条辨》587 行](../../corpus/温病条辨.txt#L587)、[《温病条辨》589 行](../../corpus/温病条辨.txt#L589)、[《温病条辨》591 行](../../corpus/温病条辨.txt#L591)、[《温病条辨》594–595 行](../../corpus/温病条辨.txt#L594-L595)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB02D.lean#L28)、[`trials`](../../formal/MedicalHarness/Studies/WB02D.lean#L30)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`models`](../../formal/MedicalHarness/Studies/WB02D.lean#L36)、[`family`](../../formal/MedicalHarness/Studies/WB02D.lean#L40)

完整引文、假设和计算结果可按 `WB02D.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02d-recipes"></a>

## 本批逐味列出的方剂有几项药材或复方原料，哪些分量有明文？

**已证明**　核录 1 方、9 项主列原料。明确分量 9 项，其余 0 项无确定数值。按方逐项核验药名不重、量值有无及分量分子分母为正。方后有另加、移除或复引时以原句为限，未证明临床效果。

**读法和前提**

- 按方题与药行逐味登记。括注内炮制、代用、按语与另加的辅料不重复计为主列。按各味所注古单位分项，不折算今量。
- 冬地三黄汤苇根汁、银花露各半酒杯，均保留原单位。

**原文依据**

- [《温病条辨》卷二·中焦篇 第 29 条 · 第 576 行](../../corpus/温病条辨.txt#L576)　冬地三黃湯方（甘苦合化陰氣法）
- [《温病条辨》卷二·中焦篇 第 29 条 · 第 577 行](../../corpus/温病条辨.txt#L577)　麥冬（八錢）　黃連（一錢）　葦根汁（半酒杯，沖）　元參（四錢）　黃柏（一錢）　銀花露（半酒杯，沖）　細生地（四錢…
- [《温病条辨》卷二·中焦篇 第 29 条 · 第 578 行](../../corpus/温病条辨.txt#L578)　水八杯，煮取三杯，分三次服，以小便得利為度。

**Lean 证据**　[`check02D`](../../formal/MedicalHarness/Studies/WBMoreRecipes2.lean#L158)、[`each_recipe`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L45)、[`no_invented_amount`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L51)、[`kept_iff`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L59)、[`missing_one`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L64)

完整引文、假设和计算结果可按 `WB02D.recipes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02d-commentary"></a>

## 就禁淡渗与下后食禁，撤去“小便不通”后还能单凭所选解释推出“归于上游热结与肺气不化”吗？

**前提不足**　本组 7 项分别有相容模型。指定分支撤去该前件后，同一组剩余证据允许判断成立或不成立。未核实所述病机、疗效或其余未拆分的说明。

**读法和前提**

- 按每一段的说话人与局部语境列单向解释。表内前件齐备时接受本行判断，未明项不按否定处理，其他条文不补入。
- 仅在第 575 行所选读法中撤去“小便不通”，保留同支其他证据。

**原文依据**

- [《温病条辨》卷二·中焦篇 第 29 条 · 第 575 行](../../corpus/温病条辨.txt#L575)　大凡小便不通，有責之膀胱不開者，有責之上游結熱者，有責之肺氣不化者。溫熱之小便不通，無膀胱不開證，皆上游（指小腸…
- [《温病条辨》卷二·中焦篇 第 30 条 · 第 580 行](../../corpus/温病条辨.txt#L580)　此用淡滲之禁也。熱病有餘於火，不足於水，惟以滋水瀉火為急務，豈可再以淡滲動陽而燥津乎？奈何吳又可於小便條下，特立…
- [《温病条辨》卷二·中焦篇 第 31 条 · 第 582 行](../../corpus/温病条辨.txt#L582)　此用苦寒之禁也。溫病有餘於火，不用淡滲猶易明，並苦寒亦設禁條，則未易明也。舉世皆以苦能降火，寒能瀉熱，坦然用之而…

其余引文　[《温病条辨》584 行](../../corpus/温病条辨.txt#L584)、[《温病条辨》586 行](../../corpus/温病条辨.txt#L586)、[《温病条辨》590 行](../../corpus/温病条辨.txt#L590)、[《温病条辨》592 行](../../corpus/温病条辨.txt#L592)

**Lean 证据**　[`ok02D`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L124)、[`applies02D`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L126)、[`border02D`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L131)、[`aligned`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L11)、[`outcomes`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L24)、[`checked_row`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L36)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)

完整引文、假设和计算结果可按 `WB02D.commentary` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 17 个不同的定理，其中 4 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 20 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB02E　《温病条辨》暑温、伏暑第 38–42 条](WB02E.md)。
