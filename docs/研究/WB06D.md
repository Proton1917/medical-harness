# WB06D　《温病条辨》痘证总论至行浆务令满足论

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB06D.lean) · [统一数据](../../data/medical-harness.json)

本批 2 个研究问题，已反驳 1 项，前提不足 1 项。

[底本第 1587–1613 行](../../corpus/温病条辨.txt#L1587-L1613)共 7 个非标题行，本批直接引用其中 7 行。引用行数只供查漏。

本批有分项的正文行 7/7。共 263 个分项，其中 238 项在条件齐备时保留原语气，25 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [WBBEnd.collapse](../校读/温病条辨.md#case-wbbend-collapse) | 例靨黑陷 | 倒靥黑陷 |
| [WBBEnd.child](../校读/温病条辨.md#case-wbbend-child) | 審定藝之壯弱肥瘦 | 患儿 |
| [WBBEnd.author](../校读/温病条辨.md#case-wbbend-author) | 遇則以為 | 愚则以为，吴氏自陈 |
| [WBBEnd.period](../校读/温病条辨.md#case-wbbend-period) | 十二日者 | 三岁以后结痂的参照，百日内仍属痘科 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb06d-branches"></a>

## 痘证十二日是结痂参照，还是所有年龄、所有事件的统一终点？

**已反驳**　年龄变化可得七、九、十二三种结痂参照。每种参照之后仍有百日内的时点，不能把结痂当作全程终点。个案未给患目确日，不补日期或推算风险。

**读法和前提**

- 把年龄分为未满一周岁、一至未满三周岁、三岁起，九日与十二日重叠处暂取年长组。未周七日为上限，其余只作参照。
- 时医收功说、古传百日事、作者分龄说和表侄女个案四层分列。七日前后的治法偏向另保留始终实热或虚寒的特例。

**原文依据**

- [《温病条辨》痘证总论 · 第 1587 行](../../corpus/温病条辨.txt#L1587)　痘證總論
- [《温病条辨》痘证总论 · 第 1589 行](../../corpus/温病条辨.txt#L1589)　肝腎而脾胃而心肺，是矣。總未議及發於子午卯酉之年，而他年罕發者何故。蓋子午者，君火司天；卯酉者，君火在泉；人身之…
- [《温病条辨》痘证禁表药论 · 第 1591 行](../../corpus/温病条辨.txt#L1591)　痘證禁表藥論

其余引文　[《温病条辨》1593 行](../../corpus/温病条辨.txt#L1593)、[《温病条辨》1595–1597 行](../../corpus/温病条辨.txt#L1595-L1597)、[《温病条辨》1599–1601 行](../../corpus/温病条辨.txt#L1599-L1601)、[《温病条辨》1603–1605 行](../../corpus/温病条辨.txt#L1603-L1605)、[《温病条辨》1607–1609 行](../../corpus/温病条辨.txt#L1607-L1609)、[《温病条辨》1611–1613 行](../../corpus/温病条辨.txt#L1611-L1613)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB06D.lean#L34)、[`trials`](../../formal/MedicalHarness/Studies/WB06D.lean#L36)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`ages`](../../formal/MedicalHarness/Studies/WB06D.lean#L43)、[`separate`](../../formal/MedicalHarness/Studies/WB06D.lean#L47)

完整引文、假设和计算结果可按 `WB06D.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb06d-commentary"></a>

## 就痘证先后、行浆与诸家宗旨，撤去“君火之年”后还能单凭所选解释推出“作者以相搏解释发病”吗？

**前提不足**　本组 10 项分别有相容模型。指定分支撤去该前件后，同一组剩余证据允许判断成立或不成立。未核实所述病机、疗效或其余未拆分的说明。

**读法和前提**

- 按每一段的说话人与局部语境列单向解释。表内前件齐备时接受本行判断，未明项不按否定处理，其他条文不补入。
- 仅在第 1589 行所选读法中撤去“君火之年”，保留同支其他证据。

**原文依据**

- [《温病条辨》痘证总论 · 第 1589 行](../../corpus/温病条辨.txt#L1589)　《素問》曰：治病必求其本。蓋不知其本，舉手便誤，後雖有錦繡心思，皆鞭長莫及矣。治痘明家，古來不下數十，可稱盡善，…
- [《温病条辨》痘证禁表药论 · 第 1593 行](../../corpus/温病条辨.txt#L1593)　表藥者，為寒水之氣鬱於人之皮膚經絡，與人身寒水之氣相結，不能自出而設者也。痘證由君火溫氣而發，要表藥何用？以寒水…
- [《温病条辨》痘证初起用药论 · 第 1597 行](../../corpus/温病条辨.txt#L1597)　痘證初起，用藥甚難，難者何？預護之為難也。蓋痘之放肥，灌漿，結痂，總從見點之初立根基，非深思遠慮者不能也。且其形…

其余引文　[《温病条辨》1601 行](../../corpus/温病条辨.txt#L1601)、[《温病条辨》1605 行](../../corpus/温病条辨.txt#L1605)、[《温病条辨》1613 行](../../corpus/温病条辨.txt#L1613)

**Lean 证据**　[`ok06D`](../../formal/MedicalHarness/Studies/WBMoreNotes4.lean#L189)、[`applies06D`](../../formal/MedicalHarness/Studies/WBMoreNotes4.lean#L191)、[`border06D`](../../formal/MedicalHarness/Studies/WBMoreNotes4.lean#L196)、[`aligned`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L11)、[`outcomes`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L24)、[`checked_row`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L36)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)

完整引文、假设和计算结果可按 `WB06D.commentary` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 12 个不同的定理，其中 4 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 14 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB06E　《温病条辨》疹论至草木各得一太极论及结语](WB06E.md)。
