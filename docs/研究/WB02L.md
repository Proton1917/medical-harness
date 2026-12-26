# WB02L　《温病条辨》秋燥第 100–102 条

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB02L.lean) · [统一数据](../../data/medical-harness.json)

本批 3 个研究问题，已证明 1 项，已反驳 1 项，前提不足 1 项。

[底本第 954–967 行](../../corpus/温病条辨.txt#L954-L967)共 12 个非标题行，本批直接引用其中 12 行。引用行数只供查漏。

本批有分项的正文行 12/12。共 31 个分项，其中 29 项在条件齐备时保留原语气，2 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [WBB.licorice](../校读/温病条辨.md#case-wbb-licorice) | 生甘草（錢） | 一钱 |
| [WBB.milk](../校读/温病条辨.md#case-wbb-milk) | 牛乳（杯） | 一杯 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb02l-branches"></a>

## 中焦篇第一百条的两方必须合用吗？

**已反驳**　两方各单取一方均满足第一百条，故合用并非必要。土虚加味只列在玉竹麦门冬汤下。后两条分别需要外感已净、燥证等条件。

**读法和前提**

- 依整理记录保留一〇〇、一〇一、一〇二。亦主之作可择另一方，未规定禁合用。
- 五汁饮方见前，玉女煎回引上焦，回指不移植原证。牛乳原量仅记杯，不补数字。

**原文依据**

- [《温病条辨》秋燥 第 100 条 · 第 956 行](../../corpus/温病条辨.txt#L956)　一〇〇、燥傷胃陰，五汁飲主之，玉竹麥門冬湯亦主之。
- [《温病条辨》秋燥 第 100 条 · 第 957 行](../../corpus/温病条辨.txt#L957)　五汁飲（方法並見前）
- [《温病条辨》秋燥 第 100 条 · 第 958 行](../../corpus/温病条辨.txt#L958)　玉竹麥門冬湯（甘寒法）

其余引文　[《温病条辨》960–961 行](../../corpus/温病条辨.txt#L960-L961)、[《温病条辨》964–967 行](../../corpus/温病条辨.txt#L964-L967)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB02L.lean#L17)、[`trials`](../../formal/MedicalHarness/Studies/WB02L.lean#L19)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`single_options`](../../formal/MedicalHarness/Studies/WB02L.lean#L23)、[`different_basis`](../../formal/MedicalHarness/Studies/WB02L.lean#L28)

完整引文、假设和计算结果可按 `WB02L.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02l-recipes"></a>

## 本批逐味列出的方剂有几项药材或复方原料，哪些分量有明文？

**已证明**　核录 2 方、5 项主列原料。明确分量 3 项，其余 2 项无确定数值。按方逐项核验药名不重、量值有无及分量分子分母为正。方后有另加、移除或复引时以原句为限，未证明临床效果。

**读法和前提**

- 按方题与药行逐味登记。括注内炮制、代用、按语与另加的辅料不重复计为主列。按各味所注古单位分项，不折算今量。
- 原量表保留底本仅写钱、杯两处。另据校读分别取生甘草一钱、牛乳一杯。

**校读对照**　[WBB.licorice](../校读/温病条辨.md#case-wbb-licorice)、[WBB.milk](../校读/温病条辨.md#case-wbb-milk)

**原文依据**

- [《温病条辨》秋燥 第 100 条 · 第 958 行](../../corpus/温病条辨.txt#L958)　玉竹麥門冬湯（甘寒法）
- [《温病条辨》秋燥 第 100 条 · 第 959 行](../../corpus/温病条辨.txt#L959)　玉竹（三錢）　麥冬（三錢）　沙參（二錢）　生甘草（錢）
- [《温病条辨》秋燥 第 100 条 · 第 960 行](../../corpus/温病条辨.txt#L960)　水五杯，煮取二杯，分二次服。土虛者，加生扁豆。氣虛者，加人參。

其余引文　[《温病条辨》963–965 行](../../corpus/温病条辨.txt#L963-L965)

**Lean 证据**　[`check02L`](../../formal/MedicalHarness/Studies/WBMoreRecipes2.lean#L738)、[`each_recipe`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L45)、[`no_invented_amount`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L51)、[`kept_iff`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L59)、[`missing_one`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L64)

完整引文、假设和计算结果可按 `WB02L.recipes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02l-commentary"></a>

## 就牛乳饮方义，撤去“牛乳饮”后还能单凭所选解释推出“津血填津血法”吗？

**前提不足**　本组 1 项分别有相容模型。指定分支撤去该前件后，同一组剩余证据允许判断成立或不成立。未核实所述病机、疗效或其余未拆分的说明。

**读法和前提**

- 按每一段的说话人与局部语境列单向解释。表内前件齐备时接受本行判断，未明项不按否定处理，其他条文不补入。
- 仅在第 962 行所选读法中撤去“牛乳饮”，保留同支其他证据。

**原文依据**

- [《温病条辨》秋燥 第 101 条 · 第 962 行](../../corpus/温病条辨.txt#L962)　此以津血填津血法也。

**Lean 证据**　[`ok02L`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L359)、[`applies02L`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L361)、[`border02L`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L366)、[`aligned`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L11)、[`outcomes`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L24)、[`checked_row`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L36)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)

完整引文、假设和计算结果可按 `WB02L.commentary` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 17 个不同的定理，其中 3 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 12 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB03A　《温病条辨》第 1–10 条](WB03A.md)。
