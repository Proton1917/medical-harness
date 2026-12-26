# WB03I　《温病条辨》秋燥第 78 条及卷末

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB03I.lean) · [统一数据](../../data/medical-harness.json)

本批 3 个研究问题，已证明 2 项，已反驳 1 项。

[底本第 1335–1342 行](../../corpus/温病条辨.txt#L1335-L1342)共 6 个非标题行，本批直接引用其中 6 行。引用行数只供查漏。

本批有分项的正文行 6/6。共 126 个分项，其中 126 项在条件齐备时保留原语气，0 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [WBB.sequence](../校读/温病条辨.md#case-wbb-sequence) | 去渣；再熬六晝夜 | 本批依项目底本先三后六 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb03i-branches"></a>

## 第七十八条两种咳况是否都能成立，卷尾加方是否与自述计数一致？

**已证明**　两种咳况都可引出三方选项，昼夜倒置不足。本方二十一味、加方二十四味符合卷尾自述。制膏及服用文字归本卷，未检验其效验或数理解释。

**读法和前提**

- 干咳、不咳分支，痉厥只限甚者。三方并列，暴虚与久虚依按语分列。
- 卷尾专翕大生膏按题下原列名目计数，代人参不另加一味，另加三味只在胎事兼证下。

**原文依据**

- [《温病条辨》秋燥 第 78 条 · 第 1337 行](../../corpus/温病条辨.txt#L1337)　七十八、燥久傷及肝腎之陰，上盛下虛，晝涼夜熱，或乾咳，或不咳，甚則痙厥者，三甲復脈湯主之，定風珠亦主之，專翕大生…
- [《温病条辨》秋燥 第 78 条 · 第 1338 行](../../corpus/温病条辨.txt#L1338)　再暴虛易復者，則用二湯；久虛難復者，則用專翕。
- [《温病条辨》秋燥 第 78 条 · 第 1339 行](../../corpus/温病条辨.txt#L1339)　三甲復脈湯、定風珠（並見前）

其余引文　[《温病条辨》1340–1342 行](../../corpus/温病条辨.txt#L1340-L1342)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB03I.lean#L17)、[`trials`](../../formal/MedicalHarness/Studies/WB03I.lean#L19)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`both`](../../formal/MedicalHarness/Studies/WB03I.lean#L29)、[`counts`](../../formal/MedicalHarness/Studies/WB03I.lean#L27)

完整引文、假设和计算结果可按 `WB03I.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb03i-recipes"></a>

## 本批逐味列出的方剂有几项药材或复方原料，哪些分量有明文？

**已证明**　核录 1 方、21 项主列原料。明确分量 21 项，其余 0 项无确定数值。按方逐项核验药名不重、量值有无及分量分子分母为正。方后有另加、移除或复引时以原句为限，未证明临床效果。

**读法和前提**

- 按方题与药行逐味登记。括注内炮制、代用、按语与另加的辅料不重复计为主列。按各味所注古单位分项，不折算今量。
- 专翕大生膏莲子与芡实据独立括注分开。代参和殒胎加味不进入本方二十一味。

**原文依据**

- [《温病条辨》秋燥 第 78 条 · 第 1340 行](../../corpus/温病条辨.txt#L1340)　專翕大生膏（酸甘鹹法）
- [《温病条辨》秋燥 第 78 条 · 第 1341 行](../../corpus/温病条辨.txt#L1341)　人參（二斤，無力者以制洋參代之）　茯苓（二斤）　龜板（另熬膠，一斤）　烏骨雞（一對）　鱉甲（一斤，另熬膠）　牡蠣…
- [《温病条辨》秋燥 第 78 条 · 第 1342 行](../../corpus/温病条辨.txt#L1342)　上藥分四銅鍋（忌鐵器，攪用銅勺），以有情歸有情者二，無情歸無情者二，文火細鍊三晝夜，去渣；再熬六晝夜；陸續合為一…

**Lean 证据**　[`check03I`](../../formal/MedicalHarness/Studies/WBMoreRecipes3.lean#L571)、[`each_recipe`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L45)、[`no_invented_amount`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L51)、[`kept_iff`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L59)、[`missing_one`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L64)

完整引文、假设和计算结果可按 `WB03I.recipes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb03i-sourceofdryness"></a>

## 外感久羁与内伤致燥都以培养津液为主，能反推出唯一病因或唯一方剂吗？

**已反驳**　两组不同前件给出同一治法，反向并不唯一。仅得培养津液，不能代替急缓所需的虚损病程。

**读法和前提**

- 病因两支共用同一治法表述，各有不同的完整前件。暴虚易复与久虚难复另作为选择急缓的条件。
- 本段看重血肉之品及批评苦药的意见不移作所有方药的普遍性质。

**原文依据**

- [《温病条辨》秋燥 第 78 条 · 第 1337 行](../../corpus/温病条辨.txt#L1337)　七十八、燥久傷及肝腎之陰，上盛下虛，晝涼夜熱，或乾咳，或不咳，甚則痙厥者，三甲復脈湯主之，定風珠亦主之，專翕大生…
- [《温病条辨》秋燥 第 78 条 · 第 1338 行](../../corpus/温病条辨.txt#L1338)　腎主五液而惡燥，或由外感邪氣久羈而傷及腎陰，或不由外感而內傷致燥，均以培養津液為主。肝木全賴腎水滋養，腎水枯竭，…

**Lean 证据**　[`sourceOfDrynessChecked`](../../formal/MedicalHarness/Studies/WBPassagesRecovery.lean#L126)、[`sourceOfDrynessModels`](../../formal/MedicalHarness/Studies/WBPassagesRecovery.lean#L128)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)、[`not_unique`](../../formal/MedicalHarness/Studies/WBPassagesRecovery.lean#L133)、[`both`](../../formal/MedicalHarness/Studies/WB03I.lean#L29)

完整引文、假设和计算结果可按 `WB03I.sourceOfDryness` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 14 个不同的定理，其中 5 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 6 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB04A　《温病条辨》汗论至医书亦有经子史集论](WB04A.md)。
