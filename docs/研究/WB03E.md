# WB03E　《温病条辨》暑温、伏暑第 36–41 条

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB03E.lean) · [统一数据](../../data/medical-harness.json)

本批 4 个研究问题，已证明 3 项，前提不足 1 项。

[底本第 1125–1156 行](../../corpus/温病条辨.txt#L1125-L1156)共 30 个非标题行，本批直接引用其中 30 行。引用行数只供查漏。

本批有分项的正文行 30/30。共 300 个分项，其中 297 项在条件齐备时保留原语气，3 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [WBB.stage](../校读/温病条辨.md#case-wbb-stage) | 病至未傳 | 按本文余邪已少、湿化后的时段理解 |
| [WBB.water](../校读/温病条辨.md#case-wbb-water) | 水在肝而用十棗之證 | 按吴氏合读肝水与悬饮两段 |
| [WB.1151.apricot](../校读/温病条辨.md#case-wb-1151-apricot) | 蘇子霜（三錢） | 按语列苏子、杏仁，药表按实列七项，不加杏仁 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb03e-branches"></a>

## 第四十一条咳嗽与寒热两组变化能否分别组合？

**已证明**　四种组合均各触发一次本条主方，即使寒热如疟也不套柴胡证。控涎丹须再有久不解。回指只保留候选来源。

**读法和前提**

- 取咳与不咳、无寒但潮热与寒热如疟两组明示情况，假定两组独立。
- 第四十条同法暂回指下焦第二十一条蓄血、第二十八至二十九条热入血室，各阶段仍需另核，未假定只指这些条。

**原文依据**

- [《温病条辨》暑温、伏暑 第 36 条 · 第 1127 行](../../corpus/温病条辨.txt#L1127)　三十六、暑邪深入少陰消渴者，連梅湯主之，入厥陰麻痹者，連梅湯主之；心熱煩躁神迷甚者；先與紫雪丹，再與連梅湯。
- [《温病条辨》暑温、伏暑 第 37 条 · 第 1132 行](../../corpus/温病条辨.txt#L1132)　三十七、暑邪深入厥陰，舌灰，消渴，心下板實，嘔惡吐蛔，寒熱，下利血水，甚至聲音不出，上下格拒者，椒梅湯主之。
- [《温病条辨》暑温、伏暑 第 37 条 · 第 1134 行](../../corpus/温病条辨.txt#L1134)　椒梅湯方（酸苦復辛甘法，即仲景烏梅丸法也，方義已見中焦篇）

其余引文　[《温病条辨》1137 行](../../corpus/温病条辨.txt#L1137)、[《温病条辨》1141–1142 行](../../corpus/温病条辨.txt#L1141-L1142)、[《温病条辨》1147–1149 行](../../corpus/温病条辨.txt#L1147-L1149)、[《温病条辨》1152 行](../../corpus/温病条辨.txt#L1152)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB03E.lean#L26)、[`trials`](../../formal/MedicalHarness/Studies/WB03E.lean#L28)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`all_four`](../../formal/MedicalHarness/Studies/WB03E.lean#L36)、[`duration`](../../formal/MedicalHarness/Studies/WB03E.lean#L41)

完整引文、假设和计算结果可按 `WB03E.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb03e-recipes"></a>

## 本批逐味列出的方剂有几项药材或复方原料，哪些分量有明文？

**已证明**　核录 6 方、33 项主列原料。明确分量 30 项，其余 3 项无确定数值。按方逐项核验药名不重、量值有无及分量分子分母为正。方后有另加、移除或复引时以原句为限，未证明临床效果。

**读法和前提**

- 按方题与药行逐味登记。括注内炮制、代用、按语与另加的辅料不重复计为主列。按各味所注古单位分项，不折算今量。
- 控涎丹题下隔一行方义再列药。等分没有给出每味具体质量。

**原文依据**

- [《温病条辨》暑温、伏暑 第 36 条 · 第 1129 行](../../corpus/温病条辨.txt#L1129)　連梅湯方（酸甘化陰酸苦泄熱法）
- [《温病条辨》暑温、伏暑 第 36 条 · 第 1130 行](../../corpus/温病条辨.txt#L1130)　云連（二錢）　烏梅（去核，三錢）　麥冬（連心，三錢）　生地（三錢）　阿膠（二錢）
- [《温病条辨》暑温、伏暑 第 36 条 · 第 1131 行](../../corpus/温病条辨.txt#L1131)　水五杯，煮取二杯，分二次服。脈虛大而芤者，加人參。

其余引文　[《温病条辨》1134–1136 行](../../corpus/温病条辨.txt#L1134-L1136)、[《温病条辨》1139–1140 行](../../corpus/温病条辨.txt#L1139-L1140)、[《温病条辨》1144–1146 行](../../corpus/温病条辨.txt#L1144-L1146)、[《温病条辨》1150–1153 行](../../corpus/温病条辨.txt#L1150-L1153)、[《温病条辨》1155–1156 行](../../corpus/温病条辨.txt#L1155-L1156)

**Lean 证据**　[`check03E`](../../formal/MedicalHarness/Studies/WBMoreRecipes3.lean#L224)、[`each_recipe`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L45)、[`no_invented_amount`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L51)、[`kept_iff`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L59)、[`missing_one`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L64)

完整引文、假设和计算结果可按 `WB03E.recipes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb03e-commentary"></a>

## 就暑邪阴阳两伤与护阳，撤去“肾液不供”后还能单凭所选解释推出“消渴”吗？

**前提不足**　本组 10 项分别有相容模型。指定分支撤去该前件后，同一组剩余证据允许判断成立或不成立。未核实所述病机、疗效或其余未拆分的说明。

**读法和前提**

- 按每一段的说话人与局部语境列单向解释。表内前件齐备时接受本行判断，未明项不按否定处理，其他条文不补入。
- 仅在第 1128 行所选读法中撤去“肾液不供”，保留同支其他证据。

**原文依据**

- [《温病条辨》暑温、伏暑 第 36 条 · 第 1128 行](../../corpus/温病条辨.txt#L1128)　腎主五液而惡燥，暑先入心，助心火獨亢於上，腎液不供，故消渴也。再心與腎均為少陰，主火，暑為火邪，以火從火，二火相…
- [《温病条辨》暑温、伏暑 第 36 条 · 第 1131 行](../../corpus/温病条辨.txt#L1131)　水五杯，煮取二杯，分二次服。脈虛大而芤者，加人參。
- [《温病条辨》暑温、伏暑 第 37 条 · 第 1133 行](../../corpus/温病条辨.txt#L1133)　此土敗木乘，正虛邪熾，最危之候，故以酸苦泄熱，輔正驅邪立法，據理制方，冀其轉關耳。

其余引文　[《温病条辨》1138 行](../../corpus/温病条辨.txt#L1138)、[《温病条辨》1143 行](../../corpus/温病条辨.txt#L1143)、[《温病条辨》1146 行](../../corpus/温病条辨.txt#L1146)、[《温病条辨》1154 行](../../corpus/温病条辨.txt#L1154)、[《温病条辨》1156 行](../../corpus/温病条辨.txt#L1156)

**Lean 证据**　[`ok03E`](../../formal/MedicalHarness/Studies/WBMoreNotes3.lean#L140)、[`applies03E`](../../formal/MedicalHarness/Studies/WBMoreNotes3.lean#L142)、[`border03E`](../../formal/MedicalHarness/Studies/WBMoreNotes3.lean#L147)、[`aligned`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L11)、[`outcomes`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L24)、[`checked_row`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L36)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)

完整引文、假设和计算结果可按 `WB03E.commentary` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb03e-newdrink"></a>

## 胁下新搏、久积与前治不合后久居，能否只据同一部位推出同一治法？

**已证明**　新搏最低条件不足以触发久积及前治不合两支。缓攻解释要保留该条所述的前治经过，不能从同一部位补足。按语提苏子、杏仁，本地及 CM069 的药行均列苏子霜而不列杏仁。按语不增补药表。

**读法和前提**

- 十枣是所引里水久积例。新搏与久居分别取证。久不解间用控涎丹另按第四十一条。此处只检验注文展开的那一种经过。
- 来复丹王氏方论与香附旋覆花汤按语分开，方义提及不等于方内实列。

**校读对照**　[WB.1151.apricot](../校读/温病条辨.md#case-wb-1151-apricot)

**原文依据**

- [《温病条辨》暑温、伏暑 第 38 条 · 第 1141 行](../../corpus/温病条辨.txt#L1141)　〔方論〕晉三王氏云：《易》言一陽來復於下，在人則為少陽生氣所出之臟。病上盛下虛，則陽氣去，生氣竭，此丹能復陽於下…
- [《温病条辨》暑温、伏暑 第 41 条 · 第 1148 行](../../corpus/温病条辨.txt#L1148)　四十一、伏暑、濕溫脅痛，或咳，或不咳，無寒，但潮熱，或竟寒熱如瘧狀，不可誤認柴胡證，香附旋覆花湯主之；久不解者，…
- [《温病条辨》暑温、伏暑 第 41 条 · 第 1149 行](../../corpus/温病条辨.txt#L1149)　按伏暑、濕溫，積留支飲，懸於脅下，而成脅痛之證甚多，即《金匱》水在肝而用十棗之證。彼因里水久積，非峻敗不可；此因…
- [《温病条辨》暑温、伏暑 第 41 条 · 第 1150 行](../../corpus/温病条辨.txt#L1150)　香附旋覆花湯方（苦辛淡合芳香開絡法）
- [《温病条辨》暑温、伏暑 第 41 条 · 第 1151 行](../../corpus/温病条辨.txt#L1151)　生香附（三錢）　旋覆花（絹包，三錢）　蘇子霜（三錢）　廣皮（二錢）　半夏（五錢）　茯苓塊（三錢）　薏仁（五錢）

**Lean 证据**　[`newDrinkChecked`](../../formal/MedicalHarness/Studies/WBPassagesLower.lean#L157)、[`newDrinkModels`](../../formal/MedicalHarness/Studies/WBPassagesLower.lean#L159)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)、[`duration_matters`](../../formal/MedicalHarness/Studies/WBPassagesLower.lean#L164)、[`duration`](../../formal/MedicalHarness/Studies/WB03E.lean#L41)、[`absent_apricot`](../../formal/MedicalHarness/Studies/WBPassagesLower.lean#L170)

完整引文、假设和计算结果可按 `WB03E.newDrink` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 21 个不同的定理，其中 6 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 30 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB03F　《温病条辨》寒湿第 42–54 条](WB03F.md)。
