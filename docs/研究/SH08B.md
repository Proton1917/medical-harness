# SH08B　《伤寒论》第 186–207 条

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/SH08B.lean) · [统一数据](../../data/medical-harness.json)

本批 3 个研究问题，已证明 2 项，已反驳 1 项。

[底本第 779–821 行](../../corpus/伤寒杂病论.txt#L779-L821)共 22 个非标题行，本批直接引用其中 22 行。引用行数只供查漏。

本批有分项的正文行 22/22。共 65 个分项，其中 60 项在条件齐备时保留原语气，5 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

逐组核对所选条件。未提供某组证据只说明当前分支缺依据。方名、方后文字与异文须分别追溯。

<a id="study-sh08b-sweat"></a>

## 阳明病“法多汗”能否用作无例外的事实，能食分类受此影响吗？

**已反驳**　保留多汗预期、反无汗、如虫行和久虚即可反驳必汗。改变能食会改第190条的标签，未改变第196条的条件。

**读法和前提**

- 阳明病为共同论域。能食与不能食分别命名，未记不分类。法多汗记作预期，反无汗而如虫行按原文归为久虚。
- 只比较第190、196条命名和例外。第191条另有中寒手足汗出等限定，不将手足汗出和全身多汗等同。

**原文依据**

- [《伤寒论》辨阳明病脉证并治第八 第 190 条 · 第 787 行](../../corpus/伤寒杂病论.txt#L787)　〔190〕陽明病，若能食，名中風；不能食，名中寒。
- [《伤寒论》辨阳明病脉证并治第八 第 191 条 · 第 789 行](../../corpus/伤寒杂病论.txt#L789)　〔191〕陽明病，若中寒者，不能食，小便不利，手足濈然汗出，此欲作固瘕，必大便初鞕後溏。所以然者，以胃中冷，水穀…
- [《伤寒论》辨阳明病脉证并治第八 第 196 条 · 第 799 行](../../corpus/伤寒杂病论.txt#L799)　〔196〕陽明病，法多汗，反無汗，其身如蟲行皮中狀者，此以久虛故也。

**Lean 证据**　[`both`](../../formal/MedicalHarness/Studies/SH08B.lean#L21)、[`noLaw`](../../formal/MedicalHarness/Studies/SH08B.lean#L24)、[`independent`](../../formal/MedicalHarness/Studies/SH08B.lean#L27)

完整引文、假设和计算结果可按 `SH08B.sweat` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sh08b-conditions"></a>

## 按本批逐项列出的读法，每支选足条件与逐组删去有何差别？

**已证明**　各支均有满足条件的输入。逐组删去后该支均不触发。结论限于表列条件和各自原句，未证明所有可能读法。

**读法和前提**

- 同一支各组并取，组内任选一项。每项只表示提供该句所需的依据，未提供也不推为反面。
- 每支先取各组首项作为见证，再逐次删去一组。只验此支能否触发，不将禁令、预期或建议当成已发生。
- 另有病因、脉象说明及第206条发热色黄句待细分。

**原文依据**

- [《伤寒论》辨阳明病脉证并治第八 第 186 条 · 第 779 行](../../corpus/伤寒杂病论.txt#L779)　〔186〕傷寒三日，陽明脈大。
- [《伤寒论》辨阳明病脉证并治第八 第 187 条 · 第 781 行](../../corpus/伤寒杂病论.txt#L781)　〔187〕傷寒脈浮而緩，手足自溫者，是為繫在太陰。太陰者，身當發黃，若小便自利者，不能發黃；至七八日，大便鞕者，…
- [《伤寒论》辨阳明病脉证并治第八 第 188 条 · 第 783 行](../../corpus/伤寒杂病论.txt#L783)　〔188〕傷寒轉繫陽明者，其人濈然微汗出也。

其余引文　[《伤寒论》785–821 行](../../corpus/伤寒杂病论.txt#L785-L821)

**Lean 证据**　[`branchModels`](../../formal/MedicalHarness/Studies/SH08B.lean#L66)、[`exactTest`](../../formal/MedicalHarness/Studies/SHCore.lean#L22)、[`witness`](../../formal/MedicalHarness/Studies/SHCore.lean#L31)、[`missing`](../../formal/MedicalHarness/Studies/SHCore.lean#L41)、[`table`](../../formal/MedicalHarness/Studies/SHCore.lean#L47)

完整引文、假设和计算结果可按 `SH08B.conditions` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sh08b-sequence"></a>

## 欲作固瘕和重汗后微烦，各自怎样沿病程推及大便？

**已证明**　两段所说的便硬与先硬后溏没有合并为一项无时点的判断。 所列 2 条接续各有完整见证。撤去承接或其中任一项，本条链均不再完整。

**读法和前提**

- 前者取胃冷水谷不别，后者以小便原三四行、今再行的观察区别先后。
- 每条分别保存前件、中间解释或判断、追加条件和末句。中间判断只按该段读法接续，不因先后相邻认定因果。

**原文依据**

- [《伤寒论》辨阳明病脉证并治第八 第 191 条 · 第 789 行](../../corpus/伤寒杂病论.txt#L789)　〔191〕陽明病，若中寒者，不能食，小便不利，手足濈然汗出，此欲作固瘕，必大便初鞕後溏。所以然者，以胃中冷，水穀…
- [《伤寒论》辨阳明病脉证并治第八 第 203 条 · 第 813 行](../../corpus/伤寒杂病论.txt#L813)　〔203〕陽明病，本自汗出，醫更重發汗，病已差，尚微煩不了了者，此必大便鞕故也。以亡津液，胃中乾燥，故令大便鞕。…

**Lean 证据**　[`ready08B`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L297)、[`fullReading`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L33)、[`complete`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L37)、[`localOnly`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L42)、[`withoutEarlier`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L44)、[`withoutIntermediate`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L49)、[`withoutLater`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L54)

完整引文、假设和计算结果可按 `SH08B.sequence` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 15 个不同的定理，其中 0 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 22 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [SH08C　《伤寒论》第 208–220 条](SH08C.md)。
