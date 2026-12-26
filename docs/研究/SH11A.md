# SH11A　《伤寒论》第 11 篇第 281–300 条

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/SH11A.lean) · [统一数据](../../data/medical-harness.json)

本批 3 个研究问题，已证明 2 项，已反驳 1 项。

[底本第 1012–1052 行](../../corpus/伤寒杂病论.txt#L1012-L1052)共 20 个非标题行，本批直接引用其中 20 行。引用行数只供查漏。

本批有分项的正文行 20/20。共 42 个分项，其中 39 项在条件齐备时保留原语气，3 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

逐组核对所选条件。未提供某组证据只说明当前分支缺依据。方名、方后文字与异文须分别追溯。

<a id="study-sh11a-course"></a>

## 下利停止是否足以决定可治或死？

**已反驳**　同样利止能分别满足两支，也能都不满足。若要两支齐触发，须两组兼症均有。息高一项也不足以抹去日序。

**读法和前提**

- 少阴曾下利。第288条利自止作为停止的特例，另并取恶寒、蜷卧、手足温。第297条取利止、头眩、时时自冒。
- 可治不改读为必生。第299条另验六七日与息高。

**原文依据**

- [《伤寒论》辨少阴病脉证并治第十一 · 第 1012 行](../../corpus/伤寒杂病论.txt#L1012)　辨少陰病脈證並治第十一
- [《伤寒论》辨少阴病脉证并治第十一 第 288 条 · 第 1028 行](../../corpus/伤寒杂病论.txt#L1028)　〔288〕少陰病，下利，若利自止，惡寒而踡臥，手足溫者，可治。
- [《伤寒论》辨少阴病脉证并治第十一 第 297 条 · 第 1046 行](../../corpus/伤寒杂病论.txt#L1046)　〔297〕少陰病，下利止而頭眩，時時自冒者，死。
- [《伤寒论》辨少阴病脉证并治第十一 第 299 条 · 第 1050 行](../../corpus/伤寒杂病论.txt#L1050)　〔299〕少陰病，六七日，息高者，死。

**Lean 证据**　[`examples`](../../formal/MedicalHarness/Studies/SH11A.lean#L11)、[`simultaneous`](../../formal/MedicalHarness/Studies/SH11A.lean#L16)、[`window`](../../formal/MedicalHarness/Studies/SH11A.lean#L23)

完整引文、假设和计算结果可按 `SH11A.course` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sh11a-conditions"></a>

## 按本批逐项列出的读法，每支选足条件与逐组删去有何差别？

**已证明**　各支均有满足条件的输入。逐组删去后该支均不触发。结论限于表列条件和各自原句，未证明所有可能读法。

**读法和前提**

- 同一支各组并取，组内任选一项。每项只表示提供该句所需的依据，未提供也不推为反面。
- 每支先取各组首项作为见证，再逐次删去一组。只验此支能否触发，不将禁令、预期或建议当成已发生。
- 第292条另列脉不至支，第294条出血所在没有预定唯一答案。欲愈、可治、不死和自愈依各句分别保留。

**原文依据**

- [《伤寒论》辨少阴病脉证并治第十一 第 281 条 · 第 1014 行](../../corpus/伤寒杂病论.txt#L1014)　〔281〕少陰之為病，脈微細，但欲寐也。
- [《伤寒论》辨少阴病脉证并治第十一 第 282 条 · 第 1016 行](../../corpus/伤寒杂病论.txt#L1016)　〔282〕少陰病，欲吐不吐，心煩，但欲寐，五六日自利而渴者，屬少陰也。虛故引水自救。若小便色白者，少陰病形悉具。…
- [《伤寒论》辨少阴病脉证并治第十一 第 283 条 · 第 1018 行](../../corpus/伤寒杂病论.txt#L1018)　〔283〕病人脈陰陽俱緊，反汗出者，亡陽也，此屬少陰，法當咽痛而復吐利。

其余引文　[《伤寒论》1020–1052 行](../../corpus/伤寒杂病论.txt#L1020-L1052)

**Lean 证据**　[`branchModels`](../../formal/MedicalHarness/Studies/SH11A.lean#L51)、[`exactTest`](../../formal/MedicalHarness/Studies/SHCore.lean#L22)、[`witness`](../../formal/MedicalHarness/Studies/SHCore.lean#L31)、[`missing`](../../formal/MedicalHarness/Studies/SHCore.lean#L41)、[`table`](../../formal/MedicalHarness/Studies/SHCore.lean#L47)

完整引文、假设和计算结果可按 `SH11A.conditions` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sh11a-sequence"></a>

## 少阴渴与谵语分别有何解释？

**已证明**　第282、284条归因不同，阴阳脉见证不能从另一条自动补入。 所列 2 条接续各有完整见证。撤去承接或其中任一项，本条链均不再完整。

**读法和前提**

- 小便色白与小便难分开，虚而引水不改成已饮多少水。
- 每条分别保存前件、中间解释或判断、追加条件和末句。中间判断只按该段读法接续，不因先后相邻认定因果。

**原文依据**

- [《伤寒论》辨少阴病脉证并治第十一 第 282 条 · 第 1016 行](../../corpus/伤寒杂病论.txt#L1016)　〔282〕少陰病，欲吐不吐，心煩，但欲寐，五六日自利而渴者，屬少陰也。虛故引水自救。若小便色白者，少陰病形悉具。…
- [《伤寒论》辨少阴病脉证并治第十一 第 284 条 · 第 1020 行](../../corpus/伤寒杂病论.txt#L1020)　〔284〕少陰病，欬而下利，譫語者，被火氣劫故也。小便必難，以強責少陰汗也。

**Lean 证据**　[`ready11A`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L332)、[`fullReading`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L33)、[`complete`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L37)、[`localOnly`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L42)、[`withoutEarlier`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L44)、[`withoutIntermediate`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L49)、[`withoutLater`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L54)

完整引文、假设和计算结果可按 `SH11A.sequence` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 15 个不同的定理，其中 2 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 21 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [SH11B　《伤寒论》第 301–325 条](SH11B.md)。
