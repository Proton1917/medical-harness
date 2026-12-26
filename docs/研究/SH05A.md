# SH05A　《伤寒论》第 5 篇第 1–11 条

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/SH05A.lean) · [统一数据](../../data/medical-harness.json)

本批 3 个研究问题，已证明 2 项，已反驳 1 项。

[底本第 169–191 行](../../corpus/伤寒杂病论.txt#L169-L191)共 11 个非标题行，本批直接引用其中 11 行。引用行数只供查漏。

本批有分项的正文行 11/11。共 41 个分项，其中 41 项在条件齐备时保留原语气，0 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [SH.177.1](../校读/伤寒论.md#case-sh-177-1) | 頗欲吐，若躁煩，脈數急者 | 欲吐或躁烦，另须脉数急 |
| [SH.181.1](../校读/伤寒论.md#case-sh-181-1) | 若火熏之，一逆尚引日 | 先被火一次，更用火熏为再逆 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

对读　[X12 温病条文中的桂枝汤转引](X12.md)

逐组核对所选条件。未提供某组证据只说明当前分支缺依据。方名、方后文字与异文须分别追溯。

<a id="study-sh05a-fever"></a>

## 伤寒是否必已发热？与温病支能否同据一次恶寒观察？

**已反驳**　明载未发热的输入也满足伤寒命名条件。温病要求不恶寒，不能与明载恶寒并取。第6条仅采用本书原文。

**读法和前提**

- 限定太阳病。两支各取原文合取，已发和未发并列。未记不自动视为未发。恶寒和不恶寒在同一观察相斥。

**原文依据**

- [《伤寒论》辨太阳病脉证并治上第五 · 第 169 行](../../corpus/伤寒杂病论.txt#L169)　辨太陽病脈證並治上第五
- [《伤寒论》辨太阳病脉证并治上第五 第 3 条 · 第 175 行](../../corpus/伤寒杂病论.txt#L175)　〔3〕太陽病，或已發熱，或未發熱，必惡寒，體痛，嘔逆，脈陰陽俱緊者，名為傷寒。
- [《伤寒论》辨太阳病脉证并治上第五 第 6 条 · 第 181 行](../../corpus/伤寒杂病论.txt#L181)　〔6〕太陽病，發熱而渴，不惡寒者，為溫病。若發汗已，身灼熱者，名風溫。風溫為病，脈陰陽俱浮，自汗出，身重，多眠睡…

**Lean 证据**　[`cases3`](../../formal/MedicalHarness/Studies/SH05A.lean#L14)、[`eitherFever`](../../formal/MedicalHarness/Studies/SH05A.lean#L17)、[`apart`](../../formal/MedicalHarness/Studies/SH05A.lean#L20)、[`silence`](../../formal/MedicalHarness/Studies/SH05A.lean#L25)

完整引文、假设和计算结果可按 `SH05A.fever` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sh05a-conditions"></a>

## 按本批逐项列出的读法，每支选足条件与逐组删去有何差别？

**已证明**　各支均有满足条件的输入。逐组删去后该支均不触发。结论限于表列条件和各自原句，未证明所有可能读法。

**读法和前提**

- 同一支各组并取，组内任选一项。每项只表示提供该句所需的依据，未提供也不推为反面。
- 每支先取各组首项作为见证，再逐次删去一组。只验此支能否触发，不将禁令、预期或建议当成已发生。
- 第4条暂让数急统辖欲吐、躁烦两支。第6条火熏次数与第8条再经针法单列，未推广到其他病程。

**原文依据**

- [《伤寒论》辨太阳病脉证并治上第五 第 1 条 · 第 171 行](../../corpus/伤寒杂病论.txt#L171)　〔1〕太陽之為病，脈浮，頭項強痛而惡寒。
- [《伤寒论》辨太阳病脉证并治上第五 第 2 条 · 第 173 行](../../corpus/伤寒杂病论.txt#L173)　〔2〕太陽病，發熱，汗出，惡風，脈緩者，名為中風。
- [《伤寒论》辨太阳病脉证并治上第五 第 3 条 · 第 175 行](../../corpus/伤寒杂病论.txt#L175)　〔3〕太陽病，或已發熱，或未發熱，必惡寒，體痛，嘔逆，脈陰陽俱緊者，名為傷寒。

其余引文　[《伤寒论》177–191 行](../../corpus/伤寒杂病论.txt#L177-L191)

**Lean 证据**　[`branchModels`](../../formal/MedicalHarness/Studies/SH05A.lean#L50)、[`exactTest`](../../formal/MedicalHarness/Studies/SHCore.lean#L22)、[`witness`](../../formal/MedicalHarness/Studies/SHCore.lean#L31)、[`missing`](../../formal/MedicalHarness/Studies/SHCore.lean#L41)、[`table`](../../formal/MedicalHarness/Studies/SHCore.lean#L47)

完整引文、假设和计算结果可按 `SH05A.conditions` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sh05a-sequence"></a>

## 温病、风温与被火后剧候如何分层？

**已证明**　风温链仍要求汗已和身灼热，痫状须另有剧候。 所列 2 条接续各有完整见证。撤去承接或其中任一项，本条链均不再完整。

**读法和前提**

- 暂取发汗承接上文温病。被火与发汗已不混用。
- 每条分别保存前件、中间解释或判断、追加条件和末句。中间判断只按该段读法接续，不因先后相邻认定因果。

**原文依据**

- [《伤寒论》辨太阳病脉证并治上第五 第 6 条 · 第 181 行](../../corpus/伤寒杂病论.txt#L181)　〔6〕太陽病，發熱而渴，不惡寒者，為溫病。若發汗已，身灼熱者，名風溫。風溫為病，脈陰陽俱浮，自汗出，身重，多眠睡…

**Lean 证据**　[`ready05A`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L211)、[`fullReading`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L33)、[`complete`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L37)、[`localOnly`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L42)、[`withoutEarlier`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L44)、[`withoutIntermediate`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L49)、[`withoutLater`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L54)

完整引文、假设和计算结果可按 `SH05A.sequence` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 16 个不同的定理，其中 2 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 12 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [SH05B　《伤寒论》第 12–30 条](SH05B.md)。
