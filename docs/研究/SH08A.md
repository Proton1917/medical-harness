# SH08A　《伤寒论》卷五第 8 篇第 179–185 条

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/SH08A.lean) · [统一数据](../../data/medical-harness.json)

本批 6 个研究问题，已证明 1 项，已反驳 3 项，前提矛盾 2 项。

[底本第 761–777 行](../../corpus/伤寒杂病论.txt#L761-L777)共 7 个非标题行，本批直接引用其中 7 行。引用行数只供查漏。

本批有分项的正文行 7/7。共 30 个分项，其中 24 项在条件齐备时保留原语气，6 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [SH.765.1](../校读/伤寒论.md#case-sh-765-1) | 發汗利小便已 | 宋本文句并取发汗和利小便，均为已行 |
| [SH.765.2](../校读/伤寒论.md#case-sh-765-2) | 正陽陽明者，胃家實是也 | 第180条作提纲，第179条正阳阳明按胃中实满这一分型解 |
| [SH.769.1](../校读/伤寒论.md#case-sh-769-1) | 不更衣，內實，大便難者 | 局部承接亡津、胃燥，作不更衣、内实、大便难连续描述 |
| [SH.771.1](../校读/伤寒论.md#case-sh-771-1) | 不惡寒，反惡熱 | 分首日尚带表邪与恶寒已罢之后 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

逐组核对所选条件。未提供某组证据只说明当前分支缺依据。方名、方后文字与异文须分别追溯。

<a id="study-sh08a-scope"></a>

## 三分名能否单凭列举保证阳明异于正阳阳明？

**已反驳**　甲丙同范围，三名可重叠。乙丁均容许区别实例。另加三类互斥且各有实例与甲冲突。

**读法和前提**

- 太阳阳明按脾约命名。三者归入阳明，胃家实先按同义读。甲取两句双向。
- 乙删胃家实到正阳，丙删胃家实到阳明，丁删阳明到胃家实。另验三类非空、互斥与穷尽。

**原文依据**

- [《伤寒论》卷第五 · 第 761 行](../../corpus/伤寒杂病论.txt#L761)　卷第五
- [《伤寒论》辨阳明病脉证并治第八 · 第 763 行](../../corpus/伤寒杂病论.txt#L763)　辨陽明病脈證並治第八
- [《伤寒论》辨阳明病脉证并治第八 第 179 条 · 第 765 行](../../corpus/伤寒杂病论.txt#L765)　太陽陽明者，脾約是也；正陽陽明者，胃家實是也
- [《伤寒论》辨阳明病脉证并治第八 第 180 条 · 第 767 行](../../corpus/伤寒杂病论.txt#L767)　〔180〕陽明之為病，胃家實是也。

**Lean 证据**　[`groupA_model`](../../formal/MedicalHarness/Yangming.lean#L31)、[`other_groups_coincident`](../../formal/MedicalHarness/Yangming.lean#L56)、[`groupA_scope`](../../formal/MedicalHarness/Yangming.lean#L40)、[`groupC_scope`](../../formal/MedicalHarness/Yangming.lean#L62)、[`groupB_model`](../../formal/MedicalHarness/Yangming.lean#L88)、[`groupD_model`](../../formal/MedicalHarness/Yangming.lean#L95)、[`overlap_model`](../../formal/MedicalHarness/Yangming.lean#L132)、[`groupA_distinct_conflict`](../../formal/MedicalHarness/Yangming.lean#L162)、[`partition_model`](../../formal/MedicalHarness/Yangming.lean#L170)、[`separate_senses`](../../formal/MedicalHarness/Yangming.lean#L109)

完整引文、假设和计算结果可按 `SH08A.scope` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sh08a-lesser"></a>

## 少阳阳明的两项处理经过能否任取其一？

**已反驳**　合取满足任选，单发汗保留后两项时仅任选读法触发。宋本校读取发汗、利小便均已行的合取解释。

**读法和前提**

- 发汗、利小便分别作已发生的前件，比较合取和任选。胃中燥烦实作为一组原文限定，大便难另记。

**校读对照**　[SH.765.1](../校读/伤寒论.md#case-sh-765-1)

**原文依据**

- [《伤寒论》辨阳明病脉证并治第八 第 179 条 · 第 765 行](../../corpus/伤寒杂病论.txt#L765)　少陽陽明者，發汗利小便已，胃中燥煩實，大便難是也

**Lean 证据**　[`bothModel`](../../formal/MedicalHarness/Studies/SH08A.lean#L54)、[`impliesEither`](../../formal/MedicalHarness/Studies/SH08A.lean#L55)、[`oneOnly`](../../formal/MedicalHarness/Studies/SH08A.lean#L57)

完整引文、假设和计算结果可按 `SH08A.lesser` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sh08a-transfer"></a>

## 转属阳明的三路依据是否须同时满足？

**已反驳**　每路均有单独满足的输入。反汗出一支可推出两次观察有序，合并时点会失去这一依据。未从转属倒推特定处理。

**读法和前提**

- 第181条保留太阳病、三种处理之一及亡津液、胃中干燥。不更衣、内实、大便难另作命名条件。
- 第185条分别取初得发汗不彻、伤寒发热无汗呕不能食后反汗出两支。后支要求前后异时。

**原文依据**

- [《伤寒论》辨阳明病脉证并治第八 第 181 条 · 第 769 行](../../corpus/伤寒杂病论.txt#L769)　太陽病，若發汗，若下，若利小便，此亡津液，胃中乾燥，因轉屬陽明。不更衣，內實，大便難者，此名陽明也
- [《伤寒论》辨阳明病脉证并治第八 第 185 条 · 第 777 行](../../corpus/伤寒杂病论.txt#L777)　〔185〕本太陽，初得病時，發其汗，汗先出不徹，因轉屬陽明也。傷寒發熱，無汗，嘔不能食，而反汗出濈濈然者，是轉屬…

**Lean 证据**　[`model`](../../formal/MedicalHarness/Studies/SH08A.lean#L37)、[`reversal`](../../formal/MedicalHarness/Studies/SH08A.lean#L39)、[`merged`](../../formal/MedicalHarness/Studies/SH08A.lean#L44)、[`differentGrounds`](../../formal/MedicalHarness/Studies/SH08A.lean#L46)

完整引文、假设和计算结果可按 `SH08A.transfer` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sh08a-stage"></a>

## 同一病程的恶寒与不恶寒能否合为同一时点？

**前提矛盾**　首日已属阳明或仅次日归属均可建模。强合同一时点的正反判断矛盾，分属两病程则可同日并存。

**读法和前提**

- 同病程首日不发热而恶寒，次日恶寒止。身热与发热分记，外证限定在后时点。
- 居中、主土等保留为答者解释。额外把两次观察合一，或将不恶寒扩至首日。

**原文依据**

- [《伤寒论》辨阳明病脉证并治第八 第 182 条 · 第 771 行](../../corpus/伤寒杂病论.txt#L771)　陽明病外證云何？答曰：身熱，汗自出，不惡寒，反惡熱也
- [《伤寒论》辨阳明病脉证并治第八 第 183 条 · 第 773 行](../../corpus/伤寒杂病论.txt#L773)　雖得之一日，惡寒將自罷，即自汗出而惡熱也
- [《伤寒论》辨阳明病脉证并治第八 第 184 条 · 第 775 行](../../corpus/伤寒杂病论.txt#L775)　陽明居中，主土也，萬物所歸，無所復傳，始雖惡寒，二日自止，此為陽明病也

**Lean 证据**　[`two_day_model`](../../formal/MedicalHarness/Temporal.lean#L77)、[`ordered_model`](../../formal/MedicalHarness/Temporal.lean#L90)、[`late_only_model`](../../formal/MedicalHarness/Temporal.lean#L111)、[`same_time_impossible`](../../formal/MedicalHarness/Temporal.lean#L63)、[`different_courses`](../../formal/MedicalHarness/Temporal.lean#L128)、[`two_day_static_conflict`](../../formal/MedicalHarness/Temporal.lean#L86)

完整引文、假设和计算结果可按 `SH08A.stage` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sh08a-sequence"></a>

## 第181条转属解释中哪些中项不能直接省去？

**已证明**　在这条解释链内，单有既往处理不足以替代两个中项。 所列 1 条接续各有完整见证。撤去承接或其中任一项，本条链均不再完整。

**读法和前提**

- 病程中若发汗、若下、若利小便先作选支合组，亡津液与胃中干燥另列。
- 每条分别保存前件、中间解释或判断、追加条件和末句。中间判断只按该段读法接续，不因先后相邻认定因果。

**原文依据**

- [《伤寒论》辨阳明病脉证并治第八 第 181 条 · 第 769 行](../../corpus/伤寒杂病论.txt#L769)　〔181〕問曰：何緣得陽明病？答曰：太陽病，若發汗，若下，若利小便，此亡津液，胃中乾燥，因轉屬陽明。不更衣，內實…

**Lean 证据**　[`ready08A`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L291)、[`fullReading`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L33)、[`complete`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L37)、[`localOnly`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L42)、[`withoutEarlier`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L44)、[`withoutIntermediate`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L49)、[`withoutLater`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L54)

完整引文、假设和计算结果可按 `SH08A.sequence` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sh08a-questions"></a>

## 第 183、184 条起问的恶寒能否一律移到停止以后？

**前提矛盾**　先有、后止的读法有见证。若把问中之恶寒当成停止后同一时点的肯定事实，才得到冲突。

**读法和前提**

- 第 179 条和第 182 条的问句只限定答题对象。第 183、184 条区分问中提到的先前状态和答中所说停止以后的状态。

**原文依据**

- [《伤寒论》辨阳明病脉证并治第八 第 179 条 · 第 765 行](../../corpus/伤寒杂病论.txt#L765)　〔179〕問曰：病有太陽陽明，有正陽陽明，有少陽陽明，何謂也？答曰：太陽陽明者，脾約是也；正陽陽明者，胃家實是也…
- [《伤寒论》辨阳明病脉证并治第八 第 182 条 · 第 771 行](../../corpus/伤寒杂病论.txt#L771)　〔182〕問曰：陽明病外證云何？答曰：身熱，汗自出，不惡寒，反惡熱也。
- [《伤寒论》辨阳明病脉证并治第八 第 183 条 · 第 773 行](../../corpus/伤寒杂病论.txt#L773)　〔183〕問曰：病有得之一日，不發熱而惡寒者，何也？答曰：雖得之一日，惡寒將自罷，即自汗出而惡熱也。
- [《伤寒论》辨阳明病脉证并治第八 第 184 条 · 第 775 行](../../corpus/伤寒杂病论.txt#L775)　〔184〕問曰：惡寒何故自罷？答曰：陽明居中，主土也，萬物所歸，無所復傳，始雖惡寒，二日自止，此為陽明病也。

**Lean 证据**　[`questionModel`](../../formal/MedicalHarness/Studies/Passages.lean#L63)、[`questionCollision`](../../formal/MedicalHarness/Studies/Passages.lean#L64)

完整引文、假设和计算结果可按 `SH08A.questions` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 32 个不同的定理，其中 22 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 9 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [SH00　《伤寒论》总题、宋本分书题及两序](SH00.md)。
