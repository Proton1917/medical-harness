# SH07C　《伤寒论》第 169–178 条

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/SH07C.lean) · [统一数据](../../data/medical-harness.json)

本批 8 个研究问题，已证明 5 项，已反驳 3 项。

[底本第 717–759 行](../../corpus/伤寒杂病论.txt#L717-L759)共 34 个非标题行，本批直接引用其中 34 行。引用行数只供查漏。

本批有分项的正文行 34/34。共 222 个分项，其中 212 项在条件齐备时保留原语气，10 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [SH.723.1](../校读/伤寒论.md#case-sh-723-1) | 若嘔者 | 承太阳少阳合病自下利而兼呕 |
| [SH.728.1](../校读/伤寒论.md#case-sh-728-1) | 生薑（一兩半，一方三兩，切） | 以一两半为主读，三两另列 |
| [SH.749.1](../校读/伤寒论.md#case-sh-749-1) | 表有熱，裏有寒 | 寒读入里的邪气，病性按里热解释，原字不改 |
| [SH.759.1](../校读/伤寒论.md#case-sh-759-1) | 得此脈者，必難治 | 近指不能自还而因而复动的代脉 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

逐组核对所选条件。未提供某组证据只说明当前分支缺依据。方名、方后文字与异文须分别追溯。

<a id="study-sh07c-surface"></a>

## 第170条能否把禁令扩至所有渴欲饮水者？

**已反驳**　即使渴欲饮水，表证资料不同，两支可分别或均不触发。第176条浮滑另论，未由禁用白虎汤推及加人参方。

**读法和前提**

- 以伤寒为域，浮、发热、无汗、表不解并取。另以渴欲饮水和无表证为加人参方的依据。
- 表不解和无表证在同次观察取相反值。未判明时取未知。

**原文依据**

- [《伤寒论》辨太阳病脉证并治下第七 第 170 条 · 第 719 行](../../corpus/伤寒杂病论.txt#L719)　〔170〕傷寒，脈浮，發熱無汗，其表不解，不可與白虎湯；渴欲飲水，無表證者，白虎加人參湯主之。
- [《伤寒论》辨太阳病脉证并治下第七 第 176 条 · 第 749 行](../../corpus/伤寒杂病论.txt#L749)　〔176〕傷寒，脈浮滑，此以表有熱，裏有寒，白虎湯主之。

**Lean 证据**　[`alternatives`](../../formal/MedicalHarness/Studies/SH07C.lean#L82)、[`noOverlap`](../../formal/MedicalHarness/Studies/SH07C.lean#L87)

完整引文、假设和计算结果可按 `SH07C.surface` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sh07c-returning"></a>

## 中止后复动是否等同自行恢复？

**已反驳**　同有中止与复动而自还不同，分别保留结与代的依据。自还未记不作不能自还。

**读法和前提**

- 仅取后两条脉来动而中止、又复动的比较。结支另固定更来小数等条件。自还另记，不以复动替代。

**原文依据**

- [《伤寒论》辨太阳病脉证并治下第七 第 178 条 · 第 759 行](../../corpus/伤寒杂病论.txt#L759)　〔178〕脈按之來緩，時一止復來者，名曰結。又脈來動而中止，更來小數，中有還者反動，名曰結，陰也。脈來動而中止，…

**Lean 证据**　[`distinction`](../../formal/MedicalHarness/Studies/SH07C.lean#L94)

完整引文、假设和计算结果可按 `SH07C.returning` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sh07c-conditions"></a>

## 按本批逐项列出的读法，每支选足条件与逐组删去有何差别？

**已证明**　各支均有满足条件的输入。逐组删去后该支均不触发。结论限于表列条件和各自原句，未证明所有可能读法。

**读法和前提**

- 同一支各组并取，组内任选一项。每项只表示提供该句所需的依据，未提供也不推为反面。
- 每支先取各组首项作为见证，再逐次删去一组。只验此支能否触发，不将禁令、预期或建议当成已发生。
- 并病、合病各守原词。第174条方后另有剂量疑问，第177条方后一名复脉汤只在该方内记录。

**原文依据**

- [《伤寒论》辨太阳病脉证并治下第七 第 169 条 · 第 717 行](../../corpus/伤寒杂病论.txt#L717)　〔169〕傷寒無大熱，口燥渴，心煩，背微惡寒者，白虎加人參湯主之。
- [《伤寒论》辨太阳病脉证并治下第七 第 170 条 · 第 719 行](../../corpus/伤寒杂病论.txt#L719)　〔170〕傷寒，脈浮，發熱無汗，其表不解，不可與白虎湯；渴欲飲水，無表證者，白虎加人參湯主之。
- [《伤寒论》辨太阳病脉证并治下第七 第 171 条 · 第 721 行](../../corpus/伤寒杂病论.txt#L721)　〔171〕太陽少陽并病，心下鞕，頸項強而眩者，當刺大椎、肺俞、肝俞，慎勿下之。

其余引文　[《伤寒论》723 行](../../corpus/伤寒杂病论.txt#L723)、[《伤寒论》731 行](../../corpus/伤寒杂病论.txt#L731)、[《伤寒论》736 行](../../corpus/伤寒杂病论.txt#L736)、[《伤寒论》742–744 行](../../corpus/伤寒杂病论.txt#L742-L744)、[《伤寒论》749 行](../../corpus/伤寒杂病论.txt#L749)、[《伤寒论》754 行](../../corpus/伤寒杂病论.txt#L754)、[《伤寒论》759 行](../../corpus/伤寒杂病论.txt#L759)

共用表另引　[《伤寒论》747 行](../../corpus/伤寒杂病论.txt#L747)

**Lean 证据**　[`branchModels`](../../formal/MedicalHarness/Studies/SH07C.lean#L119)、[`exactTest`](../../formal/MedicalHarness/Studies/SHCore.lean#L22)、[`witness`](../../formal/MedicalHarness/Studies/SHCore.lean#L31)、[`missing`](../../formal/MedicalHarness/Studies/SHCore.lean#L41)、[`table`](../../formal/MedicalHarness/Studies/SHCore.lean#L47)

完整引文、假设和计算结果可按 `SH07C.conditions` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sh07c-formulas"></a>

## 列有“右若干味”的方，逐方列味数与所报是否一致？

**已证明**　本批所列 8 段逐方一致，任删去首味均破坏计数。计数相合不能推出异本、剂量或方证相同。

**读法和前提**

- 只取方题、列药、方后自报味数连续的方段。以各段列药为准，加减、异说及方后另加物不混入。
- 保留各味原量、原制法与方后全文。“各”字的管辖仍按原列回查，不换算剂量。

**原文依据**

- [《伤寒论》辨太阳病脉证并治下第七 第 172 条 · 第 724 行](../../corpus/伤寒杂病论.txt#L724)　黃芩湯方
- [《伤寒论》辨太阳病脉证并治下第七 第 172 条 · 第 725 行](../../corpus/伤寒杂病论.txt#L725)　黃芩（三兩）　芍藥（二兩）　甘草（二兩，炙）　大棗（十二枚，擘）
- [《伤寒论》辨太阳病脉证并治下第七 第 172 条 · 第 726 行](../../corpus/伤寒杂病论.txt#L726)　右四味，以水一斗，煮取三升，去滓，溫服一升，日再、夜一服。

其余引文　[《伤寒论》727–729 行](../../corpus/伤寒杂病论.txt#L727-L729)、[《伤寒论》732–734 行](../../corpus/伤寒杂病论.txt#L732-L734)、[《伤寒论》737–742 行](../../corpus/伤寒杂病论.txt#L737-L742)、[《伤寒论》745–747 行](../../corpus/伤寒杂病论.txt#L745-L747)、[《伤寒论》750–752 行](../../corpus/伤寒杂病论.txt#L750-L752)、[《伤寒论》755–757 行](../../corpus/伤寒杂病论.txt#L755-L757)

**Lean 证据**　[`formulaModels`](../../formal/MedicalHarness/Studies/SH07C.lean#L72)、[`countRule`](../../formal/MedicalHarness/Studies/SHFormulaCore.lean#L21)、[`shortList`](../../formal/MedicalHarness/Studies/SHFormulaCore.lean#L23)

完整引文、假设和计算结果可按 `SH07C.formulas` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sh07c-twomethods"></a>

## 一方二法能否靠一项便况决定去桂或加桂？

**已反驳**　硬且自利、明确不硬且不利分别触发。交叉组合和缺一项均不能在两支间择定，亦无一组同触发两支。

**读法和前提**

- 限定本条风湿病程。大便硬与明确不硬、小便自利与明确不利各有正反值。未记以空值保留。

**原文依据**

- [《伤寒论》辨太阳病脉证并治下第七 第 174 条 · 第 736 行](../../corpus/伤寒杂病论.txt#L736)　〔174〕傷寒八九日，風濕相摶，身體疼煩，不能自轉側，不嘔不渴，脈浮虛而濇者，桂枝附子湯主之。若其人大便鞕，小便…
- [《伤寒论》辨太阳病脉证并治下第七 第 174 条 · 第 742 行](../../corpus/伤寒杂病论.txt#L742)　此本一方二法：以大便鞕、小便自利，去桂也；以大便不鞕、小便不利，當加桂。

**Lean 证据**　[`bothCases`](../../formal/MedicalHarness/Studies/SHMoreSteps.lean#L81)、[`noDouble`](../../formal/MedicalHarness/Studies/SHMoreSteps.lean#L86)

完整引文、假设和计算结果可按 `SH07C.twoMethods` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sh07c-afterword"></a>

## 去桂加白术汤等方后所记的阶段、兼症或例外，逐项撤去会怎样？

**已证明**　所列 9 支各自可满足。任撤一项，单据此支均不再能定其结论。原文用量和服法限于底本校读。

**读法和前提**

- 每条按所在方后文字单独取证，同一行可分多支。全取输入时仅核验给定条件能否支持相应说法。
- 分支内各条件按次序列明。撤去其一后构造两个满足剩余前提的模型，分别保留和不保留结论。不否定其他条文有另外的依据。

**原文依据**

- [《伤寒论》辨太阳病脉证并治下第七 第 174 条 · 第 742 行](../../corpus/伤寒杂病论.txt#L742)　右五味，以水六升，煮取兩升，去滓，分溫三服。初一服，其人身如痹，半日許復服之，三服都盡，其人如冒狀，勿怪。此以附…
- [《伤寒论》辨太阳病脉证并治下第七 第 175 条 · 第 747 行](../../corpus/伤寒杂病论.txt#L747)　右四味，以水六升，煮取三升，去滓，溫服一升，日三服。初取得微汗則解。能食汗止復煩者，將服五合，恐一升多者，宜服六…

**Lean 证据**　[`nonempty07C`](../../formal/MedicalHarness/Studies/SHMoreSteps.lean#L231)、[`exact`](../../formal/MedicalHarness/Studies/SHMoreSteps.lean#L26)、[`full`](../../formal/MedicalHarness/Studies/SHMoreSteps.lean#L36)、[`withdrawal`](../../formal/MedicalHarness/Studies/SHMoreSteps.lean#L41)、[`openAfterWithdrawal`](../../formal/MedicalHarness/Studies/SHMoreSteps.lean#L47)、[`applies_iff`](../../formal/MedicalHarness/Evidence.lean#L18)、[`no_derivation_open`](../../formal/MedicalHarness/Evidence.lean#L43)

完整引文、假设和计算结果可按 `SH07C.afterword` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sh07c-sequence"></a>

## 第172条“若呕”如兼承上句自下利，会多要求什么？

**已证明**　窄读中撤去自下利便失据，不以此排除较宽的读法。 所列 1 条接续各有完整见证。撤去承接或其中任一项，本条链均不再完整。

**读法和前提**

- 这里明确试兼承自下利的窄读，原表另保留只承合病的宽读。
- 每条分别保存前件、中间解释或判断、追加条件和末句。中间判断只按该段读法接续，不因先后相邻认定因果。

**原文依据**

- [《伤寒论》辨太阳病脉证并治下第七 第 172 条 · 第 723 行](../../corpus/伤寒杂病论.txt#L723)　〔172〕太陽與少陽合病，自下利者，與黃芩湯；若嘔者，黃芩加半夏生薑湯主之。

**Lean 证据**　[`ready07C`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L286)、[`fullReading`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L33)、[`complete`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L37)、[`localOnly`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L42)、[`withoutEarlier`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L44)、[`withoutIntermediate`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L49)、[`withoutLater`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L54)

完整引文、假设和计算结果可按 `SH07C.sequence` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sh07c-inherit"></a>

## 黄芩加半夏生姜汤的“若呕”是否兼承“自下利”？

**已证明**　兼承读法恰是只承合病再加自下利。只给呕时两读有别，按校读采用承自下利而兼呕的分支。

**读法和前提**

- 限太阳少阳合病，比较只承合病与兼承自下利。两读均须呕，未给自下利不指明确无下利。

**校读对照**　[SH.723.1](../校读/伤寒论.md#case-sh-723-1)

**原文依据**

- [《伤寒论》辨太阳病脉证并治下第七 第 172 条 · 第 723 行](../../corpus/伤寒杂病论.txt#L723)　〔172〕太陽與少陽合病，自下利者，與黃芩湯；若嘔者，黃芩加半夏生薑湯主之。

**Lean 证据**　[`combined`](../../formal/MedicalHarness/Studies/SHMore.lean#L102)、[`twoScopes`](../../formal/MedicalHarness/Studies/SHMore.lean#L105)

完整引文、假设和计算结果可按 `SH07C.inherit` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 29 个不同的定理，其中 5 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 34 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [SH08B　《伤寒论》第 186–207 条](SH08B.md)。
