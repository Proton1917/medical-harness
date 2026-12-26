# SH08E　《伤寒论》第 236–262 条

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/SH08E.lean) · [统一数据](../../data/medical-harness.json)

本批 5 个研究问题，已证明 4 项，前提矛盾 1 项。

[底本第 895–962 行](../../corpus/伤寒杂病论.txt#L895-L962)共 42 个非标题行，本批直接引用其中 42 行。引用行数只供查漏。

本批有分项的正文行 42/42。共 209 个分项，其中 202 项在条件齐备时保留原语气，7 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [SH.895.1](../校读/伤寒论.md#case-sh-895-1) | 發熱汗出者 | 前支取身汗出，后支为但头汗身无汗 |
| [SH.934.1](../校读/伤寒论.md#case-sh-934-1) | 至六日，與承氣湯一升 | 承前小承气汤，原文仍记承气汤一升 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

逐组核对所选条件。未提供某组证据只说明当前分支缺依据。方名、方后文字与异文须分别追溯。

<a id="study-sh08e-yellow"></a>

## 第236条前句汗出若包括仅头汗，会怎样？

**前提矛盾**　窄读两支不能同触发。宽读在这组额外假设下同时要求发黄与不发黄，导致矛盾。

**读法和前提**

- 限定阳明病。前句要求发热，窄读取身汗，宽读也收头汗。后句另取但头汗、身无汗、齐颈而还、小便不利、渴引水浆。
- 在后支加入发热，另将不能发黄与必发黄解释为同一时段同一判断的正反。

**原文依据**

- [《伤寒论》辨阳明病脉证并治第八 第 236 条 · 第 895 行](../../corpus/伤寒杂病论.txt#L895)　〔236〕陽明病，發熱汗出者，此為熱越，不能發黃也；但頭汗出，身無汗，劑頸而還，小便不利，渴引水漿者，此為瘀熱在…

**Lean 证据**　[`examples`](../../formal/MedicalHarness/Studies/SH08E.lean#L56)、[`compatible`](../../formal/MedicalHarness/Studies/SH08E.lean#L60)、[`widen`](../../formal/MedicalHarness/Studies/SH08E.lean#L64)、[`collision`](../../formal/MedicalHarness/Studies/SH08E.lean#L66)

完整引文、假设和计算结果可按 `SH08E.yellow` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sh08e-conditions"></a>

## 按本批逐项列出的读法，每支选足条件与逐组删去有何差别？

**已证明**　各支均有满足条件的输入。逐组删去后该支均不触发。结论限于表列条件和各自原句，未证明所有可能读法。

**读法和前提**

- 同一支各组并取，组内任选一项。每项只表示提供该句所需的依据，未提供也不推为反面。
- 每支先取各组首项作为见证，再逐次删去一组。只验此支能否触发，不将禁令、预期或建议当成已发生。
- 发黄诸条不按同一病因合并。第244条后段和第251条服量及先后未逐句展开。

**原文依据**

- [《伤寒论》辨阳明病脉证并治第八 第 236 条 · 第 895 行](../../corpus/伤寒杂病论.txt#L895)　〔236〕陽明病，發熱汗出者，此為熱越，不能發黃也；但頭汗出，身無汗，劑頸而還，小便不利，渴引水漿者，此為瘀熱在…
- [《伤寒论》辨阳明病脉证并治第八 第 237 条 · 第 900 行](../../corpus/伤寒杂病论.txt#L900)　〔237〕陽明證，其人喜忘者，必有畜血。所以然者，本有久瘀血，故令喜忘，屎雖鞕，大便反易，其色必黑者，宜抵當湯下…
- [《伤寒论》辨阳明病脉证并治第八 第 238 条 · 第 902 行](../../corpus/伤寒杂病论.txt#L902)　〔238〕陽明病，下之，心中懊憹而煩，胃中有燥屎者，可攻。腹微滿，初頭鞕，後必溏，不可攻之。若有燥屎者，宜大承氣…

其余引文　[《伤寒论》904–912 行](../../corpus/伤寒杂病论.txt#L904-L912)、[《伤寒论》917–923 行](../../corpus/伤寒杂病论.txt#L917-L923)、[《伤寒论》928–954 行](../../corpus/伤寒杂病论.txt#L928-L954)、[《伤寒论》959 行](../../corpus/伤寒杂病论.txt#L959)

**Lean 证据**　[`branchModels`](../../formal/MedicalHarness/Studies/SH08E.lean#L113)、[`exactTest`](../../formal/MedicalHarness/Studies/SHCore.lean#L22)、[`witness`](../../formal/MedicalHarness/Studies/SHCore.lean#L31)、[`missing`](../../formal/MedicalHarness/Studies/SHCore.lean#L41)、[`table`](../../formal/MedicalHarness/Studies/SHCore.lean#L47)

完整引文、假设和计算结果可按 `SH08E.conditions` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sh08e-formulas"></a>

## 列有“右若干味”的方，逐方列味数与所报是否一致？

**已证明**　本批所列 5 段逐方一致，任删去首味均破坏计数。计数相合不能推出异本、剂量或方证相同。

**读法和前提**

- 只取方题、列药、方后自报味数连续的方段。以各段列药为准，加减、异说及方后另加物不混入。
- 保留各味原量、原制法与方后全文。“各”字的管辖仍按原列回查，不换算剂量。

**原文依据**

- [《伤寒论》辨阳明病脉证并治第八 第 236 条 · 第 896 行](../../corpus/伤寒杂病论.txt#L896)　茵陳蒿湯方
- [《伤寒论》辨阳明病脉证并治第八 第 236 条 · 第 897 行](../../corpus/伤寒杂病论.txt#L897)　茵陳蒿（六兩）　梔子（十四枚，擘）　大黃（二兩，去皮）
- [《伤寒论》辨阳明病脉证并治第八 第 236 条 · 第 898 行](../../corpus/伤寒杂病论.txt#L898)　右三味，以水一斗二升，先煮茵陳，減六升，內二味，煮取三升，去滓，分三服。小便當利，尿如皂莢汁狀，色正赤，一宿腹減…

其余引文　[《伤寒论》913–915 行](../../corpus/伤寒杂病论.txt#L913-L915)、[《伤寒论》924–926 行](../../corpus/伤寒杂病论.txt#L924-L926)、[《伤寒论》955–957 行](../../corpus/伤寒杂病论.txt#L955-L957)、[《伤寒论》960–962 行](../../corpus/伤寒杂病论.txt#L960-L962)

**Lean 证据**　[`formulaModels`](../../formal/MedicalHarness/Studies/SH08E.lean#L46)、[`countRule`](../../formal/MedicalHarness/Studies/SHFormulaCore.lean#L21)、[`shortList`](../../formal/MedicalHarness/Studies/SHFormulaCore.lean#L23)

完整引文、假设和计算结果可按 `SH08E.formulas` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sh08e-afterword"></a>

## 茵陈蒿汤等方后所记的阶段、兼症或例外，逐项撤去会怎样？

**已证明**　所列 3 支各自可满足。任撤一项，单据此支均不再能定其结论。原文用量和服法限于底本校读。

**读法和前提**

- 每条按所在方后文字单独取证，同一行可分多支。全取输入时仅核验给定条件能否支持相应说法。
- 分支内各条件按次序列明。撤去其一后构造两个满足剩余前提的模型，分别保留和不保留结论。不否定其他条文有另外的依据。

**原文依据**

- [《伤寒论》辨阳明病脉证并治第八 第 236 条 · 第 898 行](../../corpus/伤寒杂病论.txt#L898)　右三味，以水一斗二升，先煮茵陳，減六升，內二味，煮取三升，去滓，分三服。小便當利，尿如皂莢汁狀，色正赤，一宿腹減…
- [《伤寒论》辨阳明病脉证并治第八 第 247 条 · 第 926 行](../../corpus/伤寒杂病论.txt#L926)　右六味，蜜和丸，如梧桐子大，飲服十丸，日三服，漸加，以知為度。

**Lean 证据**　[`nonempty08E`](../../formal/MedicalHarness/Studies/SHMoreSteps.lean#L246)、[`exact`](../../formal/MedicalHarness/Studies/SHMoreSteps.lean#L26)、[`full`](../../formal/MedicalHarness/Studies/SHMoreSteps.lean#L36)、[`withdrawal`](../../formal/MedicalHarness/Studies/SHMoreSteps.lean#L41)、[`openAfterWithdrawal`](../../formal/MedicalHarness/Studies/SHMoreSteps.lean#L47)、[`applies_iff`](../../formal/MedicalHarness/Evidence.lean#L18)、[`no_derivation_open`](../../formal/MedicalHarness/Evidence.lean#L43)

完整引文、假设和计算结果可按 `SH08E.afterword` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sh08e-sequence"></a>

## 日序和便况怎样限制转归判断？

**已证明**　第251条六日承气汤未补成特定大小方。初硬后溏与屎定硬分开。 所列 5 条接续各有完整见证。撤去承接或其中任一项，本条链均不再完整。

**读法和前提**

- 只列第244、251、257条等的后段。二三日、四五日和至六日分别保存。
- 每条分别保存前件、中间解释或判断、追加条件和末句。中间判断只按该段读法接续，不因先后相邻认定因果。

**原文依据**

- [《伤寒论》辨阳明病脉证并治第八 第 237 条 · 第 900 行](../../corpus/伤寒杂病论.txt#L900)　〔237〕陽明證，其人喜忘者，必有畜血。所以然者，本有久瘀血，故令喜忘，屎雖鞕，大便反易，其色必黑者，宜抵當湯下…
- [《伤寒论》辨阳明病脉证并治第八 第 244 条 · 第 917 行](../../corpus/伤寒杂病论.txt#L917)　〔244〕太陽病，寸緩、關浮、尺弱，其人發熱汗出，復惡寒，不嘔，但心下痞者，此以醫下之也。如其不下者，病人不惡寒…
- [《伤寒论》辨阳明病脉证并治第八 第 251 条 · 第 934 行](../../corpus/伤寒杂病论.txt#L934)　〔251〕得病二三日，脈弱，無太陽柴胡證，煩躁，心下鞕，至四五日，雖能食，以小承氣湯少少與，微和之，令小安。至六…
- [《伤寒论》辨阳明病脉证并治第八 第 257 条 · 第 946 行](../../corpus/伤寒杂病论.txt#L946)　〔257〕病人無表裏證，發熱七八日，雖脈浮數者，可下之。假令已下，脈數不解，合熱則消穀善飢，至六七日，不大便者，…

**Lean 证据**　[`ready08E`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L321)、[`fullReading`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L33)、[`complete`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L37)、[`localOnly`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L42)、[`withoutEarlier`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L44)、[`withoutIntermediate`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L49)、[`withoutLater`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L54)

完整引文、假设和计算结果可按 `SH08E.sequence` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 26 个不同的定理，其中 4 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 42 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [SH09　《伤寒论》第 9 篇第 263–272 条](SH09.md)。
