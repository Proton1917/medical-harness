# SH08D　《伤寒论》第 221–235 条

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/SH08D.lean) · [统一数据](../../data/medical-harness.json)

本批 5 个研究问题，已证明 4 项，已反驳 1 项。

[底本第 855–893 行](../../corpus/伤寒杂病论.txt#L855-L893)共 25 个非标题行，本批直接引用其中 25 行。引用行数只供查漏。

本批有分项的正文行 25/25。共 104 个分项，其中 100 项在条件齐备时保留原语气，4 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [SH.859.1](../校读/伤寒论.md#case-sh-859-1) | 豬苓湯主之 | 先区分水蓄与汗多致燥的小便少，后者排除 |
| [SH.882.1](../校读/伤寒论.md#case-sh-882-1) | 若土瓜根及大豬膽汁 | 另列可择用的两种导法，本方缺载 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

逐组核对所选条件。未提供某组证据只说明当前分支缺依据。方名、方后文字与异文须分别追溯。

<a id="study-sh08d-omit"></a>

## 呕或不大便缺少一项，还能由第230条推出可与小柴胡汤吗？

**已反驳**　本条五组须齐。撤去呕或不大便均使该条失去依据，也未据此判为禁用。

**读法和前提**

- 以条文为单向依据。依次列阳明病、胁下硬满、不大便、呕、舌上白胎五组，逐项撤去。
- 第229、231条另有条件，未认定第230条为全书必要条件。

**原文依据**

- [《伤寒论》辨阳明病脉证并治第八 第 229 条 · 第 874 行](../../corpus/伤寒杂病论.txt#L874)　〔229〕陽明病，發潮熱，大便溏，小便自可，胸脇滿不去者，與小柴胡湯。
- [《伤寒论》辨阳明病脉证并治第八 第 230 条 · 第 876 行](../../corpus/伤寒杂病论.txt#L876)　〔230〕陽明病，脇下鞕滿，不大便，而嘔，舌上白胎者，可與小柴胡湯。上焦得通，津液得下，胃氣因和，身濈然汗出而解…
- [《伤寒论》辨阳明病脉证并治第八 第 231 条 · 第 878 行](../../corpus/伤寒杂病论.txt#L878)　〔231〕陽明中風，脈弦浮大而短氣，腹都滿，脇下及心痛，久按之氣不通，鼻乾，不得汗，嗜臥，一身及目悉黃，小便難，…

**Lean 证据**　[`fullCase`](../../formal/MedicalHarness/Studies/SH08D.lean#L31)、[`exactConditions`](../../formal/MedicalHarness/Studies/SH08D.lean#L33)、[`everyOmission`](../../formal/MedicalHarness/Studies/SH08D.lean#L45)、[`alternative`](../../formal/MedicalHarness/Studies/SH08D.lean#L47)

完整引文、假设和计算结果可按 `SH08D.omit` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sh08d-conditions"></a>

## 按本批逐项列出的读法，每支选足条件与逐组删去有何差别？

**已证明**　各支均有满足条件的输入。逐组删去后该支均不触发。结论限于表列条件和各自原句，未证明所有可能读法。

**读法和前提**

- 同一支各组并取，组内任选一项。每项只表示提供该句所需的依据，未提供也不推为反面。
- 每支先取各组首项作为见证，再逐次删去一组。只验此支能否触发，不将禁令、预期或建议当成已发生。
- 第221、231条各自保留兼症。第222、223条若字暂取局部条件。第233条土瓜根方已佚，不补组成。

**原文依据**

- [《伤寒论》辨阳明病脉证并治第八 第 221 条 · 第 855 行](../../corpus/伤寒杂病论.txt#L855)　〔221〕陽明病，脈浮而緊，咽燥，口苦，腹滿而喘，發熱汗出，不惡寒，反惡熱，身重。若發汗則躁，心憒憒，反譫語，若…
- [《伤寒论》辨阳明病脉证并治第八 第 222 条 · 第 857 行](../../corpus/伤寒杂病论.txt#L857)　〔222〕若渴欲飲水，口乾舌燥者，白虎加人參湯主之。
- [《伤寒论》辨阳明病脉证并治第八 第 223 条 · 第 859 行](../../corpus/伤寒杂病论.txt#L859)　〔223〕若脈浮，發熱，渴欲飲水，小便不利者，豬苓湯主之。

其余引文　[《伤寒论》864–882 行](../../corpus/伤寒杂病论.txt#L864-L882)、[《伤寒论》886–893 行](../../corpus/伤寒杂病论.txt#L886-L893)

**Lean 证据**　[`branchModels`](../../formal/MedicalHarness/Studies/SH08D.lean#L73)、[`exactTest`](../../formal/MedicalHarness/Studies/SHCore.lean#L22)、[`witness`](../../formal/MedicalHarness/Studies/SHCore.lean#L31)、[`missing`](../../formal/MedicalHarness/Studies/SHCore.lean#L41)、[`table`](../../formal/MedicalHarness/Studies/SHCore.lean#L47)

完整引文、假设和计算结果可按 `SH08D.conditions` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sh08d-formulas"></a>

## 列有“右若干味”的方，逐方列味数与所报是否一致？

**已证明**　本批所列 2 段逐方一致，任删去首味均破坏计数。计数相合不能推出异本、剂量或方证相同。

**读法和前提**

- 只取方题、列药、方后自报味数连续的方段。以各段列药为准，加减、异说及方后另加物不混入。
- 保留各味原量、原制法与方后全文。“各”字的管辖仍按原列回查，不换算剂量。

**原文依据**

- [《伤寒论》辨阳明病脉证并治第八 第 223 条 · 第 860 行](../../corpus/伤寒杂病论.txt#L860)　豬苓湯方
- [《伤寒论》辨阳明病脉证并治第八 第 223 条 · 第 861 行](../../corpus/伤寒杂病论.txt#L861)　豬苓（去皮）　茯苓　澤瀉　阿膠　滑石（碎，各一兩）
- [《伤寒论》辨阳明病脉证并治第八 第 223 条 · 第 862 行](../../corpus/伤寒杂病论.txt#L862)　右五味，以水四升，先煮四味，取二升，去滓，內阿膠烊消，溫服七合，日三服。

其余引文　[《伤寒论》883–885 行](../../corpus/伤寒杂病论.txt#L883-L885)

**Lean 证据**　[`formulaModels`](../../formal/MedicalHarness/Studies/SH08D.lean#L22)、[`countRule`](../../formal/MedicalHarness/Studies/SHFormulaCore.lean#L21)、[`shortList`](../../formal/MedicalHarness/Studies/SHFormulaCore.lean#L23)

完整引文、假设和计算结果可按 `SH08D.formulas` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sh08d-sequence"></a>

## 猪苓汤禁令与小柴胡汤汗出而解分别经过哪些解释？

**已证明**　第230条可与和身汗出而解分别列位，未由许可直接认定结局。 所列 2 条接续各有完整见证。撤去承接或其中任一项，本条链均不再完整。

**读法和前提**

- 胃燥与再利小便取原文解释。上焦通、津液下、胃气和各列后层根据。
- 每条分别保存前件、中间解释或判断、追加条件和末句。中间判断只按该段读法接续，不因先后相邻认定因果。

**原文依据**

- [《伤寒论》辨阳明病脉证并治第八 第 224 条 · 第 864 行](../../corpus/伤寒杂病论.txt#L864)　〔224〕陽明病，汗出多而渴者，不可與豬苓湯，以汗多胃中燥，豬苓湯復利其小便故也。
- [《伤寒论》辨阳明病脉证并治第八 第 230 条 · 第 876 行](../../corpus/伤寒杂病论.txt#L876)　〔230〕陽明病，脇下鞕滿，不大便，而嘔，舌上白胎者，可與小柴胡湯。上焦得通，津液得下，胃氣因和，身濈然汗出而解…

**Lean 证据**　[`ready08D`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L312)、[`fullReading`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L33)、[`complete`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L37)、[`localOnly`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L42)、[`withoutEarlier`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L44)、[`withoutIntermediate`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L49)、[`withoutLater`](../../formal/MedicalHarness/Studies/SHMoreChains.lean#L54)

完整引文、假设和计算结果可按 `SH08D.sequence` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sh08d-pig"></a>

## 猪苓汤主之与不可与猪苓汤是否存在条件交集？

**已证明**　浮、热、渴、欲饮水、小便不利和汗多齐备时两支都有依据，撤去汗多或脉浮分别只剩一侧。只有附加许可正反的读法才矛盾。

**读法和前提**

- 暂让第223条若字只承阳明病。渴欲饮水暂拆为渴和欲饮水，两句的渴按同一观察。
- 先比较条件，再试把主之与不可与强作同一时点许可的正反事实。

**原文依据**

- [《伤寒论》辨阳明病脉证并治第八 第 223 条 · 第 859 行](../../corpus/伤寒杂病论.txt#L859)　〔223〕若脈浮，發熱，渴欲飲水，小便不利者，豬苓湯主之。
- [《伤寒论》辨阳明病脉证并治第八 第 224 条 · 第 864 行](../../corpus/伤寒杂病论.txt#L864)　〔224〕陽明病，汗出多而渴者，不可與豬苓湯，以汗多胃中燥，豬苓湯復利其小便故也。

**Lean 证据**　[`drinkModels`](../../formal/MedicalHarness/Studies/SHMore.lean#L85)、[`overlap`](../../formal/MedicalHarness/Studies/SHMore.lean#L90)、[`conflictPig`](../../formal/MedicalHarness/Studies/SHMore.lean#L94)

完整引文、假设和计算结果可按 `SH08D.pig` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 22 个不同的定理，其中 5 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 25 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [SH08E　《伤寒论》第 236–262 条](SH08E.md)。
