# JG17B　《金匮要略》17.24–17.47 及附方

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/JG17B.lean) · [统一数据](../../data/medical-harness.json)

本批 4 个研究问题，已证明 2 项，已反驳 1 项，前提不足 1 项。

[底本第 2673–2750 行](../../corpus/伤寒杂病论.txt#L2673-L2750)共 53 个非标题行，本批直接引用其中 53 行。引用行数只供查漏。

本批有分项的正文行 53/53。共 222 个分项，其中 210 项在条件齐备时保留原语气，12 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [JG.2677.reading](../校读/金匮要略.md#case-jg-2677-reading) | 少陰負趺陽 | 少阴负于趺阳，顺另起一支 |
| [JG.2723.reading](../校读/金匮要略.md#case-jg-2723-reading) | 黃連（三兩，黃柏三兩） | 黄连、黄柏各三两，共四味 |
| [JG.2736.reading](../校读/金匮要略.md#case-jg-2736-reading) | 下利肺痛 | 依底本取肺痛，腹痛保留为校疑 |
| [JG.2741.reading](../校读/金匮要略.md#case-jg-2741-reading) | 氣利 | 按气与便俱失释 |
| [JG.2749.reading](../校读/金匮要略.md#case-jg-2749-reading) | 人參（三兩乾薑三兩） | 人参、干姜分别计，共六味 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、校语、附方及回指按来源区分。缺少配伍或组成记录时保留未知，不从同名方补写内容。

<a id="study-jg17b-branches"></a>

## 〔17.24–17.47〕下利清谷、禁攻表与汗出后果如何分开，何时才有温里攻表的先后？

**已证明**　下利清谷本身只据〔17.33〕触发禁攻表，有汗出才接胀满。另见里寒外热、汗出而厥有〔17.45〕支。〔17.36〕的先后只给下利、腹胀满、身体疼痛同见者。

**读法和前提**

- 下利清谷另作限定。攻表、发汗实施、汗出所见不预设等价。〔17.34〕解与〔17.33〕胀满不强定同一时点。
- 〔17.29〕今自愈作预期，不差作后来条件。〔17.35〕晬时承前，手足温不省。
- 〔17.36〕以严格先后表示温里、攻表。下利气与气利分记。方后、疑非仲景方和附方分层。
- 各支独立检验明文条件，未记不等于否定。表中预后和方治只表示本段文献判断。

**原文依据**

- [《金匮要略》呕吐哕下利病脉证治第十七 第 17.24 条 · 第 2673 行](../../corpus/伤寒杂病论.txt#L2673)　〔17.24〕夫六腑氣絕於外者，手足寒、上氣、腳縮；五臟氣絕於內者，利不禁，下甚者，手足不仁。
- [《金匮要略》呕吐哕下利病脉证治第十七 第 17.25 条 · 第 2675 行](../../corpus/伤寒杂病论.txt#L2675)　〔17.25〕下利脈沉弦者、下重；脈大者、為未止；脈微弱數者、為欲自止，雖發熱不死。
- [《金匮要略》呕吐哕下利病脉证治第十七 第 17.26 条 · 第 2677 行](../../corpus/伤寒杂病论.txt#L2677)　〔17.26〕下利，手足厥冷，無脈者，灸之不溫。若脈不還，反微喘者、死。少陰負趺陽者，為順也。

其余引文　[《金匮要略》2679–2750 行](../../corpus/伤寒杂病论.txt#L2679-L2750)

**Lean 证据**　[`compatible`](../../formal/MedicalHarness/Studies/JG17B.lean#L121)、[`per_branch`](../../formal/MedicalHarness/Studies/JG17B.lean#L122)、[`comparisons`](../../formal/MedicalHarness/Studies/JG17B.lean#L124)、[`exact_select`](../../formal/MedicalHarness/Studies/JGCore.lean#L25)、[`exact_support`](../../formal/MedicalHarness/Studies/JGCore.lean#L65)、[`withdraw`](../../formal/MedicalHarness/Studies/JGCore.lean#L36)、[`histories`](../../formal/MedicalHarness/Studies/JG17B.lean#L146)、[`consequence`](../../formal/MedicalHarness/Studies/JG17B.lean#L154)、[`priority`](../../formal/MedicalHarness/Studies/JG17B.lean#L156)

完整引文、假设和计算结果可按 `JG17B.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-jg17b-contrast"></a>

## 〔17.33〕知禁攻表是否足以判定已发汗或已经汗出？

**前提不足**　同样有禁令，可未发汗且无汗出，也可发汗后汗出，或未施发汗而有汗出。后两例都满足汗出后的胀满判断。

**读法和前提**

- 下利清谷另作限定。攻表、发汗实施、汗出所见不预设等价。〔17.34〕解与〔17.33〕胀满不强定同一时点。
- 〔17.29〕今自愈作预期，不差作后来条件。〔17.35〕晬时承前，手足温不省。
- 〔17.36〕以严格先后表示温里、攻表。下利气与气利分记。方后、疑非仲景方和附方分层。
- 各支独立检验明文条件，未记不等于否定。表中预后和方治只表示本段文献判断。

**原文依据**

- [《金匮要略》呕吐哕下利病脉证治第十七 第 17.33 条 · 第 2691 行](../../corpus/伤寒杂病论.txt#L2691)　〔17.33〕下利清穀，不可攻其表，汗出必脹滿。
- [《金匮要略》呕吐哕下利病脉证治第十七 第 17.34 条 · 第 2693 行](../../corpus/伤寒杂病论.txt#L2693)　〔17.34〕下利，脈沉而遲，其人面少赤，身有微熱，下利清穀者，必鬱冒，汗出而解，病人必微熱。所以然者，其面戴陽…
- [《金匮要略》呕吐哕下利病脉证治第十七 第 17.45 条 · 第 2731 行](../../corpus/伤寒杂病论.txt#L2731)　〔17.45〕下利清穀，裏寒外熱，汗出而厥者，通脈四逆湯主之。

**Lean 证据**　[`compatible`](../../formal/MedicalHarness/Studies/JG17B.lean#L121)、[`comparisons`](../../formal/MedicalHarness/Studies/JG17B.lean#L124)、[`histories`](../../formal/MedicalHarness/Studies/JG17B.lean#L146)、[`consequence`](../../formal/MedicalHarness/Studies/JG17B.lean#L154)

完整引文、假设和计算结果可按 `JG17B.contrast` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-jg17b-formulae"></a>

## 本批哪些方另有名录，哪些位置只有回指、另说或条件？原列数能否复核？

**已证明**　列有 9 处方文名录。按所列分读，9 处与明载数吻合，0 处未另记总数，2 处保留另一种计数。另列 6 处指代、异说或缺载记录，6 个条件或层次分支。

**读法和前提**

- 每个方题单独定位。仅数该处基本名录，方后另提、异本、附说不自动加进名录。题下若未明写味数，计数吻合栏留空。
- 古制与夹注保留原字。共用量词按一开始的首末序位标出，修治语仍归所在片段。分读有疑的另列备选计数。回指只列候选行，不替换本条条件。
- 方后分支只核对所取条件和文字层次。涉及方文的叙述仅供校读，不作现代处方、剂量换算或疗效结论。
- 白头翁汤括内黄柏与外台黄芩汤括内干姜为候选分读。四逆汤及附方小承气汤各自回指。

**原文依据**

- [《金匮要略》呕吐哕下利病脉证治第十七 第 17.36 条 · 第 2697 行](../../corpus/伤寒杂病论.txt#L2697)　〔17.36〕下利腹脹滿，身體疼痛者，先溫其裏，乃攻其表。溫裏宜四逆湯，攻表宜桂枝湯。
- [《金匮要略》呕吐哕下利病脉证治第十七 第 17.36 条 · 第 2699 行](../../corpus/伤寒杂病论.txt#L2699)　桂枝湯方：
- [《金匮要略》呕吐哕下利病脉证治第十七 第 17.36 条 · 第 2700 行](../../corpus/伤寒杂病论.txt#L2700)　桂枝（三兩，去皮）　芍藥（三兩）　甘草（二兩，炙）　生薑（三兩）　大棗（十二枚）

其余引文　[《金匮要略》2698 行](../../corpus/伤寒杂病论.txt#L2698)、[《金匮要略》2701–2744 行](../../corpus/伤寒杂病论.txt#L2701-L2744)、[《金匮要略》2747–2750 行](../../corpus/伤寒杂病论.txt#L2747-L2750)

**Lean 证据**　[`recorded`](../../formal/MedicalHarness/Studies/JGMoreCore.lean#L40)、[`noCount`](../../formal/MedicalHarness/Studies/JGMoreCore.lean#L44)、[`omission`](../../formal/MedicalHarness/Studies/JGMoreCore.lean#L47)、[`countRule`](../../formal/MedicalHarness/Studies/SHFormulaCore.lean#L21)、[`shortList`](../../formal/MedicalHarness/Studies/SHFormulaCore.lean#L23)、[`witness`](../../formal/MedicalHarness/Studies/JGCore.lean#L29)、[`withdraw`](../../formal/MedicalHarness/Studies/JGCore.lean#L36)、[`exact_select`](../../formal/MedicalHarness/Studies/JGCore.lean#L25)、[`compareJG17B`](../../formal/MedicalHarness/Studies/JGMoreRows.lean#L1696)、[`rulesJG17B`](../../formal/MedicalHarness/Studies/JGMoreNotes.lean#L331)

完整引文、假设和计算结果可按 `JG17B.formulae` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-jg17b-samepost"></a>

## 两处桂枝汤同名且所列五味原字相同，能否据此认定方后文字也相同？

**已反驳**　两处药名与紧接的量词、夹注相同。下利篇桂枝汤另述汗出病瘥等条件，不能把这些字当作寒疝篇该方的原载文字。

**读法和前提**

- 名录比较逐项保留原字和次序。方后文字另按所在篇比较。

**原文依据**

- [《金匮要略》腹满寒疝宿食病脉证治第十 第 10.19 条 · 第 2085 行](../../corpus/伤寒杂病论.txt#L2085)　桂枝湯方：
- [《金匮要略》腹满寒疝宿食病脉证治第十 第 10.19 条 · 第 2086 行](../../corpus/伤寒杂病论.txt#L2086)　桂枝（三兩，去皮）　芍藥（三兩）　甘草（二兩，炙）　生薑（三兩）　大棗（十二枚）
- [《金匮要略》腹满寒疝宿食病脉证治第十 第 10.19 条 · 第 2087 行](../../corpus/伤寒杂病论.txt#L2087)　右五味，銼，以水七升，微火煮取三升，去滓。

其余引文　[《金匮要略》2697 行](../../corpus/伤寒杂病论.txt#L2697)、[《金匮要略》2699–2701 行](../../corpus/伤寒杂病论.txt#L2699-L2701)

**Lean 证据**　[`compareJG10`](../../formal/MedicalHarness/Studies/JGMoreRows.lean#L1004)、[`compareJG17B`](../../formal/MedicalHarness/Studies/JGMoreRows.lean#L1696)、[`guizhi`](../../formal/MedicalHarness/Studies/JGMore.lean#L72)

完整引文、假设和计算结果可按 `JG17B.samePost` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 19 个不同的定理，其中 5 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 57 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [JG18　《金匮要略》第 18 篇 18.1–18.8](JG18.md)。
