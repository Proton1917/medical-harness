# JG02A　《金匮要略》第 2 篇 2.1–2.13

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/JG02A.lean) · [统一数据](../../data/medical-harness.json)

本批 2 个研究问题，已证明 2 项。

[底本第 1540–1575 行](../../corpus/伤寒杂病论.txt#L1540-L1575)共 22 个非标题行，本批直接引用其中 22 行。引用行数只供查漏。

本批有分项的正文行 22/22。共 110 个分项，其中 106 项在条件齐备时保留原语气，4 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [JGA.1554.1](../校读/金匮要略.md#case-jga-1554-1) | 其脈如蛇 | 依正文如蛇，按伏而曲读 |
| [JGA.1556.1](../校读/金匮要略.md#case-jga-1556-1) | 暴腹脹大者 | 保留欲解，脉如故反伏弦则仍属痉 |
| [JGA.1562.1](../校读/金匮要略.md#case-jga-1562-1) | 𠘧𠘧然 | 颈背强而俯仰不自如 |
| [JGA.1572.1](../校读/金匮要略.md#case-jga-1572-1) | 痙為病 | 依正文痉病兼下文具体证候 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、校语、附方及回指按来源区分。缺少配伍或组成记录时保留未知，不从同名方补写内容。

<a id="study-jg02a-branches"></a>

## 太阳病发热时，无汗和汗出各还需哪项条件才符合刚柔之名？

**已证明**　四项齐备各触发一支，交换寒证后均不触发。欲作与已成分开，方后啜粥条件各异。方量与制法留原文，未作剂量换算。

**读法和前提**

- 反恶寒与不恶寒按同次明确相反记录处理。汗出与发汗分开。
- 底本作刚痉、柔痉，保留与《伤寒论》第四篇刚痓、柔痓的字形差别，不承接该篇校语。
- 各分支只检验所列明文条件，缺项不作否定，触发只表示本文有相应判断。

**原文依据**

- [《金匮要略》痉湿暍病脉证并治第二 第 2.1 条 · 第 1542 行](../../corpus/伤寒杂病论.txt#L1542)　〔2.1〕太陽病，發熱無汗，反惡寒者，名曰剛痙。
- [《金匮要略》痉湿暍病脉证并治第二 第 2.2 条 · 第 1544 行](../../corpus/伤寒杂病论.txt#L1544)　〔2.2〕太陽病，發熱汗出，而不惡寒，名曰柔痙。
- [《金匮要略》痉湿暍病脉证并治第二 第 2.3 条 · 第 1546 行](../../corpus/伤寒杂病论.txt#L1546)　〔2.3〕太陽病，發熱，脈沉而細者，名曰痙，為難治。

其余引文　[《金匮要略》1548–1575 行](../../corpus/伤寒杂病论.txt#L1548-L1575)

**Lean 证据**　[`compatible`](../../formal/MedicalHarness/Studies/JG02A.lean#L69)、[`per_branch`](../../formal/MedicalHarness/Studies/JG02A.lean#L70)、[`comparisons`](../../formal/MedicalHarness/Studies/JG02A.lean#L72)、[`exact_select`](../../formal/MedicalHarness/Studies/JGCore.lean#L25)、[`exact_support`](../../formal/MedicalHarness/Studies/JGCore.lean#L65)、[`withdraw`](../../formal/MedicalHarness/Studies/JGCore.lean#L36)、[`examples`](../../formal/MedicalHarness/Studies/JG02A.lean#L85)、[`exclusive`](../../formal/MedicalHarness/Studies/JG02A.lean#L88)、[`mismatch`](../../formal/MedicalHarness/Studies/JG02A.lean#L91)

完整引文、假设和计算结果可按 `JG02A.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-jg02a-formulae"></a>

## 本批哪些方另有名录，哪些位置只有回指、另说或条件？原列数能否复核？

**已证明**　列有 3 处方文名录。按所列分读，3 处与明载数吻合，0 处未另记总数，0 处保留另一种计数。另列 1 处指代、异说或缺载记录，3 个条件或层次分支。

**读法和前提**

- 每个方题单独定位。仅数该处基本名录，方后另提、异本、附说不自动加进名录。题下若未明写味数，计数吻合栏留空。
- 古制与夹注保留原字。共用量词按一开始的首末序位标出，修治语仍归所在片段。分读有疑的另列备选计数。回指只列候选行，不替换本条条件。
- 方后分支只核对所取条件和文字层次。涉及方文的叙述仅供校读，不作现代处方、剂量换算或疗效结论。
- 葛根汤余法的回指不等于组成相同。

**原文依据**

- [《金匮要略》痉湿暍病脉证并治第二 第 2.11 条 · 第 1562 行](../../corpus/伤寒杂病论.txt#L1562)　〔2.11〕太陽病，其證備，身體強，𠘧𠘧然，脈反沉遲，此為痙，栝蔞桂枝湯主之。
- [《金匮要略》痉湿暍病脉证并治第二 第 2.11 条 · 第 1563 行](../../corpus/伤寒杂病论.txt#L1563)　栝蔞桂枝湯方：
- [《金匮要略》痉湿暍病脉证并治第二 第 2.11 条 · 第 1564 行](../../corpus/伤寒杂病论.txt#L1564)　栝蔞根（二兩）　桂枝（三兩）　芍藥（三兩）　甘草（二兩）　生薑（三兩）　大棗（十二枚）

其余引文　[《金匮要略》1565–1575 行](../../corpus/伤寒杂病论.txt#L1565-L1575)

**Lean 证据**　[`recorded`](../../formal/MedicalHarness/Studies/JGMoreCore.lean#L40)、[`noCount`](../../formal/MedicalHarness/Studies/JGMoreCore.lean#L44)、[`omission`](../../formal/MedicalHarness/Studies/JGMoreCore.lean#L47)、[`countRule`](../../formal/MedicalHarness/Studies/SHFormulaCore.lean#L21)、[`shortList`](../../formal/MedicalHarness/Studies/SHFormulaCore.lean#L23)、[`witness`](../../formal/MedicalHarness/Studies/JGCore.lean#L29)、[`withdraw`](../../formal/MedicalHarness/Studies/JGCore.lean#L36)、[`exact_select`](../../formal/MedicalHarness/Studies/JGCore.lean#L25)、[`compareJG02A`](../../formal/MedicalHarness/Studies/JGMoreRows.lean#L47)、[`rulesJG02A`](../../formal/MedicalHarness/Studies/JGMoreNotes.lean#L25)

完整引文、假设和计算结果可按 `JG02A.formulae` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 17 个不同的定理，其中 6 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 22 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [JG02B　《金匮要略》2.14–2.27 及篇末](JG02B.md)。
