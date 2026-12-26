# JG17A　《金匮要略》第 17 篇 17.1–17.23

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/JG17A.lean) · [统一数据](../../data/medical-harness.json)

本批 3 个研究问题，已证明 2 项，已反驳 1 项。

[底本第 2581–2671 行](../../corpus/伤寒杂病论.txt#L2581-L2671)共 67 个非标题行，本批直接引用其中 67 行。引用行数只供查漏。

本批有分项的正文行 67/67。共 308 个分项，其中 294 项在条件齐备时保留原语气，14 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [JG.2585.reading](../校读/金匮要略.md#case-jg-2585-reading) | 先嘔卻渴 | 却读为随后，另段本渴今不渴单列支饮 |
| [JG.2601.reading](../校读/金匮要略.md#case-jg-2601-reading) | 吳茱萸（一升，人參三兩） | 括内人参三两另立一项，合四味 |
| [JG.2618.reading](../校读/金匮要略.md#case-jg-2618-reading) | 後思水者 | 前句先吐后思水，后句按与水后仍呕且有饮释 |
| [JG.2663.reading](../校读/金匮要略.md#case-jg-2663-reading) | 乾嘔、噦，若手足厥 | 按呕哕兼厥的合见证读，若字引入手足厥 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、校语、附方及回指按来源区分。缺少配伍或组成记录时保留未知，不从同名方补写内容。

<a id="study-jg17a-branches"></a>

## 〔17.1–17.23〕不可治呕、欲吐不可下、同方异证和停服条件如何区别？

**已证明**　呕家合有痈脓才据首条得禁治呕。茱萸汤两支均有独立前提。〔17.22〕仅干呕兼厥在分读可入、并读不入。呕止停后服只系于本方。

**读法和前提**

- 〔17.1〕后脓尽指同一呕家病程的后时点。〔17.6〕欲吐单列。先呕后渴与先渴后呕不互代。
- 〔17.13〕后句按与水后仍呕且有饮读。〔17.19〕兼主另列，〔17.22〕手足厥保留，两种读法分别要求干呕与哕同见或其一。
- 方后、千金、外台与正文分层，方题“豬”与本条“猪”均照引。
- 各支独立检验明文条件，未记不等于否定。表中预后和方治只表示本段文献判断。

**原文依据**

- [《金匮要略》呕吐哕下利病脉证治第十七 · 第 2581 行](../../corpus/伤寒杂病论.txt#L2581)　嘔吐噦下利病脈證治第十七
- [《金匮要略》呕吐哕下利病脉证治第十七 第 17.1 条 · 第 2583 行](../../corpus/伤寒杂病论.txt#L2583)　〔17.1〕夫嘔家有癰膿，不可治嘔，膿盡自愈。
- [《金匮要略》呕吐哕下利病脉证治第十七 第 17.2 条 · 第 2585 行](../../corpus/伤寒杂病论.txt#L2585)　〔17.2〕先嘔卻渴者，此為欲解。先渴卻嘔者，為水停心下，此屬飲家。

其余引文　[《金匮要略》2586–2671 行](../../corpus/伤寒杂病论.txt#L2586-L2671)

**Lean 证据**　[`compatible`](../../formal/MedicalHarness/Studies/JG17A.lean#L135)、[`per_branch`](../../formal/MedicalHarness/Studies/JG17A.lean#L136)、[`comparisons`](../../formal/MedicalHarness/Studies/JG17A.lean#L138)、[`exact_select`](../../formal/MedicalHarness/Studies/JGCore.lean#L25)、[`exact_support`](../../formal/MedicalHarness/Studies/JGCore.lean#L65)、[`withdraw`](../../formal/MedicalHarness/Studies/JGCore.lean#L36)、[`compatible_scope`](../../formal/MedicalHarness/Studies/JG17A.lean#L157)、[`after`](../../formal/MedicalHarness/Studies/JG17A.lean#L161)

完整引文、假设和计算结果可按 `JG17A.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-jg17a-contrast"></a>

## 〔17.1〕能推广为一切呕家均不可治呕吗？

**已反驳**　取呕家成立、无痈脓、无该禁令的模型，两条条件都成立，普遍禁令不成立。未记有痈脓时也不触发本条。

**读法和前提**

- 〔17.1〕后脓尽指同一呕家病程的后时点。〔17.6〕欲吐单列。先呕后渴与先渴后呕不互代。
- 〔17.13〕后句按与水后仍呕且有饮读。〔17.19〕兼主另列，〔17.22〕手足厥保留，两种读法分别要求干呕与哕同见或其一。
- 方后、千金、外台与正文分层，方题“豬”与本条“猪”均照引。
- 各支独立检验明文条件，未记不等于否定。表中预后和方治只表示本段文献判断。

**原文依据**

- [《金匮要略》呕吐哕下利病脉证治第十七 第 17.1 条 · 第 2583 行](../../corpus/伤寒杂病论.txt#L2583)　〔17.1〕夫嘔家有癰膿，不可治嘔，膿盡自愈。
- [《金匮要略》呕吐哕下利病脉证治第十七 第 17.6 条 · 第 2595 行](../../corpus/伤寒杂病论.txt#L2595)　〔17.6〕病人欲吐者，不可下之。
- [《金匮要略》呕吐哕下利病脉证治第十七 第 17.8 条 · 第 2599 行](../../corpus/伤寒杂病论.txt#L2599)　〔17.8〕嘔而胸滿者，茱萸湯主之。

**Lean 证据**　[`compatible`](../../formal/MedicalHarness/Studies/JG17A.lean#L135)、[`comparisons`](../../formal/MedicalHarness/Studies/JG17A.lean#L138)、[`compatible_scope`](../../formal/MedicalHarness/Studies/JG17A.lean#L157)、[`not_all`](../../formal/MedicalHarness/Studies/JG17A.lean#L164)

完整引文、假设和计算结果可按 `JG17A.contrast` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-jg17a-formulae"></a>

## 本批哪些方另有名录，哪些位置只有回指、另说或条件？原列数能否复核？

**已证明**　列有 14 处方文名录。按所列分读，14 处与明载数吻合，0 处未另记总数，1 处保留另一种计数。另列 3 处指代、异说或缺载记录，3 个条件或层次分支。

**读法和前提**

- 每个方题单独定位。仅数该处基本名录，方后另提、异本、附说不自动加进名录。题下若未明写味数，计数吻合栏留空。
- 古制与夹注保留原字。共用量词按一开始的首末序位标出，修治语仍归所在片段。分读有疑的另列备选计数。回指只列候选行，不替换本条条件。
- 方后分支只核对所取条件和文字层次。涉及方文的叙述仅供校读，不作现代处方、剂量换算或疗效结论。
- 茱萸汤括内人参暂分读。橘皮竹茹汤按逗号分读，不改原标点。

**原文依据**

- [《金匮要略》呕吐哕下利病脉证治第十七 第 17.8 条 · 第 2599 行](../../corpus/伤寒杂病论.txt#L2599)　〔17.8〕嘔而胸滿者，茱萸湯主之。
- [《金匮要略》呕吐哕下利病脉证治第十七 第 17.8 条 · 第 2600 行](../../corpus/伤寒杂病论.txt#L2600)　茱萸湯方：
- [《金匮要略》呕吐哕下利病脉证治第十七 第 17.8 条 · 第 2601 行](../../corpus/伤寒杂病论.txt#L2601)　吳茱萸（一升，人參三兩）　生薑（六兩）　大棗（十二枚。）

其余引文　[《金匮要略》2602–2671 行](../../corpus/伤寒杂病论.txt#L2602-L2671)

**Lean 证据**　[`recorded`](../../formal/MedicalHarness/Studies/JGMoreCore.lean#L40)、[`noCount`](../../formal/MedicalHarness/Studies/JGMoreCore.lean#L44)、[`omission`](../../formal/MedicalHarness/Studies/JGMoreCore.lean#L47)、[`countRule`](../../formal/MedicalHarness/Studies/SHFormulaCore.lean#L21)、[`shortList`](../../formal/MedicalHarness/Studies/SHFormulaCore.lean#L23)、[`witness`](../../formal/MedicalHarness/Studies/JGCore.lean#L29)、[`withdraw`](../../formal/MedicalHarness/Studies/JGCore.lean#L36)、[`exact_select`](../../formal/MedicalHarness/Studies/JGCore.lean#L25)、[`compareJG17A`](../../formal/MedicalHarness/Studies/JGMoreRows.lean#L1616)、[`rulesJG17A`](../../formal/MedicalHarness/Studies/JGMoreNotes.lean#L312)

完整引文、假设和计算结果可按 `JG17A.formulae` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 17 个不同的定理，其中 6 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 68 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [JG17B　《金匮要略》17.24–17.47 及附方](JG17B.md)。
