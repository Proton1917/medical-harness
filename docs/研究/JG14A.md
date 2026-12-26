# JG14A　《金匮要略》第 14 篇 14.1–14.17

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/JG14A.lean) · [统一数据](../../data/medical-harness.json)

本批 3 个研究问题，已证明 2 项，已反驳 1 项。

[底本第 2357–2395 行](../../corpus/伤寒杂病论.txt#L2357-L2395)共 21 个非标题行，本批直接引用其中 21 行。引用行数只供查漏。

本批有分项的正文行 21/21。共 159 个分项，其中 157 项在条件齐备时保留原语气，2 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [JG.2371.reading](../校读/金匮要略.md#case-jg-2371-reading) | 假如小便自利 | 接病水兼小便不利，自利是相反设例 |
| [JG.2418.reading](../校读/金匮要略.md#case-jg-2418-reading) | 裏水 | 底本里水照录，外台皮水另作异读 |
| [JG.2383.reading](../校读/金匮要略.md#case-jg-2383-reading) | 脈沉絕 | 据腹大、小便不利上下文读深伏难见 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、校语、附方及回指按来源区分。缺少配伍或组成记录时保留未知，不从同名方补写内容。

<a id="study-jg14a-branches"></a>

## 第十四篇〔14.1–14.17〕篇首五类与五脏水怎样并列，哪些条件限制发汗？

**已证明**　两名录各五项。加入脏名不抹去已有篇首分支。禁汗支逐项去一即不能触发，〔14.12〕后来自利仍须汗出才合自愈支。

**读法和前提**

- 篇首名、脏名是两个描述维度，允许并列，未要求每一配对都存在临床实例。
- 〔14.4〕的不可发汗仅限本条诸病且渴、下利、小便数同见。〔14.5〕方名暂承里水。
- 〔14.12〕及字按并且读，前期不利与后来自利分开。
- 各支独立检验明文条件，未记不等于否定。表中预后和方治只表示本段文献判断。

**原文依据**

- [《金匮要略》水气病脉证并治第十四 · 第 2357 行](../../corpus/伤寒杂病论.txt#L2357)　水氣病脈證并治第十四
- [《金匮要略》水气病脉证并治第十四 第 14.1 条 · 第 2359 行](../../corpus/伤寒杂病论.txt#L2359)　〔14.1〕師曰：病有風水、有皮水、有正水、有石水、有黃汗。風水其脈自浮，外證骨節疼痛，惡風；皮水其脈亦浮，外證…
- [《金匮要略》水气病脉证并治第十四 第 14.2 条 · 第 2361 行](../../corpus/伤寒杂病论.txt#L2361)　〔14.2〕脈浮而洪，浮則為風，洪則為氣，風氣相搏，風強則為癮疹，身體為癢，癢為泄風，久為痂癩；氣強則為水，難以…

其余引文　[《金匮要略》2363–2395 行](../../corpus/伤寒杂病论.txt#L2363-L2395)

**Lean 证据**　[`compatible`](../../formal/MedicalHarness/Studies/JG14A.lean#L84)、[`per_branch`](../../formal/MedicalHarness/Studies/JG14A.lean#L85)、[`comparisons`](../../formal/MedicalHarness/Studies/JG14A.lean#L87)、[`exact_select`](../../formal/MedicalHarness/Studies/JGCore.lean#L25)、[`exact_support`](../../formal/MedicalHarness/Studies/JGCore.lean#L65)、[`withdraw`](../../formal/MedicalHarness/Studies/JGCore.lean#L36)、[`separate`](../../formal/MedicalHarness/Studies/JG14A.lean#L100)、[`projection`](../../formal/MedicalHarness/Studies/JG14A.lean#L106)

完整引文、假设和计算结果可按 `JG14A.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-jg14a-contrast"></a>

## 五脏水一经列出，篇首风水支是否必定失效？

**已反驳**　风水、心水并列的记录同时保留〔14.1〕与〔14.13〕的所见，构成分支互斥假设的反例。

**读法和前提**

- 篇首名、脏名是两个描述维度，允许并列，未要求每一配对都存在临床实例。
- 〔14.4〕的不可发汗仅限本条诸病且渴、下利、小便数同见。〔14.5〕方名暂承里水。
- 〔14.12〕及字按并且读，前期不利与后来自利分开。
- 各支独立检验明文条件，未记不等于否定。表中预后和方治只表示本段文献判断。

**原文依据**

- [《金匮要略》水气病脉证并治第十四 第 14.1 条 · 第 2359 行](../../corpus/伤寒杂病论.txt#L2359)　〔14.1〕師曰：病有風水、有皮水、有正水、有石水、有黃汗。風水其脈自浮，外證骨節疼痛，惡風；皮水其脈亦浮，外證…
- [《金匮要略》水气病脉证并治第十四 第 14.13 条 · 第 2387 行](../../corpus/伤寒杂病论.txt#L2387)　〔14.13〕心水者，其身重而少氣，不得臥，煩而躁，其人陰腫。

**Lean 证据**　[`compatible`](../../formal/MedicalHarness/Studies/JG14A.lean#L84)、[`comparisons`](../../formal/MedicalHarness/Studies/JG14A.lean#L87)、[`coexists`](../../formal/MedicalHarness/Studies/JG14A.lean#L104)、[`projection`](../../formal/MedicalHarness/Studies/JG14A.lean#L106)

完整引文、假设和计算结果可按 `JG14A.contrast` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-jg14a-formulae"></a>

## 本批哪些方另有名录，哪些位置只有回指、另说或条件？原列数能否复核？

**已证明**　列有 0 处方文名录。按所列分读，0 处与明载数吻合，0 处未另记总数，0 处保留另一种计数。另列 1 处指代、异说或缺载记录，0 个条件或层次分支。

**读法和前提**

- 每个方题单独定位。仅数该处基本名录，方后另提、异本、附说不自动加进名录。题下若未明写味数，计数吻合栏留空。
- 古制与夹注保留原字。共用量词按一开始的首末序位标出，修治语仍归所在片段。分读有疑的另列备选计数。回指只列候选行，不替换本条条件。
- 方后分支只核对所取条件和文字层次。涉及方文的叙述仅供校读，不作现代处方、剂量换算或疗效结论。
- 越婢加术汤方见下，仅确定后文有同名方题。

**原文依据**

- [《金匮要略》水气病脉证并治第十四 第 14.5 条 · 第 2371 行](../../corpus/伤寒杂病论.txt#L2371)　〔14.5〕裏水者，一身面目黃腫，其脈沉，小便不利，故令病水。假如小便自利，此亡津液，故令渴也。越婢加朮湯主之。…

**Lean 证据**　[`recorded`](../../formal/MedicalHarness/Studies/JGMoreCore.lean#L40)、[`noCount`](../../formal/MedicalHarness/Studies/JGMoreCore.lean#L44)、[`omission`](../../formal/MedicalHarness/Studies/JGMoreCore.lean#L47)、[`countRule`](../../formal/MedicalHarness/Studies/SHFormulaCore.lean#L21)、[`shortList`](../../formal/MedicalHarness/Studies/SHFormulaCore.lean#L23)、[`witness`](../../formal/MedicalHarness/Studies/JGCore.lean#L29)、[`withdraw`](../../formal/MedicalHarness/Studies/JGCore.lean#L36)、[`exact_select`](../../formal/MedicalHarness/Studies/JGCore.lean#L25)、[`rulesJG14A`](../../formal/MedicalHarness/Studies/JGMoreNotes.lean#L250)

完整引文、假设和计算结果可按 `JG14A.formulae` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 16 个不同的定理，其中 5 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 22 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [JG14B　《金匮要略》14.18–14.32 及附方](JG14B.md)。
