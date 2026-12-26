# JG14B　《金匮要略》14.18–14.32 及附方

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/JG14B.lean) · [统一数据](../../data/medical-harness.json)

本批 3 个研究问题，已证明 2 项，前提不足 1 项。

[底本第 2397–2456 行](../../corpus/伤寒杂病论.txt#L2397-L2456)共 44 个非标题行，本批直接引用其中 44 行。引用行数只供查漏。

本批有分项的正文行 44/44。共 312 个分项，其中 293 项在条件齐备时保留原语气，19 项仅供回查。涉及未决校读 1 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [JG.2397.reading](../校读/金匮要略.md#case-jg-2397-reading) | 諸有水者 | 诸水病皆列入本段论域，仍需分肿处上下 |
| [JG.2404.reading](../校读/金匮要略.md#case-jg-2404-reading) | 先治新病，病當在後 | 新病指冲气、咳喘，后一个病指原水病 |
| [JG.2419.reading](../校读/金匮要略.md#case-jg-2419-reading) | 於內加白朮四兩 | 就本篇越婢汤风水加术互指，脚气处作另一对读 |
| [JG.2418.reading](../校读/金匮要略.md#case-jg-2418-reading) | 裏水 | 底本里水照录，外台皮水另作异读 |
| [JG.2428.reading](../校读/金匮要略.md#case-jg-2428-reading) | 恐是 | **未决**　杏子汤的组成可定吗 |
| [JG.2432.reading](../校读/金匮要略.md#case-jg-2432-reading) | 身體腫 | 取肿为主文，重作一作 |
| [JG.2445.reading](../校读/金匮要略.md#case-jg-2445-reading) | 邊如旋杯 | 两处保持各自字形和方名，边缘比喻可以并查 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、校语、附方及回指按来源区分。缺少配伍或组成记录时保留未知，不从同名方补写内容。

<a id="study-jg14b-branches"></a>

## 〔14.18–14.32〕腰上、腰下肿和病水先后分别改变什么判断？

**已证明**　上下两支并列，部位不明时均不触发。经先断与病水先起分属血分、水分，难易不同。正文、方后加减和外台另有各自触发条件。

**读法和前提**

- 上下指肿的部位，不以腰以上汗出代腰以上肿。〔14.20〕按先后严格区分。
- 〔14.21〕按大下、重吐、与丸、食饮过度分阶段。〔14.29〕假令发热暂承两胫。
- 〔14.31–32〕旋杯、旋盘不互换。外台或头汗不作必备条件。杏子汤的疑似方不当同方。
- 各支独立检验明文条件，未记不等于否定。表中预后和方治只表示本段文献判断。

**原文依据**

- [《金匮要略》水气病脉证并治第十四 第 14.18 条 · 第 2397 行](../../corpus/伤寒杂病论.txt#L2397)　〔14.18〕師曰：諸有水者，腰以下腫，當利小便；腰以上腫，當發汗乃愈。
- [《金匮要略》水气病脉证并治第十四 第 14.19 条 · 第 2399 行](../../corpus/伤寒杂病论.txt#L2399)　〔14.19〕師曰：寸口脈沉而遲，沉則為水，遲則為寒，寒水相搏。趺陽脈伏，水穀不化，脾氣衰則鶩溏，胃氣衰則身腫。…
- [《金匮要略》水气病脉证并治第十四 第 14.20 条 · 第 2401 行](../../corpus/伤寒杂病论.txt#L2401)　〔14.20〕問曰：病有血分水分，何也？師曰：經水前斷，後病水，名曰血分，此病難治；先病水，後經水斷，名曰水分，…

其余引文　[《金匮要略》2403–2456 行](../../corpus/伤寒杂病论.txt#L2403-L2456)

**Lean 证据**　[`compatible`](../../formal/MedicalHarness/Studies/JG14B.lean#L137)、[`per_branch`](../../formal/MedicalHarness/Studies/JG14B.lean#L138)、[`comparisons`](../../formal/MedicalHarness/Studies/JG14B.lean#L140)、[`exact_select`](../../formal/MedicalHarness/Studies/JGCore.lean#L25)、[`exact_support`](../../formal/MedicalHarness/Studies/JGCore.lean#L65)、[`withdraw`](../../formal/MedicalHarness/Studies/JGCore.lean#L36)、[`side_models`](../../formal/MedicalHarness/Studies/JG14B.lean#L156)、[`split`](../../formal/MedicalHarness/Studies/JG14B.lean#L159)

完整引文、假设和计算结果可按 `JG14B.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-jg14b-contrast"></a>

## 〔14.18〕只记有水时能否确定处理方向？

**前提不足**　同样有水，腰下肿和腰上肿的两个模型分别只满足利小便和发汗的要求。记录未定部位不能决定任一方向。

**读法和前提**

- 上下指肿的部位，不以腰以上汗出代腰以上肿。〔14.20〕按先后严格区分。
- 〔14.21〕按大下、重吐、与丸、食饮过度分阶段。〔14.29〕假令发热暂承两胫。
- 〔14.31–32〕旋杯、旋盘不互换。外台或头汗不作必备条件。杏子汤的疑似方不当同方。
- 各支独立检验明文条件，未记不等于否定。表中预后和方治只表示本段文献判断。

**原文依据**

- [《金匮要略》水气病脉证并治第十四 第 14.18 条 · 第 2397 行](../../corpus/伤寒杂病论.txt#L2397)　〔14.18〕師曰：諸有水者，腰以下腫，當利小便；腰以上腫，當發汗乃愈。

**Lean 证据**　[`compatible`](../../formal/MedicalHarness/Studies/JG14B.lean#L137)、[`comparisons`](../../formal/MedicalHarness/Studies/JG14B.lean#L140)、[`side_models`](../../formal/MedicalHarness/Studies/JG14B.lean#L156)、[`unspecified`](../../formal/MedicalHarness/Studies/JG14B.lean#L161)

完整引文、假设和计算结果可按 `JG14B.contrast` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-jg14b-formulae"></a>

## 本批哪些方另有名录，哪些位置只有回指、另说或条件？原列数能否复核？

**已证明**　列有 8 处方文名录。按所列分读，8 处与明载数吻合，0 处未另记总数，0 处保留另一种计数。另列 8 处指代、异说或缺载记录，7 个条件或层次分支。

**读法和前提**

- 每个方题单独定位。仅数该处基本名录，方后另提、异本、附说不自动加进名录。题下若未明写味数，计数吻合栏留空。
- 古制与夹注保留原字。共用量词按一开始的首末序位标出，修治语仍归所在片段。分读有疑的另列备选计数。回指只列候选行，不替换本条条件。
- 方后分支只核对所取条件和文字层次。涉及方文的叙述仅供校读，不作现代处方、剂量换算或疗效结论。
- 越婢加术汤按上文加文与脚气中两处对读。杏子汤恐是之说未作等同。

**原文依据**

- [《金匮要略》水气病脉证并治第十四 第 14.23 条 · 第 2408 行](../../corpus/伤寒杂病论.txt#L2408)　〔14.23〕風水惡風，一身悉腫，脈浮不渴，續自汗出，無大熱，越婢湯主之。
- [《金匮要略》水气病脉证并治第十四 第 14.23 条 · 第 2409 行](../../corpus/伤寒杂病论.txt#L2409)　越婢湯方：
- [《金匮要略》水气病脉证并治第十四 第 14.23 条 · 第 2410 行](../../corpus/伤寒杂病论.txt#L2410)　麻黃（六兩）　石膏（半斤）　生薑（三兩）　甘草（二兩）　大棗（十五枚）

其余引文　[《金匮要略》2404–2406 行](../../corpus/伤寒杂病论.txt#L2404-L2406)、[《金匮要略》2411–2435 行](../../corpus/伤寒杂病论.txt#L2411-L2435)、[《金匮要略》2438–2441 行](../../corpus/伤寒杂病论.txt#L2438-L2441)、[《金匮要略》2445–2453 行](../../corpus/伤寒杂病论.txt#L2445-L2453)、[《金匮要略》2456 行](../../corpus/伤寒杂病论.txt#L2456)

**Lean 证据**　[`recorded`](../../formal/MedicalHarness/Studies/JGMoreCore.lean#L40)、[`noCount`](../../formal/MedicalHarness/Studies/JGMoreCore.lean#L44)、[`omission`](../../formal/MedicalHarness/Studies/JGMoreCore.lean#L47)、[`countRule`](../../formal/MedicalHarness/Studies/SHFormulaCore.lean#L21)、[`shortList`](../../formal/MedicalHarness/Studies/SHFormulaCore.lean#L23)、[`witness`](../../formal/MedicalHarness/Studies/JGCore.lean#L29)、[`withdraw`](../../formal/MedicalHarness/Studies/JGCore.lean#L36)、[`exact_select`](../../formal/MedicalHarness/Studies/JGCore.lean#L25)、[`compareJG14B`](../../formal/MedicalHarness/Studies/JGMoreRows.lean#L1368)、[`rulesJG14B`](../../formal/MedicalHarness/Studies/JGMoreNotes.lean#L272)

完整引文、假设和计算结果可按 `JG14B.formulae` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 17 个不同的定理，其中 6 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 45 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [JG15　《金匮要略》第 15 篇 15.1–15.22](JG15.md)。
