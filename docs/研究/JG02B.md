# JG02B　《金匮要略》2.14–2.27 及篇末

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/JG02B.lean) · [统一数据](../../data/medical-harness.json)

本批 2 个研究问题，已证明 2 项。

[底本第 1577–1627 行](../../corpus/伤寒杂病论.txt#L1577-L1627)共 38 个非标题行，本批直接引用其中 38 行。引用行数只供查漏。

本批有分项的正文行 38/38。共 284 个分项，其中 275 项在条件齐备时保留原语气，9 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [JGA3.1577.1](../校读/金匮要略.md#case-jga3-1577-1) | 脈沉而細 | 读沉而细，异读沉而缓 |
| [JGA3.1581.1](../校读/金匮要略.md#case-jga3-1581-1) | 小便不利 | 读不利，与胸满分列或见 |
| [JGA3.1583.1](../校读/金匮要略.md#case-jga3-1583-1) | 小便利 | 小便利 |
| [JGA3.1604.1](../校读/金匮要略.md#case-jga3-1604-1) | 若大便堅 | 承前证又见大便坚小便自利时用去桂加术方 |
| [JGA3.1615.1](../校读/金匮要略.md#case-jga3-1615-1) | 能食 | 微汗解则能食，汗出复烦则服五合 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、校语、附方及回指按来源区分。缺少配伍或组成记录时保留未知，不从同名方补写内容。

<a id="study-jg02b-branches"></a>

## 湿痹正文与异文对脉细、脉缓的要求如何分开？

**已证明**　脉沉同在，只有细时符合正文，只有缓时符合一作，未记二者时均无据。另存两处小便异文、方后加减、风湿与暍各支。第二十三条若又见便坚、小便自利，校读取去桂加术分支，原条件表分列。

**读法和前提**

- 一作缓暂按只换细字，保留沉。玉函中湿只登记异名，不并作正文结论。
- 第十六、十七条小便利与不利异文各归本条。第二十三条若句承接前文，第二十四条或身微肿按可选读。
- 第二十七条夏月伤冷水作条中解释，不将夏月泛化至所有暍证。
- 各分支只检验所列明文条件，缺项不作否定，触发只表示本文有相应判断。

**原文依据**

- [《金匮要略》痉湿暍病脉证并治第二 第 2.14 条 · 第 1577 行](../../corpus/伤寒杂病论.txt#L1577)　〔2.14〕太陽病，關節疼痛而煩，脈沉而細（一作緩）者，此名濕痹（《玉函》云中濕）。濕痹之候，小便不利，大便反快…
- [《金匮要略》痉湿暍病脉证并治第二 第 2.15 条 · 第 1579 行](../../corpus/伤寒杂病论.txt#L1579)　〔2.15〕濕家之為病，一身盡疼（一云疼煩）。發熱，身色如熏黃也。
- [《金匮要略》痉湿暍病脉证并治第二 第 2.16 条 · 第 1581 行](../../corpus/伤寒杂病论.txt#L1581)　〔2.16〕濕家，其人但頭汗出，背強，欲得被覆向火。若下之早則噦，或胸滿，小便不利（一云利）。舌上如胎者，以丹田…

其余引文　[《金匮要略》1583–1627 行](../../corpus/伤寒杂病论.txt#L1583-L1627)

**Lean 证据**　[`compatible`](../../formal/MedicalHarness/Studies/JG02B.lean#L93)、[`per_branch`](../../formal/MedicalHarness/Studies/JG02B.lean#L94)、[`comparisons`](../../formal/MedicalHarness/Studies/JG02B.lean#L96)、[`exact_select`](../../formal/MedicalHarness/Studies/JGCore.lean#L25)、[`exact_support`](../../formal/MedicalHarness/Studies/JGCore.lean#L65)、[`withdraw`](../../formal/MedicalHarness/Studies/JGCore.lean#L36)、[`divergence`](../../formal/MedicalHarness/Studies/JG02B.lean#L107)、[`fine_only`](../../formal/MedicalHarness/Studies/JG02B.lean#L111)

完整引文、假设和计算结果可按 `JG02B.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-jg02b-formulae"></a>

## 本批哪些方另有名录，哪些位置只有回指、另说或条件？原列数能否复核？

**已证明**　列有 8 处方文名录。按所列分读，5 处与明载数吻合，3 处未另记总数，0 处保留另一种计数。另列 1 处指代、异说或缺载记录，5 个条件或层次分支。

**读法和前提**

- 每个方题单独定位。仅数该处基本名录，方后另提、异本、附说不自动加进名录。题下若未明写味数，计数吻合栏留空。
- 古制与夹注保留原字。共用量词按一开始的首末序位标出，修治语仍归所在片段。分读有疑的另列备选计数。回指只列候选行，不替换本条条件。
- 方后分支只核对所取条件和文字层次。涉及方文的叙述仅供校读，不作现代处方、剂量换算或疗效结论。
- 白术附子汤与上文去桂加白术汤先按邻接对读。方中另有出现于后文的用物。

**原文依据**

- [《金匮要略》痉湿暍病脉证并治第二 第 2.20 条 · 第 1589 行](../../corpus/伤寒杂病论.txt#L1589)　〔2.20〕濕家身煩疼，可與麻黃加朮湯發其汗為宜，慎不可以火攻之。
- [《金匮要略》痉湿暍病脉证并治第二 第 2.20 条 · 第 1590 行](../../corpus/伤寒杂病论.txt#L1590)　麻黃加朮湯方：
- [《金匮要略》痉湿暍病脉证并治第二 第 2.20 条 · 第 1591 行](../../corpus/伤寒杂病论.txt#L1591)　麻黃（三兩，去節）　桂枝（二兩，去皮）　甘草（二兩，炙）　杏仁（七十個，去皮尖）　白朮（四兩）

其余引文　[《金匮要略》1592–1615 行](../../corpus/伤寒杂病论.txt#L1592-L1615)、[《金匮要略》1619–1627 行](../../corpus/伤寒杂病论.txt#L1619-L1627)

**Lean 证据**　[`recorded`](../../formal/MedicalHarness/Studies/JGMoreCore.lean#L40)、[`noCount`](../../formal/MedicalHarness/Studies/JGMoreCore.lean#L44)、[`omission`](../../formal/MedicalHarness/Studies/JGMoreCore.lean#L47)、[`countRule`](../../formal/MedicalHarness/Studies/SHFormulaCore.lean#L21)、[`shortList`](../../formal/MedicalHarness/Studies/SHFormulaCore.lean#L23)、[`witness`](../../formal/MedicalHarness/Studies/JGCore.lean#L29)、[`withdraw`](../../formal/MedicalHarness/Studies/JGCore.lean#L36)、[`exact_select`](../../formal/MedicalHarness/Studies/JGCore.lean#L25)、[`compareJG02B`](../../formal/MedicalHarness/Studies/JGMoreRows.lean#L126)、[`rulesJG02B`](../../formal/MedicalHarness/Studies/JGMoreNotes.lean#L38)

完整引文、假设和计算结果可按 `JG02B.formulae` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 16 个不同的定理，其中 5 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 38 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [JG03　《金匮要略》第 3 篇 3.1–3.15](JG03.md)。
