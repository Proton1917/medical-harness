# JG01B　《金匮要略》1.2–1.17

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/JG01B.lean) · [统一数据](../../data/medical-harness.json)

本批 3 个研究问题，已证明 2 项，前提不足 1 项。

[底本第 1506–1538 行](../../corpus/伤寒杂病论.txt#L1506-L1538)共 18 个非标题行，本批直接引用其中 18 行。引用行数只供查漏。

本批有分项的正文行 18/18。共 169 个分项，其中 144 项在条件齐备时保留原语气，25 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [JGA.1509.1](../校读/金匮要略.md#case-jga-1509-1) | 苦冷者死 | 青主痛，兼苦冷主死 |
| [JGA.1509.2](../校读/金匮要略.md#case-jga-1509-2) | 色黃者便難 | 以小便难解 |
| [JGA.1521.1](../校读/金匮要略.md#case-jga-1521-1) | 浮者在前 | 关前关后 |
| [JGA.1529.1](../校读/金匮要略.md#case-jga-1529-1) | 陰病十八 | 依底本分九项 |
| [JGA.1529.2](../校读/金匮要略.md#case-jga-1529-2) | 噦、咽 | 咽中哽塞 |
| [JGA.1529.3](../校读/金匮要略.md#case-jga-1529-3) | 六微 | 读六腑病，各十八合一百八，另列于五脏九十之外 |
| [JGA.1530.1](../校读/金匮要略.md#case-jga-1530-1) | 䅽飪之邪 | 谷物熟食之邪 |
| [JGA.1530.2](../校读/金匮要略.md#case-jga-1530-2) | 風中於前 | 早间 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、校语、附方及回指按来源区分。缺少配伍或组成记录时保留未知，不从同名方补写内容。

<a id="study-jg01b-branches"></a>

## 浮脉在前和在后如何分表里，病程早晚能替代吗？

**已证明**　同为早期，改变脉位标记则表里分支改变。只有早晚均不触发。另核对清谷与清便两支及病数乘积，余下病机和类推范围未尽释。

**读法和前提**

- 本表在前、在后先作两个脉位标记，校读据注家限定为关前、关后，病程时点单列。
- 先后救治按下后便证分别判断。色脉、内外、厥证与攻治分条，不串联推理。
- 各分支只检验所列明文条件，缺项不作否定，触发只表示本文有相应判断。

**原文依据**

- [《金匮要略》脏腑经络先后病脉证第一 第 1.2 条 · 第 1506 行](../../corpus/伤寒杂病论.txt#L1506)　〔1.2〕夫人稟五常，因風氣而生長，風氣雖能生萬物，亦能害萬物，如水能浮舟，亦能覆舟。若五臟元真通暢，人即安和。…
- [《金匮要略》脏腑经络先后病脉证第一 第 1.2 条 · 第 1507 行](../../corpus/伤寒杂病论.txt#L1507)　若人能養慎，不令邪風干忤經絡；適中經絡，未流傳臟腑，即醫治之。四肢才覺重滯，即導引、吐納、鍼灸、膏摩，勿令九竅閉…
- [《金匮要略》脏腑经络先后病脉证第一 第 1.3 条 · 第 1509 行](../../corpus/伤寒杂病论.txt#L1509)　〔1.3〕問曰：病人有氣色見於面部，願聞其說。師曰：鼻頭色青，腹中痛，苦冷者死（一云腹中冷，苦痛者死）。鼻頭色微…

其余引文　[《金匮要略》1511–1538 行](../../corpus/伤寒杂病论.txt#L1511-L1538)

**Lean 证据**　[`compatible`](../../formal/MedicalHarness/Studies/JG01B.lean#L85)、[`per_branch`](../../formal/MedicalHarness/Studies/JG01B.lean#L86)、[`comparisons`](../../formal/MedicalHarness/Studies/JG01B.lean#L88)、[`exact_select`](../../formal/MedicalHarness/Studies/JGCore.lean#L25)、[`exact_support`](../../formal/MedicalHarness/Studies/JGCore.lean#L65)、[`withdraw`](../../formal/MedicalHarness/Studies/JGCore.lean#L36)、[`same_time`](../../formal/MedicalHarness/Studies/JG01B.lean#L101)、[`counts`](../../formal/MedicalHarness/Studies/JG01B.lean#L103)、[`urgent_order`](../../formal/MedicalHarness/Studies/JG01B.lean#L104)

完整引文、假设和计算结果可按 `JG01B.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-jg01b-formulae"></a>

## 本批哪些方另有名录，哪些位置只有回指、另说或条件？原列数能否复核？

**已证明**　列有 0 处方文名录。按所列分读，0 处与明载数吻合，0 处未另记总数，0 处保留另一种计数。另列 1 处指代、异说或缺载记录，0 个条件或层次分支。

**读法和前提**

- 每个方题单独定位。仅数该处基本名录，方后另提、异本、附说不自动加进名录。题下若未明写味数，计数吻合栏留空。
- 古制与夹注保留原字。共用量词按一开始的首末序位标出，修治语仍归所在片段。分读有疑的另列备选计数。回指只列候选行，不替换本条条件。
- 方后分支只核对所取条件和文字层次。涉及方文的叙述仅供校读，不作现代处方、剂量换算或疗效结论。
- 如渴者与猪苓汤在此为举例，未写方见何处。

**原文依据**

- [《金匮要略》脏腑经络先后病脉证第一 第 1.17 条 · 第 1538 行](../../corpus/伤寒杂病论.txt#L1538)　〔1.17〕夫諸病在臟，欲攻之，當隨其所得而攻之，如渴者與豬苓湯。餘皆仿此。

**Lean 证据**　[`recorded`](../../formal/MedicalHarness/Studies/JGMoreCore.lean#L40)、[`noCount`](../../formal/MedicalHarness/Studies/JGMoreCore.lean#L44)、[`omission`](../../formal/MedicalHarness/Studies/JGMoreCore.lean#L47)、[`countRule`](../../formal/MedicalHarness/Studies/SHFormulaCore.lean#L21)、[`shortList`](../../formal/MedicalHarness/Studies/SHFormulaCore.lean#L23)、[`witness`](../../formal/MedicalHarness/Studies/JGCore.lean#L29)、[`withdraw`](../../formal/MedicalHarness/Studies/JGCore.lean#L36)、[`exact_select`](../../formal/MedicalHarness/Studies/JGCore.lean#L25)、[`rulesJG01B`](../../formal/MedicalHarness/Studies/JGMoreNotes.lean#L14)

完整引文、假设和计算结果可按 `JG01B.formulae` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-jg01b-tallies"></a>

## 把六微读为六腑后，九十和一百八能否直接相加得不同病名数？

**前提不足**　两列各合九十、一百八。即使各列内部无重名，重合数从零到九十都合乎计数条件，并集可从一百零八到一百九十八。原文没有给出这个重合数。

**读法和前提**

- 依《金匮悬解》等将六微读为六腑，按每脏每腑各十八分别累计。原列之外的五劳等不计。
- 另设每列内部病名不重复。若比较两列并集，须从合数减去两列共有的病名数。

**校读对照**　[JGA.1529.3](../校读/金匮要略.md#case-jga-1529-3)

**原文依据**

- [《金匮要略》脏腑经络先后病脉证第一 第 1.13 条 · 第 1529 行](../../corpus/伤寒杂病论.txt#L1529)　〔1.13〕問曰：陽病十八，何謂也？師曰：頭痛、項、腰、脊、臂、腳掣痛。陰病十八，何謂也？師曰：咳、上氣、喘、噦…

**Lean 证据**　[`counts`](../../formal/MedicalHarness/Studies/JG01B.lean#L103)、[`range`](../../formal/MedicalHarness/Studies/VariantChecks.lean#L16)、[`two_counts`](../../formal/MedicalHarness/Studies/VariantChecks.lean#L24)

完整引文、假设和计算结果可按 `JG01B.tallies` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 18 个不同的定理，其中 5 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 18 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [JG02A　《金匮要略》第 2 篇 2.1–2.13](JG02A.md)。
