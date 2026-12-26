# JG12A　《金匮要略》第 12 篇 12.1–12.20

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/JG12A.lean) · [统一数据](../../data/medical-harness.json)

本批 4 个研究问题，已证明 2 项，已反驳 2 项。

[底本第 2166–2213 行](../../corpus/伤寒杂病论.txt#L2166-L2213)共 27 个非标题行，本批直接引用其中 27 行。引用行数只供查漏。

本批有分项的正文行 27/27。共 101 个分项，其中 96 项在条件齐备时保留原语气，5 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [JG12.2168.1](../校读/金匮要略.md#case-jg12-2168-1) | 有痰飲 | 四饮枚举中为分名，治则中为通称 |
| [JG12.2172.1](../校读/金匮要略.md#case-jg12-2172-1) | 心下堅築 | 坚而有力的悸动 |
| [JG12.2182.1](../校读/金匮要略.md#case-jg12-2182-1) | 如手大 | 以手掌大小比喻局部 |
| [JG12.2184.1](../校读/金匮要略.md#case-jg12-2184-1) | 咳嗽則輒已 | 取本条一作转甚 |
| [JG12.2188.1](../校读/金匮要略.md#case-jg12-2188-1) | 滿喘咳吐 | 正文读咳吐、目泣自出 |
| [JG12.2191.1](../校读/金匮要略.md#case-jg12-2191-1) | 脈雙弦 | 双为两手，偏为一手 |
| [JG12.2191.2](../校读/金匮要略.md#case-jg12-2191-2) | 皆大下後善虛 | 承双弦，大下后易虚 |
| [JG12.2193.1](../校读/金匮要略.md#case-jg12-2193-1) | 肺飲不弦 | 按肺饮不弦与支饮脉平分别保存 |
| [JG12.2197.1](../校读/金匮要略.md#case-jg12-2197-1) | 溫藥和之 | 依原句读和 |
| [JG12.2204.1](../校读/金匮要略.md#case-jg12-2204-1) | 腎氣丸亦主之 | 两方并列，呼吸分法另属注解 |
| [JG12.2208.1](../校读/金匮要略.md#case-jg12-2208-1) | 一本作無 | 主列保留甘草，原注存另一读 |
| [JG12.2213.1](../校读/金匮要略.md#case-jg12-2213-1) | 脈弦數 | 保留弦数 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、校语、附方及回指按来源区分。缺少配伍或组成记录时保留未知，不从同名方补写内容。

<a id="study-jg12a-branches"></a>

## 四饮名录是否需要因后文出现留饮等词而增项？

**已证明**　第二条四个定义分支分别能命中一个名录项。留饮、伏饮和寒饮没有作为第一条的独立名录项。两种咳嗽后读法结论不同。

**读法和前提**

- 逐条核对摘录中的条件，缺项表示没有该项依据。下列结论仅在本表给定读法中解释。
- 第一条按封闭名录核对。后文的病位和修饰语另记，留饮条正文与一作本分别启用。

**原文依据**

- [《金匮要略》痰饮咳嗽病脉证并治第十二 第 12.1 条 · 第 2168 行](../../corpus/伤寒杂病论.txt#L2168)　〔12.1〕問曰：夫飲有四，何謂也？師曰：有痰飲，有懸飲，有溢飲，有支飲。
- [《金匮要略》痰饮咳嗽病脉证并治第十二 第 12.2 条 · 第 2170 行](../../corpus/伤寒杂病论.txt#L2170)　〔12.2〕問曰：四飲何以為異？師曰：其人素盛今瘦，水走腸間，瀝瀝有聲，謂之痰飲；飲後水流在脅下，咳唾引痛，謂之…
- [《金匮要略》痰饮咳嗽病脉证并治第十二 第 12.3 条 · 第 2172 行](../../corpus/伤寒杂病论.txt#L2172)　〔12.3〕水在心，心下堅築，短氣，惡水不欲飲。

其余引文　[《金匮要略》2174–2199 行](../../corpus/伤寒杂病论.txt#L2174-L2199)、[《金匮要略》2204–2206 行](../../corpus/伤寒杂病论.txt#L2204-L2206)、[《金匮要略》2211–2213 行](../../corpus/伤寒杂病论.txt#L2211-L2213)

**Lean 证据**　[`verified`](../../formal/MedicalHarness/Studies/JG12A.lean#L78)、[`compatible`](../../formal/MedicalHarness/Studies/JG12A.lean#L73)、[`comparisons`](../../formal/MedicalHarness/Studies/JG12A.lean#L80)、[`exact_select`](../../formal/MedicalHarness/Studies/JGCore.lean#L25)、[`exact_support`](../../formal/MedicalHarness/Studies/JGCore.lean#L65)、[`withdraw`](../../formal/MedicalHarness/Studies/JGCore.lean#L36)、[`exact`](../../formal/MedicalHarness/Studies/JGReason.lean#L26)、[`classified`](../../formal/MedicalHarness/Studies/JG12A.lean#L85)、[`otherNames`](../../formal/MedicalHarness/Studies/JG12A.lean#L87)、[`counter`](../../formal/MedicalHarness/Studies/JG12A.lean#L90)

完整引文、假设和计算结果可按 `JG12A.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-jg12a-roster"></a>

## 凡带饮字的名称是否都属于篇首四个名称？

**已反驳**　留饮是反例。四种判断与原列名录顺序一致，三种后文名称都不在这张明列名单。

**读法和前提**

- 第一条按封闭名录核对。后文的病位和修饰语另记，留饮条正文与一作本分别启用。
- 只检验名录中的字面成员关系，未决定后文术语是否为其中的亚型。

**原文依据**

- [《金匮要略》痰饮咳嗽病脉证并治第十二 第 12.1 条 · 第 2168 行](../../corpus/伤寒杂病论.txt#L2168)　〔12.1〕問曰：夫飲有四，何謂也？師曰：有痰飲，有懸飲，有溢飲，有支飲。
- [《金匮要略》痰饮咳嗽病脉证并治第十二 第 12.2 条 · 第 2170 行](../../corpus/伤寒杂病论.txt#L2170)　〔12.2〕問曰：四飲何以為異？師曰：其人素盛今瘦，水走腸間，瀝瀝有聲，謂之痰飲；飲後水流在脅下，咳唾引痛，謂之…
- [《金匮要略》痰饮咳嗽病脉证并治第十二 第 12.8 条 · 第 2182 行](../../corpus/伤寒杂病论.txt#L2182)　〔12.8〕夫心下有留飲，其人背寒冷如手大。
- [《金匮要略》痰饮咳嗽病脉证并治第十二 第 12.11 条 · 第 2188 行](../../corpus/伤寒杂病论.txt#L2188)　〔12.11〕膈上病痰，滿喘咳吐，發則寒熱，背痛腰疼，目泣自出，其人振振身瞤劇，必有伏飲。
- [《金匮要略》痰饮咳嗽病脉证并治第十二 第 12.20 条 · 第 2213 行](../../corpus/伤寒杂病论.txt#L2213)　〔12.20〕脈弦數，有寒飲，冬夏難治。

**Lean 证据**　[`compatible`](../../formal/MedicalHarness/Studies/JG12A.lean#L73)、[`classified`](../../formal/MedicalHarness/Studies/JG12A.lean#L85)、[`otherNames`](../../formal/MedicalHarness/Studies/JG12A.lean#L87)、[`counter`](../../formal/MedicalHarness/Studies/JG12A.lean#L90)

完整引文、假设和计算结果可按 `JG12A.roster` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-jg12a-formulae"></a>

## 本批哪些方另有名录，哪些位置只有回指、另说或条件？原列数能否复核？

**已证明**　列有 2 处方文名录。按所列分读，2 处与明载数吻合，0 处未另记总数，1 处保留另一种计数。另列 2 处指代、异说或缺载记录，1 个条件或层次分支。

**读法和前提**

- 每个方题单独定位。仅数该处基本名录，方后另提、异本、附说不自动加进名录。题下若未明写味数，计数吻合栏留空。
- 古制与夹注保留原字。共用量词按一开始的首末序位标出，修治语仍归所在片段。分读有疑的另列备选计数。回指只列候选行，不替换本条条件。
- 方后分支只核对所取条件和文字层次。涉及方文的叙述仅供校读，不作现代处方、剂量换算或疗效结论。
- 甘遂半夏汤主列依本篇及心典保留甘草，一本作无接甘草仅作对照。保留有无两种计数，不改写原文。

**原文依据**

- [《金匮要略》痰饮咳嗽病脉证并治第十二 第 12.16 条 · 第 2199 行](../../corpus/伤寒杂病论.txt#L2199)　〔12.16〕心下有痰飲，胸脅支滿，目眩。苓桂朮甘湯主之。
- [《金匮要略》痰饮咳嗽病脉证并治第十二 第 12.16 条 · 第 2200 行](../../corpus/伤寒杂病论.txt#L2200)　苓桂朮甘湯方：
- [《金匮要略》痰饮咳嗽病脉证并治第十二 第 12.16 条 · 第 2201 行](../../corpus/伤寒杂病论.txt#L2201)　茯苓（四兩）　桂枝　白朮（各三兩）　甘草（二兩）

其余引文　[《金匮要略》2202–2209 行](../../corpus/伤寒杂病论.txt#L2202-L2209)

**Lean 证据**　[`recorded`](../../formal/MedicalHarness/Studies/JGMoreCore.lean#L40)、[`noCount`](../../formal/MedicalHarness/Studies/JGMoreCore.lean#L44)、[`omission`](../../formal/MedicalHarness/Studies/JGMoreCore.lean#L47)、[`countRule`](../../formal/MedicalHarness/Studies/SHFormulaCore.lean#L21)、[`shortList`](../../formal/MedicalHarness/Studies/SHFormulaCore.lean#L23)、[`witness`](../../formal/MedicalHarness/Studies/JGCore.lean#L29)、[`withdraw`](../../formal/MedicalHarness/Studies/JGCore.lean#L36)、[`exact_select`](../../formal/MedicalHarness/Studies/JGCore.lean#L25)、[`compareJG12A`](../../formal/MedicalHarness/Studies/JGMoreRows.lean#L1062)、[`rulesJG12A`](../../formal/MedicalHarness/Studies/JGMoreNotes.lean#L201)

完整引文、假设和计算结果可按 `JG12A.formulae` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-jg12a-coughreading"></a>

## 留饮条采用转甚后，是否可省去咳嗽条件？

**已反驳**　两种读法都有胁下痛引缺盆。只有留饮而没有咳嗽时，都不据这条增加痛势变化。不能把两个版本合成先后转归。

**读法和前提**

- 取《脉经》《千金》及《医宗金鉴》支持的一作转甚，底本辄已单独复算。只比较本问中的留饮、咳嗽两个输入。

**校读对照**　[JG12.2184.1](../校读/金匮要略.md#case-jg12-2184-1)

**原文依据**

- [《金匮要略》痰饮咳嗽病脉证并治第十二 第 12.9 条 · 第 2184 行](../../corpus/伤寒杂病论.txt#L2184)　〔12.9〕留飲者，脅下痛引缺盆，咳嗽則輒已。（一作轉甚。）

**Lean 证据**　[`compatible`](../../formal/MedicalHarness/Studies/JG12A.lean#L73)、[`comparisons`](../../formal/MedicalHarness/Studies/JG12A.lean#L80)、[`cough_cases`](../../formal/MedicalHarness/Studies/ReadingConsequences.lean#L77)、[`exact_support`](../../formal/MedicalHarness/Studies/JGCore.lean#L65)

完整引文、假设和计算结果可按 `JG12A.coughReading` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 19 个不同的定理，其中 4 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 27 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [JG12B　《金匮要略》12.21–12.41](JG12B.md)。
