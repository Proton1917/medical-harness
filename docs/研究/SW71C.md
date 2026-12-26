# SW71C　《素问》第 71 篇五运复岁至篇末

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/SW71C.lean) · [统一数据](../../data/medical-harness.json)

本批 4 个研究问题，已证明 4 项。

[底本第 1734–1809 行](../../corpus/黄帝内经.txt#L1734-L1809)共 76 个非标题行，本批直接引用其中 76 行。引用行数只供查漏。

本批有分项的正文行 76/76。共 467 个分项，其中 435 项在条件齐备时保留原语气，32 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [SWB.1743.a](../校读/素问.md#case-swb-1743-a) | 田牧土駒 | 退水后土石散如群驹 |
| [SWB.1743.b](../校读/素问.md#case-swb-1743-b) | 化氣迺敷善 | 化气敷而为时雨 |
| [SWB.1745.a](../校读/素问.md#case-swb-1745-a) | 其氣二火前後 | 君相二火 |
| [SWB.1747.a](../校读/素问.md#case-swb-1747-a) | 其氣四 | 第四气 |
| [SWB.1754.a](../校读/素问.md#case-swb-1754-a) | 三十度而有奇 | 四十三刻又四十分刻之三十 |
| [SWB.1760.a](../校读/素问.md#case-swb-1760-a) | 歸其已勝 | 胜己者 |
| [SWB.1780.a](../校读/素问.md#case-swb-1780-a) | 禁止 | 闭阻不通 |
| [SWB.1802.a](../校读/素问.md#case-swb-1802-a) | 有故無殞 | 母与子分列 |
| [SWB.1804.a](../校读/素问.md#case-swb-1804-a) | 衰其太半而止 | 取攻下大半即止的限度语 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

同一行内的问答、比喻和列举可能有多种切分。条件表只在各自语境中正向使用。多次引用同一条判断不重复计算概念。

<a id="study-sw71c-delay"></a>

## 失位、迟早和五郁之甚能否共用一个触发条件？

**已证明**　失位名差，换当位不再据此得差。运不及至后，运太过至先。郁治承接甚字，不能略去。

**读法和前提**

- 差取五气发不当位之答。三十度而有奇保留余数不明。木发无时不强配一季。
- 同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。

**原文依据**

- [《素问》六元正纪大论篇第七十一 · 第 1734 行](../../corpus/黄帝内经.txt#L1734)　帝曰：「善。五運之氣亦復歲乎？」
- [《素问》六元正纪大论篇第七十一 · 第 1735 行](../../corpus/黄帝内经.txt#L1735)　歧伯曰：「鬱極迺發，待時而作也。」
- [《素问》六元正纪大论篇第七十一 · 第 1743 行](../../corpus/黄帝内经.txt#L1743)　歧伯曰：「土鬱之發，巖谷震驚，雷殷氣交，埃昏黃黑，化為白氣，飄驟高深。擊石飛空，洪水迺從，川流漫衍，田牧土駒。化…

其余引文　[《素问》1744–1748 行](../../corpus/黄帝内经.txt#L1744-L1748)、[《素问》1751–1752 行](../../corpus/黄帝内经.txt#L1751-L1752)、[《素问》1754 行](../../corpus/黄帝内经.txt#L1754)、[《素问》1756 行](../../corpus/黄帝内经.txt#L1756)、[《素问》1762 行](../../corpus/黄帝内经.txt#L1762)、[《素问》1764 行](../../corpus/黄帝内经.txt#L1764)、[《素问》1805–1806 行](../../corpus/黄帝内经.txt#L1805-L1806)

**Lean 证据**　[`coherent`](../../formal/MedicalHarness/Studies/SWCore.lean#L45)、[`entails`](../../formal/MedicalHarness/Studies/SWCore.lean#L49)、[`wrong`](../../formal/MedicalHarness/Studies/SW71C.lean#L31)、[`lag`](../../formal/MedicalHarness/Studies/SW71C.lean#L36)、[`spring`](../../formal/MedicalHarness/Studies/SW71C.lean#L41)、[`release`](../../formal/MedicalHarness/Studies/SW71C.lean#L46)

完整引文、假设和计算结果可按 `SW71C.delay` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sw71c-exception"></a>

## 一般远寒热的读法如何容纳发表、攻里及有假其气？

**已证明**　主客两项俱全时解除本条限制。仅发表解除远热，攻里解除远寒，互换所对气则原限制仍在。重身问答不并入此模型。

**读法和前提**

- 限已知是否发表、攻里、主气不足、客气胜的同气相犯情形。主不足且客胜合读为假。无禁不推出应行。

**原文依据**

- [《素问》六元正纪大论篇第七十一 · 第 1791 行](../../corpus/黄帝内经.txt#L1791)　帝曰：「善。論言熱無犯熱，寒無犯寒，余欲不遠寒不遠熱，奈何？」
- [《素问》六元正纪大论篇第七十一 · 第 1792 行](../../corpus/黄帝内经.txt#L1792)　歧伯曰：「悉乎哉問也。發表不遠熱，攻裏不遠寒。」
- [《素问》六元正纪大论篇第七十一 · 第 1793 行](../../corpus/黄帝内经.txt#L1793)　帝曰：「不發不攻而犯寒犯熱，何如？」

其余引文　[《素问》1794–1796 行](../../corpus/黄帝内经.txt#L1794-L1796)、[《素问》1800 行](../../corpus/黄帝内经.txt#L1800)、[《素问》1807–1808 行](../../corpus/黄帝内经.txt#L1807-L1808)

**Lean 证据**　[`ordinary`](../../formal/MedicalHarness/Studies/SW71C.lean#L79)、[`special`](../../formal/MedicalHarness/Studies/SW71C.lean#L80)、[`splitCases`](../../formal/MedicalHarness/Studies/SW71C.lean#L82)

完整引文、假设和计算结果可按 `SW71C.exception` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sw71c-sixchanges"></a>

## 时化、司化、德化与布政同列一气时能否混用？

**已证明**　少阴少阳同为羽化，而少阴热生中寒与少阳火生终蒸溽不同。时化和平只在本表厥阴项。

**读法和前提**

- 德化两行分时序与虫类。阴阳所至各依六项并列记录，合词只作同一栏摘录。
- 各条按列出的对象与条件单向读取。未载的判断不作否定，不跨表递推。

**原文依据**

- [《素问》六元正纪大论篇第七十一 · 第 1736 行](../../corpus/黄帝内经.txt#L1736)　帝曰：「請問其所謂也？」
- [《素问》六元正纪大论篇第七十一 · 第 1737 行](../../corpus/黄帝内经.txt#L1737)　歧伯曰：「五常之氣太過不及，其發異也。」
- [《素问》六元正纪大论篇第七十一 · 第 1738 行](../../corpus/黄帝内经.txt#L1738)　帝曰：「願卒聞之！」

其余引文　[《素问》1739–1742 行](../../corpus/黄帝内经.txt#L1739-L1742)、[《素问》1749–1750 行](../../corpus/黄帝内经.txt#L1749-L1750)、[《素问》1753 行](../../corpus/黄帝内经.txt#L1753)、[《素问》1755 行](../../corpus/黄帝内经.txt#L1755)、[《素问》1757–1761 行](../../corpus/黄帝内经.txt#L1757-L1761)、[《素问》1763 行](../../corpus/黄帝内经.txt#L1763)、[《素问》1765–1776 行](../../corpus/黄帝内经.txt#L1765-L1776)

**Lean 证据**　[`coherent`](../../formal/MedicalHarness/Studies/SWCore.lean#L45)、[`sixChangesRows`](../../formal/MedicalHarness/Studies/SWMore71C.lean#L71)、[`sixChangesTest1`](../../formal/MedicalHarness/Studies/SWMore71C.lean#L73)、[`sixChangesTest2`](../../formal/MedicalHarness/Studies/SWMore71C.lean#L78)、[`sixChangesTest3`](../../formal/MedicalHarness/Studies/SWMore71C.lean#L83)、[`sixChangesTest4`](../../formal/MedicalHarness/Studies/SWMore71C.lean#L88)

完整引文、假设和计算结果可按 `SW71C.sixChanges` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sw71c-constant"></a>

## 四列病之常、六气之用和盈虚有何不同？

**已证明**　厥阴支痛不取代太阴蓄满。太阳腰痛与屈伸不利分栏。气用列五个施受关系，不从中补出少阳一项。

**读法和前提**

- 病一至病四仅标行次，不视为时间先后。禁止在流泄禁止中照原词，不读作禁令。重身问答不推广为安全性判断。
- 各条按列出的对象与条件单向读取。未载的判断不作否定，不跨表递推。

**原文依据**

- [《素问》六元正纪大论篇第七十一 · 第 1777 行](../../corpus/黄帝内经.txt#L1777)　厥陰所至，為裏急。少陰所至，為瘍胗、身熱。太陰所至，為積飲、否隔。少陽所至，為嚏嘔，為瘡瘍。陽明所至，為浮虛。太…
- [《素问》六元正纪大论篇第七十一 · 第 1778 行](../../corpus/黄帝内经.txt#L1778)　厥陰所至，為支痛。少陰所至，為驚惑、惡寒、戰慄、譫妄。太陰所至，為蓄滿。少陽所至，為驚躁、瞀昧、暴病。陽明所至，…
- [《素问》六元正纪大论篇第七十一 · 第 1779 行](../../corpus/黄帝内经.txt#L1779)　厥陰所至為緛戾。少陰所至為悲妄衂衊。太陰所至，為中滿、霍亂、吐下。少陽所至，為喉痹、耳鳴、嘔、涌。陽明所至皴揭。…

其余引文　[《素问》1780–1790 行](../../corpus/黄帝内经.txt#L1780-L1790)、[《素问》1797–1799 行](../../corpus/黄帝内经.txt#L1797-L1799)、[《素问》1801–1804 行](../../corpus/黄帝内经.txt#L1801-L1804)、[《素问》1809 行](../../corpus/黄帝内经.txt#L1809)

**Lean 证据**　[`coherent`](../../formal/MedicalHarness/Studies/SWCore.lean#L45)、[`constantRows`](../../formal/MedicalHarness/Studies/SWMore71C.lean#L146)、[`constantTest1`](../../formal/MedicalHarness/Studies/SWMore71C.lean#L148)、[`constantTest2`](../../formal/MedicalHarness/Studies/SWMore71C.lean#L153)、[`constantTest3`](../../formal/MedicalHarness/Studies/SWMore71C.lean#L158)、[`constantTest4`](../../formal/MedicalHarness/Studies/SWMore71C.lean#L163)

完整引文、假设和计算结果可按 `SW71C.constant` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 19 个不同的定理，其中 4 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 76 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [SW74A　《素问》第 74 篇开篇至尺候](SW74A.md)。
