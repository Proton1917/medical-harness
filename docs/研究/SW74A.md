# SW74A　《素问》第 74 篇开篇至尺候

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/SW74A.lean) · [统一数据](../../data/medical-harness.json)

本批 3 个研究问题，已证明 3 项。

[底本第 1811–1855 行](../../corpus/黄帝内经.txt#L1811-L1855)共 41 个非标题行，本批直接引用其中 41 行。引用行数只供查漏。

本批有分项的正文行 41/41。共 108 个分项，其中 90 项在条件齐备时保留原语气，18 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [SWB.1829.a](../校读/素问.md#case-swb-1829-a) | 居氣為灼化 | 保留居气，指君火居左右之位 |
| [SWB.1838.a](../校读/素问.md#case-swb-1838-a) | 先歲物 | 优先备岁物 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

同一行内的问答、比喻和列举可能有多种切分。条件表只在各自语境中正向使用。多次引用同一条判断不重复计算概念。

<a id="study-sw74a-seats"></a>

## 同名六气在司天、在泉、间气是否都作同一化？

**已证明**　六项由司天换在泉，原化均不再由本表推出。少阴居气的灼化不转给间气。主岁纪岁与间气纪步分开。

**读法和前提**

- 分列司天、在泉、司气、间气。少阴句不司气化、居气为灼化保留异文，不依邻行补齐。
- 同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。

**原文依据**

- [《素问》至真要大论篇第七十四 · 第 1820 行](../../corpus/黄帝内经.txt#L1820)　歧伯曰：「厥陰司天，其化以風。少陰司天，其化以熱。太陰司天，其化以濕。少陽司天，其化以火。陽明司天，其化以燥。太…
- [《素问》至真要大论篇第七十四 · 第 1822 行](../../corpus/黄帝内经.txt#L1822)　歧伯曰：「司天同候，間氣皆然。」
- [《素问》至真要大论篇第七十四 · 第 1823 行](../../corpus/黄帝内经.txt#L1823)　帝曰：「間氣何謂？」

其余引文　[《素问》1824 行](../../corpus/黄帝内经.txt#L1824)、[《素问》1826 行](../../corpus/黄帝内经.txt#L1826)、[《素问》1828–1833 行](../../corpus/黄帝内经.txt#L1828-L1833)、[《素问》1837 行](../../corpus/黄帝内经.txt#L1837)

共用表另引　[《素问》1853 行](../../corpus/黄帝内经.txt#L1853)、[《素问》1855 行](../../corpus/黄帝内经.txt#L1855)

**Lean 证据**　[`coherent`](../../formal/MedicalHarness/Studies/SWCore.lean#L45)、[`entails`](../../formal/MedicalHarness/Studies/SWCore.lean#L49)、[`seat0`](../../formal/MedicalHarness/Studies/SW74A.lean#L45)、[`seat1`](../../formal/MedicalHarness/Studies/SW74A.lean#L50)、[`seat2`](../../formal/MedicalHarness/Studies/SW74A.lean#L55)、[`seat3`](../../formal/MedicalHarness/Studies/SW74A.lean#L60)、[`seat4`](../../formal/MedicalHarness/Studies/SW74A.lean#L65)、[`seat5`](../../formal/MedicalHarness/Studies/SW74A.lean#L70)、[`resident`](../../formal/MedicalHarness/Studies/SW74A.lean#L75)、[`year`](../../formal/MedicalHarness/Studies/SW74A.lean#L80)

完整引文、假设和计算结果可按 `SW74A.seats` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sw74a-pulse"></a>

## 哪一候不应可以只看阴名吗？

**已证明**　北政厥阴在泉有右不应，换南政需另核司天条件。北政三阴上下互换则尺、寸判断不同。

**读法和前提**

- 寸尺条依北政上下、南政天泉原词。左右按前一段的政向与气位配合。
- 同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。

**原文依据**

- [《素问》至真要大论篇第七十四 · 第 1853 行](../../corpus/黄帝内经.txt#L1853)　歧伯曰：「北政之歲，少陰在泉，則寸口不應。厥陰在泉，則右不應。太陰在泉，則左不應。南政之歲，少陰司天，則寸口不應…
- [《素问》至真要大论篇第七十四 · 第 1854 行](../../corpus/黄帝内经.txt#L1854)　帝曰：「尺候何如？」
- [《素问》至真要大论篇第七十四 · 第 1855 行](../../corpus/黄帝内经.txt#L1855)　歧伯曰：「北政之歲，三陰在下則寸不應，三陰在上則尺不應。南政之歲，三陰在天則寸不應，三陰在泉則尺不應，左右同。故…

共用表另引　[《素问》1824 行](../../corpus/黄帝内经.txt#L1824)、[《素问》1826 行](../../corpus/黄帝内经.txt#L1826)、[《素问》1828–1833 行](../../corpus/黄帝内经.txt#L1828-L1833)

**Lean 证据**　[`coherent`](../../formal/MedicalHarness/Studies/SWCore.lean#L45)、[`entails`](../../formal/MedicalHarness/Studies/SWCore.lean#L49)、[`direction`](../../formal/MedicalHarness/Studies/SW74A.lean#L85)、[`pulse`](../../formal/MedicalHarness/Studies/SW74A.lean#L90)

完整引文、假设和计算结果可按 `SW74A.pulse` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sw74a-materials"></a>

## 非司岁物、先岁物和诊候正反能否据同一个质字合并？

**已证明**　先岁物称天地专精，非司岁物答散、质同异等。质同不足以推出同一强度。正反两项换前提则所宜改变。

**读法和前提**

- 先岁物按帝问原字，司岁物另有本段用语，暂不校同。正反分支不改成实际施治。
- 各条按列出的对象与条件单向读取。未载的判断不作否定，不跨表递推。

**原文依据**

- [《素问》至真要大论篇第七十四 · 第 1815 行](../../corpus/黄帝内经.txt#L1815)　黃帝問曰：「五氣交合，盈虛更作，余知之矣，六氣分治，司天地者，其至何如？」
- [《素问》至真要大论篇第七十四 · 第 1816 行](../../corpus/黄帝内经.txt#L1816)　歧伯再拜對曰：「明乎哉問也！天地之大紀，人神之通應也。」
- [《素问》至真要大论篇第七十四 · 第 1817 行](../../corpus/黄帝内经.txt#L1817)　帝曰：「願聞上合昭昭，下合冥冥，奈何？」

其余引文　[《素问》1818–1819 行](../../corpus/黄帝内经.txt#L1818-L1819)、[《素问》1821 行](../../corpus/黄帝内经.txt#L1821)、[《素问》1825 行](../../corpus/黄帝内经.txt#L1825)、[《素问》1827 行](../../corpus/黄帝内经.txt#L1827)、[《素问》1834–1836 行](../../corpus/黄帝内经.txt#L1834-L1836)、[《素问》1838–1852 行](../../corpus/黄帝内经.txt#L1838-L1852)

**Lean 证据**　[`coherent`](../../formal/MedicalHarness/Studies/SWCore.lean#L45)、[`materialsRows`](../../formal/MedicalHarness/Studies/SWMore74A.lean#L25)、[`materialsTest1`](../../formal/MedicalHarness/Studies/SWMore74A.lean#L27)、[`materialsTest2`](../../formal/MedicalHarness/Studies/SWMore74A.lean#L32)、[`materialsTest3`](../../formal/MedicalHarness/Studies/SWMore74A.lean#L37)

完整引文、假设和计算结果可按 `SW74A.materials` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 16 个不同的定理，其中 1 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 41 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [SW74B　《素问》第 74 篇内淫至六气之复](SW74B.md)。
