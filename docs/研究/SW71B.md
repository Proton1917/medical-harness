# SW71B　《素问》第 71 篇气应、同化及岁例

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/SW71B.lean) · [统一数据](../../data/medical-harness.json)

本批 6 个研究问题，已证明 5 项，已反驳 1 项。

[底本第 1681–1733 行](../../corpus/黄帝内经.txt#L1681-L1733)共 53 个非标题行，本批直接引用其中 53 行。引用行数只供查漏。

本批有分项的正文行 53/53。共 462 个分项，其中 447 项在条件齐备时保留原语气，15 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [SWB.1706.a](../校读/素问.md#case-swb-1706-a) | 所謂正化日也 | 分列时与数 |
| [SWB.1727.a](../校读/素问.md#case-swb-1727-a) | 乙酉、乙卯歲 | 据高士宗本在乙酉乙卯后补读丙戌丙辰与丁亥丁巳两组 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

同一行内的问答、比喻和列举可能有多种切分。条件表只在各自语境中正向使用。多次引用同一条判断不重复计算概念。

<a id="study-sw71b-same"></a>

## 下加与上临交换后，太过不及的分类如何变化？

**已证明**　上临两组均为天符共十二岁。下加另依太过、不及分同天符与同岁会各六岁。二十四岁无重名。

**读法和前提**

- 加承接下加，临承接上临，同天符、同岁会作为本段原称，与天符分列。

**原文依据**

- [《素问》六元正纪大论篇第七十一 · 第 1686 行](../../corpus/黄帝内经.txt#L1686)　歧伯曰：「悉乎哉問也！是明道也。數之始起於上而終於下，歲半之前，天氣主之，歲半之後，地氣主之。上下交互，氣交主之…
- [《素问》六元正纪大论篇第七十一 · 第 1691 行](../../corpus/黄帝内经.txt#L1691)　帝曰：「五運行同天化者，命曰：『天符。』余知之矣，願聞同地化者何謂也？」
- [《素问》六元正纪大论篇第七十一 · 第 1692 行](../../corpus/黄帝内经.txt#L1692)　歧伯曰：「太過而同天化者三，不及而同天化者亦三，太過而同地化者三，不及而同地化者亦三，此凡二十四歲也。」

其余引文　[《素问》1694–1698 行](../../corpus/黄帝内经.txt#L1694-L1698)

**Lean 证据**　[`branches`](../../formal/MedicalHarness/Studies/SW71B.lean#L25)、[`count`](../../formal/MedicalHarness/Studies/SW71B.lean#L28)

完整引文、假设和计算结果可按 `SW71B.same` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sw71b-years"></a>

## 后段上中下三位表是否列齐开篇六政的六十岁？

**已反驳**　后段二十八组共五十六岁。与六政表比较缺丙辰、丙戌、丁巳、丁亥，四岁在上临段另有记录。甲辰中土与下土各有位置，不能据土字判作天符。

**读法和前提**

- 以后段每行两个实列年名核算，六政表作对照。上、中、下分别保存完整称谓。

**原读复算**　以上结论限于所列的原始前提。相关的[算术校勘文献](../算术校勘文献.md)和校读结果见[六元正纪六十岁（SW71B.restored）](SW71B.md)。

**原文依据**

- [《素问》六元正纪大论篇第七十一 · 第 1706 行](../../corpus/黄帝内经.txt#L1706)　歧伯曰：「臣請次之。甲子、甲午歲，上少陰火，中太宮土運，下陽明金。熱化二，雨化五，燥化四，所謂正化日也。其化，上…
- [《素问》六元正纪大论篇第七十一 · 第 1707 行](../../corpus/黄帝内经.txt#L1707)　乙丑、乙未歲，上太陰土，中少商金運，下太陽水，熱化寒化，勝復同，所謂邪氣化日也。災七宮，濕化五，清化四，寒化六，…
- [《素问》六元正纪大论篇第七十一 · 第 1708 行](../../corpus/黄帝内经.txt#L1708)　丙寅、丙申歲。上少陽相火，中太羽水運，下厥陰木。火化二，寒化六，風化三，所謂正化日也。其化，上鹹寒，中鹹溫，下辛…

其余引文　[《素问》1638 行](../../corpus/黄帝内经.txt#L1638)、[《素问》1675 行](../../corpus/黄帝内经.txt#L1675)、[《素问》1694 行](../../corpus/黄帝内经.txt#L1694)、[《素问》1709–1733 行](../../corpus/黄帝内经.txt#L1709-L1733)

**Lean 证据**　[`gaps`](../../formal/MedicalHarness/Studies/SW71B.lean#L71)、[`roles`](../../formal/MedicalHarness/Studies/SW71B.lean#L76)

完整引文、假设和计算结果可按 `SW71B.years` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sw71b-regularity"></a>

## 正岁、四畏与气反时的条件能否略去？

**已证明**　明言非有余还不能定正岁。间气同主与异主的处理不同，反时可犯仍保留以平为度。

**读法和前提**

- 无犯按避免相犯读，异其主小犯和反胜可犯另列。正岁须两项明确否定。
- 各条按列出的对象与条件单向读取。未载的判断不作否定，不跨表递推。

**原文依据**

- [《素问》六元正纪大论篇第七十一 · 第 1681 行](../../corpus/黄帝内经.txt#L1681)　帝曰：「善。夫子言可謂悉矣，然何以明其應乎？」
- [《素问》六元正纪大论篇第七十一 · 第 1682 行](../../corpus/黄帝内经.txt#L1682)　歧伯曰：「昭乎哉問也！夫六氣者，行有次，止有位，故常以正月朔日平旦視之，覩其位而知其所在矣。此天之道，氣之常也。…
- [《素问》六元正纪大论篇第七十一 · 第 1683 行](../../corpus/黄帝内经.txt#L1683)　帝曰：「勝復之氣其常在也，災眚時至，候也奈何？」

其余引文　[《素问》1684–1690 行](../../corpus/黄帝内经.txt#L1684-L1690)、[《素问》1693 行](../../corpus/黄帝内经.txt#L1693)、[《素问》1699–1705 行](../../corpus/黄帝内经.txt#L1699-L1705)

**Lean 证据**　[`coherent`](../../formal/MedicalHarness/Studies/SWCore.lean#L45)、[`regularityRows`](../../formal/MedicalHarness/Studies/SWMore71B.lean#L29)、[`regularityTest1`](../../formal/MedicalHarness/Studies/SWMore71B.lean#L31)、[`regularityTest2`](../../formal/MedicalHarness/Studies/SWMore71B.lean#L36)、[`regularityTest3`](../../formal/MedicalHarness/Studies/SWMore71B.lean#L41)

完整引文、假设和计算结果可按 `SW71B.regularity` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sw71b-calendar"></a>

## 同一岁组的上中下药食、正化日与正化度可以互换吗？

**已证明**　甲子甲午上咸寒、中苦热、下酸热。乙亥乙巳行虽前言邪气化日，后列正化度，不能逐行统一改成日。

**读法和前提**

- 每行两岁并作一个检索单位。上中下分位，正化明列两数者不补第三数，不将日和度合一。
- 各条按列出的对象与条件单向读取。未载的判断不作否定，不跨表递推。

**原文依据**

- [《素问》六元正纪大论篇第七十一 · 第 1706 行](../../corpus/黄帝内经.txt#L1706)　歧伯曰：「臣請次之。甲子、甲午歲，上少陰火，中太宮土運，下陽明金。熱化二，雨化五，燥化四，所謂正化日也。其化，上…
- [《素问》六元正纪大论篇第七十一 · 第 1707 行](../../corpus/黄帝内经.txt#L1707)　乙丑、乙未歲，上太陰土，中少商金運，下太陽水，熱化寒化，勝復同，所謂邪氣化日也。災七宮，濕化五，清化四，寒化六，…
- [《素问》六元正纪大论篇第七十一 · 第 1708 行](../../corpus/黄帝内经.txt#L1708)　丙寅、丙申歲。上少陽相火，中太羽水運，下厥陰木。火化二，寒化六，風化三，所謂正化日也。其化，上鹹寒，中鹹溫，下辛…

其余引文　[《素问》1709–1719 行](../../corpus/黄帝内经.txt#L1709-L1719)

**Lean 证据**　[`coherent`](../../formal/MedicalHarness/Studies/SWCore.lean#L45)、[`calendarRows`](../../formal/MedicalHarness/Studies/SWMore71B.lean#L149)、[`calendarTest1`](../../formal/MedicalHarness/Studies/SWMore71B.lean#L151)、[`calendarTest2`](../../formal/MedicalHarness/Studies/SWMore71B.lean#L156)、[`calendarTest3`](../../formal/MedicalHarness/Studies/SWMore71B.lean#L161)

完整引文、假设和计算结果可按 `SW71B.calendar` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sw71b-lateyears"></a>

## 岁例后半同一上位用语能决定中位吗？

**已证明**　甲申甲寅与庚寅庚申同为上咸寒，中位分别咸和、辛温。壬辰壬戌的上苦温也不移作下位。

**读法和前提**

- 逐行保存正化度与宫数，未出现的宫数不填零。
- 各条按列出的对象与条件单向读取。未载的判断不作否定，不跨表递推。

**原文依据**

- [《素问》六元正纪大论篇第七十一 · 第 1720 行](../../corpus/黄帝内经.txt#L1720)　戊寅、戊申歲。上少陽相火，中太徵火運，下厥陰木。火化七，風化三，正化度也。其化，上鹹寒，中甘和，下辛涼，藥食宜也…
- [《素问》六元正纪大论篇第七十一 · 第 1721 行](../../corpus/黄帝内经.txt#L1721)　己卯、己酉歲。上陽明金，中少宮土運，下少陰火。風化清化，勝復同，邪氣化度也。災五宮，清化九、雨化五，熱化七，正化…
- [《素问》六元正纪大论篇第七十一 · 第 1722 行](../../corpus/黄帝内经.txt#L1722)　庚辰、庚戌歲。上太陽水，中太商金運，下太陰土。寒化一、清化九，雨化五。正化度也。其化，上苦熱，中辛溫，下甘熱，藥…

其余引文　[《素问》1723–1733 行](../../corpus/黄帝内经.txt#L1723-L1733)

**Lean 证据**　[`coherent`](../../formal/MedicalHarness/Studies/SWCore.lean#L45)、[`lateYearsRows`](../../formal/MedicalHarness/Studies/SWMore71B.lean#L269)、[`lateYearsTest1`](../../formal/MedicalHarness/Studies/SWMore71B.lean#L271)、[`lateYearsTest2`](../../formal/MedicalHarness/Studies/SWMore71B.lean#L276)、[`lateYearsTest3`](../../formal/MedicalHarness/Studies/SWMore71B.lean#L281)、[`lateYearsTest4`](../../formal/MedicalHarness/Studies/SWMore71B.lean#L286)

完整引文、假设和计算结果可按 `SW71B.lateYears` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sw71b-restored"></a>

## 六元正纪的后表按他本补入两组，能否逐位对上六十岁？

**已证明**　补入丙戌丙辰、丁亥丁巳后，三十组共六十岁，无重漏，各组的岁对及上中下三位均吻合。交换两组仍有六十岁，却不再符合次序。原底本二十八组保留。

**读法和前提**

- 只补读《黄帝素问直解》和《素问吴注》在乙酉乙卯后同列的两组。每组第二岁后移三十位。
- 取甲子为起点，干十支十二循环。上、下按六组循环，中按十干对运。前段六政表另作岁名对照。

**校读对照**　[SWB.1727.a](../校读/素问.md#case-swb-1727-a)

**据两本补读**　上临段和两个注本共同支持补读两组，校读位置单列。详见[算术校勘文献](../算术校勘文献.md)。

- [《黄帝素问直解》六元正纪](https://jicheng.tw/tcm/book/黃帝素問直解/index.html)　丙戌丙辰歲。上太陽水，中太羽水運，下太陰土。
- [《黄帝素问直解》六元正纪](https://jicheng.tw/tcm/book/黃帝素問直解/index.html)　丁亥丁巳歲。上厥陰木，中少角木運，下少陽相火。
- [《素问吴注》六元正纪](https://jicheng.tw/tcm/book/素問吳註/index.html)　丙戌丙辰歲
- [《素问吴注》六元正纪](https://jicheng.tw/tcm/book/素問吳註/index.html)　丁亥丁巳歲

**原文依据**

- [《素问》六元正纪大论篇第七十一 · 第 1694 行](../../corpus/黄帝内经.txt#L1694)　丙辰、丙戌，太羽上臨太陽。如是者三。丁巳、丁亥，少角上臨厥陰
- [《素问》六元正纪大论篇第七十一 · 第 1706 行](../../corpus/黄帝内经.txt#L1706)　甲子、甲午歲，上少陰火，中太宮土運，下陽明金
- [《素问》六元正纪大论篇第七十一 · 第 1727 行](../../corpus/黄帝内经.txt#L1727)　乙酉、乙卯歲。上陽明金，中少商金運，下少陰火
- [《素问》六元正纪大论篇第七十一 · 第 1728 行](../../corpus/黄帝内经.txt#L1728)　戊子、戊午歲。上少陰火，中太徵火運，下陽明金
- [《素问》六元正纪大论篇第七十一 · 第 1733 行](../../corpus/黄帝内经.txt#L1733)　癸巳、癸亥。上厥陰木，中少徵火運，下少陽相火

共用表另引　[《素问》1707–1726 行](../../corpus/黄帝内经.txt#L1707-L1726)、[《素问》1729–1732 行](../../corpus/黄帝内经.txt#L1729-L1732)

**Lean 证据**　[`coverage`](../../formal/MedicalHarness/Studies/SW71A.lean#L34)、[`gaps`](../../formal/MedicalHarness/Studies/SW71B.lean#L71)、[`cycle`](../../formal/MedicalHarness/Studies/YearReading.lean#L32)、[`unique_slots`](../../formal/MedicalHarness/Studies/YearReading.lean#L36)、[`complete`](../../formal/MedicalHarness/Studies/YearReading.lean#L43)、[`corresponds`](../../formal/MedicalHarness/Studies/YearReading.lean#L48)、[`line_unchanged`](../../formal/MedicalHarness/Studies/YearReading.lean#L55)、[`countertests`](../../formal/MedicalHarness/Studies/YearReading.lean#L64)

完整引文、假设和计算结果可按 `SW71B.restored` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 25 个不同的定理，其中 8 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 55 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [SW71C　《素问》第 71 篇五运复岁至篇末](SW71C.md)。
