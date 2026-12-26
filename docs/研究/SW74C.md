# SW74C　《素问》第 74 篇胜复时序、方制与标本

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/SW74C.lean) · [统一数据](../../data/medical-harness.json)

本批 6 个研究问题，已证明 5 项，前提矛盾 1 项。

[底本第 1898–1957 行](../../corpus/黄帝内经.txt#L1898-L1957)共 60 个非标题行，本批直接引用其中 60 行。引用行数只供查漏。

本批有分项的正文行 60/60。共 367 个分项，其中 337 项在条件齐备时保留原语气，30 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [SWB.1913.a](../校读/素问.md#case-swb-1913-a) | 清復內餘 | 不补客主两项 |
| [SWB.1914.a](../校读/素问.md#case-swb-1914-a) | 寒復內餘 | 不补客主两项 |
| [SWB.1919.a](../校读/素问.md#case-swb-1919-a) | 氣有多少異用也 | 答阴阳何以分三 |
| [SW.1925.order](../校读/素问.md#case-sw-1925-order) | 汗者不以奇，下者不以偶 | 本篇保留汗不用奇、下不用偶，王注反向解释另算 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

同一行内的问答、比喻和列举可能有多种切分。条件表只在各自语境中正向使用。多次引用同一条判断不重复计算概念。

<a id="study-sw74c-source"></a>

## 从本与治本能否通用，奇偶大小是否同轴？

**已证明**　少阳从本不推出治本，阳明从中不移太阳。近小远大，暴复与和复分别取夺和平。

**读法和前提**

- 标本指六气所从，治本是另一类处置。近远取服量，不把奇偶换成大小。
- 同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。

**原文依据**

- [《素问》至真要大论篇第七十四 · 第 1907 行](../../corpus/黄帝内经.txt#L1907)　歧伯曰：「夫氣之勝也，微者隨之，甚者制之。氣之復也，和者平之，暴者奪之，皆隨勝氣，安其屈伏，無問其數，以平為期，…
- [《素问》至真要大论篇第七十四 · 第 1925 行](../../corpus/黄帝内经.txt#L1925)　歧伯曰：「氣有高下，病有遠近，證有中外，治有輕重，適其至所為故也。〈大要〉曰：「君一臣二，奇之制也。君二臣四，偶…
- [《素问》至真要大论篇第七十四 · 第 1926 行](../../corpus/黄帝内经.txt#L1926)　是故平氣之道，近而奇偶制小其服也，遠而奇偶制大其服也。大則數少，小則數多，多則九之，少則二之。奇之不去則偶之，是…

其余引文　[《素问》1934–1935 行](../../corpus/黄帝内经.txt#L1934-L1935)、[《素问》1937 行](../../corpus/黄帝内经.txt#L1937)

**Lean 证据**　[`coherent`](../../formal/MedicalHarness/Studies/SWCore.lean#L45)、[`entails`](../../formal/MedicalHarness/Studies/SWCore.lean#L49)、[`source`](../../formal/MedicalHarness/Studies/SW74C.lean#L27)、[`middle`](../../formal/MedicalHarness/Studies/SW74C.lean#L32)、[`range`](../../formal/MedicalHarness/Studies/SW74C.lean#L37)、[`recover`](../../formal/MedicalHarness/Studies/SW74C.lean#L42)

完整引文、假设和计算结果可按 `SW74C.source` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sw74c-time"></a>

## 有胜则复能否不分客主而通用？

**前提矛盾**　普通有胜、有胜而属客主、普通无胜均可各自相容。强令客主有胜也必复则矛盾。

**读法和前提**

- 胜先复后，前三气后三气仅作常位。一般命题中的无胜则否按无复读。客主之胜单列例外，不据时段推断已发生。

**原文依据**

- [《素问》至真要大论篇第七十四 · 第 1898 行](../../corpus/黄帝内经.txt#L1898)　帝曰：「勝復之動，時有常乎？氣有必乎？」
- [《素问》至真要大论篇第七十四 · 第 1899 行](../../corpus/黄帝内经.txt#L1899)　歧伯曰：「時有常位而氣無必也。」
- [《素问》至真要大论篇第七十四 · 第 1901 行](../../corpus/黄帝内经.txt#L1901)　歧伯曰：「初氣，終三氣，天氣主之，勝之常也。四氣，盡終氣，地氣主之，復之常也。有勝則復，無勝則否。」

其余引文　[《素问》1902–1903 行](../../corpus/黄帝内经.txt#L1902-L1903)、[《素问》1908–1909 行](../../corpus/黄帝内经.txt#L1908-L1909)、[《素问》1943 行](../../corpus/黄帝内经.txt#L1943)

**Lean 证据**　[`variants`](../../formal/MedicalHarness/Studies/SW74C.lean#L65)、[`ordinary`](../../formal/MedicalHarness/Studies/SW74C.lean#L69)、[`collapsed`](../../formal/MedicalHarness/Studies/SW74C.lean#L73)、[`boundary`](../../formal/MedicalHarness/Studies/SW74C.lean#L79)

完整引文、假设和计算结果可按 `SW74C.time` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sw74c-parity"></a>

## 四种君臣配比的奇偶与所列总数奇偶相合吗？

**已证明**　总数三、六、五、八依次奇偶奇偶，合于原次。不由奇偶推出大小。

**读法和前提**

- 只加君、臣实列数，暂不把佐使计入。

**原文依据**

- [《素问》至真要大论篇第七十四 · 第 1925 行](../../corpus/黄帝内经.txt#L1925)　歧伯曰：「氣有高下，病有遠近，證有中外，治有輕重，適其至所為故也。〈大要〉曰：「君一臣二，奇之制也。君二臣四，偶…
- [《素问》至真要大论篇第七十四 · 第 1926 行](../../corpus/黄帝内经.txt#L1926)　是故平氣之道，近而奇偶制小其服也，遠而奇偶制大其服也。大則數少，小則數多，多則九之，少則二之。奇之不去則偶之，是…

**Lean 证据**　[`parity`](../../formal/MedicalHarness/Studies/SW74C.lean#L80)

完整引文、假设和计算结果可按 `SW74C.parity` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sw74c-hosts"></a>

## 六气客主之胜如何依位置分症，哪几行不能补成客主两项？

**已证明**　厥阴客胜在上列耳鸣，在泉列大关节不利。阳明司天和太阳在泉两处不给未记的客主分支。仅以阳明客胜不能触发清复内余之咳。

**读法和前提**

- 阳明司天只列清复内余，太阳在泉只列寒复内余，均保留原条件。客主气胜与天地主胜分开。
- 各条按列出的对象与条件单向读取。未载的判断不作否定，不跨表递推。

**原文依据**

- [《素问》至真要大论篇第七十四 · 第 1900 行](../../corpus/黄帝内经.txt#L1900)　帝曰：「願聞其道也。」
- [《素问》至真要大论篇第七十四 · 第 1904 行](../../corpus/黄帝内经.txt#L1904)　帝曰：「復而反病，何也？」
- [《素问》至真要大论篇第七十四 · 第 1905 行](../../corpus/黄帝内经.txt#L1905)　歧伯曰：「居非其位，不相得也。大復其勝則主勝之，故反病也。所謂火燥熱也。」

其余引文　[《素问》1906 行](../../corpus/黄帝内经.txt#L1906)、[《素问》1910–1919 行](../../corpus/黄帝内经.txt#L1910-L1919)

**Lean 证据**　[`coherent`](../../formal/MedicalHarness/Studies/SWCore.lean#L45)、[`hostsRows`](../../formal/MedicalHarness/Studies/SWMore74C.lean#L78)、[`hostsTest1`](../../formal/MedicalHarness/Studies/SWMore74C.lean#L80)、[`hostsTest2`](../../formal/MedicalHarness/Studies/SWMore74C.lean#L85)、[`hostsTest3`](../../formal/MedicalHarness/Studies/SWMore74C.lean#L90)

完整引文、假设和计算结果可按 `SW74C.hosts` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sw74c-rhythm"></a>

## 六气至脉、按脉和主味先后如何区分？

**已证明**　少阳与太阳同见大，但一浮一长。诸阴与诸阳按后鼓否有别。少阳少阴主味先后同，至脉仍异。

**读法和前提**

- 把六气来脉、按后反应分开。第1955行依大要引语保留先后，不改成同时使用。
- 各条按列出的对象与条件单向读取。未载的判断不作否定，不跨表递推。

**原文依据**

- [《素问》至真要大论篇第七十四 · 第 1920 行](../../corpus/黄帝内经.txt#L1920)　帝曰：「陽明，何謂也？」
- [《素问》至真要大论篇第七十四 · 第 1921 行](../../corpus/黄帝内经.txt#L1921)　歧伯曰：「兩陽合明也。」
- [《素问》至真要大论篇第七十四 · 第 1922 行](../../corpus/黄帝内经.txt#L1922)　帝曰：「厥陰，何也？」

其余引文　[《素问》1923–1924 行](../../corpus/黄帝内经.txt#L1923-L1924)、[《素问》1927–1933 行](../../corpus/黄帝内经.txt#L1927-L1933)、[《素问》1936 行](../../corpus/黄帝内经.txt#L1936)、[《素问》1938–1942 行](../../corpus/黄帝内经.txt#L1938-L1942)、[《素问》1944–1957 行](../../corpus/黄帝内经.txt#L1944-L1957)

**Lean 证据**　[`coherent`](../../formal/MedicalHarness/Studies/SWCore.lean#L45)、[`rhythmRows`](../../formal/MedicalHarness/Studies/SWMore74C.lean#L152)、[`rhythmTest1`](../../formal/MedicalHarness/Studies/SWMore74C.lean#L154)、[`rhythmTest2`](../../formal/MedicalHarness/Studies/SWMore74C.lean#L159)、[`rhythmTest3`](../../formal/MedicalHarness/Studies/SWMore74C.lean#L164)、[`rhythmTest4`](../../formal/MedicalHarness/Studies/SWMore74C.lean#L169)

完整引文、假设和计算结果可按 `SW74C.rhythm` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-sw74c-order"></a>

## 近奇远偶与汗下禁句同用于一方时，哪几种组合相容？

**已证明**　原读下近与汗、远与下各有冲突。王注下改为近与下、远与汗冲突。每条规范单独都有模型，放弃同一方次合用的前提就不能据此判全篇矛盾。

**读法和前提**

- 假定每次确知近远之一和汗下之一，限同一方、同一时点、同一奇偶含义，两条规范都必须满足。
- 据经文汗禁奇、下禁偶。另据王注、吴注和《类经》互换所禁的奇偶。不把服量大小等同于奇偶。

**校读对照**　[SW.1925.order](../校读/素问.md#case-sw-1925-order)

**原文依据**

- [《素问》至真要大论篇第七十四 · 第 1925 行](../../corpus/黄帝内经.txt#L1925)　近者奇之，遠者偶之，汗者不以奇，下者不以偶
- [《素问》至真要大论篇第七十四 · 第 1926 行](../../corpus/黄帝内经.txt#L1926)　近而奇偶制小其服也，遠而奇偶制大其服也

**Lean 证据**　[`parity`](../../formal/MedicalHarness/Studies/SW74C.lean#L80)、[`solution_iff`](../../formal/MedicalHarness/Studies/ReadingConsequences.lean#L17)、[`unique`](../../formal/MedicalHarness/Studies/ReadingConsequences.lean#L24)、[`fork`](../../formal/MedicalHarness/Studies/ReadingConsequences.lean#L27)、[`each_alone`](../../formal/MedicalHarness/Studies/ReadingConsequences.lean#L33)

完整引文、假设和计算结果可按 `SW74C.order` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 24 个不同的定理，其中 9 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 60 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [SW74D　《素问》第 74 篇病机至篇末](SW74D.md)。
