# WB00A　《温病条辨》书名、原序与凡例

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB00A.lean) · [统一数据](../../data/medical-harness.json)

本批 5 个研究问题，已证明 2 项，已反驳 1 项，前提不足 2 项。

[底本第 1–22 行](../../corpus/温病条辨.txt#L1-L22)共 15 个非标题行，本批直接引用其中 15 行。引用行数只供查漏。

本批有分项的正文行 15/15。共 161 个分项，其中 148 项在条件齐备时保留原语气，13 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [WBA.12.a](../校读/温病条辨.md#case-wba-12-a) | 是書分為五卷 | 五卷为本序例自述，附卷另记，现存篇章据实分列 |
| [WBA.13.a](../校读/温病条辨.md#case-wba-13-a) | 第四條謂溫毒 | 温毒同暑温湿温统属例外，第四条另列温疟 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb00a-branches"></a>

## 凡例把暑温与湿温收入书中，能否据此援用上焦第四条？

**已证明**　两类均在名录且明确排除于第四条。凡例称五卷，实收卷一至六，末两卷分别论产、儿。各段另列写法、引经、剂量和例外等，诸家评议、疗效与著述史未作事实证明。

**读法和前提**

- 原序为吴瑭自述，包括父病、犹子病温、京师温疫、采辑及友人促成书，所述存活数没有对照组。
- 凡例十四段以段首行区分。实收目录只数带卷次的篇题，原病篇另列，凡例首卷、末附一卷的口径不强行换算。
- 采用首题九类与第四条适用性解释，兼湿与湿退分时。

**原文依据**

- [《温病条辨》 · 第 1 行](../../corpus/温病条辨.txt#L1)　《溫病條辨》
- [《温病条辨》问心堂温病条辨原序 · 第 3 行](../../corpus/温病条辨.txt#L3)　問心堂溫病條辨原序
- [《温病条辨》问心堂温病条辨原序 · 第 5 行](../../corpus/温病条辨.txt#L5)　因有志採輯歷代名賢著述，去其駁雜，取其精微，間附己意，以及考驗，合成一書，名曰《溫病條辨》

其余引文　[《温病条辨》7–22 行](../../corpus/温病条辨.txt#L7-L22)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB00A.lean#L35)、[`trials`](../../formal/MedicalHarness/Studies/WB00A.lean#L37)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`inventory`](../../formal/MedicalHarness/Studies/WB00A.lean#L44)、[`extension_faithful`](../../formal/MedicalHarness/Exceptions.lean#L59)、[`included_but_excepted`](../../formal/MedicalHarness/Studies/WB00A.lean#L48)

完整引文、假设和计算结果可按 `WB00A.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb00a-directory"></a>

## 凡例所述卷数与实收卷首如何对照，卷尾材料属于哪一卷？

**已证明**　实收六个不同卷首。补论方下清单仍归卷一，中、下焦末段分别归卷二、卷三，附方与结语分别归卷五、卷六。

**读法和前提**

- 以连续卷题为边界。原病篇另列，卷一补论不独立起卷。只据底本记录篇章次序，末附二卷的自述顺序不移动实际卷题。

**原文依据**

- [《温病条辨》凡例 · 第 12 行](../../corpus/温病条辨.txt#L12)　一、是書分為五卷，首卷歷引經文為綱，分注為目，原溫病之始。卷一為上焦篇，凡一切溫病之属上焦者係之。卷二為中焦篇，…
- [《温病条辨》原病篇 · 第 24 行](../../corpus/温病条辨.txt#L24)　原病篇
- [《温病条辨》卷一·上焦篇 · 第 84 行](../../corpus/温病条辨.txt#L84)　卷一·上焦篇

其余引文　[《温病条辨》86 行](../../corpus/温病条辨.txt#L86)、[《温病条辨》207 行](../../corpus/温病条辨.txt#L207)、[《温病条辨》265 行](../../corpus/温病条辨.txt#L265)、[《温病条辨》294 行](../../corpus/温病条辨.txt#L294)、[《温病条辨》332 行](../../corpus/温病条辨.txt#L332)、[《温病条辨》355 行](../../corpus/温病条辨.txt#L355)、[《温病条辨》413 行](../../corpus/温病条辨.txt#L413)、[《温病条辨》440–442 行](../../corpus/温病条辨.txt#L440-L442)、[《温病条辨》597 行](../../corpus/温病条辨.txt#L597)、[《温病条辨》627 行](../../corpus/温病条辨.txt#L627)、[《温病条辨》714–716 行](../../corpus/温病条辨.txt#L714-L716)、[《温病条辨》954 行](../../corpus/温病条辨.txt#L954)、[《温病条辨》967 行](../../corpus/温病条辨.txt#L967)、[《温病条辨》969–971 行](../../corpus/温病条辨.txt#L969-L971)、[《温病条辨》1125 行](../../corpus/温病条辨.txt#L1125)、[《温病条辨》1158 行](../../corpus/温病条辨.txt#L1158)、[《温病条辨》1224 行](../../corpus/温病条辨.txt#L1224)、[《温病条辨》1335 行](../../corpus/温病条辨.txt#L1335)、[《温病条辨》1342 行](../../corpus/温病条辨.txt#L1342)、[《温病条辨》1344 行](../../corpus/温病条辨.txt#L1344)、[《温病条辨》1420 行](../../corpus/温病条辨.txt#L1420)、[《温病条辨》1495 行](../../corpus/温病条辨.txt#L1495)、[《温病条辨》1497 行](../../corpus/温病条辨.txt#L1497)、[《温病条辨》1630 行](../../corpus/温病条辨.txt#L1630)

**Lean 证据**　[`limits`](../../formal/MedicalHarness/Studies/WBMoreLinks.lean#L37)

完整引文、假设和计算结果可按 `WB00A.directory` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb00a-histories"></a>

## 原序及各篇选录的个案，能由记载的先后关系单独确定另一处理的结局吗？

**前提不足**　九例各有至少两个不同叙事节点。固定所记结局，另一处理下的结局可以相同也可以不同。作者把结局归于某药或某法，是书中解释。

**读法和前提**

- 每例按原段选录不重复的叙事节点，不比较不同人的时间序号。原序巧官病、黄氏妊娠和儿科个案分人记录。
- 把某一结局是否出现作为布尔量，只给实际处理下的值，不另加因果律或对照资料。

**原文依据**

- [《温病条辨》问心堂温病条辨原序 · 第 5 行](../../corpus/温病条辨.txt#L5)　夫立德立功立言，聖賢事也，瑭何人斯，敢以自任？緣瑭十九歲時，父病年餘，至於不起，瑭愧恨難名，哀痛欲絕，以為父病不…
- [《温病条辨》补秋燥胜气论 第 6 条 · 第 406 行](../../corpus/温病条辨.txt#L406)　〔附治驗〕丙辰年，瑭治一山陰幕友車姓，年五十五歲，鬚髮已白大半。臍左堅大如盤，隱隱微痛，不大便數十日。先延外科治…
- [《温病条辨》补秋燥胜气论 第 6 条 · 第 407 行](../../corpus/温病条辨.txt#L407)　乙丑年，治通廷尉，久疝不愈。時年六十八歲。先是通廷尉外任時，每發疝，醫者必用人參，故留邪在絡，久不得愈。至乙丑季…

其余引文　[《温病条辨》1452 行](../../corpus/温病条辨.txt#L1452)、[《温病条辨》1468 行](../../corpus/温病条辨.txt#L1468)、[《温病条辨》1472 行](../../corpus/温病条辨.txt#L1472)、[《温病条辨》1564 行](../../corpus/温病条辨.txt#L1564)、[《温病条辨》1609 行](../../corpus/温病条辨.txt#L1609)、[《温病条辨》1621 行](../../corpus/温病条辨.txt#L1621)

**Lean 证据**　[`records`](../../formal/MedicalHarness/Studies/WBMoreCases.lean#L37)、[`order`](../../formal/MedicalHarness/Studies/WBMoreCases.lean#L30)、[`no_counterfactual`](../../formal/MedicalHarness/Studies/WBMoreCases.lean#L44)

完整引文、假设和计算结果可按 `WB00A.histories` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb00a-principles"></a>

## 先知治法是否意味着治法唯一决定方名？

**已反驳**　识证先于择方与同法多方相容。给定同法异方的见证已能反驳一法一方。湿退热存属后续阶段，不能只据先前兼湿延续原限制。

**读法和前提**

- 先后用三个时点，法同方异按同法有两个不同方的存在句解释。方似同限于相似，不把它作为相同方名。
- 凡例中诸家评价、推尊仲景、九分一分的木工比喻和立规矩的自述均归吴瑭，未用来判定历史功过。

**原文依据**

- [《温病条辨》凡例 · 第 10 行](../../corpus/温病条辨.txt#L10)　一、是書雖為溫病而設，實可羽翼傷寒。若真能識得傷寒，斷不致疑麻桂之法不可用；若真能識得溫病，斷不致以辛溫治傷寒之…
- [《温病条辨》凡例 · 第 11 行](../../corpus/温病条辨.txt#L11)　一、晉唐以來諸名家，其識見學問工夫，未易窺測，瑭豈敢輕率毀謗乎？奈溫病一症，諸賢悉未能透過此關，多所彌縫補救，皆…
- [《温病条辨》凡例 · 第 16 行](../../corpus/温病条辨.txt#L16)　一、《傷寒論》六經，由表入裏，由淺及深，須橫看；《本論》論三焦，由上及下，亦由淺入深，須豎看，與《傷寒論》為對待…

其余引文　[《温病条辨》18 行](../../corpus/温病条辨.txt#L18)、[《温病条辨》21–22 行](../../corpus/温病条辨.txt#L21-L22)

**Lean 证据**　[`principlesChecked`](../../formal/MedicalHarness/Studies/WBPassagesOrigin.lean#L23)、[`principlesModels`](../../formal/MedicalHarness/Studies/WBPassagesOrigin.lean#L25)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)、[`same_method`](../../formal/MedicalHarness/Studies/WBPassagesOrigin.lean#L36)、[`stage_order`](../../formal/MedicalHarness/Studies/WBPassagesOrigin.lean#L41)

完整引文、假设和计算结果可按 `WB00A.principles` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb00a-measure"></a>

## 十衰其六至九是在规定方中药量吗？

**前提不足**　依引文顺序，十份中所余依次为四、三、二、一。任一给定程度都能配两个不同的量值，故单凭引文不能确定方量。

**读法和前提**

- 把十衰其几暂按病势十份中已衰的份数，方中用量另设正整数变量。没有补入剂量与病势的换算。
- 甘草用量和儿科痘证逐日加药是作者批评的例子。十份是本段的文本模型，不能当作疗效统计。

**原文依据**

- [《温病条辨》凡例 · 第 17 行](../../corpus/温病条辨.txt#L17)　一、方中所定分量，宜多宜少，不過大概而已，尚須臨證者自行斟酌。蓋藥必中病而後可，病重藥輕，見病不愈，反生疑惑。若…

**Lean 证据**　[`measureChecked`](../../formal/MedicalHarness/Studies/WBPassagesOrigin.lean#L60)、[`measureModels`](../../formal/MedicalHarness/Studies/WBPassagesOrigin.lean#L62)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)、[`ordered`](../../formal/MedicalHarness/Studies/WBPassagesOrigin.lean#L70)、[`free_amount`](../../formal/MedicalHarness/Studies/WBPassagesOrigin.lean#L72)

完整引文、假设和计算结果可按 `WB00A.measure` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 19 个不同的定理，其中 12 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 55 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB00B　《温病条辨》原病篇第 1–8 条](WB00B.md)。
