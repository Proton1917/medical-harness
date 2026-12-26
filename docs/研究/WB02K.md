# WB02K　《温病条辨》第 85–99 条

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB02K.lean) · [统一数据](../../data/medical-harness.json)

本批 5 个研究问题，已证明 3 项，前提不足 2 项。

[底本第 881–952 行](../../corpus/温病条辨.txt#L881-L952)共 72 个非标题行，本批直接引用其中 71 行。引用行数只供查漏。

本批有分项的正文行 72/72。共 613 个分项，其中 606 项在条件齐备时保留原语气，7 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [WBB.wet](../校读/温病条辨.md#case-wbb-wet) | 皆溫為之也 | 湿所致 |
| [WBB.hunger](../校读/温病条辨.md#case-wbb-hunger) | 撐不死的痢疾 | 读䐜，指邪正相争而胀 |
| [WBBEnd.costus](../校读/温病条辨.md#case-wbbend-costus) | 木香（一錢） | 底本一钱 |
| [WBBEnd.damp](../校读/温病条辨.md#case-wbbend-damp) | 暑濕風寒 | 保留暑湿与风湿门 |
| [WBB.cardamom](../校读/温病条辨.md#case-wbb-cardamom) | 白蔻仁（錢） | 一钱 |
| [WBBEnd.fuling](../校读/温病条辨.md#case-wbbend-fuling) | 茯苓（三錢） | 底本三钱 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb02k-branches"></a>

## 渴不多饮能替换成不渴吗？滞与利颠倒后判断是否相同？

**已证明**　交换两项渴饮证据后第九十一、九十五条各自均失据。若先滞后利，颠倒次序即不满足该易治支。概括语未覆盖病程、老年及部位限制。

**读法和前提**

- 滞下与自利依第八十六条分别登记。渴不多饮与不渴分别入证。先后比较仅取滞与利这一维，未定同时。
- 难易各据单项线索，老年久衰另有特例，未设多条并见时的综合评分。

**原文依据**

- [《温病条辨》湿温 第 85 条 · 第 881 行](../../corpus/温病条辨.txt#L881)　八五、舌白脘悶，寒起四末，渴喜熱飲，濕蘊之故，名曰濕瘧，厚朴草果湯主之。
- [《温病条辨》湿温 第 85 条 · 第 886 行](../../corpus/温病条辨.txt#L886)　按中焦之瘧，脾胃正當其沖。偏於熱者胃受之，法則偏於救胃；偏於濕者脾受之，法則偏於救脾。胃，陽腑也，救胃必用甘寒苦…
- [《温病条辨》湿温 第 86 条 · 第 887 行](../../corpus/温病条辨.txt#L887)　八六、濕溫內蘊，夾雜飲食停滯，氣不得運，血不得行，遂成滯下，俗名痢疾，古稱重證，以其深入臟腑也。初起腹痛脹者易治…

其余引文　[《温病条辨》888–889 行](../../corpus/温病条辨.txt#L888-L889)、[《温病条辨》894–895 行](../../corpus/温病条辨.txt#L894-L895)、[《温病条辨》900 行](../../corpus/温病条辨.txt#L900)、[《温病条辨》905–906 行](../../corpus/温病条辨.txt#L905-L906)、[《温病条辨》909 行](../../corpus/温病条辨.txt#L909)、[《温病条辨》914 行](../../corpus/温病条辨.txt#L914)、[《温病条辨》918 行](../../corpus/温病条辨.txt#L918)、[《温病条辨》923 行](../../corpus/温病条辨.txt#L923)、[《温病条辨》928 行](../../corpus/温病条辨.txt#L928)、[《温病条辨》933 行](../../corpus/温病条辨.txt#L933)、[《温病条辨》938 行](../../corpus/温病条辨.txt#L938)、[《温病条辨》943 行](../../corpus/温病条辨.txt#L943)、[《温病条辨》948 行](../../corpus/温病条辨.txt#L948)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB02K.lean#L52)、[`trials`](../../formal/MedicalHarness/Studies/WB02K.lean#L54)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`drinks`](../../formal/MedicalHarness/Studies/WB02K.lean#L58)、[`reverse`](../../formal/MedicalHarness/Studies/WB02K.lean#L64)

完整引文、假设和计算结果可按 `WB02K.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02k-recipes"></a>

## 本批逐味列出的方剂有几项药材或复方原料，哪些分量有明文？

**已证明**　核录 12 方、81 项主列原料。明确分量 80 项，其余 1 项无确定数值。按方逐项核验药名不重、量值有无及分量分子分母为正。方后有另加、移除或复引时以原句为限，未证明临床效果。

**读法和前提**

- 按方题与药行逐味登记。括注内炮制、代用、按语与另加的辅料不重复计为主列。按各味所注古单位分项，不折算今量。
- 活人败毒散以上各一两仅及桔梗及之前九味。滑石藿香汤白蔻仁仅写钱，不推一钱。

**原文依据**

- [《温病条辨》湿温 第 85 条 · 第 883 行](../../corpus/温病条辨.txt#L883)　厚朴草果湯方（苦辛溫法）
- [《温病条辨》湿温 第 85 条 · 第 884 行](../../corpus/温病条辨.txt#L884)　厚朴（一錢五分）　杏仁（一錢五分）　草果（一錢）　半夏（二錢）　茯苓塊（三錢）　廣皮（一錢）
- [《温病条辨》湿温 第 85 条 · 第 885 行](../../corpus/温病条辨.txt#L885)　水五杯，煮取二杯，分二次，溫服。

其余引文　[《温病条辨》892–894 行](../../corpus/温病条辨.txt#L892-L894)、[《温病条辨》897–899 行](../../corpus/温病条辨.txt#L897-L899)、[《温病条辨》902–905 行](../../corpus/温病条辨.txt#L902-L905)、[《温病条辨》911–913 行](../../corpus/温病条辨.txt#L911-L913)、[《温病条辨》920–922 行](../../corpus/温病条辨.txt#L920-L922)、[《温病条辨》925–927 行](../../corpus/温病条辨.txt#L925-L927)、[《温病条辨》930–932 行](../../corpus/温病条辨.txt#L930-L932)、[《温病条辨》935–937 行](../../corpus/温病条辨.txt#L935-L937)、[《温病条辨》940–942 行](../../corpus/温病条辨.txt#L940-L942)、[《温病条辨》945–947 行](../../corpus/温病条辨.txt#L945-L947)、[《温病条辨》950–952 行](../../corpus/温病条辨.txt#L950-L952)

**Lean 证据**　[`check02K`](../../formal/MedicalHarness/Studies/WBMoreRecipes2.lean#L720)、[`each_recipe`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L45)、[`no_invented_amount`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L51)、[`kept_iff`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L59)、[`missing_one`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L64)

完整引文、假设和计算结果可按 `WB02K.recipes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02k-changes"></a>

## 本批方后增删逐项对照所指底方，能否按原名直接处理？

**已证明**　明列的新增名目与底方主列没有同名项，未把原方外的兼证加味一并加入。

**读法和前提**

- 只比对主列原词。去药只移走同名项，新增同名项不重复计数。计算结果是文字差异，不能据此拼制完整处方。

**原文依据**

- [《温病条辨》寒湿 第 45 条 · 第 642 行](../../corpus/温病条辨.txt#L642)　五苓散（甘溫淡法）
- [《温病条辨》寒湿 第 45 条 · 第 643 行](../../corpus/温病条辨.txt#L643)　豬苓（一兩）　赤朮（一兩）　茯苓（一兩）　澤瀉（一兩六錢）　桂枝（五錢）
- [《温病条辨》湿温 第 92 条 · 第 916 行](../../corpus/温病条辨.txt#L916)　五苓散加寒水石方（辛溫淡復寒法）
- [《温病条辨》湿温 第 92 条 · 第 917 行](../../corpus/温病条辨.txt#L917)　即於五苓散內加寒水石三錢，如服五苓散法，久痢不在用之。

**Lean 证据**　[`compare02K`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L94)、[`membership`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L22)、[`absent_iff`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L26)、[`duplicate_iff`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L29)

完整引文、假设和计算结果可按 `WB02K.changes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02k-commentary"></a>

## 就滞下禁忌与红白加减，撤去“渴喜热饮”后还能单凭所选解释推出“湿漫于中喜热以开”吗？

**前提不足**　本组 26 项分别有相容模型。指定分支撤去该前件后，同一组剩余证据允许判断成立或不成立。虚实和频下限制分别保留。未核实所述病机、疗效或其余未拆分的说明。

**读法和前提**

- 按每一段的说话人与局部语境列单向解释。表内前件齐备时接受本行判断，未明项不按否定处理，其他条文不补入。
- 仅在第 882 行所选读法中撤去“渴喜热饮”，保留同支其他证据。

**原文依据**

- [《温病条辨》湿温 第 85 条 · 第 882 行](../../corpus/温病条辨.txt#L882)　此熱少濕多之證。舌白脘悶，皆溫為之也；寒起四末，濕鬱脾陽，脾主四肢，故寒起於此；渴，熱也，當喜涼飲，而反喜熱飲者…
- [《温病条辨》湿温 第 87 条 · 第 890 行](../../corpus/温病条辨.txt#L890)　既自利（俗謂泄瀉）矣，理當快利，而又不爽者何？蓋濕中藏熱，氣為濕熱鬱傷，而不得暢遂其本性，故滯。臟腑之中，全賴此…
- [《温病条辨》湿温 第 87 条 · 第 891 行](../../corpus/温病条辨.txt#L891)　按浙人倪涵初，作瘧痢三方，於痢疾條下，先立禁汗、禁分利、禁大下、禁溫補之法，是誠見世之妄醫者，誤汗、誤下、誤分利…

其余引文　[《温病条辨》896 行](../../corpus/温病条辨.txt#L896)、[《温病条辨》899 行](../../corpus/温病条辨.txt#L899)、[《温病条辨》901 行](../../corpus/温病条辨.txt#L901)、[《温病条辨》905 行](../../corpus/温病条辨.txt#L905)、[《温病条辨》907 行](../../corpus/温病条辨.txt#L907)、[《温病条辨》910 行](../../corpus/温病条辨.txt#L910)、[《温病条辨》915 行](../../corpus/温病条辨.txt#L915)、[《温病条辨》917 行](../../corpus/温病条辨.txt#L917)、[《温病条辨》919 行](../../corpus/温病条辨.txt#L919)、[《温病条辨》924 行](../../corpus/温病条辨.txt#L924)、[《温病条辨》929 行](../../corpus/温病条辨.txt#L929)、[《温病条辨》934 行](../../corpus/温病条辨.txt#L934)、[《温病条辨》939 行](../../corpus/温病条辨.txt#L939)、[《温病条辨》944 行](../../corpus/温病条辨.txt#L944)、[《温病条辨》949 行](../../corpus/温病条辨.txt#L949)

**Lean 证据**　[`ok02K`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L342)、[`applies02K`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L344)、[`border02K`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L349)、[`aligned`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L11)、[`outcomes`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L24)、[`checked_row`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L36)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)

完整引文、假设和计算结果可按 `WB02K.commentary` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02k-proverb"></a>

## 谚语中知饿和腹胀是在指示禁食、多食吗？

**前提不足**　知饿与病机尚浅可以和两种相反的命令取值共存，单凭征象不能推出禁食。痢疾一支同样不触发时人的多食主张。谚语依作者解释读作邪正相争而胀，不作多进食。

**读法和前提**

- 原谚作撑，解释中另作䐜，保留原字，暂读后者为腹胀。按作者句读以知饿、䐜记录病情征象，时人读法另列。
- 只从征象与轻重关系推论，另要求同一时点强令饥饿和嘱进食不同时成立。少愈限制不前移至初病。中焦疟法的篇间阅读提示与痢疾谚语分开。

**原文依据**

- [《温病条辨》湿温 第 85 条 · 第 886 行](../../corpus/温病条辨.txt#L886)　按中焦之瘧，脾胃正當其沖。偏於熱者胃受之，法則偏於救胃；偏於濕者脾受之，法則偏於救脾。胃，陽腑也，救胃必用甘寒苦…
- [《温病条辨》湿温 第 86 条 · 第 887 行](../../corpus/温病条辨.txt#L887)　八六、濕溫內蘊，夾雜飲食停滯，氣不得運，血不得行，遂成滯下，俗名痢疾，古稱重證，以其深入臟腑也。初起腹痛脹者易治…
- [《温病条辨》湿温 第 86 条 · 第 888 行](../../corpus/温病条辨.txt#L888)　此痢疾之大綱。雖羅列難治易治十數條，總不出邪機向外者易治，深入臟絡者難治也。諺云：餓不死的傷寒，撐不死的痢疾。時…

**Lean 证据**　[`proverbChecked`](../../formal/MedicalHarness/Studies/WBPassagesMiddle.lean#L220)、[`proverbModels`](../../formal/MedicalHarness/Studies/WBPassagesMiddle.lean#L222)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)、[`not_an_order`](../../formal/MedicalHarness/Studies/WBPassagesMiddle.lean#L237)、[`separate_speakers`](../../formal/MedicalHarness/Studies/WBPassagesMiddle.lean#L243)

完整引文、假设和计算结果可按 `WB02K.proverb` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 25 个不同的定理，其中 7 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 73 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB02L　《温病条辨》秋燥第 100–102 条](WB02L.md)。
