# WB02G　《温病条辨》第 51–53 条及附录

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB02G.lean) · [统一数据](../../data/medical-harness.json)

本批 7 个研究问题，已证明 5 项，前提不足 2 项。

[底本第 674–712 行](../../corpus/温病条辨.txt#L674-L712)共 39 个非标题行，本批直接引用其中 39 行。引用行数只供查漏。

本批有分项的正文行 39/39。共 324 个分项，其中 314 项在条件齐备时保留原语气，10 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [WBC.middle](../校读/温病条辨.md#case-wbc-middle) | 中土濕而厥陰肝木 | 依本句作中土湿 |
| [WBC.lizhong](../校读/温病条辨.md#case-wbc-lizhong) | 悉照《金匱》原文 | 吴氏自称照金匮，方名据吴氏改汤，水量依本书杯制 |
| [WBC.ginseng](../校读/温病条辨.md#case-wbc-ginseng) | 原方無人參 | 吴氏加人参一两，柯琴疑脱仍作引说 |
| [WBC.rescue](../校读/温病条辨.md#case-wbc-rescue) | 厚朴（三錢） | 底本三钱 |
| [WBC.pregnant](../校读/温病条辨.md#case-wbc-pregnant) | 惟孕婦忌之 | 兼治记录和孕妇禁忌并列保留 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb02g-branches"></a>

## 霍乱的两组表现是否都要出现，干霍乱能否按名称套入？

**已证明**　两种表现分别可成立，要求并见与寒热互斥冲突。第五十三条原有证据不满足第五十一条。附录方义、治验和诸俗名未作跨书等价。

**读法和前提**

- 同次寒热与不寒热不共存，既吐且利为第五十一条两支共有。欲吐利而不得与已吐利分开。
- 第五十三条俗名只在本条成立。《外台》附录、吴按所引《医方集解》、立生丹和独胜散另定位。

**原文依据**

- [《温病条辨》寒湿 第 51 条 · 第 674 行](../../corpus/温病条辨.txt#L674)　五一、濕傷脾胃兩陽，既吐且利，寒熱身痛，或不寒熱，但腹中痛，名曰霍亂。寒多，不欲飲水者，理中湯主之。熱多，欲飲水…
- [《温病条辨》寒湿 第 51 条 · 第 679 行](../../corpus/温病条辨.txt#L679)　〔加減法〕若臍上築者，腎氣動也，去朮加桂四兩。吐多者，去朮加生薑三兩。下多者還用術。悸者加茯苓二兩。渴欲飲水者，…
- [《温病条辨》寒湿 第 51 条 · 第 681 行](../../corpus/温病条辨.txt#L681)　〔加減法〕腹滿者，加厚朴、廣皮各一兩。渴甚面赤，脈大緊而急，扇扇不知涼，飲冰不知冷，腹痛甚，時時躁煩者，格陽也，…

其余引文　[《温病条辨》686–687 行](../../corpus/温病条辨.txt#L686-L687)、[《温病条辨》691 行](../../corpus/温病条辨.txt#L691)、[《温病条辨》701 行](../../corpus/温病条辨.txt#L701)、[《温病条辨》704–705 行](../../corpus/温病条辨.txt#L704-L705)、[《温病条辨》708–709 行](../../corpus/温病条辨.txt#L708-L709)、[《温病条辨》712 行](../../corpus/温病条辨.txt#L712)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB02G.lean#L34)、[`trials`](../../formal/MedicalHarness/Studies/WB02G.lean#L36)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`split_cases`](../../formal/MedicalHarness/Studies/WB02G.lean#L42)、[`exclusive`](../../formal/MedicalHarness/Studies/WB02G.lean#L46)

完整引文、假设和计算结果可按 `WB02G.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02g-recipes"></a>

## 本批逐味列出的方剂有几项药材或复方原料，哪些分量有明文？

**已证明**　核录 7 方、26 项主列原料。明确分量 25 项，其余 1 项无确定数值。按方逐项核验药名不重、量值有无及分量分子分母为正。方后有另加、移除或复引时以原句为限，未证明临床效果。

**读法和前提**

- 按方题与药行逐味登记。括注内炮制、代用、按语与另加的辅料不重复计为主列。按各味所注古单位分项，不折算今量。
- 理中汤各三两分配给前列四味。四逆汤加人参据明列计。立生丹方后蟾酥作为制丸加料保留在方后文，未计入主列。

**原文依据**

- [《温病条辨》寒湿 第 51 条 · 第 676 行](../../corpus/温病条辨.txt#L676)　理中湯方（甘熱微苦法，此方分量以及後加減法，悉照《金匱》原文，用者臨時斟酌）
- [《温病条辨》寒湿 第 51 条 · 第 677 行](../../corpus/温病条辨.txt#L677)　人參　甘草　白朮　乾薑（各三兩）
- [《温病条辨》寒湿 第 51 条 · 第 678 行](../../corpus/温病条辨.txt#L678)　水八杯，煮取三杯，溫服一杯，日三服。

其余引文　[《温病条辨》679 行](../../corpus/温病条辨.txt#L679)、[《温病条辨》683–685 行](../../corpus/温病条辨.txt#L683-L685)、[《温病条辨》693–699 行](../../corpus/温病条辨.txt#L693-L699)、[《温病条辨》701–703 行](../../corpus/温病条辨.txt#L701-L703)、[《温病条辨》705–707 行](../../corpus/温病条辨.txt#L705-L707)、[《温病条辨》709–711 行](../../corpus/温病条辨.txt#L709-L711)

**Lean 证据**　[`check02G`](../../formal/MedicalHarness/Studies/WBMoreRecipes2.lean#L328)、[`each_recipe`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L45)、[`no_invented_amount`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L51)、[`kept_iff`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L59)、[`missing_one`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L64)

完整引文、假设和计算结果可按 `WB02G.recipes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02g-changes"></a>

## 本批方后增删逐项对照所指底方，能否按原名直接处理？

**已证明**　五苓散原有桂枝，方后足前成二两指合计量。不得再算一味。

**读法和前提**

- 只比对主列原词。去药只移走同名项，新增同名项不重复计数。计算结果是文字差异，不能据此拼制完整处方。

**原文依据**

- [《温病条辨》寒湿 第 45 条 · 第 642 行](../../corpus/温病条辨.txt#L642)　五苓散（甘溫淡法）
- [《温病条辨》寒湿 第 45 条 · 第 643 行](../../corpus/温病条辨.txt#L643)　豬苓（一兩）　赤朮（一兩）　茯苓（一兩）　澤瀉（一兩六錢）　桂枝（五錢）
- [《温病条辨》寒湿 第 52 条 · 第 689 行](../../corpus/温病条辨.txt#L689)　五苓散加防己桂枝薏仁方
- [《温病条辨》寒湿 第 52 条 · 第 690 行](../../corpus/温病条辨.txt#L690)　即於前五苓散內，加防己一兩，桂枝一兩半，足前成二兩，薏仁二兩。寒甚者，加附子大者一枚。杵為細末，每服五錢，百沸湯…

**Lean 证据**　[`compare02G`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L87)、[`membership`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L22)、[`absent_iff`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L26)、[`duplicate_iff`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L29)

完整引文、假设和计算结果可按 `WB02G.changes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02g-commentary"></a>

## 就霍乱、转筋及附方限制，撤去“重证”后还能单凭所选解释推出“作者反对一概藿香正气散”吗？

**前提不足**　本组 14 项分别有相容模型。指定分支撤去该前件后，同一组剩余证据允许判断成立或不成立。未核实所述病机、疗效或其余未拆分的说明。

**读法和前提**

- 按每一段的说话人与局部语境列单向解释。表内前件齐备时接受本行判断，未明项不按否定处理，其他条文不补入。
- 仅在第 675 行所选读法中撤去“重证”，保留同支其他证据。

**原文依据**

- [《温病条辨》寒湿 第 51 条 · 第 675 行](../../corpus/温病条辨.txt#L675)　按霍亂一證，長夏最多，本於陽虛寒濕凝聚，關係非輕，傷人於頃刻之間。奈時醫不讀《金匱》，不識病源，不問輕重，一概主…
- [《温病条辨》寒湿 第 51 条 · 第 682 行](../../corpus/温病条辨.txt#L682)　百沸湯和，每服五錢，日三服。
- [《温病条辨》寒湿 第 52 条 · 第 688 行](../../corpus/温病条辨.txt#L688)　肝藏血，主筋，筋為寒濕搏急而轉，故於五苓和霍亂之中，加桂枝溫筋，防己急驅下焦血分之寒濕，薏仁主濕痹腳氣，扶土抑木…

其余引文　[《温病条辨》690 行](../../corpus/温病条辨.txt#L690)、[《温病条辨》692 行](../../corpus/温病条辨.txt#L692)、[《温病条辨》695 行](../../corpus/温病条辨.txt#L695)、[《温病条辨》698–700 行](../../corpus/温病条辨.txt#L698-L700)、[《温病条辨》707 行](../../corpus/温病条辨.txt#L707)、[《温病条辨》711 行](../../corpus/温病条辨.txt#L711)

**Lean 证据**　[`ok02G`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L211)、[`applies02G`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L213)、[`border02G`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L218)、[`aligned`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L11)、[`outcomes`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L24)、[`checked_row`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L36)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)

完整引文、假设和计算结果可按 `WB02G.commentary` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02g-unit"></a>

## 五苓散桂枝足前成二两，怎样读前后数量才相容？

**已证明**　该等式成立当且仅当一两按十钱计。桂枝仍为一个原料名。只核本处数量，不向其他年代、其他药书或现代克数外推。

**读法和前提**

- 前方桂枝五钱，另加一两半，二两读为加前量后的总数。局部以一两等于整数钱为参数，等式各项同乘二。

**原文依据**

- [《温病条辨》寒湿 第 45 条 · 第 642 行](../../corpus/温病条辨.txt#L642)　五苓散（甘溫淡法）
- [《温病条辨》寒湿 第 45 条 · 第 643 行](../../corpus/温病条辨.txt#L643)　豬苓（一兩）　赤朮（一兩）　茯苓（一兩）　澤瀉（一兩六錢）　桂枝（五錢）
- [《温病条辨》寒湿 第 52 条 · 第 689 行](../../corpus/温病条辨.txt#L689)　五苓散加防己桂枝薏仁方
- [《温病条辨》寒湿 第 52 条 · 第 690 行](../../corpus/温病条辨.txt#L690)　即於前五苓散內，加防己一兩，桂枝一兩半，足前成二兩，薏仁二兩。寒甚者，加附子大者一枚。杵為細末，每服五錢，百沸湯…

**Lean 证据**　[`qian_per_liang`](../../formal/MedicalHarness/Studies/WBMoreReadings.lean#L77)、[`repeated_cinnamon`](../../formal/MedicalHarness/Studies/WBMoreReadings.lean#L79)

完整引文、假设和计算结果可按 `WB02G.unit` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02g-experience"></a>

## 理中汤加减的照录声明能否覆盖后列五苓散格阳加味？

**已证明**　五苓散格阳加干姜和饮家阴吹均属作者自称治验。照录声明不能跨方迁移。未据此确认前书底本逐字相同。

**读法和前提**

- 限作者明言的归属。理中汤方题所称照录只管其分量和后加减。以非仲景原文、余治验也的自注确定格阳加味的层次。

**原文依据**

- [《温病条辨》寒湿 第 51 条 · 第 676 行](../../corpus/温病条辨.txt#L676)　理中湯方（甘熱微苦法，此方分量以及後加減法，悉照《金匱》原文，用者臨時斟酌）
- [《温病条辨》寒湿 第 51 条 · 第 679 行](../../corpus/温病条辨.txt#L679)　〔加減法〕若臍上築者，腎氣動也，去朮加桂四兩。吐多者，去朮加生薑三兩。下多者還用術。悸者加茯苓二兩。渴欲飲水者，…
- [《温病条辨》寒湿 第 51 条 · 第 680 行](../../corpus/温病条辨.txt#L680)　五苓散（方見前）
- [《温病条辨》寒湿 第 51 条 · 第 681 行](../../corpus/温病条辨.txt#L681)　〔加減法〕腹滿者，加厚朴、廣皮各一兩。渴甚面赤，脈大緊而急，扇扇不知涼，飲冰不知冷，腹痛甚，時時躁煩者，格陽也，…
- [《温病条辨》寒湿 第 51 条 · 第 1202 行](../../corpus/温病条辨.txt#L1202)　《金匱》謂陰吹正喧，豬膏發煎主之。蓋以胃中津液不足，大腸津液枯槁，氣不後行，逼走前陰，故重用潤法，俾津液充足流行…

**Lean 证据**　[`labels`](../../formal/MedicalHarness/Studies/WBMoreMechanisms.lean#L72)

完整引文、假设和计算结果可按 `WB02G.experience` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02g-versions"></a>

## 霍乱附方的人参与独胜散个案，能否直接覆写所引旧方？

**前提不足**　本方加参与怀疑脱落都成立时，假设原来有参或无参仍能分别成模。独胜散主列并无个案代用物。不能据这些文字补改前书或把代用扩大为通例。

**读法和前提**

- 本书实际加参与猜测旧方脱文分开。即使另给原有则本书使用的弱关系，也不提供与原方相同的反向保证。
- 独胜散方下明列与九江个案临时改用分别记。择日误犯红痧是疑问，随手奏功是叙事。

**原文依据**

- [《温病条辨》寒湿 第 51 条 · 第 683 行](../../corpus/温病条辨.txt#L683)　四逆湯方（辛甘熱法，分量臨時斟酌）
- [《温病条辨》寒湿 第 51 条 · 第 684 行](../../corpus/温病条辨.txt#L684)　炙甘草（二兩）　乾薑（一兩半）　生附子（一枚，去皮）　加人參（一兩）
- [《温病条辨》寒湿 第 51 条 · 第 686 行](../../corpus/温病条辨.txt#L686)　按：原方無人參，此獨加人參者，前條寒多不飲水，較厥逆尚輕，仲景已用人參；此條諸陽欲脫，中虛更急，不用人參，何以固…

其余引文　[《温病条辨》704 行](../../corpus/温病条辨.txt#L704)、[《温病条辨》709–710 行](../../corpus/温病条辨.txt#L709-L710)、[《温病条辨》712 行](../../corpus/温病条辨.txt#L712)

**Lean 证据**　[`versionsChecked`](../../formal/MedicalHarness/Studies/WBPassagesMiddle.lean#L90)、[`versionsModels`](../../formal/MedicalHarness/Studies/WBPassagesMiddle.lean#L92)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)、[`no_restoration`](../../formal/MedicalHarness/Studies/WBPassagesMiddle.lean#L99)、[`different_material`](../../formal/MedicalHarness/Studies/WBPassagesMiddle.lean#L103)

完整引文、假设和计算结果可按 `WB02G.versions` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 28 个不同的定理，其中 6 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 42 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB02H　《温病条辨》湿温第 54–64 条](WB02H.md)。
