# WB01I　《温病条辨》补秋燥胜气论及卷末

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB01I.lean) · [统一数据](../../data/medical-harness.json)

本批 9 个研究问题，已证明 5 项，已反驳 2 项，前提不足 2 项。

[底本第 382–438 行](../../corpus/温病条辨.txt#L382-L438)共 55 个非标题行，本批直接引用其中 54 行。引用行数只供查漏。

本批有分项的正文行 55/55。共 701 个分项，其中 689 项在条件齐备时保留原语气，12 项仅供回查。涉及未决校读 5 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [WBA.385.a](../校读/温病条辨.md#case-wba-385-a) | 若治燥病 | 沈论以凉投凉指凉燥，吴氏另立复气可用、胜气不用 |
| [WBA.438.a](../校读/温病条辨.md#case-wba-438-a) | 脫秋傷於燥 | 吴氏及所引沈说主张脱文，传本秋伤于湿仍保留 |
| [WBA.388.a](../校读/温病条辨.md#case-wba-388-a) | 從標本者 | 取从标本 |
| [WBA.390.a](../校读/温病条辨.md#case-wba-390-a) | 嗌寒者 | 读嗌塞 |
| [WBA.394.a](../校读/温病条辨.md#case-wba-394-a) | 桔、半、茯苓 | 甘桔指甘草桔梗，后处指橘皮配半夏茯苓 |
| [WBA.394.b](../校读/温病条辨.md#case-wba-394-b) | 以白芷易原方之白朮 | 保留替换方论，白芷实际加用据头痛兼眉棱骨痛 |
| [WBA.395.a](../校读/温病条辨.md#case-wba-395-a) | 不咳，不嘔，不痛者 | **未决**　不痛与注文头痛身痛是否同部位同一时点 |
| [WBA.399.a](../校读/温病条辨.md#case-wba-399-a) | 本病與金病 | 读木病 |
| [WBA.402.a](../校读/温病条辨.md#case-wba-402-a) | 或嘔，或泄 | 包括呕泄兼见、仅泄、仅呕及两者均无 |
| [WBA.403.a](../校读/温病条辨.md#case-wba-403-a) | 燥淫所勝 | 吴引甘辛照录，方义近燥淫于内，不等同于所胜条各本字句 |
| [WBA.406.a](../校读/温病条辨.md#case-wba-406-a) | 加巴豆霜一分 | 据本书作一分 |
| [WBA.409.a](../校读/温病条辨.md#case-wba-409-a) | 合醋與蜜共三十六味 | **未决**　自述三十六味如何与药表相合 |
| [WBA.411.a](../校读/温病条辨.md#case-wba-411-a) | 小茴香炭（三兩） | 保留本书小茴香炭三两、鳖甲胶一斤 |
| [WBA.412.a](../校读/温病条辨.md#case-wba-412-a) | 同時溫開水和 | 读用时 |
| [WBA.413.a](../校读/温病条辨.md#case-wba-413-a) | 一、治癥結 | 方下十四项主治 |
| [WBA.428.a](../校读/温病条辨.md#case-wba-428-a) | 任之為病 | 难经负责男女分见，两套分目各依署名 |
| [WBA.428.b](../校读/温病条辨.md#case-wba-428-b) | 丁香、萆薢 | 方论有丁香，药表按所列保留炙龟板而不增删 |
| [WBA.438.b](../校读/温病条辨.md#case-wba-438-b) | 自利而渴者 | 吴引以虚故求饮解释渴思凉，非单渴足证少阴 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb01i-branches"></a>

## 补论第七项方下十四条分别受什么限制？能与第八项合并吗？

**已证明**　十四项分别有独立前提，腰痛缺跌扑死血、产后瘀血少腹痛缺拒按均不足。第七与第八项的最低证据不通用。复亨丹与卷尾霹雳散独立，未逐一验证治验叙事和方论病机。

**读法和前提**

- 沈目南引述、吴按、补论一至八项及方下清单分层。两个治验只记个案。补论第三项如太阳证与不痛并存，按语头痛身痛的范围待辨。
- 方下十四个一按顺序归化癥回生丹。第八项不与血搏为明示，未提血搏不自动算不搏。

**原文依据**

- [《温病条辨》补秋燥胜气论 · 第 382 行](../../corpus/温病条辨.txt#L382)　補秋燥勝氣論
- [《温病条辨》补秋燥胜气论 · 第 384 行](../../corpus/温病条辨.txt#L384)　按前所序之秋燥方論，乃燥之復氣也，標氣也。蓋燥屬金而剋木，木之子，少陽相火也，火氣來復，故現燥熱乾燥之證。又《靈…
- [《温病条辨》补秋燥胜气论 · 第 385 行](../../corpus/温病条辨.txt#L385)　沈目南《燥病論》曰：《天元紀大論》云：天以六為節，地以五為制。蓋六乃風寒暑濕燥火為節，五即木火土金水為制。然天氣…

其余引文　[《温病条辨》386–387 行](../../corpus/温病条辨.txt#L386-L387)、[《温病条辨》389 行](../../corpus/温病条辨.txt#L389)、[《温病条辨》393 行](../../corpus/温病条辨.txt#L393)、[《温病条辨》395–396 行](../../corpus/温病条辨.txt#L395-L396)、[《温病条辨》398 行](../../corpus/温病条辨.txt#L398)、[《温病条辨》402 行](../../corpus/温病条辨.txt#L402)、[《温病条辨》404 行](../../corpus/温病条辨.txt#L404)、[《温病条辨》406–408 行](../../corpus/温病条辨.txt#L406-L408)、[《温病条辨》410 行](../../corpus/温病条辨.txt#L410)、[《温病条辨》412–427 行](../../corpus/温病条辨.txt#L412-L427)、[《温病条辨》429–430 行](../../corpus/温病条辨.txt#L429-L430)、[《温病条辨》432 行](../../corpus/温病条辨.txt#L432)、[《温病条辨》434–435 行](../../corpus/温病条辨.txt#L434-L435)、[《温病条辨》437–438 行](../../corpus/温病条辨.txt#L437-L438)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB01I.lean#L42)、[`trials`](../../formal/MedicalHarness/Studies/WB01I.lean#L44)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`fourteen`](../../formal/MedicalHarness/Studies/WB01I.lean#L50)、[`restriction`](../../formal/MedicalHarness/Studies/WB01I.lean#L55)

完整引文、假设和计算结果可按 `WB01I.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb01i-recipes"></a>

## 本批逐味列出的方剂有几项药材或复方原料，哪些分量有明文？

**已证明**　核录 5 方、92 项主列原料。明确分量 68 项，其余 24 项无确定数值。按方逐项核验药名不重、量值有无及分量分子分母为正。方后有另加、移除或复引时以原句为限，未证明临床效果。

**读法和前提**

- 按方题与药行逐味登记。括注内炮制、代用、按语与另加的辅料不重复计为主列。按各味所注古单位分项，不折算今量。
- 杏苏散等未明用量者保留缺项。复亨丹枸杞子与人参按两个括注分开。炮制中另提的辅料不计入主列。

**原文依据**

- [《温病条辨》补秋燥胜气论 第 2 条 · 第 391 行](../../corpus/温病条辨.txt#L391)　杏蘇散方
- [《温病条辨》补秋燥胜气论 第 2 条 · 第 392 行](../../corpus/温病条辨.txt#L392)　蘇葉　半夏　茯苓　前胡　苦桔梗　枳殼　甘草　生薑　大棗（去核）　桔皮　杏仁
- [《温病条辨》补秋燥胜气论 第 2 条 · 第 393 行](../../corpus/温病条辨.txt#L393)　〔加減法〕無汗，脈弦甚或緊，加羌活，微透汗。汗後咳不止，去蘇葉、羌活，加蘇梗。兼泄瀉腹滿者，加蒼朮、厚朴。頭痛兼…

其余引文　[《温病条辨》400–401 行](../../corpus/温病条辨.txt#L400-L401)、[《温病条辨》410–412 行](../../corpus/温病条辨.txt#L410-L412)、[《温病条辨》430–432 行](../../corpus/温病条辨.txt#L430-L432)、[《温病条辨》434 行](../../corpus/温病条辨.txt#L434)、[《温病条辨》436–437 行](../../corpus/温病条辨.txt#L436-L437)

**Lean 证据**　[`check01I`](../../formal/MedicalHarness/Studies/WBMoreRecipes1.lean#L498)、[`each_recipe`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L45)、[`no_invented_amount`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L51)、[`kept_iff`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L59)、[`missing_one`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L64)

完整引文、假设和计算结果可按 `WB01I.recipes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb01i-commentary"></a>

## 就燥之寒化、热化与方后禁例，撤去“兼泄泻腹满”后还能单凭所选解释推出“加苍术厚朴”吗？

**前提不足**　本组 17 项分别有相容模型。指定分支撤去该前件后，同一组剩余证据允许判断成立或不成立。另见或字专题，注文明确允许但痛。未核实所述病机、疗效或其余未拆分的说明。

**读法和前提**

- 按每一段的说话人与局部语境列单向解释。表内前件齐备时接受本行判断，未明项不按否定处理，其他条文不补入。
- 仅在第 393 行所选读法中撤去“兼泄泻腹满”，保留同支其他证据。

**原文依据**

- [《温病条辨》补秋燥胜气论 第 1 条 · 第 388 行](../../corpus/温病条辨.txt#L388)　揭燥氣之大綱，兼敘其子母之氣、勝復之氣，而燥氣自明。重則為寒者，寒水為燥金之子也；化氣為濕者，土生金，濕土其母氣…
- [《温病条辨》补秋燥胜气论 第 2 条 · 第 390 行](../../corpus/温病条辨.txt#L390)　本臟者，肺胃也。經有嗌塞而咳之明文，故上焦之病自此始。燥傷皮毛，故頭微痛惡寒也，微痛者，不似傷寒之痛甚也。陽明之…
- [《温病条辨》补秋燥胜气论 第 2 条 · 第 393 行](../../corpus/温病条辨.txt#L393)　〔加減法〕無汗，脈弦甚或緊，加羌活，微透汗。汗後咳不止，去蘇葉、羌活，加蘇梗。兼泄瀉腹滿者，加蒼朮、厚朴。頭痛兼…

其余引文　[《温病条辨》394 行](../../corpus/温病条辨.txt#L394)、[《温病条辨》399 行](../../corpus/温病条辨.txt#L399)、[《温病条辨》403 行](../../corpus/温病条辨.txt#L403)、[《温病条辨》405 行](../../corpus/温病条辨.txt#L405)、[《温病条辨》409 行](../../corpus/温病条辨.txt#L409)、[《温病条辨》412 行](../../corpus/温病条辨.txt#L412)、[《温病条辨》428 行](../../corpus/温病条辨.txt#L428)、[《温病条辨》433 行](../../corpus/温病条辨.txt#L433)

**Lean 证据**　[`ok01I`](../../formal/MedicalHarness/Studies/WBMoreNotes1.lean#L303)、[`applies01I`](../../formal/MedicalHarness/Studies/WBMoreNotes1.lean#L305)、[`border01I`](../../formal/MedicalHarness/Studies/WBMoreNotes1.lean#L310)、[`aligned`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L11)、[`outcomes`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L24)、[`checked_row`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L36)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)

完整引文、假设和计算结果可按 `WB01I.commentary` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb01i-relief"></a>

## 补论所附两则治验能按两次通便计算吗？

**已证明**　两人有三段记录。只用原文行会把车姓两段合并。三段用法数三、二、三合八，车姓两段所记四十九与十五枚合六十四，另一人枚数未知。

**读法和前提**

- 作者接手后，车姓初次、再发与通廷尉各记一段。前医三四次另存，不将约数并入。
- 记录每次得通时的次数及排出枚数，通廷尉只见次数，不补枚数。

**原文依据**

- [《温病条辨》补秋燥胜气论 第 6 条 · 第 406 行](../../corpus/温病条辨.txt#L406)　〔附治驗〕丙辰年，瑭治一山陰幕友車姓，年五十五歲，鬚髮已白大半。臍左堅大如盤，隱隱微痛，不大便數十日。先延外科治…
- [《温病条辨》补秋燥胜气论 第 6 条 · 第 407 行](../../corpus/温病条辨.txt#L407)　乙丑年，治通廷尉，久疝不愈。時年六十八歲。先是通廷尉外任時，每發疝，醫者必用人參，故留邪在絡，久不得愈。至乙丑季…

**Lean 证据**　[`distinct_visits`](../../formal/MedicalHarness/Studies/WBMoreCases.lean#L60)

完整引文、假设和计算结果可按 `WB01I.relief` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb01i-optional"></a>

## 补论第五项的或呕、或泄是否至少须一项？

**已反驳**　注文明确有但痛而不兼呕泄者。窄读命中均可在宽读保留，反向不成立。因此按注文解释本条时，应去掉呕泄必居其一的限制。

**读法和前提**

- 保留原 WB01I 表中至少有呕泄之一的窄读作对照，按作者随文列举另建四种情形。两种读法都有中焦、脉短涩、无表证、无下证及胸腹胁痛。

**原文依据**

- [《温病条辨》补秋燥胜气论 第 5 条 · 第 402 行](../../corpus/温病条辨.txt#L402)　五、燥淫傳入中焦，脈短而澀，無表證，無下證，胸痛，腹脅脹痛，或嘔，或泄，苦溫甘辛以和之。
- [《温病条辨》补秋燥胜气论 第 5 条 · 第 403 行](../../corpus/温病条辨.txt#L403)　燥雖傳入中焦，既無表裡證，不得誤汗、誤下，但以苦溫甘辛和之足矣。脈短而澀者，長為木，短為金，滑為潤，澀為燥也。胸…

**Lean 证据**　[`all_combinations`](../../formal/MedicalHarness/Studies/WBMoreReadings.lean#L16)、[`wider`](../../formal/MedicalHarness/Studies/WBMoreReadings.lean#L21)、[`pain_alone`](../../formal/MedicalHarness/Studies/WBMoreReadings.lean#L29)

完整引文、假设和计算结果可按 `WB01I.optional` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb01i-victory"></a>

## 沈目南与吴瑭对清燥救肺汤的分歧，能否概括为燥证一概不适用？

**已证明**　同一读法下，复气可用与胜气不用能够并存，故一概适用和一概无关都不成立。外感余邪的例子也限制了尽属内伤的说法。

**读法和前提**

- 沈氏外感凉燥之说与吴瑭回应分列。按吴说试分胜气与复气，另把由外感余邪转热读作可有不以内伤为起因的病例。
- 清燥救肺汤即复脉汤之说先取治法比拟，不作两方组成等同。脱简、古人原意、寒暑纲领均为作者间争论。

**原文依据**

- [《温病条辨》秋燥 第 58 条 · 第 377 行](../../corpus/温病条辨.txt#L377)　喻氏云：諸氣膹郁之屬於肺者，屬於肺之燥也，而古今治氣鬱之方，用辛香行氣，絕無一方治肺之燥者。諸痿喘嘔之屬於上者，…
- [《温病条辨》补秋燥胜气论 · 第 384 行](../../corpus/温病条辨.txt#L384)　按前所序之秋燥方論，乃燥之復氣也，標氣也。蓋燥屬金而剋木，木之子，少陽相火也，火氣來復，故現燥熱乾燥之證。又《靈…
- [《温病条辨》补秋燥胜气论 · 第 385 行](../../corpus/温病条辨.txt#L385)　沈目南《燥病論》曰：《天元紀大論》云：天以六為節，地以五為制。蓋六乃風寒暑濕燥火為節，五即木火土金水為制。然天氣…
- [《温病条辨》补秋燥胜气论 · 第 386 行](../../corpus/温病条辨.txt#L386)　按先生此論，可謂獨具隻眼，不為流俗所汩沒者。其責喻氏補燥論用甘寒滋陰之品，殊失燥淫所勝，平以苦溫之法，亦甚有理。…

**Lean 证据**　[`victoryChecked`](../../formal/MedicalHarness/Studies/WBPassagesAutumn.lean#L101)、[`victoryModels`](../../formal/MedicalHarness/Studies/WBPassagesAutumn.lean#L103)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)、[`divergence`](../../formal/MedicalHarness/Studies/WBPassagesAutumn.lean#L118)、[`scope_limits`](../../formal/MedicalHarness/Studies/WBPassagesAutumn.lean#L122)

完整引文、假设和计算结果可按 `WB01I.victory` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb01i-coldsigns"></a>

## 霹雳散方论的恶热、思凉能否单独确定真阴之证并解除禁例？

**前提不足**　即使诸阳证齐见，缺任一明确必要条件也不能成立该读法。即便两项都给，仍有真阴判断相反的模型。主治所列禁例没有因此取消。

**读法和前提**

- 方论中必当脐痛甚拒按者方为，先作诸阳证已具时的必要条件，不将这一句倒转为充分条件。
- 主治末尾禁例另立。未证纯受与明确非纯受不合并。阴阳、寒疠、温疠均按作者表述，不据单一症状套用。

**原文依据**

- [《温病条辨》补秋燥胜气论 第 8 条 · 第 434 行](../../corpus/温病条辨.txt#L434)　霹靂散方
- [《温病条辨》补秋燥胜气论 第 8 条 · 第 435 行](../../corpus/温病条辨.txt#L435)　主治中燥吐瀉腹痛，甚則四肢厥逆，轉筋，腿痛、肢麻，起臥不安，煩躁不寧，甚則六脈全無，陰毒發斑，疝瘕等證，並一切凝…
- [《温病条辨》补秋燥胜气论 第 8 条 · 第 437 行](../../corpus/温病条辨.txt#L437)　上藥共為細末，開水和服。大人每服三錢，病重者五錢；小人減半。再病重者，連服數次，以痛止厥回，或瀉止筋不轉為度。
- [《温病条辨》补秋燥胜气论 第 8 条 · 第 438 行](../../corpus/温病条辨.txt#L438)　〔方論〕按《內經》有五疫之稱，五行偏勝之極。皆可致疫。雖癘氣之至，多見火證，而燥金寒濕之疫，亦復時有。蓋風火暑三…

**Lean 证据**　[`coldSignsChecked`](../../formal/MedicalHarness/Studies/WBPassagesAutumn.lean#L143)、[`coldSignsModels`](../../formal/MedicalHarness/Studies/WBPassagesAutumn.lean#L145)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)、[`cold_examples`](../../formal/MedicalHarness/Studies/WBPassagesAutumn.lean#L153)、[`cannot_drop`](../../formal/MedicalHarness/Studies/WBPassagesAutumn.lean#L158)

完整引文、假设和计算结果可按 `WB01I.coldSigns` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb01i-count"></a>

## 化癥回生丹主列加醋、蜜各一，能否与方论的三十六味相合？

**已反驳**　主列三十五项，醋蜜各另计一项得三十七。只另计其中之一可得三十六，两种取法都符合数字。作者本意仍未决，不改药表。

**读法和前提**

- 按药表主列原名逐项计。醋及蜜各自可以另计一项或归入制法，试遍四种取值。

**校读对照**　[WBA.409.a](../校读/温病条辨.md#case-wba-409-a)

**原文依据**

- [《温病条辨》补秋燥胜气论 第 7 条 · 第 409 行](../../corpus/温病条辨.txt#L409)　此方合醋與蜜共三十六味，得四九之數
- [《温病条辨》补秋燥胜气论 第 7 条 · 第 410 行](../../corpus/温病条辨.txt#L410)　化癥回生丹方
- [《温病条辨》补秋燥胜气论 第 7 条 · 第 411 行](../../corpus/温病条辨.txt#L411)　大黃（八兩，共為細末，以高米醋一斤半
- [《温病条辨》补秋燥胜气论 第 7 条 · 第 412 行](../../corpus/温病条辨.txt#L412)　以鱉甲、益母、大黃三膠和勻，再加煉蜜為丸

**Lean 证据**　[`check01I`](../../formal/MedicalHarness/Studies/WBMoreRecipes1.lean#L498)、[`listed`](../../formal/MedicalHarness/Studies/VariantChecks.lean#L36)、[`count_iff`](../../formal/MedicalHarness/Studies/VariantChecks.lean#L43)、[`no_unique`](../../formal/MedicalHarness/Studies/VariantChecks.lean#L48)

完整引文、假设和计算结果可按 `WB01I.count` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb01i-minimum"></a>

## 伤燥条的“不痛”和注文的头痛、身痛在什么条件下冲突？

**已证明**　三个对应都加入才矛盾。任去一项都有相容见证。这个检验不能推定实际部位或先后，也不把类比中的痛增列为主条必要条件。

**读法和前提**

- 条文读作不痛，注文类比读作有痛。对其中一处痛候，分别要求类比落实到同一人、否定覆盖该部位、对应同一时点。
- 两点取值只用于构造区分见证，原文没有明说在两个时点或两个部位。

**校读对照**　[WBA.395.a](../校读/温病条辨.md#case-wba-395-a)

**原文依据**

- [《温病条辨》补秋燥胜气论 第 3 条 · 第 395 行](../../corpus/温病条辨.txt#L395)　如傷寒太陽證，有汗，不咳，不嘔，不痛者
- [《温病条辨》补秋燥胜气论 第 3 条 · 第 396 行](../../corpus/温病条辨.txt#L396)　如傷寒太陽證者，指頭痛、身痛、惡風寒而言也

**Lean 证据**　[`separated_ok`](../../formal/MedicalHarness/Studies/VariantChecks.lean#L78)、[`incompatible`](../../formal/MedicalHarness/Studies/VariantChecks.lean#L83)、[`align_iff`](../../formal/MedicalHarness/Studies/VariantChecks.lean#L93)、[`proper_iff`](../../formal/MedicalHarness/Studies/Conflict.lean#L18)、[`subsets_cover`](../../formal/MedicalHarness/Studies/Conflict.lean#L240)

完整引文、假设和计算结果可按 `WB01I.minimum` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 37 个不同的定理，其中 12 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 56 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB02A　《温病条辨》第 1–9 条](WB02A.md)。
