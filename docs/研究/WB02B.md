# WB02B　《温病条辨》第 10–17 条

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB02B.lean) · [统一数据](../../data/medical-harness.json)

本批 7 个研究问题，已证明 5 项，已反驳 1 项，前提不足 1 项。

[底本第 479–533 行](../../corpus/温病条辨.txt#L479-L533)共 55 个非标题行，本批直接引用其中 53 行。引用行数只供查漏。

本批有分项的正文行 55/55。共 361 个分项，其中 342 项在条件齐备时保留原语气，19 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [WBC.agitation](../校读/温病条辨.md#case-wbc-agitation) | 脈不浮而燥甚 | 脉不浮而躁甚 |
| [WBC.ref10](../校读/温病条辨.md#case-wbc-ref10) | 當與前第九條 | 采用第十条，底本第九条回指不合 |
| [WBC.pulse](../校读/温病条辨.md#case-wbc-pulse) | 脈下甚沉 | 不甚沉，或沉而无力 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb02b-branches"></a>

## 第十七条下之不通的五证能否各自独立成立？

**已证明**　五组最低证据在五证中各只触发本组，不要求五证并见。第五证尚未复查不能推出增液承气汤，第十一条缺观察时限也不能据该条合方。未裁定多支重合时次序。

**读法和前提**

- 五证共用阳明温病、下之不通。末证先间服增液，再不下另立后续路径。
- 第十一条周十二时后观察独立，保留古时单位，不代换成现代小时。

**原文依据**

- [《温病条辨》卷二·中焦篇 第 10 条 · 第 479 行](../../corpus/温病条辨.txt#L479)　十、溫病三焦俱急，大熱大渴，舌燥。脈不浮而燥甚，舌色金黃，痰涎壅甚，不可單行承氣者，承氣合小陷胸湯主之。
- [《温病条辨》卷二·中焦篇 第 10 条 · 第 483 行](../../corpus/温病条辨.txt#L483)　水八杯，煮取三杯，先服一杯，不下，再服一杯，得快利，止後服，不便再服。
- [《温病条辨》卷二·中焦篇 第 11 条 · 第 484 行](../../corpus/温病条辨.txt#L484)　十一、陽明溫病，無上焦證，數日不大便，當下之，若其人陰素虛，不可行承氣者，增液湯主之。服增液湯已。周十二時觀之，…

其余引文　[《温病条辨》490 行](../../corpus/温病条辨.txt#L490)、[《温病条辨》492 行](../../corpus/温病条辨.txt#L492)、[《温病条辨》497 行](../../corpus/温病条辨.txt#L497)、[《温病条辨》502 行](../../corpus/温病条辨.txt#L502)、[《温病条辨》509 行](../../corpus/温病条辨.txt#L509)、[《温病条辨》515 行](../../corpus/温病条辨.txt#L515)、[《温病条辨》517–518 行](../../corpus/温病条辨.txt#L517-L518)、[《温病条辨》532 行](../../corpus/温病条辨.txt#L532)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB02B.lean#L29)、[`trials`](../../formal/MedicalHarness/Studies/WB02B.lean#L31)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`isolation`](../../formal/MedicalHarness/Studies/WB02B.lean#L38)、[`review`](../../formal/MedicalHarness/Studies/WB02B.lean#L42)

完整引文、假设和计算结果可按 `WB02B.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02b-recipes"></a>

## 本批逐味列出的方剂有几项药材或复方原料，哪些分量有明文？

**已证明**　核录 10 方、53 项主列原料。明确分量 53 项，其余 0 项无确定数值。按方逐项核验药名不重、量值有无及分量分子分母为正。方后有另加、移除或复引时以原句为限，未证明临床效果。

**读法和前提**

- 按方题与药行逐味登记。括注内炮制、代用、按语与另加的辅料不重复计为主列。按各味所注古单位分项，不折算今量。
- 牛黄承气汤所引安宫牛黄丸按复方原料计一项，不展开为全部药味。增液承气汤的增药另记。

**原文依据**

- [《温病条辨》卷二·中焦篇 第 10 条 · 第 481 行](../../corpus/温病条辨.txt#L481)　承氣合小陷胸湯方（苦辛寒法）
- [《温病条辨》卷二·中焦篇 第 10 条 · 第 482 行](../../corpus/温病条辨.txt#L482)　生大黃（五錢）　厚朴（二錢）　枳實（二錢）　半夏（三錢）　栝蔞（三錢）　黃連（二錢）
- [《温病条辨》卷二·中焦篇 第 10 条 · 第 483 行](../../corpus/温病条辨.txt#L483)　水八杯，煮取三杯，先服一杯，不下，再服一杯，得快利，止後服，不便再服。

其余引文　[《温病条辨》486–488 行](../../corpus/温病条辨.txt#L486-L488)、[《温病条辨》494–496 行](../../corpus/温病条辨.txt#L494-L496)、[《温病条辨》499–500 行](../../corpus/温病条辨.txt#L499-L500)、[《温病条辨》504–507 行](../../corpus/温病条辨.txt#L504-L507)、[《温病条辨》511–513 行](../../corpus/温病条辨.txt#L511-L513)、[《温病条辨》519–521 行](../../corpus/温病条辨.txt#L519-L521)、[《温病条辨》523–530 行](../../corpus/温病条辨.txt#L523-L530)

**Lean 证据**　[`check02B`](../../formal/MedicalHarness/Studies/WBMoreRecipes2.lean#L113)、[`each_recipe`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L45)、[`no_invented_amount`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L51)、[`kept_iff`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L59)、[`missing_one`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L64)

完整引文、假设和计算结果可按 `WB02B.recipes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02b-changes"></a>

## 本批方后增删逐项对照所指底方，能否按原名直接处理？

**已证明**　明列的新增名目与底方主列没有同名项，未把原方外的兼证加味一并加入。

**读法和前提**

- 只比对主列原词。去药只移走同名项，新增同名项不重复计数。计算结果是文字差异，不能据此拼制完整处方。

**原文依据**

- [《温病条辨》卷二·中焦篇 第 11 条 · 第 486 行](../../corpus/温病条辨.txt#L486)　增液湯方（鹹寒苦甘法）
- [《温病条辨》卷二·中焦篇 第 11 条 · 第 487 行](../../corpus/温病条辨.txt#L487)　元參（一兩）　麥冬（連心，八錢）　細生地（八錢）
- [《温病条辨》卷二·中焦篇 第 17 条 · 第 531 行](../../corpus/温病条辨.txt#L531)　增液承氣湯
- [《温病条辨》卷二·中焦篇 第 17 条 · 第 532 行](../../corpus/温病条辨.txt#L532)　即於增液湯內，加大黃（三錢），芒硝（一錢五分）。
- [《温病条辨》卷二·中焦篇 第 17 条 · 第 533 行](../../corpus/温病条辨.txt#L533)　水八杯，煮取三杯，先服一杯，不知再服。

**Lean 证据**　[`compare02B`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L77)、[`membership`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L22)、[`absent_iff`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L26)、[`duplicate_iff`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L29)

完整引文、假设和计算结果可按 `WB02B.changes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02b-commentary"></a>

## 就三焦俱急、下后病机与复查先后，撤去“脉躁苔焦”后还能单凭所选解释推出“单下恐引余邪陷入”吗？

**前提不足**　本组 27 项分别有相容模型。指定分支撤去该前件后，同一组剩余证据允许判断成立或不成立。未核实所述病机、疗效或其余未拆分的说明。

**读法和前提**

- 按每一段的说话人与局部语境列单向解释。表内前件齐备时接受本行判断，未明项不按否定处理，其他条文不补入。
- 仅在第 480 行所选读法中撤去“脉躁苔焦”，保留同支其他证据。

**原文依据**

- [《温病条辨》卷二·中焦篇 第 10 条 · 第 480 行](../../corpus/温病条辨.txt#L480)　三焦俱急，謂上焦未清，已入中焦陽明，大熱大渴，脈躁苔焦，陽土燥烈，煎熬腎水，不下則陰液立見消亡，下則引上焦餘邪陷…
- [《温病条辨》卷二·中焦篇 第 10 条 · 第 483 行](../../corpus/温病条辨.txt#L483)　水八杯，煮取三杯，先服一杯，不下，再服一杯，得快利，止後服，不便再服。
- [《温病条辨》卷二·中焦篇 第 11 条 · 第 485 行](../../corpus/温病条辨.txt#L485)　此方所以代吳又可承氣養榮湯法也。妙在寓瀉於補，以補藥之體，作瀉藥之用，既可攻實，又可防虛。余治體虛之溫病，與前醫…

其余引文　[《温病条辨》488–489 行](../../corpus/温病条辨.txt#L488-L489)、[《温病条辨》491 行](../../corpus/温病条辨.txt#L491)、[《温病条辨》493 行](../../corpus/温病条辨.txt#L493)、[《温病条辨》498 行](../../corpus/温病条辨.txt#L498)、[《温病条辨》503 行](../../corpus/温病条辨.txt#L503)、[《温病条辨》507–508 行](../../corpus/温病条辨.txt#L507-L508)、[《温病条辨》510 行](../../corpus/温病条辨.txt#L510)、[《温病条辨》513 行](../../corpus/温病条辨.txt#L513)、[《温病条辨》516 行](../../corpus/温病条辨.txt#L516)、[《温病条辨》521–522 行](../../corpus/温病条辨.txt#L521-L522)、[《温病条辨》525 行](../../corpus/温病条辨.txt#L525)、[《温病条辨》528 行](../../corpus/温病条辨.txt#L528)、[《温病条辨》530 行](../../corpus/温病条辨.txt#L530)

**Lean 证据**　[`ok02B`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L67)、[`applies02B`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L69)、[`border02B`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L74)、[`aligned`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L11)、[`outcomes`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L24)、[`checked_row`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L36)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)

完整引文、假设和计算结果可按 `WB02B.commentary` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02b-review"></a>

## 新加黄龙汤第二、第三杯的条件是否可以互换？

**已证明**　每次有据追加只能递进一杯，最多到第三杯。漏候时或未记结果均不触发。得便后不再触发追加，方后另有止后服之文。

**读法和前提**

- 只看已服杯数和是否有据进入下一杯。第一杯后候一二时，第二杯后候二十四刻。按各段独立判断是否已候足，不换算时与刻。
- 得便、不便、未记分开。腹响或转矢气只表欲便。无下一杯依据不概括为禁令。

**原文依据**

- [《温病条辨》卷二·中焦篇 第 17 条 · 第 519 行](../../corpus/温病条辨.txt#L519)　新加黃龍湯（苦甘鹹法）
- [《温病条辨》卷二·中焦篇 第 17 条 · 第 520 行](../../corpus/温病条辨.txt#L520)　細生地（五錢）　生甘草（二錢）　人參（一錢五分，另煎）　生大黃（三錢）　芒硝（一錢）　元參（五錢）　麥冬（連心，…
- [《温病条辨》卷二·中焦篇 第 17 条 · 第 521 行](../../corpus/温病条辨.txt#L521)　水八杯，煮取三杯。先用一杯，沖參汁五分、薑汁二匙，頓服之，如腹中有響聲，或轉矢氣者。為欲便也；候一、二時不便，再…

**Lean 证据**　[`advance`](../../formal/MedicalHarness/Studies/WBMoreReadings.lean#L44)、[`wait_and_check`](../../formal/MedicalHarness/Studies/WBMoreReadings.lean#L57)

完整引文、假设和计算结果可按 `WB02B.review` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02b-fivecauses"></a>

## 中焦第十七条注文指前第九条承气、陷胸合法，和本篇实列次序是否相合？

**已反驳**　本篇第九条没有承气合小陷胸汤，第十条有。底本注文仍作第九条，依另一传本与本篇方证改读第十条。第五条先后次序吻合。第十七条注中即便已服两剂、脏燥太甚，仍要有未下依据。

**读法和前提**

- 复用中焦第五、九、十条的既有方证路径，比较所给序号与实际出现合方的条目。第五条有不大便这一再与条件。
- 法当自下按预期读，不能代替复查。注文写合调胃承气汤，方下增液承气汤实列加大黄芒硝，二者不强行视为同方。

**校读对照**　[WBC.ref10](../校读/温病条辨.md#case-wbc-ref10)

**原文依据**

- [《温病条辨》卷二·中焦篇 第 5 条 · 第 461 行](../../corpus/温病条辨.txt#L461)　五、陽明溫病，無汗，小便不利，譫語者，先與牛黃丸；不大便，再與調胃承氣湯。
- [《温病条辨》卷二·中焦篇 第 9 条 · 第 470 行](../../corpus/温病条辨.txt#L470)　九、陽明溫病，下利譫語，陽明脈實，或滑疾者，小承氣湯主之；脈不實者，牛黃丸主之，紫雪丹亦主之。
- [《温病条辨》卷二·中焦篇 第 10 条 · 第 479 行](../../corpus/温病条辨.txt#L479)　十、溫病三焦俱急，大熱大渴，舌燥。脈不浮而燥甚，舌色金黃，痰涎壅甚，不可單行承氣者，承氣合小陷胸湯主之。

其余引文　[《温病条辨》517–518 行](../../corpus/温病条辨.txt#L517-L518)、[《温病条辨》531–532 行](../../corpus/温病条辨.txt#L531-L532)

**Lean 证据**　[`fiveCausesChecked`](../../formal/MedicalHarness/Studies/WBPassagesMiddle.lean#L25)、[`fiveCausesModels`](../../formal/MedicalHarness/Studies/WBPassagesMiddle.lean#L27)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)、[`referent`](../../formal/MedicalHarness/Studies/WBPassagesMiddle.lean#L42)、[`expected_not_observed`](../../formal/MedicalHarness/Studies/WBPassagesMiddle.lean#L46)、[`isolation`](../../formal/MedicalHarness/Studies/WB02B.lean#L38)、[`review`](../../formal/MedicalHarness/Studies/WB02B.lean#L42)

完整引文、假设和计算结果可按 `WB02B.fiveCauses` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02b-pulsereading"></a>

## 中焦第十、十六条的两个脉候校读会改变哪些前提？

**已证明**　第十条只给原表的燥甚不足以命中校读。第十六条任一脉候加齐共同条件都有据，脉候和观察时点不能省去。

**读法和前提**

- 第十条脉候取躁甚，舌燥另记。第十六条按不甚沉和沉而无力分支，各支仍保留下后二三日、下证复现。

**校读对照**　[WBC.agitation](../校读/温病条辨.md#case-wbc-agitation)、[WBC.pulse](../校读/温病条辨.md#case-wbc-pulse)

**原文依据**

- [《温病条辨》卷二·中焦篇 第 10 条 · 第 479 行](../../corpus/温病条辨.txt#L479)　脈不浮而燥甚
- [《温病条辨》卷二·中焦篇 第 10 条 · 第 480 行](../../corpus/温病条辨.txt#L480)　脈躁苔焦
- [《温病条辨》卷二·中焦篇 第 16 条 · 第 515 行](../../corpus/温病条辨.txt#L515)　下後二、三日，下證復現，脈下甚沉，或沉而無力

**Lean 证据**　[`pulse_checks`](../../formal/MedicalHarness/Studies/VariantChecks.lean#L136)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`trial`](../../formal/MedicalHarness/Studies/WBCore.lean#L47)

完整引文、假设和计算结果可按 `WB02B.pulseReading` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 29 个不同的定理，其中 8 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 55 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB02C　《温病条辨》第 18–28 条](WB02C.md)。
