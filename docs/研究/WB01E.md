# WB01E　《温病条辨》伏暑第 35–42 条

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB01E.lean) · [统一数据](../../data/medical-harness.json)

本批 5 个研究问题，已证明 3 项，已反驳 1 项，前提不足 1 项。

[底本第 265–292 行](../../corpus/温病条辨.txt#L265-L292)共 26 个非标题行，本批直接引用其中 25 行。引用行数只供查漏。

本批有分项的正文行 26/26。共 172 个分项，其中 162 项在条件齐备时保留原语气，10 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [WBA.268.a](../校读/温病条辨.md#case-wba-268-a) | 溫熱平等者 | 读湿热平等，湿热两解 |
| [WBA.271.a](../校读/温病条辨.md#case-wba-271-a) | 未濕土司天 | 取司天 |
| [WBA.156.b](../校读/温病条辨.md#case-wba-156-b) | 倍元參 | 发疹方依明列加至一两，伏暑方照记去元参，不补原方 |
| [WBA.287.a](../校读/温病条辨.md#case-wba-287-a) | 生石膏（二兩） | 本书记二两 |
| [WBA.290.a](../校读/温病条辨.md#case-wba-290-a) | 麥冬（二錢） | 本书记二钱 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb01e-branches"></a>

## 过夏才发与冬月仍可辨太阴伏暑是否相容？

**已证明**　长夏后发病的时间条件可延续到冬月。第三十七条给齐症候时冬月仍可成立，冬月本身不足。无汗两支仅换舌色即改变加减。未据同源说作无条件替换。

**读法和前提**

- 长夏受暑与其后发病分时。冬月视为过夏，霜降前后轻重与诊断条件分列。
- 第三十五条本表保留原称“溫熱平等”。校读采用另一传本“濕熱平等”，指前列暑之湿与热。多见不取全称。汗多、有汗和无汗分开。

**原文依据**

- [《温病条辨》伏暑 · 第 267 行](../../corpus/温病条辨.txt#L267)　（按暑溫伏暑，名雖異而病實同，治法須前後互參，故中下焦篇不另一門。）
- [《温病条辨》伏暑 第 35 条 · 第 268 行](../../corpus/温病条辨.txt#L268)　三五、暑兼濕熱，偏於暑之熱者為暑溫，多手太陰證而宜清；偏於暑之濕者為濕溫，多足太陰證而宜溫；溫熱平等者兩解之。各…
- [《温病条辨》伏暑 第 36 条 · 第 270 行](../../corpus/温病条辨.txt#L270)　三六、長夏受暑，過夏而發者，名曰伏暑。霜未降而發者少輕，霜既降而發者則重，冬日發者尤重，子、午、醜、未之年為多也…

其余引文　[《温病条辨》272 行](../../corpus/温病条辨.txt#L272)、[《温病条辨》274–281 行](../../corpus/温病条辨.txt#L274-L281)、[《温病条辨》283 行](../../corpus/温病条辨.txt#L283)、[《温病条辨》292 行](../../corpus/温病条辨.txt#L292)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB01E.lean#L26)、[`trials`](../../formal/MedicalHarness/Studies/WB01E.lean#L28)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`winter`](../../formal/MedicalHarness/Studies/WB01E.lean#L35)、[`after_summer`](../../formal/MedicalHarness/Studies/WB01E.lean#L40)、[`color_change`](../../formal/MedicalHarness/Studies/WB01E.lean#L43)

完整引文、假设和计算结果可按 `WB01E.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb01e-recipes"></a>

## 本批逐味列出的方剂有几项药材或复方原料，哪些分量有明文？

**已证明**　核录 1 方、5 项主列原料。明确分量 5 项，其余 0 项无确定数值。按方逐项核验药名不重、量值有无及分量分子分母为正。方后有另加、移除或复引时以原句为限，未证明临床效果。

**读法和前提**

- 按方题与药行逐味登记。括注内炮制、代用、按语与另加的辅料不重复计为主列。按各味所注古单位分项，不折算今量。
- 仅本节加减生脉散有另列全方，银翘散各支只据所写加减另列。

**原文依据**

- [《温病条辨》伏暑 第 41 条 · 第 289 行](../../corpus/温病条辨.txt#L289)　加減生脈散方（酸甘化陰）
- [《温病条辨》伏暑 第 41 条 · 第 290 行](../../corpus/温病条辨.txt#L290)　沙參（三錢）　麥冬（二錢）　五味子（一錢）　丹皮（二錢）　細生地（三錢）
- [《温病条辨》伏暑 第 41 条 · 第 291 行](../../corpus/温病条辨.txt#L291)　水五杯，煮二杯，分溫再服。

**Lean 证据**　[`check01E`](../../formal/MedicalHarness/Studies/WBMoreRecipes1.lean#L249)、[`each_recipe`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L45)、[`no_invented_amount`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L51)、[`kept_iff`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L59)、[`missing_one`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L64)

完整引文、假设和计算结果可按 `WB01E.recipes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb01e-changes"></a>

## 本批方后增删逐项对照所指底方，能否按原名直接处理？

**已证明**　两处去元参均在银翘散主列找不到同名项。照录加减语，不倒填底方。生地和细生地不互换。

**读法和前提**

- 只比对主列原词。去药只移走同名项，新增同名项不重复计数。计算结果是文字差异，不能据此拼制完整处方。

**原文依据**

- [《温病条辨》卷一·上焦篇 第 4 条 · 第 102 行](../../corpus/温病条辨.txt#L102)　辛涼平劑銀翹散方
- [《温病条辨》卷一·上焦篇 第 4 条 · 第 103 行](../../corpus/温病条辨.txt#L103)　連翹（一兩）　銀花（一兩）　苦桔梗（六錢）　薄荷（六錢）　竹葉（四錢）　生甘草（五錢）　芥穗（四錢）　淡豆豉（五…
- [《温病条辨》伏暑 第 41 条 · 第 282 行](../../corpus/温病条辨.txt#L282)　銀翹散去牛蒡子元參加杏仁滑石方

其余引文　[《温病条辨》283–287 行](../../corpus/温病条辨.txt#L283-L287)

**Lean 证据**　[`compare01E`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L72)、[`membership`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L22)、[`absent_iff`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L26)、[`duplicate_iff`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L29)

完整引文、假设和计算结果可按 `WB01E.changes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb01e-commentary"></a>

## 就伏暑延发与去牛蒡子元参方兼证，撤去“气壮”后还能单凭所选解释推出“不受”吗？

**前提不足**　本组 7 项分别有相容模型。指定分支撤去该前件后，同一组剩余证据允许判断成立或不成立。未核实所述病机、疗效或其余未拆分的说明。

**读法和前提**

- 按每一段的说话人与局部语境列单向解释。表内前件齐备时接受本行判断，未明项不按否定处理，其他条文不补入。
- 仅在第 271 行所选读法中撤去“气壮”，保留同支其他证据。

**原文依据**

- [《温病条辨》伏暑 第 35 条 · 第 269 行](../../corpus/温病条辨.txt#L269)　此承上起下之文。按暑溫、濕溫，古來方法最多精妙，不比前條溫病毫無尺度，本論原可不必再議，特以《內經》有先夏至為病…
- [《温病条辨》伏暑 第 36 条 · 第 271 行](../../corpus/温病条辨.txt#L271)　長夏盛暑，氣壯者不受也；稍弱者但頭暈片刻，或半日而已；次則即病；其不即病而內舍於骨髓，外舍於分肉之間，氣虛者也。…
- [《温病条辨》伏暑 第 37 条 · 第 273 行](../../corpus/温病条辨.txt#L273)　頭痛惡寒，與傷寒無異；面赤煩渴，則非傷寒矣，然猶似傷寒陽明證；若脈濡而數，則斷斷非傷寒矣。蓋寒脈緊，風脈緩，暑脈…
- [《温病条辨》伏暑 第 41 条 · 第 283 行](../../corpus/温病条辨.txt#L283)　即於銀翹散內，去牛蒡子、元參，加杏仁六錢，飛滑石一兩。服如銀翹散法。胸悶加鬱金四錢，香豉四錢；嘔而痰多，加半夏六…

**Lean 证据**　[`ok01E`](../../formal/MedicalHarness/Studies/WBMoreNotes1.lean#L211)、[`applies01E`](../../formal/MedicalHarness/Studies/WBMoreNotes1.lean#L213)、[`border01E`](../../formal/MedicalHarness/Studies/WBMoreNotes1.lean#L218)、[`aligned`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L11)、[`outcomes`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L24)、[`checked_row`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L36)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)

完整引文、假设和计算结果可按 `WB01E.commentary` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb01e-equalmix"></a>

## 第三十五条校作湿热平等，能否把偏湿或偏热直接用作两解的依据？

**已反驳**　两种偏胜均不能单独触发这一分支。原表中温热平等的记号也不自动推出湿热平等。

**读法和前提**

- 按前两偏及异本把平等限于暑兼湿热的语境。保持偏热、偏湿两个分支。

**校读对照**　[WBA.268.a](../校读/温病条辨.md#case-wba-268-a)

**原文依据**

- [《温病条辨》伏暑 第 35 条 · 第 268 行](../../corpus/温病条辨.txt#L268)　暑兼濕熱
- [《温病条辨》伏暑 第 35 条 · 第 268 行](../../corpus/温病条辨.txt#L268)　溫熱平等者兩解之

**Lean 证据**　[`balanced`](../../formal/MedicalHarness/Studies/VariantChecks.lean#L145)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`missing`](../../formal/MedicalHarness/Studies/WBCore.lean#L34)

完整引文、假设和计算结果可按 `WB01E.equalMix` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 24 个不同的定理，其中 6 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 27 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB01F　《温病条辨》湿温、寒湿第 43–49 条](WB01F.md)。
