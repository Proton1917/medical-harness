# WB01C　《温病条辨》第 16–21 条

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB01C.lean) · [统一数据](../../data/medical-harness.json)

本批 5 个研究问题，已证明 4 项，前提不足 1 项。

[底本第 156–205 行](../../corpus/温病条辨.txt#L156-L205)共 50 个非标题行，本批直接引用其中 48 行。引用行数只供查漏。

本批有分项的正文行 50/50。共 527 个分项，其中 506 项在条件齐备时保留原语气，21 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [WBA.156.a](../校读/温病条辨.md#case-wba-156-a) | 禁升麻 | 斑疹支不以升药升发，紫雪丹在神昏谵语支欲降先升 |
| [WBA.156.b](../校读/温病条辨.md#case-wba-156-b) | 倍元參 | 发疹方依明列加至一两，伏暑方照记去元参，不补原方 |
| [WBA.167.a](../校读/温病条辨.md#case-wba-167-a) | 三春為山川 | 按吴氏音转说同指三春柳 |
| [WBA.169.a](../校读/温病条辨.md#case-wba-169-a) | 連心麥冬 | 连心用，不另立单用心或去心法 |
| [WBA.190.a](../校读/温病条辨.md#case-wba-190-a) | 普濟消毒飲 | 取本书普济消毒饮，引药表银花一两 |
| [WBA.196.a](../校读/温病条辨.md#case-wba-196-a) | 苦能升火敗毒 | 读苦能降火败毒 |
| [WBA.198.a](../校读/温病条辨.md#case-wba-198-a) | 與根鬚 | 本书读连同老赤皮一起去掉 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb01c-branches"></a>

## 禁汗、误汗不出与汗过多能合成一个必然后果吗？

**已证明**　禁汗本身不推出已发汗。两种误汗结果在同次互斥的假设下不能合取。温毒另分初期去药、后期加药和已敷后禁再敷。禁升发承发疹支，紫雪丹用升麻在神昏谵语支，两支分开。

**读法和前提**

- 禁令提供规范，已发汗才是事件。同一次干预的汗不出与出过多不相容。斑疹先保留合称，辨出斑或疹后再分。
- 心包支两方并列，温毒神昏另有先后。温毒但外肿单列，耳聋只作甚者可能表现。

**原文依据**

- [《温病条辨》卷一·上焦篇 第 16 条 · 第 156 行](../../corpus/温病条辨.txt#L156)　十六、太陰溫病，不可發汗，發汗而汗不出者，必發斑疹，汗出過多者，必神昏譫語。發斑者，化斑湯主之；發疹者，銀翹散去…
- [《温病条辨》卷一·上焦篇 第 16 条 · 第 157 行](../../corpus/温病条辨.txt#L157)　溫病忌汗者，病由口鼻而入，邪不在足太陽之表，故不得傷太陽經也。時醫不知而誤發之，若其人熱甚血燥，不能蒸汗，溫邪鬱…
- [《温病条辨》卷一·上焦篇 第 16 条 · 第 164 行](../../corpus/温病条辨.txt#L164)　細生地（四錢）　大青葉（三錢）　丹皮（三錢）　元參（加至一兩）

其余引文　[《温病条辨》166 行](../../corpus/温病条辨.txt#L166)、[《温病条辨》170 行](../../corpus/温病条辨.txt#L170)、[《温病条辨》174 行](../../corpus/温病条辨.txt#L174)、[《温病条辨》177 行](../../corpus/温病条辨.txt#L177)、[《温病条辨》182 行](../../corpus/温病条辨.txt#L182)、[《温病条辨》186–187 行](../../corpus/温病条辨.txt#L186-L187)、[《温病条辨》190 行](../../corpus/温病条辨.txt#L190)、[《温病条辨》195 行](../../corpus/温病条辨.txt#L195)、[《温病条辨》198–199 行](../../corpus/温病条辨.txt#L198-L199)、[《温病条辨》203–204 行](../../corpus/温病条辨.txt#L203-L204)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB01C.lean#L35)、[`trials`](../../formal/MedicalHarness/Studies/WB01C.lean#L37)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`alternatives_after_sweating`](../../formal/MedicalHarness/Studies/WB01C.lean#L43)、[`incompatible`](../../formal/MedicalHarness/Studies/WB01C.lean#L48)

完整引文、假设和计算结果可按 `WB01C.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb01c-recipes"></a>

## 本批逐味列出的方剂有几项药材或复方原料，哪些分量有明文？

**已证明**　核录 8 方、63 项主列原料。明确分量 61 项，其余 2 项无确定数值。按方逐项核验药名不重、量值有无及分量分子分母为正。方后有另加、移除或复引时以原句为限，未证明临床效果。

**读法和前提**

- 按方题与药行逐味登记。括注内炮制、代用、按语与另加的辅料不重复计为主列。按各味所注古单位分项，不折算今量。
- 紫雪丹分初四味、八味、朴硝硝石和最后二味。金箔衣为衣，水仙花根不拘多少，不折作零。

**原文依据**

- [《温病条辨》卷一·上焦篇 第 16 条 · 第 158 行](../../corpus/温病条辨.txt#L158)　化斑湯方
- [《温病条辨》卷一·上焦篇 第 16 条 · 第 159 行](../../corpus/温病条辨.txt#L159)　石膏（一兩）　知母（四錢）　生甘草（三錢）　元參（三錢）　犀角（二錢）　白粳米（一合）
- [《温病条辨》卷一·上焦篇 第 16 条 · 第 160 行](../../corpus/温病条辨.txt#L160)　水八杯，煮取三杯，日三服，渣再煮一鍾，夜一服。

其余引文　[《温病条辨》168–170 行](../../corpus/温病条辨.txt#L168-L170)、[《温病条辨》172–174 行](../../corpus/温病条辨.txt#L172-L174)、[《温病条辨》176–181 行](../../corpus/温病条辨.txt#L176-L181)、[《温病条辨》183–185 行](../../corpus/温病条辨.txt#L183-L185)、[《温病条辨》192–194 行](../../corpus/温病条辨.txt#L192-L194)、[《温病条辨》197–198 行](../../corpus/温病条辨.txt#L197-L198)、[《温病条辨》201–203 行](../../corpus/温病条辨.txt#L201-L203)

**Lean 证据**　[`check01C`](../../formal/MedicalHarness/Studies/WBMoreRecipes1.lean#L166)、[`each_recipe`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L45)、[`no_invented_amount`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L51)、[`kept_iff`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L59)、[`missing_one`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L64)

完整引文、假设和计算结果可按 `WB01C.recipes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb01c-changes"></a>

## 本批方后增删逐项对照所指底方，能否按原名直接处理？

**已证明**　原方作淡豆豉，不能按严格原词直接删除豆豉。元参也未见于该原方主列。加至一两不据此倒推出原方剂量。

**读法和前提**

- 只比对主列原词。去药只移走同名项，新增同名项不重复计数。计算结果是文字差异，不能据此拼制完整处方。

**原文依据**

- [《温病条辨》卷一·上焦篇 第 4 条 · 第 102 行](../../corpus/温病条辨.txt#L102)　辛涼平劑銀翹散方
- [《温病条辨》卷一·上焦篇 第 4 条 · 第 103 行](../../corpus/温病条辨.txt#L103)　連翹（一兩）　銀花（一兩）　苦桔梗（六錢）　薄荷（六錢）　竹葉（四錢）　生甘草（五錢）　芥穗（四錢）　淡豆豉（五…
- [《温病条辨》卷一·上焦篇 第 16 条 · 第 162 行](../../corpus/温病条辨.txt#L162)　銀翹散去豆豉加細生地丹皮大青葉倍元參方
- [《温病条辨》卷一·上焦篇 第 16 条 · 第 163 行](../../corpus/温病条辨.txt#L163)　即於前銀翹散內去豆豉，加：
- [《温病条辨》卷一·上焦篇 第 16 条 · 第 164 行](../../corpus/温病条辨.txt#L164)　細生地（四錢）　大青葉（三錢）　丹皮（三錢）　元參（加至一兩）

**Lean 证据**　[`compare01C`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L64)、[`membership`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L22)、[`absent_iff`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L26)、[`duplicate_iff`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L29)

完整引文、假设和计算结果可按 `WB01C.changes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb01c-commentary"></a>

## 就斑疹、心包、温毒及外敷先后，撤去“石膏”后还能单凭所选解释推出“清肺胃热”吗？

**前提不足**　本组 19 项分别有相容模型。指定分支撤去该前件后，同一组剩余证据允许判断成立或不成立。未核实所述病机、疗效或其余未拆分的说明。

**读法和前提**

- 按每一段的说话人与局部语境列单向解释。表内前件齐备时接受本行判断，未明项不按否定处理，其他条文不补入。
- 仅在第 161 行所选读法中撤去“石膏”，保留同支其他证据。

**原文依据**

- [《温病条辨》卷一·上焦篇 第 16 条 · 第 161 行](../../corpus/温病条辨.txt#L161)　〔方論〕此熱淫於內，治以鹹寒，佐以苦甘法也。前人悉用白虎湯作化斑湯者，以其為陽明證也。陽明主肌肉，斑家遍體皆赤，…
- [《温病条辨》卷一·上焦篇 第 16 条 · 第 165 行](../../corpus/温病条辨.txt#L165)　〔方論〕銀翹散義見前。加四物，取其清血熱；去豆豉，畏其溫也。
- [《温病条辨》卷一·上焦篇 第 16 条 · 第 167 行](../../corpus/温病条辨.txt#L167)　再按：時人發溫熱之表，二、三日汗不出者，即云斑疹蔽伏，不惟用升、柴、羌、葛，且重以山川柳發之。不知山川柳一歲三花…

其余引文　[《温病条辨》171 行](../../corpus/温病条辨.txt#L171)、[《温病条辨》174–175 行](../../corpus/温病条辨.txt#L174-L175)、[《温病条辨》188 行](../../corpus/温病条辨.txt#L188)、[《温病条辨》191 行](../../corpus/温病条辨.txt#L191)、[《温病条辨》194 行](../../corpus/温病条辨.txt#L194)、[《温病条辨》196 行](../../corpus/温病条辨.txt#L196)、[《温病条辨》200 行](../../corpus/温病条辨.txt#L200)、[《温病条辨》203 行](../../corpus/温病条辨.txt#L203)

**Lean 证据**　[`ok01C`](../../formal/MedicalHarness/Studies/WBMoreNotes1.lean#L158)、[`applies01C`](../../formal/MedicalHarness/Studies/WBMoreNotes1.lean#L160)、[`border01C`](../../formal/MedicalHarness/Studies/WBMoreNotes1.lean#L165)、[`aligned`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L11)、[`outcomes`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L24)、[`checked_row`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L36)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)

完整引文、假设和计算结果可按 `WB01C.commentary` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb01c-sweat"></a>

## 误汗后神昏、谵语的解释能否只取一条伤心路径便合并推出？

**已证明**　只给第一链可有神昏无谵语，只给第二链可有谵语无神昏。两链都给时可合取。这一对照不撤销原条汗出过多的直接规则。

**读法和前提**

- 仅抽取第十六条注文解释，把心阳受伤神明内乱一链和心液受伤阴不济阳一链分别作为完整前件。未加原条汗出过多的直接判断。
- 斑与疹的部位、吴又可处方及吴瑭对升药的批评各有语境。方论的药性说只记作者意见。

**原文依据**

- [《温病条辨》卷一·上焦篇 第 16 条 · 第 156 行](../../corpus/温病条辨.txt#L156)　十六、太陰溫病，不可發汗，發汗而汗不出者，必發斑疹，汗出過多者，必神昏譫語。發斑者，化斑湯主之；發疹者，銀翹散去…
- [《温病条辨》卷一·上焦篇 第 16 条 · 第 157 行](../../corpus/温病条辨.txt#L157)　溫病忌汗者，病由口鼻而入，邪不在足太陽之表，故不得傷太陽經也。時醫不知而誤發之，若其人熱甚血燥，不能蒸汗，溫邪鬱…
- [《温病条辨》卷一·上焦篇 第 16 条 · 第 166 行](../../corpus/温病条辨.txt#L166)　按：吳又可有托裡舉斑湯，不言疹者，混斑疹為一氣也。考溫病中發疹者，十之七、八。發斑者十之二、三。蓋斑乃純赤，或大…
- [《温病条辨》卷一·上焦篇 第 16 条 · 第 182 行](../../corpus/温病条辨.txt#L182)　〔方論〕諸石利水火而通下竅。磁石、元參補肝腎之陰，而上濟君火。犀角、羚羊瀉心、膽之火。甘草和諸藥而敗毒，且緩肝急…

**Lean 证据**　[`sweatChecked`](../../formal/MedicalHarness/Studies/WBPassagesUpper.lean#L115)、[`sweatModels`](../../formal/MedicalHarness/Studies/WBPassagesUpper.lean#L117)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)、[`routes`](../../formal/MedicalHarness/Studies/WBPassagesUpper.lean#L125)、[`both`](../../formal/MedicalHarness/Studies/WBPassagesUpper.lean#L130)

完整引文、假设和计算结果可按 `WB01C.sweat` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 25 个不同的定理，其中 6 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 50 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB01D　《温病条辨》暑温第 22–34 条](WB01D.md)。
