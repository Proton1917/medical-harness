# WB01G　《温病条辨》温疟第 50–53 条

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB01G.lean) · [统一数据](../../data/medical-harness.json)

本批 4 个研究问题，已证明 2 项，已反驳 1 项，前提不足 1 项。

[底本第 332–353 行](../../corpus/温病条辨.txt#L332-L353)共 20 个非标题行，本批直接引用其中 18 行。引用行数只供查漏。

本批有分项的正文行 20/20。共 117 个分项，其中 114 项在条件齐备时保留原语气，3 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [WBA.349.a](../校读/温病条辨.md#case-wba-349-a) | 其受之重其 | 读其受之重者 |
| [WBA.352.a](../校读/温病条辨.md#case-wba-352-a) | 二、三茶匙 | 本书记二三茶匙 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb01g-branches"></a>

## 第四条排除温疟，是否与第五十条另有专方相冲突？

**已证明**　任取遵守第四条明文的模型，温疟都不能据第四条触发两方，仍有第五十条专方实例。但热不寒不足以合并温疟与瘅疟。

**读法和前提**

- 沿用第四条的适用范围。白虎加桂枝汤作为第五十条专方，不按同含桂枝并入桂枝汤。
- 瘅疟两支把舌干口渴读为共有，肺疟保留伏暑所致，心疟兼秽单列。

**原文依据**

- [《温病条辨》温疟 第 50 条 · 第 334 行](../../corpus/温病条辨.txt#L334)　五十、骨節疼煩，時嘔，其脈如平，但熱不寒，名曰溫瘧，白虎加桂枝湯主之。
- [《温病条辨》温疟 第 50 条 · 第 335 行](../../corpus/温病条辨.txt#L335)　陰氣先傷，陽氣獨發，故但熱不寒，令人消爍肌肉，與伏暑相似，亦溫病之類也。彼此實足以相混，故附於此，可以參觀而並見…
- [《温病条辨》温疟 第 50 条 · 第 338 行](../../corpus/温病条辨.txt#L338)　水八碗，煮取三碗。先服一碗，得汗為知，不知再服，知後仍服一劑，中病即已。

其余引文　[《温病条辨》339 行](../../corpus/温病条辨.txt#L339)、[《温病条辨》342–344 行](../../corpus/温病条辨.txt#L342-L344)、[《温病条辨》348–349 行](../../corpus/温病条辨.txt#L348-L349)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB01G.lean#L24)、[`trials`](../../formal/MedicalHarness/Studies/WB01G.lean#L26)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`dedicated`](../../formal/MedicalHarness/Studies/WB01G.lean#L30)、[`extension_faithful`](../../formal/MedicalHarness/Exceptions.lean#L59)、[`separate`](../../formal/MedicalHarness/Studies/WB01G.lean#L34)

完整引文、假设和计算结果可按 `WB01G.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb01g-recipes"></a>

## 本批逐味列出的方剂有几项药材或复方原料，哪些分量有明文？

**已证明**　核录 3 方、19 项主列原料。明确分量 19 项，其余 0 项无确定数值。按方逐项核验药名不重、量值有无及分量分子分母为正。方后有另加、移除或复引时以原句为限，未证明临床效果。

**读法和前提**

- 按方题与药行逐味登记。括注内炮制、代用、按语与另加的辅料不重复计为主列。按各味所注古单位分项，不折算今量。
- 白虎加桂枝汤列桂枝木，方名不替代药行。杏仁汤与加减银翘散另列。

**原文依据**

- [《温病条辨》温疟 第 50 条 · 第 336 行](../../corpus/温病条辨.txt#L336)　白虎加桂枝湯方（辛涼苦甘復辛溫法）
- [《温病条辨》温疟 第 50 条 · 第 337 行](../../corpus/温病条辨.txt#L337)　知母（六錢）　生石膏（一兩六錢）　粳米（一合）　桂枝木（三錢）　炙甘草（二錢）
- [《温病条辨》温疟 第 50 条 · 第 338 行](../../corpus/温病条辨.txt#L338)　水八碗，煮取三碗。先服一碗，得汗為知，不知再服，知後仍服一劑，中病即已。

其余引文　[《温病条辨》345–347 行](../../corpus/温病条辨.txt#L345-L347)、[《温病条辨》350–352 行](../../corpus/温病条辨.txt#L350-L352)

**Lean 证据**　[`check01G`](../../formal/MedicalHarness/Studies/WBMoreRecipes1.lean#L341)、[`each_recipe`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L45)、[`no_invented_amount`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L51)、[`kept_iff`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L59)、[`missing_one`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L64)

完整引文、假设和计算结果可按 `WB01G.recipes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb01g-commentary"></a>

## 就瘅疟之饮食消息与救胃阴，撤去“仲景瘅疟条仅言饮食消息”后还能单凭所选解释推出“吴氏引申为重胃阴”吗？

**前提不足**　本组 1 项分别有相容模型。指定分支撤去该前件后，同一组剩余证据允许判断成立或不成立。未核实所述病机、疗效或其余未拆分的说明。

**读法和前提**

- 按每一段的说话人与局部语境列单向解释。表内前件齐备时接受本行判断，未明项不按否定处理，其他条文不补入。
- 仅在第 340 行所选读法中撤去“仲景瘅疟条仅言饮食消息”，保留同支其他证据。

**原文依据**

- [《温病条辨》温疟 第 51 条 · 第 340 行](../../corpus/温病条辨.txt#L340)　仲景於癉瘧條下，謂以飲食消息之，並未出方，調如是重病而不用藥，特出飲食二字，重胃氣可知。陽明於臟象為陽土，於氣運…

**Lean 证据**　[`ok01G`](../../formal/MedicalHarness/Studies/WBMoreNotes1.lean#L250)、[`applies01G`](../../formal/MedicalHarness/Studies/WBMoreNotes1.lean#L252)、[`border01G`](../../formal/MedicalHarness/Studies/WBMoreNotes1.lean#L257)、[`aligned`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L11)、[`outcomes`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L24)、[`checked_row`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L36)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)

完整引文、假设和计算结果可按 `WB01G.commentary` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb01g-assistant"></a>

## 温疟方论单以桂枝一味是说全方只有桂枝吗？

**已反驳**　药行实列五项，其中桂枝木一项且另有知母等。单以一味不支持全方仅一味的读法。

**读法和前提**

- 单以桂枝一味就领邪外出这一角色解释。方论作桂枝，药行作桂枝木，限该方对照，不在全书做同义替换。
- 奇偶语按本段援引的复方法意记录，不据此强制把药味数读为偶数。

**原文依据**

- [《温病条辨》温疟 第 50 条 · 第 334 行](../../corpus/温病条辨.txt#L334)　五十、骨節疼煩，時嘔，其脈如平，但熱不寒，名曰溫瘧，白虎加桂枝湯主之。
- [《温病条辨》温疟 第 50 条 · 第 335 行](../../corpus/温病条辨.txt#L335)　陰氣先傷，陽氣獨發，故但熱不寒，令人消爍肌肉，與伏暑相似，亦溫病之類也。彼此實足以相混，故附於此，可以參觀而並見…
- [《温病条辨》温疟 第 50 条 · 第 336 行](../../corpus/温病条辨.txt#L336)　白虎加桂枝湯方（辛涼苦甘復辛溫法）
- [《温病条辨》温疟 第 50 条 · 第 337 行](../../corpus/温病条辨.txt#L337)　知母（六錢）　生石膏（一兩六錢）　粳米（一合）　桂枝木（三錢）　炙甘草（二錢）

**Lean 证据**　[`assistantChecked`](../../formal/MedicalHarness/Studies/WBPassagesAutumn.lean#L44)、[`assistantModels`](../../formal/MedicalHarness/Studies/WBPassagesAutumn.lean#L46)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)、[`guide`](../../formal/MedicalHarness/Studies/WBPassagesAutumn.lean#L53)

完整引文、假设和计算结果可按 `WB01G.assistant` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 21 个不同的定理，其中 5 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 18 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB01H　《温病条辨》秋燥第 54–58 条](WB01H.md)。
