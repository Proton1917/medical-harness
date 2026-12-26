# WB01H　《温病条辨》秋燥第 54–58 条

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB01H.lean) · [统一数据](../../data/medical-harness.json)

本批 4 个研究问题，已证明 1 项，已反驳 1 项，前提不足 2 项。

[底本第 355–380 行](../../corpus/温病条辨.txt#L355-L380)共 24 个非标题行，本批直接引用其中 24 行。引用行数只供查漏。

本批有分项的正文行 24/24。共 148 个分项，其中 141 项在条件齐备时保留原语气，7 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [WBA.377.a](../校读/温病条辨.md#case-wba-377-a) | 病寒降火 | 读苦寒降火 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb01h-branches"></a>

## 第五十五条另用桑菊饮，能决定第四条未提的秋燥是否适用吗？

**前提不足**　两套第四条范围均容纳第五十五条，却对秋燥初起恶风寒引桂枝汤给出相反答案。第六与第五十五条同方，两组最低证据不能互代。

**读法和前提**

- 方见前按第五十五条回指上焦第六条（WB01B，原文第108行）。同名方不移植风温证候。
- 秋燥节独立成立，未另设后文可回填第四条的原则。第五十六条热、咳取可兼有的两支。

**原文依据**

- [《温病条辨》秋燥 第 54 条 · 第 357 行](../../corpus/温病条辨.txt#L357)　五四、秋感燥氣，右脈數大，傷手太陰氣分者，桑杏湯主之。
- [《温病条辨》秋燥 第 54 条 · 第 361 行](../../corpus/温病条辨.txt#L361)　水二杯，煮取一杯，頓服之，重者再作服（輕藥不得重用，重用必過病所。再一次煮成三杯，其二、三次之氣味必變，藥之氣味…
- [《温病条辨》秋燥 第 55 条 · 第 362 行](../../corpus/温病条辨.txt#L362)　五五、感燥而咳者，桑菊飲主之。

其余引文　[《温病条辨》364–366 行](../../corpus/温病条辨.txt#L364-L366)、[《温病条辨》369–371 行](../../corpus/温病条辨.txt#L369-L371)、[《温病条辨》375–377 行](../../corpus/温病条辨.txt#L375-L377)、[《温病条辨》380 行](../../corpus/温病条辨.txt#L380)

共用表另引　[《温病条辨》108 行](../../corpus/温病条辨.txt#L108)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB01H.lean#L28)、[`trials`](../../formal/MedicalHarness/Studies/WB01H.lean#L30)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`distinct`](../../formal/MedicalHarness/Studies/WB01H.lean#L36)、[`autumn_trigger_open`](../../formal/MedicalHarness/Exceptions.lean#L151)、[`still_open`](../../formal/MedicalHarness/Studies/WB01H.lean#L39)

完整引文、假设和计算结果可按 `WB01H.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb01h-recipes"></a>

## 本批逐味列出的方剂有几项药材或复方原料，哪些分量有明文？

**已证明**　核录 4 方、29 项主列原料。明确分量 29 项，其余 0 项无确定数值。按方逐项核验药名不重、量值有无及分量分子分母为正。方后有另加、移除或复引时以原句为限，未证明临床效果。

**读法和前提**

- 按方题与药行逐味登记。括注内炮制、代用、按语与另加的辅料不重复计为主列。按各味所注古单位分项，不折算今量。
- 桑杏汤、沙参麦冬汤、翘荷汤及清燥救肺汤的药味分别记录，桑菊饮是复引。

**原文依据**

- [《温病条辨》秋燥 第 54 条 · 第 359 行](../../corpus/温病条辨.txt#L359)　桑杏湯（方辛涼法）
- [《温病条辨》秋燥 第 54 条 · 第 360 行](../../corpus/温病条辨.txt#L360)　桑葉（一錢）　杏仁（一錢五分）　沙參（二錢）　象貝（一錢）　香豉（一錢）　梔皮（一錢）　梨皮（一錢）
- [《温病条辨》秋燥 第 54 条 · 第 361 行](../../corpus/温病条辨.txt#L361)　水二杯，煮取一杯，頓服之，重者再作服（輕藥不得重用，重用必過病所。再一次煮成三杯，其二、三次之氣味必變，藥之氣味…

其余引文　[《温病条辨》367–369 行](../../corpus/温病条辨.txt#L367-L369)、[《温病条辨》372–374 行](../../corpus/温病条辨.txt#L372-L374)、[《温病条辨》378–380 行](../../corpus/温病条辨.txt#L378-L380)

**Lean 证据**　[`check01H`](../../formal/MedicalHarness/Studies/WBMoreRecipes1.lean#L387)、[`each_recipe`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L45)、[`no_invented_amount`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L51)、[`kept_iff`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L59)、[`missing_one`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L64)

完整引文、假设和计算结果可按 `WB01H.recipes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb01h-commentary"></a>

## 就秋燥本气与伏气轻重，撤去“伏气为病”后还能单凭所选解释推出“多而重”吗？

**前提不足**　本组 4 项分别有相容模型。指定分支撤去该前件后，同一组剩余证据允许判断成立或不成立。未核实所述病机、疗效或其余未拆分的说明。

**读法和前提**

- 按每一段的说话人与局部语境列单向解释。表内前件齐备时接受本行判断，未明项不按否定处理，其他条文不补入。
- 仅在第 358 行所选读法中撤去“伏气为病”，保留同支其他证据。

**原文依据**

- [《温病条辨》秋燥 第 54 条 · 第 358 行](../../corpus/温病条辨.txt#L358)　前人有云：六氣之中，惟燥不為病，似不盡然。蓋以《內經》少秋感於燥一條，故有此議耳。如陽明司天之年，豈無燥金之病乎…
- [《温病条辨》秋燥 第 55 条 · 第 363 行](../../corpus/温病条辨.txt#L363)　亦救肺衛之輕劑也。
- [《温病条辨》秋燥 第 57 条 · 第 374 行](../../corpus/温病条辨.txt#L374)　水二杯，煮取一杯，頓服之。日服二劑，甚者日三。

**Lean 证据**　[`ok01H`](../../formal/MedicalHarness/Studies/WBMoreNotes1.lean#L270)、[`applies01H`](../../formal/MedicalHarness/Studies/WBMoreNotes1.lean#L272)、[`border01H`](../../formal/MedicalHarness/Studies/WBMoreNotes1.lean#L277)、[`aligned`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L11)、[`outcomes`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L24)、[`checked_row`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L36)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)

完整引文、假设和计算结果可按 `WB01H.commentary` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb01h-omitteddrugs"></a>

## 喻氏承认某味能保肺或清肺，是否代表清燥救肺汤必用此味？

**已反驳**　所述两味均未入该方实列，另有麦冬。方论肯定某项作用不足以推出该方一定选它。

**读法和前提**

- 只把本段明确说不用的天门冬、知母与紧接的主列对照。正文所述功效、方中入选及未用理由三个层次分开。
- 天门冬和麦冬不因同有冬字相并。喻氏脱误之说不作为校改依据。

**原文依据**

- [《温病条辨》秋燥 第 58 条 · 第 376 行](../../corpus/温病条辨.txt#L376)　五八、諸氣膹郁，諸痿喘嘔之因於燥者，喻氏清燥救肺湯主之。
- [《温病条辨》秋燥 第 58 条 · 第 377 行](../../corpus/温病条辨.txt#L377)　喻氏云：諸氣膹郁之屬於肺者，屬於肺之燥也，而古今治氣鬱之方，用辛香行氣，絕無一方治肺之燥者。諸痿喘嘔之屬於上者，…
- [《温病条辨》秋燥 第 58 条 · 第 378 行](../../corpus/温病条辨.txt#L378)　清燥救肺湯方（辛涼甘潤法）
- [《温病条辨》秋燥 第 58 条 · 第 379 行](../../corpus/温病条辨.txt#L379)　石膏（二錢五分）　甘草（一錢）　霜桑葉（三錢）　人參（七分）　杏仁（泥，七分）　胡麻仁（炒研，一錢）　阿膠（八分…

**Lean 证据**　[`omittedDrugsChecked`](../../formal/MedicalHarness/Studies/WBPassagesAutumn.lean#L67)、[`omittedDrugsModels`](../../formal/MedicalHarness/Studies/WBPassagesAutumn.lean#L69)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)、[`not_in_recipe`](../../formal/MedicalHarness/Studies/WBPassagesAutumn.lean#L75)、[`different_roles`](../../formal/MedicalHarness/Studies/WBPassagesAutumn.lean#L79)

完整引文、假设和计算结果可按 `WB01H.omittedDrugs` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 22 个不同的定理，其中 6 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 24 个直接引文位置，另有 1 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB01I　《温病条辨》补秋燥胜气论及卷末](WB01I.md)。
