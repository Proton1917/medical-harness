# WB02E　《温病条辨》暑温、伏暑第 38–42 条

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB02E.lean) · [统一数据](../../data/medical-harness.json)

本批 4 个研究问题，已证明 3 项，前提不足 1 项。

[底本第 597–625 行](../../corpus/温病条辨.txt#L597-L625)共 27 个非标题行，本批直接引用其中 27 行。引用行数只供查漏。

本批有分项的正文行 27/27。共 158 个分项，其中 153 项在条件齐备时保留原语气，5 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [WBC.summer](../校读/温病条辨.md#case-wbc-summer) | 暑兼溫熱 | 读湿热 |
| [WBC.omit](../校读/温病条辨.md#case-wbc-omit) | 半夏瀉心湯去乾薑甘草 | 二味先去，虚者复纳 |
| [WBC.huanglian](../校读/温病条辨.md#case-wbc-huanglian) | 黃連（二錢） | 底本二钱 |
| [WBC.equal](../校读/温病条辨.md#case-wbc-equal) | 三物各等分 | 本条三物等分 |
| [WBC.stones](../校读/温病条辨.md#case-wbc-stones) | 銀花（三錢 | 银花三钱，白通草二钱，金汁一酒杯冲 |
| [WBC.apricot](../校读/温病条辨.md#case-wbc-apricot) | 黃芩（二錢） | 两味均依底本各二钱 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb02e-branches"></a>

## 水结在胸一支须核哪些饮水反应？心下痞是否也必需？

**已证明**　水结在胸一支需要饮不解渴、得水则呕和按之胸下痛，未列心下痞也能满足。邻条反之。热搏血分不自动推出热闭内窍的给药顺序。

**读法和前提**

- 第三十八条按本条合取读，第三十九条不继承前条的饮水反应。第四十一条分气、血与闭窍。
- 第三十九条条文明去四味，方题只写去二味，虚者复纳人参大枣另列。

**原文依据**

- [《温病条辨》暑温、伏暑 第 38 条 · 第 599 行](../../corpus/温病条辨.txt#L599)　三八、脈洪滑，面赤身熱頭暈，不惡寒，但惡熱，舌上黃滑苔，渴欲涼飲，飲不解渴，得水則嘔，按之胸下痛，小便短，大便閉…
- [《温病条辨》暑温、伏暑 第 39 条 · 第 604 行](../../corpus/温病条辨.txt#L604)　三九、陽明暑溫，脈滑數，不食不飢不便，濁痰凝聚，心下痞者，半夏瀉心湯去人參、乾薑、大棗、甘草加枳實、杏仁主之。
- [《温病条辨》暑温、伏暑 第 39 条 · 第 606 行](../../corpus/温病条辨.txt#L606)　半夏瀉心湯去乾薑甘草加枳實杏仁方（苦辛寒法）

其余引文　[《温病条辨》607–609 行](../../corpus/温病条辨.txt#L607-L609)、[《温病条辨》611–612 行](../../corpus/温病条辨.txt#L611-L612)、[《温病条辨》619 行](../../corpus/温病条辨.txt#L619)、[《温病条辨》621 行](../../corpus/温病条辨.txt#L621)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB02E.lean#L20)、[`trials`](../../formal/MedicalHarness/Studies/WB02E.lean#L22)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`water_test`](../../formal/MedicalHarness/Studies/WB02E.lean#L26)、[`no_pool`](../../formal/MedicalHarness/Studies/WB02E.lean#L33)

完整引文、假设和计算结果可按 `WB02E.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02e-recipes"></a>

## 本批逐味列出的方剂有几项药材或复方原料，哪些分量有明文？

**已证明**　核录 4 方、26 项主列原料。明确分量 26 项，其余 0 项无确定数值。按方逐项核验药名不重、量值有无及分量分子分母为正。方后有另加、移除或复引时以原句为限，未证明临床效果。

**读法和前提**

- 按方题与药行逐味登记。括注内炮制、代用、按语与另加的辅料不重复计为主列。按各味所注古单位分项，不折算今量。
- 半夏泻心汤以方下五味为准，方题和条文所列去药差异不据此校改。虚者复纳两味另列。

**原文依据**

- [《温病条辨》暑温、伏暑 第 38 条 · 第 601 行](../../corpus/温病条辨.txt#L601)　小陷胸加枳實湯方（苦辛寒法）
- [《温病条辨》暑温、伏暑 第 38 条 · 第 602 行](../../corpus/温病条辨.txt#L602)　黃連（二錢）　栝蔞（三錢）　枳實（二錢）　半夏（五錢）
- [《温病条辨》暑温、伏暑 第 38 条 · 第 603 行](../../corpus/温病条辨.txt#L603)　急流水五杯，煮取二杯，分二次服。

其余引文　[《温病条辨》606–608 行](../../corpus/温病条辨.txt#L606-L608)、[《温病条辨》614–616 行](../../corpus/温病条辨.txt#L614-L616)、[《温病条辨》623–625 行](../../corpus/温病条辨.txt#L623-L625)

**Lean 证据**　[`check02E`](../../formal/MedicalHarness/Studies/WBMoreRecipes2.lean#L201)、[`each_recipe`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L45)、[`no_invented_amount`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L51)、[`kept_iff`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L59)、[`missing_one`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L64)

完整引文、假设和计算结果可按 `WB02E.recipes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02e-changes"></a>

## 本批方后增删逐项对照所指底方，能否按原名直接处理？

**已证明**　明列的新增名目与底方主列没有同名项，未把原方外的兼证加味一并加入。

**读法和前提**

- 只比对主列原词。去药只移走同名项，新增同名项不重复计数。计算结果是文字差异，不能据此拼制完整处方。

**原文依据**

- [《温病条辨》卷一·上焦篇 第 16 条 · 第 168 行](../../corpus/温病条辨.txt#L168)　清宮湯方
- [《温病条辨》卷一·上焦篇 第 16 条 · 第 169 行](../../corpus/温病条辨.txt#L169)　元參心（三錢）　蓮子心（五分）　竹葉捲心（二錢）　連翹心（二錢）　犀角尖（磨沖，二錢）　連心麥冬（三錢）
- [《温病条辨》暑温、伏暑 第 41 条 · 第 618 行](../../corpus/温病条辨.txt#L618)　加味清宮湯方
- [《温病条辨》暑温、伏暑 第 41 条 · 第 619 行](../../corpus/温病条辨.txt#L619)　即於前清宮湯內加知母三錢、銀花二錢、竹瀝五茶匙衝入。

**Lean 证据**　[`compare02E`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L84)、[`membership`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L22)、[`absent_iff`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L26)、[`duplicate_iff`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L29)

完整引文、假设和计算结果可按 `WB02E.changes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02e-commentary"></a>

## 就暑湿呕闭及气血病位，撤去“水逆”后还能单凭所选解释推出“呕”吗？

**前提不足**　本组 11 项分别有相容模型。指定分支撤去该前件后，同一组剩余证据允许判断成立或不成立。未核实所述病机、疗效或其余未拆分的说明。

**读法和前提**

- 按每一段的说话人与局部语境列单向解释。表内前件齐备时接受本行判断，未明项不按否定处理，其他条文不补入。
- 仅在第 600 行所选读法中撤去“水逆”，保留同支其他证据。

**原文依据**

- [《温病条辨》暑温、伏暑 第 38 条 · 第 600 行](../../corpus/温病条辨.txt#L600)　脈洪面赤，不惡寒，病已不在上焦矣。暑兼溫熱，熱甚則渴，引水求救。濕鬱中焦，水不下行，反來上逆，則嘔。胃氣不降，則…
- [《温病条辨》暑温、伏暑 第 39 条 · 第 605 行](../../corpus/温病条辨.txt#L605)　不飢不便，而有濁痰，心下痞滿，濕熱互結而阻中焦氣分。故以半夏、枳實開氣分之濕結；黃連、黃芩開氣分之熱結、杏仁開肺…
- [《温病条辨》暑温、伏暑 第 40 条 · 第 610 行](../../corpus/温病条辨.txt#L610)　暑兼濕熱，其有體瘦質燥之人，感受熱重濕輕之證，濕先從熱化盡，只餘熱結中焦，具諸下證，方可下之。

其余引文　[《温病条辨》613 行](../../corpus/温病条辨.txt#L613)、[《温病条辨》617 行](../../corpus/温病条辨.txt#L617)、[《温病条辨》620 行](../../corpus/温病条辨.txt#L620)、[《温病条辨》622 行](../../corpus/温病条辨.txt#L622)

**Lean 证据**　[`ok02E`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L151)、[`applies02E`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L153)、[`border02E`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L158)、[`aligned`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L11)、[`outcomes`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L24)、[`checked_row`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L36)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)

完整引文、假设和计算结果可按 `WB02E.commentary` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 21 个不同的定理，其中 2 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 29 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB02F　《温病条辨》寒湿第 43–50 条](WB02F.md)。
