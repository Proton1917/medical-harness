# WB03C　《温病条辨》第 19–26 条

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB03C.lean) · [统一数据](../../data/medical-harness.json)

本批 4 个研究问题，已证明 3 项，前提不足 1 项。

[底本第 1037–1080 行](../../corpus/温病条辨.txt#L1037-L1080)共 44 个非标题行，本批直接引用其中 44 行。引用行数只供查漏。

本批有分项的正文行 44/44。共 283 个分项，其中 283 项在条件齐备时保留原语气，0 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [WBB.pigskin](../校读/温病条辨.md#case-wbb-pigskin) | 此《傷寒論》原文 | 依伤寒少阴条另冠温病 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

对读　[X13 少阴咽痛与病程限制](X13.md)

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb03c-branches"></a>

## 第二十五条的桔梗汤能从初见少阴咽痛直接推出吗？

**已证明**　须有前次给药和稍后不瘥的记录，单凭少阴咽痛、病情未记或次序相反均不够。本条未自设二三日限制，与他书的病程对照见 X13。

**读法和前提**

- 不瘥按已与甘草汤后复查仍未瘥读，许可本身不等于已给。未记与明确不瘥分开。
- 柯氏无下利胸满心烦等限制作为注文，未移入条文。第二十三条身虽热取显示有热的实例，不断言无热时必排除。

**原文依据**

- [《温病条辨》卷三·下焦篇 第 19 条 · 第 1037 行](../../corpus/温病条辨.txt#L1037)　十九、邪氣久羈，肌膚甲錯，或因下後邪欲潰，或因存陰得液蒸汗，正氣已虛，不能即出，陰陽互爭而戰者，欲作戰汗也，復脈…
- [《温病条辨》卷三·下焦篇 第 20 条 · 第 1039 行](../../corpus/温病条辨.txt#L1039)　二十、時欲漱口不欲咽，大便黑而易者，有瘀血也，犀角地黃湯主之。
- [《温病条辨》卷三·下焦篇 第 21 条 · 第 1044 行](../../corpus/温病条辨.txt#L1044)　二十一、少腹堅滿，小便自利，夜熱晝涼，大便閉，脈沉實者，蓄血也，桃仁承氣湯主之，甚則抵當湯。

其余引文　[《温病条辨》1052 行](../../corpus/温病条辨.txt#L1052)、[《温病条辨》1057 行](../../corpus/温病条辨.txt#L1057)、[《温病条辨》1062–1064 行](../../corpus/温病条辨.txt#L1062-L1064)、[《温病条辨》1068–1069 行](../../corpus/温病条辨.txt#L1068-L1069)、[《温病条辨》1074 行](../../corpus/温病条辨.txt#L1074)、[《温病条辨》1076–1077 行](../../corpus/温病条辨.txt#L1076-L1077)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB03C.lean#L25)、[`trials`](../../formal/MedicalHarness/Studies/WB03C.lean#L27)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`delayed`](../../formal/MedicalHarness/Studies/WB03C.lean#L36)、[`contrast`](../../formal/MedicalHarness/Studies/WB03C.lean#L40)

完整引文、假设和计算结果可按 `WB03C.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb03c-recipes"></a>

## 本批逐味列出的方剂有几项药材或复方原料，哪些分量有明文？

**已证明**　核录 9 方、27 项主列原料。明确分量 27 项，其余 0 项无确定数值。按方逐项核验药名不重、量值有无及分量分子分母为正。方后有另加、移除或复引时以原句为限，未证明临床效果。

**读法和前提**

- 按方题与药行逐味登记。括注内炮制、代用、按语与另加的辅料不重复计为主列。按各味所注古单位分项，不折算今量。
- 猪肤汤主列一味，白蜜白米粉见方后，不并为三味主列。桃花汤石脂分煎与末仍计一项。

**原文依据**

- [《温病条辨》卷三·下焦篇 第 20 条 · 第 1041 行](../../corpus/温病条辨.txt#L1041)　犀角地黃湯方（甘鹹微苦法）
- [《温病条辨》卷三·下焦篇 第 20 条 · 第 1042 行](../../corpus/温病条辨.txt#L1042)　乾地黃（一兩）　生白芍（三錢）　丹皮（三錢）　犀角（三錢）
- [《温病条辨》卷三·下焦篇 第 20 条 · 第 1043 行](../../corpus/温病条辨.txt#L1043)　水五杯，煮取二杯，分二次服，渣再煮一杯服。

其余引文　[《温病条辨》1046–1051 行](../../corpus/温病条辨.txt#L1046-L1051)、[《温病条辨》1054–1056 行](../../corpus/温病条辨.txt#L1054-L1056)、[《温病条辨》1059–1061 行](../../corpus/温病条辨.txt#L1059-L1061)、[《温病条辨》1065–1067 行](../../corpus/温病条辨.txt#L1065-L1067)、[《温病条辨》1070–1075 行](../../corpus/温病条辨.txt#L1070-L1075)、[《温病条辨》1078–1080 行](../../corpus/温病条辨.txt#L1078-L1080)

**Lean 证据**　[`check03C`](../../formal/MedicalHarness/Studies/WBMoreRecipes3.lean#L117)、[`each_recipe`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L45)、[`no_invented_amount`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L51)、[`kept_iff`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L59)、[`missing_one`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L64)

完整引文、假设和计算结果可按 `WB03C.recipes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb03c-commentary"></a>

## 就战汗、蓄血及利止停后服，撤去“伤寒汗解”后还能单凭所选解释推出“必在下前”吗？

**前提不足**　本组 18 项分别有相容模型。指定分支撤去该前件后，同一组剩余证据允许判断成立或不成立。未核实所述病机、疗效或其余未拆分的说明。

**读法和前提**

- 按每一段的说话人与局部语境列单向解释。表内前件齐备时接受本行判断，未明项不按否定处理，其他条文不补入。
- 仅在第 1038 行所选读法中撤去“伤寒汗解”，保留同支其他证据。

**原文依据**

- [《温病条辨》卷三·下焦篇 第 19 条 · 第 1038 行](../../corpus/温病条辨.txt#L1038)　按傷寒汗解必在下前，溫病多在下後。縛解而後得汗，誠有如吳又可所云者。凡欲汗者，必當先煩，乃有汗而解。若正虛邪重，…
- [《温病条辨》卷三·下焦篇 第 20 条 · 第 1040 行](../../corpus/温病条辨.txt#L1040)　邪在血分，不欲飲水，熱邪燥液口乾，又欲求救於水，故但欲漱口，不欲咽也。瘀血溢於腸間，血色久瘀則黑，血性柔潤，故大…
- [《温病条辨》卷三·下焦篇 第 21 条 · 第 1045 行](../../corpus/温病条辨.txt#L1045)　少腹堅滿，法當小便不利，今反自利，則非膀胱氣閉可知。夜熱者，陰熱也；晝涼者，邪氣隱伏陰分也。大便閉者，血分結也。…

其余引文　[《温病条辨》1048 行](../../corpus/温病条辨.txt#L1048)、[《温病条辨》1051 行](../../corpus/温病条辨.txt#L1051)、[《温病条辨》1053 行](../../corpus/温病条辨.txt#L1053)、[《温病条辨》1056 行](../../corpus/温病条辨.txt#L1056)、[《温病条辨》1058 行](../../corpus/温病条辨.txt#L1058)、[《温病条辨》1061 行](../../corpus/温病条辨.txt#L1061)、[《温病条辨》1067 行](../../corpus/温病条辨.txt#L1067)

**Lean 证据**　[`ok03C`](../../formal/MedicalHarness/Studies/WBMoreNotes3.lean#L85)、[`applies03C`](../../formal/MedicalHarness/Studies/WBMoreNotes3.lean#L87)、[`border03C`](../../formal/MedicalHarness/Studies/WBMoreNotes3.lean#L92)、[`aligned`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L11)、[`outcomes`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L24)、[`checked_row`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L36)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)

完整引文、假设和计算结果可按 `WB03C.commentary` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb03c-throat"></a>

## 猪肤汤与苦酒汤的注文都说少阴，是否可以只凭咽部症候通用？

**已证明**　即便保留少阴，单给咽痛不能满足猪肤汤支，只给咽中伤与声不出也未满足苦酒汤支。两支各有满足全部前提的实例。

**读法和前提**

- 沿用第二十四、二十六条原有条件。猪肤汤柯氏说与苦酒汤王氏说不混作仲景原文。白粉沿用释文，方后实际写白米粉。

**原文依据**

- [《温病条辨》卷三·下焦篇 第 24 条 · 第 1063 行](../../corpus/温病条辨.txt#L1063)　二十四、溫病少陰下利，咽痛胸滿心煩者，豬膚湯主之。
- [《温病条辨》卷三·下焦篇 第 24 条 · 第 1064 行](../../corpus/温病条辨.txt#L1064)　此《傷寒論》原文。按溫病熱入少陰，逼液下走，自利咽痛，亦復不少，故採錄於此。柯氏云：少陰下利，下焦虛矣。少陰脈循…
- [《温病条辨》卷三·下焦篇 第 24 条 · 第 1066 行](../../corpus/温病条辨.txt#L1066)　豬膚（一斤，用白皮從內刮去肥，令如紙薄）

其余引文　[《温病条辨》1067 行](../../corpus/温病条辨.txt#L1067)、[《温病条辨》1076–1077 行](../../corpus/温病条辨.txt#L1076-L1077)、[《温病条辨》1079 行](../../corpus/温病条辨.txt#L1079)

**Lean 证据**　[`throatChecked`](../../formal/MedicalHarness/Studies/WBPassagesLower.lean#L74)、[`throatModels`](../../formal/MedicalHarness/Studies/WBPassagesLower.lean#L76)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)、[`same_region`](../../formal/MedicalHarness/Studies/WBPassagesLower.lean#L81)、[`trials`](../../formal/MedicalHarness/Studies/WB03C.lean#L27)

完整引文、假设和计算结果可按 `WB03C.throat` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 20 个不同的定理，其中 4 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 44 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB03D　《温病条辨》第 27–35 条](WB03D.md)。
