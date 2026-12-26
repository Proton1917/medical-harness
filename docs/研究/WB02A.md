# WB02A　《温病条辨》第 1–9 条

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB02A.lean) · [统一数据](../../data/medical-harness.json)

本批 3 个研究问题，已证明 2 项，前提不足 1 项。

[底本第 440–478 行](../../corpus/温病条辨.txt#L440-L478)共 36 个非标题行，本批直接引用其中 31 行。引用行数只供查漏。

本批有分项的正文行 36/36。共 228 个分项，其中 220 项在条件齐备时保留原语气，8 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [WBC.sequence](../校读/温病条辨.md#case-wbc-sequence) | 終上焦，始下焦 | 始上焦，终下焦 |
| [WBC.prior](../校读/温病条辨.md#case-wbc-prior) | 方法並見前 | 定位卷二首条后大承气汤的药物和煎服法 |
| [WBC.ref10](../校读/温病条辨.md#case-wbc-ref10) | 當與前第九條 | 采用第十条，底本第九条回指不合 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb02a-branches"></a>

## 中焦第九条的脉象和方名各能否只取一支？

**已证明**　下利谵语等条件齐备时，两种脉象各能引出小承气汤。明确脉不实有单取牛黄丸、单取紫雪丹两个模型，不能推出必须合用。未判滑疾与不实能否同见。

**读法和前提**

- 首条例外独立于卷一。后文阳明温病承首条语境，不把首条诸症重复加到相反症状上。
- 第九条实、滑疾为备选依据，未记实不算不实。亦主之作为另一可选项。

**原文依据**

- [《温病条辨》卷二·中焦篇 第 1 条 · 第 444 行](../../corpus/温病条辨.txt#L444)　一、面目俱赤，語聲重濁，呼吸俱粗，大便閉，小便澀，舌苔老黃，甚則黑有芒刺，但惡熱，不惡寒，日晡益甚者，傳至中焦，…
- [《温病条辨》卷二·中焦篇 第 2 条 · 第 452 行](../../corpus/温病条辨.txt#L452)　二、陽明溫病，脈浮而促者，減味竹葉石膏湯主之。
- [《温病条辨》卷二·中焦篇 第 3 条 · 第 457 行](../../corpus/温病条辨.txt#L457)　三、陽明溫病，諸證悉有而微，脈不浮者，小承氣湯微和之。

其余引文　[《温病条辨》458–459 行](../../corpus/温病条辨.txt#L458-L459)、[《温病条辨》461 行](../../corpus/温病条辨.txt#L461)、[《温病条辨》463 行](../../corpus/温病条辨.txt#L463)、[《温病条辨》466 行](../../corpus/温病条辨.txt#L466)、[《温病条辨》468 行](../../corpus/温病条辨.txt#L468)、[《温病条辨》470 行](../../corpus/温病条辨.txt#L470)、[《温病条辨》474 行](../../corpus/温病条辨.txt#L474)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB02A.lean#L33)、[`trials`](../../formal/MedicalHarness/Studies/WB02A.lean#L35)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`either_pulse`](../../formal/MedicalHarness/Studies/WB02A.lean#L39)、[`separate_choices`](../../formal/MedicalHarness/Studies/WB02A.lean#L44)

完整引文、假设和计算结果可按 `WB02A.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02a-recipes"></a>

## 本批逐味列出的方剂有几项药材或复方原料，哪些分量有明文？

**已证明**　核录 4 方、14 项主列原料。明确分量 14 项，其余 0 项无确定数值。按方逐项核验药名不重、量值有无及分量分子分母为正。方后有另加、移除或复引时以原句为限，未证明临床效果。

**读法和前提**

- 按方题与药行逐味登记。括注内炮制、代用、按语与另加的辅料不重复计为主列。按各味所注古单位分项，不折算今量。
- 大、小、调胃三承气方的原料与分量各自记录，不因同名成分相加。

**原文依据**

- [《温病条辨》卷二·中焦篇 第 1 条 · 第 448 行](../../corpus/温病条辨.txt#L448)　大承氣湯方
- [《温病条辨》卷二·中焦篇 第 1 条 · 第 449 行](../../corpus/温病条辨.txt#L449)　大黃（六錢）　芒硝（三錢）　厚朴（三錢）　枳實（三錢）
- [《温病条辨》卷二·中焦篇 第 1 条 · 第 450 行](../../corpus/温病条辨.txt#L450)　水八杯，先煮枳、樸，後納大黃、芒硝，煮取三杯。先服一杯，約二時許，得利止後服，不知，再服一杯，再不知，再服。

其余引文　[《温病条辨》454–456 行](../../corpus/温病条辨.txt#L454-L456)、[《温病条辨》472–476 行](../../corpus/温病条辨.txt#L472-L476)

**Lean 证据**　[`check02A`](../../formal/MedicalHarness/Studies/WBMoreRecipes2.lean#L31)、[`each_recipe`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L45)、[`no_invented_amount`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L51)、[`kept_iff`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L59)、[`missing_one`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L64)

完整引文、假设和计算结果可按 `WB02A.recipes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02a-commentary"></a>

## 就阳明呼吸、脉证与承气复服，撤去“来去平等”后还能单凭所选解释推出“本段据以辨实”吗？

**前提不足**　本组 15 项分别有相容模型。指定分支撤去该前件后，同一组剩余证据允许判断成立或不成立。未核实所述病机、疗效或其余未拆分的说明。

**读法和前提**

- 按每一段的说话人与局部语境列单向解释。表内前件齐备时接受本行判断，未明项不按否定处理，其他条文不补入。
- 仅在第 445 行所选读法中撤去“来去平等”，保留同支其他证据。

**原文依据**

- [《温病条辨》卷二·中焦篇 第 1 条 · 第 445 行](../../corpus/温病条辨.txt#L445)　陽明之脈榮於面，《傷寒論》謂陽明病面緣緣正赤，火盛必剋金，故目白睛亦赤也。語聲重濁，金受火刑而音不清也。呼吸俱粗…
- [《温病条辨》卷二·中焦篇 第 1 条 · 第 446 行](../../corpus/温病条辨.txt#L446)　或問：子言溫病以手經主治，力闢用足經藥之非，今亦云陽明證者何？陽明特非足經乎？曰：陽明如市，胃為十二經之海，土者…
- [《温病条辨》卷二·中焦篇 第 1 条 · 第 450 行](../../corpus/温病条辨.txt#L450)　水八杯，先煮枳、樸，後納大黃、芒硝，煮取三杯。先服一杯，約二時許，得利止後服，不知，再服一杯，再不知，再服。

其余引文　[《温病条辨》451 行](../../corpus/温病条辨.txt#L451)、[《温病条辨》453 行](../../corpus/温病条辨.txt#L453)、[《温病条辨》460 行](../../corpus/温病条辨.txt#L460)、[《温病条辨》462 行](../../corpus/温病条辨.txt#L462)、[《温病条辨》464 行](../../corpus/温病条辨.txt#L464)、[《温病条辨》467 行](../../corpus/温病条辨.txt#L467)、[《温病条辨》469 行](../../corpus/温病条辨.txt#L469)、[《温病条辨》471 行](../../corpus/温病条辨.txt#L471)

**Lean 证据**　[`ok02A`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L24)、[`applies02A`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L26)、[`border02A`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L31)、[`aligned`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L11)、[`outcomes`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L24)、[`checked_row`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L36)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)

完整引文、假设和计算结果可按 `WB02A.commentary` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 17 个不同的定理，其中 3 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 31 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB02B　《温病条辨》第 10–17 条](WB02B.md)。
