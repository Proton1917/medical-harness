# WB02F　《温病条辨》寒湿第 43–50 条

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB02F.lean) · [统一数据](../../data/medical-harness.json)

本批 5 个研究问题，已证明 4 项，前提不足 1 项。

[底本第 627–673 行](../../corpus/温病条辨.txt#L627-L673)共 45 个非标题行，本批直接引用其中 45 行。引用行数只供查漏。

本批有分项的正文行 45/45。共 314 个分项，其中 298 项在条件齐备时保留原语气，16 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [WBC.cups](../校读/温病条辨.md#case-wbc-cups) | 八分三杯 | 记八分与三杯或二杯的原量语，不作今量换算 |
| [WB.669.scope](../校读/温病条辨.md#case-wb-669-scope) | 或脘中痞悶，或酒客濕聚 | 共用寒湿伤脾胃两阳，两或分列可能表现，不推单有一候必足 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb02f-branches"></a>

## 中焦湿的来路是否只限二选一？第四十九条换方保留哪些药？

**已证明**　来路另有内外相合。任一底方经该变换保留甘草外的其余药名并加入两味，实列方有这两味。第五十条原表试作选支。校读保留寒湿伤脾胃两阳的共同病类，或见不单独立为充分方证。

**读法和前提**

- 寒热、来路、受伤对象分轴，未假定任意搭配都在原书出现。十常八九只留原说。
- 第四十九条按药名集合比较，去甘草与加广皮厚朴分开。示例底方由实列六味逆拟，只验证增删，不冒充原方考证。

**原文依据**

- [《温病条辨》寒湿 第 43 条 · 第 629 行](../../corpus/温病条辨.txt#L629)　四三、濕之入中焦，有寒濕，有熱濕，有自表傳來，有水穀內蘊，有內外相合。其中傷也，有傷脾陽，有傷脾陰，有傷胃陽，有…
- [《温病条辨》寒湿 第 44 条 · 第 631 行](../../corpus/温病条辨.txt#L631)　四四、足太陰寒濕，痞結胸滿，不飢不食，半苓湯主之。
- [《温病条辨》寒湿 第 45 条 · 第 637 行](../../corpus/温病条辨.txt#L637)　四五、足太陰寒濕，腹脹，小便不利，大便溏而不爽，若欲滯下者，四苓加厚朴秦皮湯主之，五苓散亦主之。

其余引文　[《温病条辨》645 行](../../corpus/温病条辨.txt#L645)、[《温病条辨》649–650 行](../../corpus/温病条辨.txt#L649-L650)、[《温病条辨》657–658 行](../../corpus/温病条辨.txt#L657-L658)、[《温病条辨》664 行](../../corpus/温病条辨.txt#L664)、[《温病条辨》666–667 行](../../corpus/温病条辨.txt#L666-L667)、[《温病条辨》669 行](../../corpus/温病条辨.txt#L669)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB02F.lean#L27)、[`trials`](../../formal/MedicalHarness/Studies/WB02F.lean#L29)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`changes`](../../formal/MedicalHarness/Studies/WB02F.lean#L35)、[`examples`](../../formal/MedicalHarness/Studies/WB02F.lean#L39)

完整引文、假设和计算结果可按 `WB02F.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02f-recipes"></a>

## 本批逐味列出的方剂有几项药材或复方原料，哪些分量有明文？

**已证明**　核录 9 方、51 项主列原料。明确分量 51 项，其余 0 项无确定数值。按方逐项核验药名不重、量值有无及分量分子分母为正。方后有另加、移除或复引时以原句为限，未证明临床效果。

**读法和前提**

- 按方题与药行逐味登记。括注内炮制、代用、按语与另加的辅料不重复计为主列。按各味所注古单位分项，不折算今量。
- 方题药序与药行各自保存，生于白术保留原词，炮黑等处理不从显示名推定。

**原文依据**

- [《温病条辨》寒湿 第 44 条 · 第 634 行](../../corpus/温病条辨.txt#L634)　半苓湯方（此苦辛淡滲法也）
- [《温病条辨》寒湿 第 44 条 · 第 635 行](../../corpus/温病条辨.txt#L635)　半夏（五錢）　茯苓塊（五錢）　川連（一錢）　厚朴（三錢）　通草（八錢，煎湯煮前藥）
- [《温病条辨》寒湿 第 44 条 · 第 636 行](../../corpus/温病条辨.txt#L636)　水十二杯，煮通草成八杯，再入余藥煮成三杯，分三次服。

其余引文　[《温病条辨》639–644 行](../../corpus/温病条辨.txt#L639-L644)、[《温病条辨》647–649 行](../../corpus/温病条辨.txt#L647-L649)、[《温病条辨》652–657 行](../../corpus/温病条辨.txt#L652-L657)、[《温病条辨》660–662 行](../../corpus/温病条辨.txt#L660-L662)、[《温病条辨》666–668 行](../../corpus/温病条辨.txt#L666-L668)、[《温病条辨》671–673 行](../../corpus/温病条辨.txt#L671-L673)

**Lean 证据**　[`check02F`](../../formal/MedicalHarness/Studies/WBMoreRecipes2.lean#L279)、[`each_recipe`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L45)、[`no_invented_amount`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L51)、[`kept_iff`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L59)、[`missing_one`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L64)

完整引文、假设和计算结果可按 `WB02F.recipes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02f-commentary"></a>

## 就寒湿伤脾胃与太阴气化，撤去“脏病累腑”后还能单凭所选解释推出“痞结不能食”吗？

**前提不足**　本组 14 项分别有相容模型。指定分支撤去该前件后，同一组剩余证据允许判断成立或不成立。未核实所述病机、疗效或其余未拆分的说明。

**读法和前提**

- 按每一段的说话人与局部语境列单向解释。表内前件齐备时接受本行判断，未明项不按否定处理，其他条文不补入。
- 仅在第 633 行所选读法中撤去“脏病累腑”，保留同支其他证据。

**原文依据**

- [《温病条辨》寒湿 第 43 条 · 第 630 行](../../corpus/温病条辨.txt#L630)　此統言中焦濕證之總綱也。寒濕者，濕與寒水之氣相搏也，蓋濕水同類，其在天之陽時為雨露，陰時為霜雪，在江河為水，在土…
- [《温病条辨》寒湿 第 44 条 · 第 632 行](../../corpus/温病条辨.txt#L632)　此書以溫病名，並列寒濕者，以濕溫緊與寒濕相對，言寒濕而濕溫更易明析。
- [《温病条辨》寒湿 第 44 条 · 第 633 行](../../corpus/温病条辨.txt#L633)　痞結胸滿，仲景列於太陰篇中，乃濕鬱脾陽，足太陰之氣，不為鼓動運行。臟病而累及腑，痞結於中，故亦不能食也。故以半夏…

其余引文　[《温病条辨》638 行](../../corpus/温病条辨.txt#L638)、[《温病条辨》646 行](../../corpus/温病条辨.txt#L646)、[《温病条辨》651 行](../../corpus/温病条辨.txt#L651)、[《温病条辨》657 行](../../corpus/温病条辨.txt#L657)、[《温病条辨》659 行](../../corpus/温病条辨.txt#L659)、[《温病条辨》663 行](../../corpus/温病条辨.txt#L663)、[《温病条辨》665 行](../../corpus/温病条辨.txt#L665)、[《温病条辨》670 行](../../corpus/温病条辨.txt#L670)

**Lean 证据**　[`ok02F`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L181)、[`applies02F`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L183)、[`border02F`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L188)、[`aligned`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L11)、[`outcomes`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L24)、[`checked_row`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L36)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)

完整引文、假设和计算结果可按 `WB02F.commentary` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02f-combined"></a>

## 十常八九与十居一二能否使内外相合或两伤脾胃成为不可能？

**已证明**　两个整数范围本身连总和十都不保证。加总和十才剩八与二、九与一两种配对，仍不能取消原文另列的内外相合或两伤脾胃。未从约数估计发生率。

**读法和前提**

- 原句仅为常见程度。为测试互补性，另试把两语各限为所列整数，暂不假定同一批人且互斥穷尽。
- 从表、内蕴、内外相合是来路。脾胃两伤是脏腑范围。阳与阴是所伤之别。三个维度分开。

**原文依据**

- [《温病条辨》寒湿 第 43 条 · 第 629 行](../../corpus/温病条辨.txt#L629)　四三、濕之入中焦，有寒濕，有熱濕，有自表傳來，有水穀內蘊，有內外相合。其中傷也，有傷脾陽，有傷脾陰，有傷胃陽，有…

**Lean 证据**　[`combinedChecked`](../../formal/MedicalHarness/Studies/WBPassagesMiddle.lean#L59)、[`combinedModels`](../../formal/MedicalHarness/Studies/WBPassagesMiddle.lean#L61)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)、[`totals`](../../formal/MedicalHarness/Studies/WBPassagesMiddle.lean#L68)、[`complement`](../../formal/MedicalHarness/Studies/WBPassagesMiddle.lean#L72)、[`examples`](../../formal/MedicalHarness/Studies/WB02F.lean#L39)

完整引文、假设和计算结果可按 `WB02F.combined` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02f-orscope"></a>

## 寒湿条两处或见若各自立支，会扩大哪些输入？

**已证明**　首轮多出的输入恰是共同病类已明、至少一项或见有据而四候证据不齐。只有酒客湿聚、缺共同病类时两读都不适用。所录或见不独立授予处置。

**读法和前提**

- 寒湿伤脾胃两阳是共同语境。将前四候同见作保守的充分条件。另试首轮分支，各自允许脘中痞闷或酒客湿聚取代四候。

**校读对照**　[WB.669.scope](../校读/温病条辨.md#case-wb-669-scope)

**原文依据**

- [《温病条辨》寒湿 第 50 条 · 第 669 行](../../corpus/温病条辨.txt#L669)　寒濕傷脾胃兩陽，寒熱，不飢，吞酸，形寒，或脘中痞悶，或酒客濕聚
- [《温病条辨》寒湿 第 50 条 · 第 670 行](../../corpus/温病条辨.txt#L670)　此兼運脾胃，宣通陽氣之輕劑也。

**Lean 证据**　[`attested`](../../formal/MedicalHarness/Studies/ScopedReadings.lean#L33)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`factor`](../../formal/MedicalHarness/Studies/ScopedReadings.lean#L42)、[`short_witness`](../../formal/MedicalHarness/Studies/ScopedReadings.lean#L61)

完整引文、假设和计算结果可按 `WB02F.orScope` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 24 个不同的定理，其中 5 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 45 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB02G　《温病条辨》第 51–53 条及附录](WB02G.md)。
