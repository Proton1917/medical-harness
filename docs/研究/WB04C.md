# WB04C　《温病条辨》外感总数论至形体论

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB04C.lean) · [统一数据](../../data/medical-harness.json)

本批 3 个研究问题，已反驳 1 项，前提不足 2 项。

[底本第 1391–1418 行](../../corpus/温病条辨.txt#L1391-L1418)共 8 个非标题行，本批直接引用其中 8 行。引用行数只供查漏。

本批有分项的正文行 8/8。共 221 个分项，其中 220 项在条件齐备时保留原语气，1 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb04c-branches"></a>

## 禁黄连篇题能否当作吴瑭全书禁用黄连的依据？

**已反驳**　湿温门是全禁读法的反例。初起普济消毒饮去芩连与此各有适用域。气复论另排除暑温、湿温。算式得三十六、一千二百九十六，不能据算式证明病种穷尽。九窍明九暗十一。

**读法和前提**

- 区分吴又可之论和吴瑭的叙述。湿温门不忌且重赖解释为该语境允许使用，许可排斥同语境禁令。
- 六乘六按保留次序且可重复的配对数，九窍按明暗分别计。治法与形体比拟只保留论说。

**原文依据**

- [《温病条辨》外感总数论 · 第 1391 行](../../corpus/温病条辨.txt#L1391)　外感總數論
- [《温病条辨》外感总数论 · 第 1393 行](../../corpus/温病条辨.txt#L1393)　天以六氣生萬物，其錯綜變化無形之妙用，愚者未易窺測，而人之受病，即從此而來。近人止知六氣太過曰六淫之邪，《內經》…
- [《温病条辨》治病法论 · 第 1395 行](../../corpus/温病条辨.txt#L1395)　治病法論

其余引文　[《温病条辨》1397 行](../../corpus/温病条辨.txt#L1397)、[《温病条辨》1399–1401 行](../../corpus/温病条辨.txt#L1399-L1401)、[《温病条辨》1403–1405 行](../../corpus/温病条辨.txt#L1403-L1405)、[《温病条辨》1407–1409 行](../../corpus/温病条辨.txt#L1407-L1409)、[《温病条辨》1411–1413 行](../../corpus/温病条辨.txt#L1411-L1413)、[《温病条辨》1415–1418 行](../../corpus/温病条辨.txt#L1415-L1418)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB04C.lean#L30)、[`trials`](../../formal/MedicalHarness/Studies/WB04C.lean#L32)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`totals`](../../formal/MedicalHarness/Studies/WB04C.lean#L38)、[`local_only`](../../formal/MedicalHarness/Studies/WB04C.lean#L41)、[`incompatible_ban`](../../formal/MedicalHarness/Studies/WB04C.lean#L46)

完整引文、假设和计算结果可按 `WB04C.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb04c-commentary"></a>

## 就苦寒化燥、气复与肿证，撤去“愈服愈燥”后还能单凭所选解释推出“吴瑭解释为苦先入心其化以燥”吗？

**前提不足**　本组 7 项分别有相容模型。指定分支撤去该前件后，同一组剩余证据允许判断成立或不成立。未核实所述病机、疗效或其余未拆分的说明。

**读法和前提**

- 按每一段的说话人与局部语境列单向解释。表内前件齐备时接受本行判断，未明项不按否定处理，其他条文不补入。
- 仅在第 1401 行所选读法中撤去“愈服愈燥”，保留同支其他证据。

**原文依据**

- [《温病条辨》吴又可温病禁黄连论 · 第 1401 行](../../corpus/温病条辨.txt#L1401)　唐宋以來，治溫熱病者，初用辛溫發表，見病不為藥衰，則恣用苦寒，大隊芩、連、知、柏，愈服愈燥，河間且犯此弊。蓋苦先…
- [《温病条辨》风温、温热气复论 · 第 1405 行](../../corpus/温病条辨.txt#L1405)　仲景謂腰以上腫當發汗，腰以下腫當利小便，蓋指濕家風水、皮水之腫而言。又謂無水虛腫，當發其汗，蓋指陽氣閉結而陰不虛…
- [《温病条辨》治血论 · 第 1409 行](../../corpus/温病条辨.txt#L1409)　人之血，即天地之水也，在卦為坎（坎為血卦）治水者不求之水之所以治，而但曰治水，吾未見其能治也。蓋善治水者，不治水…
- [《温病条辨》九窍论 · 第 1413 行](../../corpus/温病条辨.txt#L1413)　人身九竅，上竅七，下竅二，上竅為陽，下竅為陰，盡人而知之也。其中陰陽奇偶生成之妙諦，《內經》未言，茲特補而論之。…

**Lean 证据**　[`ok04C`](../../formal/MedicalHarness/Studies/WBMoreNotes4.lean#L65)、[`applies04C`](../../formal/MedicalHarness/Studies/WBMoreNotes4.lean#L67)、[`border04C`](../../formal/MedicalHarness/Studies/WBMoreNotes4.lean#L72)、[`aligned`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L11)、[`outcomes`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L24)、[`checked_row`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L36)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)

完整引文、假设和计算结果可按 `WB04C.commentary` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb04c-figures"></a>

## 治中焦如衡、治下焦如权是充分条件还是必要条件的比拟？

**前提不足**　比拟中给定安或沉可排除相应条件不具备。即使具备条件，结果为真和为假也各有模型，不能倒推满足条件便保证结果。

**读法和前提**

- 非平不安、非重不沉依原句解释为缺此条件就无相应结果。暂不定义轻、平、重的现代计量标准。
- 形体论末引孟子、孝经作劝学及人伦说明。魂、魄、心、意等列举不单独派生成疗法或剂量。

**原文依据**

- [《温病条辨》治病法论 · 第 1397 行](../../corpus/温病条辨.txt#L1397)　治外感如將（兵貴神速，機圓法活，去邪務盡，善後務細，蓋早平一日，則人少受一日之害）；治內傷如相（坐鎮從容，神機默…
- [《温病条辨》形体论 · 第 1418 行](../../corpus/温病条辨.txt#L1418)　人之形體，頂天立地，端直以長，不偏不倚，木之象也。在天為元，在五常為仁，是天以仁付之人也，故使其體直，而麟鳳龜龍…

**Lean 证据**　[`figuresChecked`](../../formal/MedicalHarness/Studies/WBPassagesClosing.lean#L17)、[`figuresModels`](../../formal/MedicalHarness/Studies/WBPassagesClosing.lean#L19)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)、[`not_sufficient`](../../formal/MedicalHarness/Studies/WBPassagesClosing.lean#L26)、[`blocks`](../../formal/MedicalHarness/Studies/WBPassagesClosing.lean#L30)

完整引文、假设和计算结果可按 `WB04C.figures` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 17 个不同的定理，其中 8 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 15 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB05A　《温病条辨》题词至产后三大证论三](WB05A.md)。
