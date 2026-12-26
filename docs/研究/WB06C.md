# WB06C　《温病条辨》小儿易痉总论至疳疾论

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB06C.lean) · [统一数据](../../data/medical-harness.json)

本批 5 个研究问题，已证明 3 项，前提不足 2 项。

[底本第 1570–1585 行](../../corpus/温病条辨.txt#L1570-L1585)共 5 个非标题行，本批直接引用其中 5 行。引用行数只供查漏。

本批有分项的正文行 5/5。共 270 个分项，其中 258 项在条件齐备时保留原语气，12 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [WBBEnd.soft](../校读/温病条辨.md#case-wbbend-soft) | 有汗為柔痙 | 吴氏寒痉辨法以汗出有无分述，金匮原条另列发热、恶寒与否 |
| [WBBEnd.displaced](../校读/温病条辨.md#case-wbbend-displaced) | 有五不可發汗 | 痫证读有五志过极之脏气，温暑读断不可发汗并禁不发汗之辛甘，且伤寒门中另述兼风自汗 |
| [WBBEnd.wetSweat](../校读/温病条辨.md#case-wbbend-wetsweat) | 濕家禁汗 | 总述禁汗另有兼寒发汗条，不兼寒自汗多护阳 |
| [WBBEnd.doubleNo](../校读/温病条辨.md#case-wbbend-doubleno) | 斷不可不發汗者 | 寒水门所列当汗者不得省汗 |
| [WBBEnd.music](../校读/温病条辨.md#case-wbbend-music) | 以樂侑食 | 以乐侑食 |
| [WBBEnd.worm](../校读/温病条辨.md#case-wbbend-worm) | 如果生有疳蟲 | 只在果有疳虫时少用所举药 |
| [WBBEnd.mare](../校读/温病条辨.md#case-wbbend-mare) | 稟牡馬之貞 | 牝马之贞 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb06c-branches"></a>

## 断不可不发汗是禁发汗，还是在相应条件下禁止省略？

**已证明**　双重否定在本读法下禁止省略，不能推出已经发汗。若至少一项获许，则发汗获许且不能同受禁止。寒门兼风自汗另有禁令。疳疾也不自动补足疳虫。底本文句有疑处照录。

**读法和前提**

- 把内层不发汗作为省略动作，外层不可否定省略的许可。另加至少有一种可选动作，才从规范得到发汗许可。
- 寒水门概括受伤寒脉紧无汗等具体语境限制。寒门兼风自汗为明列禁例。强直与蠕动可兼见，痉瘛不作同义。

**原文依据**

- [《温病条辨》小儿易痉总论 · 第 1570 行](../../corpus/温病条辨.txt#L1570)　小兒易痙總論
- [《温病条辨》小儿易痉总论 · 第 1572 行](../../corpus/温病条辨.txt#L1572)　按小兒易痙之故，一由於肌膚薄弱，臟腑嫩小，傳變最速；一由於近世不明六氣感人之理，一見外感無論何邪，即與發表。既痙…
- [《温病条辨》痉病瘛病总论 · 第 1574 行](../../corpus/温病条辨.txt#L1574)　痙病瘛病總論

其余引文　[《温病条辨》1576 行](../../corpus/温病条辨.txt#L1576)、[《温病条辨》1578–1580 行](../../corpus/温病条辨.txt#L1578-L1580)、[《温病条辨》1582–1585 行](../../corpus/温病条辨.txt#L1582-L1585)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB06C.lean#L32)、[`trials`](../../formal/MedicalHarness/Studies/WB06C.lean#L34)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`feasible`](../../formal/MedicalHarness/Studies/WB06C.lean#L42)、[`enactment_open`](../../formal/MedicalHarness/Studies/WB06C.lean#L51)、[`force_choice`](../../formal/MedicalHarness/Studies/WB06C.lean#L56)、[`exception`](../../formal/MedicalHarness/Studies/WB06C.lean#L61)

完整引文、假设和计算结果可按 `WB06C.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb06c-commentary"></a>

## 就痉瘛兼见以及疳疾饮食与脾胃之说，撤去“兼风有汗”后还能单凭所选解释推出“柔痉寒而实”吗？

**前提不足**　本组 11 项分别有相容模型。指定分支撤去该前件后，同一组剩余证据允许判断成立或不成立。未核实所述病机、疗效或其余未拆分的说明。

**读法和前提**

- 按每一段的说话人与局部语境列单向解释。表内前件齐备时接受本行判断，未明项不按否定处理，其他条文不补入。
- 仅在第 1576 行所选读法中撤去“兼风有汗”，保留同支其他证据。

**原文依据**

- [《温病条辨》痉病瘛病总论 · 第 1576 行](../../corpus/温病条辨.txt#L1576)　《素問》謂太陽所至為痙，少陽所至為瘛。蓋痙者，水也；瘛者，火也；又有寒厥，熱厥之論最詳。後人不分痙、瘛、厥為三病…
- [《温病条辨》疳疾论 · 第 1584 行](../../corpus/温病条辨.txt#L1584)　疳者，干也，人所共知。不知干生於濕，濕生於土虛，土虛生於飲食不節，飲食不節，生於兒之父母愛其子，惟恐其兒之飢渴也…
- [《温病条辨》疳疾论 · 第 1585 行](../../corpus/温病条辨.txt#L1585)　近日都下相傳一方，以全蠍三錢，烘乾為末，每用精牛肉四兩，作肉團數枚，加蠍末少許，蒸熟令兒逐日食之，以全蠍末完為度…

**Lean 证据**　[`ok06C`](../../formal/MedicalHarness/Studies/WBMoreNotes4.lean#L163)、[`applies06C`](../../formal/MedicalHarness/Studies/WBMoreNotes4.lean#L165)、[`border06C`](../../formal/MedicalHarness/Studies/WBMoreNotes4.lean#L170)、[`aligned`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L11)、[`outcomes`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L24)、[`checked_row`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L36)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)

完整引文、假设和计算结果可按 `WB06C.commentary` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb06c-gan"></a>

## 仅沿疳疾论所述中焦受伤、无以行悍气一支，何时可接到肢体日瘦？

**已证明**　加接续条件后，由前两项可依次推出卫气馁、多汗、营血愈虚和日瘦。撤去接续条件后，即便前三个中间判断均成立，日瘦也可不成立。

**读法和前提**

- 仅取卫气馁、多汗、营血愈虚、血虚致瘦这一方向。另以同段相接为据，试加营血愈虚足以满足下句血虚，不设全书同义。
- 初始给定中焦受伤、无以行悍气。比较允许与不允许接续的两个读法。

**原文依据**

- [《温病条辨》疳疾论 · 第 1584 行](../../corpus/温病条辨.txt#L1584)　疳者，干也，人所共知。不知干生於濕，濕生於土虛，土虛生於飲食不節，飲食不節，生於兒之父母愛其子，惟恐其兒之飢渴也…

**Lean 证据**　[`consistent`](../../formal/MedicalHarness/Studies/WBMoreMechanisms.lean#L26)、[`connect`](../../formal/MedicalHarness/Studies/WBMoreMechanisms.lean#L29)、[`broken`](../../formal/MedicalHarness/Studies/WBMoreMechanisms.lean#L36)

完整引文、假设和计算结果可按 `WB06C.gan` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb06c-fewer"></a>

## 吴瑭说六气明而痉必少，能推出以后完全没有痉吗？

**前提不足**　保持初数相同，后为零和后为一都可减少。故即使接受减少的主张，也不能推出绝无痉。示例数不是临床数据。

**读法和前提**

- 少先试作同一总体下例数减少。取任意至少二例的初数，比较降至零和仍余一例两种逻辑可能。
- 近三十年为作者留心经历，不能代作样本量。没有给出同一总体、观察前后事件数或实际比较。

**原文依据**

- [《温病条辨》小儿易痉总论 · 第 1572 行](../../corpus/温病条辨.txt#L1572)　按小兒易痙之故，一由於肌膚薄弱，臟腑嫩小，傳變最速；一由於近世不明六氣感人之理，一見外感無論何邪，即與發表。既痙…

**Lean 证据**　[`fewerChecked`](../../formal/MedicalHarness/Studies/WBPassagesClosing.lean#L96)、[`fewerModels`](../../formal/MedicalHarness/Studies/WBPassagesClosing.lean#L98)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)、[`still_possible`](../../formal/MedicalHarness/Studies/WBPassagesClosing.lean#L105)

完整引文、假设和计算结果可按 `WB06C.fewer` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb06c-displacement"></a>

## 对照异本把禁汗语移读后，如何区分痫、温暑和伤寒兼风三者？

**已证明**　痫证段读为五志过极。禁汗和禁不发汗的辛甘药属温暑。伤寒门中这一禁汗分支还须兼风且自汗。

**读法和前提**

- 按 CM069 的两个完整句子移读一段，校验移动前后能按原边界复原。只就这两段比较，不把其他条文的禁令混入。

**校读对照**　[WBBEnd.displaced](../校读/温病条辨.md#case-wbbend-displaced)

**原文依据**

- [《温病条辨》痉病瘛病总论 · 第 1576 行](../../corpus/温病条辨.txt#L1576)　有五不可發汗，即不發汗之辛甘，亦在所當禁也。且傷志過極之臟氣
- [《温病条辨》六气当汗不当汗论 · 第 1580 行](../../corpus/温病条辨.txt#L1580)　此溫暑之斷寒門中，兼風而自汗者，即禁汗

**Lean 证据**　[`recover`](../../formal/MedicalHarness/Studies/VariantChecks.lean#L101)、[`joins`](../../formal/MedicalHarness/Studies/VariantChecks.lean#L114)、[`guarded`](../../formal/MedicalHarness/Studies/VariantChecks.lean#L125)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`trial`](../../formal/MedicalHarness/Studies/WBCore.lean#L47)

完整引文、假设和计算结果可按 `WB06C.displacement` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 24 个不同的定理，其中 9 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 9 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB06D　《温病条辨》痘证总论至行浆务令满足论](WB06D.md)。
