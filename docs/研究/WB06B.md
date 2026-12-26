# WB06B　《温病条辨》九大纲论及寒痉至本脏自病痉

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB06B.lean) · [统一数据](../../data/medical-harness.json)

本批 4 个研究问题，已证明 3 项，前提不足 1 项。

[底本第 1531–1568 行](../../corpus/温病条辨.txt#L1531-L1568)共 19 个非标题行，本批直接引用其中 19 行。引用行数只供查漏。

本批有分项的正文行 19/19。共 311 个分项，其中 301 项在条件齐备时保留原语气，10 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [WBBEnd.soft](../校读/温病条辨.md#case-wbbend-soft) | 有汗為柔痙 | 吴氏寒痉辨法以汗出有无分述，金匮原条另列发热、恶寒与否 |
| [WBBEnd.measure](../校读/温病条辨.md#case-wbbend-measure) | 約之輕重淺深 | 用药轻重浅深随病情 |
| [WBBEnd.mild](../校读/温病条辨.md#case-wbbend-mild) | 病熱輕微者 | 底本限于病热轻微 |
| [WBBEnd.ye](../校读/温病条辨.md#case-wbbend-ye) | 陰風入脾絡 | 小儿痫痉厥门有阴风入脾络案 |
| [WBBEnd.prevent](../校读/温病条辨.md#case-wbbend-prevent) | 上工不治已病 | 上工 |
| [WBBEnd.guest](../校读/温病条辨.md#case-wbbend-guest) | 若語涉支離 | 须细询确实，语涉支离者先再诊 |
| [WBBEnd.hours](../校读/温病条辨.md#case-wbbend-hours) | 戌時而痙止 | 初九戌时痉止，十四巳时战汗愈 |
| [WBBEnd.spasmTime](../校读/温病条辨.md#case-wbbend-spasmtime) | 專翕膏為痙止後 | 痉止后每日四五钱分二次 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb06b-branches"></a>

## 九分题能否与寒热虚实四纲并作十三种互斥病证？

**已证明**　九个题名与四个辨证词各自无重，前文虚热可同属本脏自病一题，不能相加当作互斥病证。咳嗽两因、客忤存疑及痉止后各有边界，未验证剂量或个案疗效。

**读法和前提**

- 九项按分题，寒热虚实按前文辨证维度。本脏自病痉在前文兼虚热两项，回指 WB06A。
- 风温等按语另辨瘛。暑痉诸兼证分别列出。客忤限确有所见，三岁儿经历只作个案。

**原文依据**

- [《温病条辨》小儿痉病瘛病共有九大纲论 · 第 1531 行](../../corpus/温病条辨.txt#L1531)　小兒痙病瘛病共有九大綱論
- [《温病条辨》寒痉 · 第 1533 行](../../corpus/温病条辨.txt#L1533)　寒痙
- [《温病条辨》寒痉 · 第 1534 行](../../corpus/温病条辨.txt#L1534)　仲景先師所述方法具在，但須對證細加尋繹，如所云太陽證體強，𠘧𠘧然，脈沉遲之類，有汗為柔痙，為風多寒少，而用桂枝湯…

其余引文　[《温病条辨》1535 行](../../corpus/温病条辨.txt#L1535)、[《温病条辨》1537–1540 行](../../corpus/温病条辨.txt#L1537-L1540)、[《温病条辨》1542 行](../../corpus/温病条辨.txt#L1542)、[《温病条辨》1544 行](../../corpus/温病条辨.txt#L1544)、[《温病条辨》1546–1548 行](../../corpus/温病条辨.txt#L1546-L1548)、[《温病条辨》1550–1552 行](../../corpus/温病条辨.txt#L1550-L1552)、[《温病条辨》1554–1555 行](../../corpus/温病条辨.txt#L1554-L1555)、[《温病条辨》1557–1559 行](../../corpus/温病条辨.txt#L1557-L1559)、[《温病条辨》1561–1564 行](../../corpus/温病条辨.txt#L1561-L1564)、[《温病条辨》1566–1568 行](../../corpus/温病条辨.txt#L1566-L1568)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB06B.lean#L43)、[`trials`](../../formal/MedicalHarness/Studies/WB06B.lean#L45)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`dimensions`](../../formal/MedicalHarness/Studies/WB06B.lean#L52)、[`overlap`](../../formal/MedicalHarness/Studies/WB06B.lean#L58)、[`distinguish`](../../formal/MedicalHarness/Studies/WB06B.lean#L65)

完整引文、假设和计算结果可按 `WB06B.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb06b-commentary"></a>

## 就温热痉所附括注，撤去“六淫火气”后还能单凭所选解释推出“消烁真阴”吗？

**前提不足**　本组 1 项分别有相容模型。指定分支撤去该前件后，同一组剩余证据允许判断成立或不成立。此为温热痉括注，未作《内经》原文校订。未核实所述病机、疗效或其余未拆分的说明。

**读法和前提**

- 按每一段的说话人与局部语境列单向解释。表内前件齐备时接受本行判断，未明项不按否定处理，其他条文不补入。
- 仅在第 1543 行所选读法中撤去“六淫火气”，保留同支其他证据。

**原文依据**

- [《温病条辨》温热痉 · 第 1543 行](../../corpus/温病条辨.txt#L1543)　（即六淫之火氣，消爍真陰者也，《內經》謂先夏至為病溫者是也）

**Lean 证据**　[`ok06B`](../../formal/MedicalHarness/Studies/WBMoreNotes3.lean#L262)、[`applies06B`](../../formal/MedicalHarness/Studies/WBMoreNotes3.lean#L264)、[`border06B`](../../formal/MedicalHarness/Studies/WBMoreNotes3.lean#L269)、[`aligned`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L11)、[`outcomes`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L24)、[`checked_row`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L36)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)

完整引文、假设和计算结果可按 `WB06B.commentary` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb06b-childorder"></a>

## 三岁儿痉止时点在次早给药之前还是之后？

**已证明**　痉止先于次早给药，战汗而愈在其后。表侄女百日内患目先于次年二月死。从妹幼时给药与其后久咳仅保留先后。

**读法和前提**

- 初九辰、戌、次早、十四日巳按叙述先后。表侄女与从妹各自是另一个病程，不换算公历。

**原文依据**

- [《温病条辨》客忤痉 · 第 1564 行](../../corpus/温病条辨.txt#L1564)　愚兒三歲，六月初九日辰時，倚門落空，少時發熱，隨熱隨痙，昏不知人，手足如冰，無脈，至戌時而痙止，身熱神昏無汗；次…
- [《温病条辨》痘证限期论 · 第 1609 行](../../corpus/温病条辨.txt#L1609)　痘證限期，近日時醫，以為十二日結痂之後，便云收功；古傳百日內，皆痘科事也。愚有表侄女，於三、四月間出痘，漿行不足…
- [《温病条辨》泻白散不可妄用论 · 第 1621 行](../../corpus/温病条辨.txt#L1621)　錢氏制瀉白散，方用桑白皮、地骨皮、甘草、粳米，治肺火皮膚蒸熱，日晡尤甚，喘咳氣急，面腫熱鬱肺逆等證。歷來注此方者…

**Lean 证据**　[`child_order`](../../formal/MedicalHarness/Studies/WBMoreCases.lean#L78)、[`order`](../../formal/MedicalHarness/Studies/WBMoreCases.lean#L30)

完整引文、假设和计算结果可按 `WB06B.childOrder` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb06b-prevent"></a>

## 内伤饮食痉的先防能等到已经发痉再做吗？

**已证明**　见吐泻即防或其后而尚未痉均可满足时序。与发作同时或发作后才采取的处置不符合这里的先防。未证明先防有效或所有吐泻一定发痉。

**读法和前提**

- 只在后来确有发作时点的比较模型中，先防须在见吐泻时或之后、发痉之前。未见发作的情形不强补一个时点。
- 叶案、华岫云及诸家书名是作者的阅读指引，所述批评不另作诊断。寒痉立名、风温痉恢复和燥痉寒化分别归原分题。

**原文依据**

- [《温病条辨》寒痉 · 第 1534 行](../../corpus/温病条辨.txt#L1534)　仲景先師所述方法具在，但須對證細加尋繹，如所云太陽證體強，𠘧𠘧然，脈沉遲之類，有汗為柔痙，為風多寒少，而用桂枝湯…
- [《温病条辨》风温痉 · 第 1539 行](../../corpus/温病条辨.txt#L1539)　乃風之正令，陽氣發泄之候，君火主氣之時，宜用辛涼正法。輕者用辛涼輕劑，重者用辛涼重劑，如本論上焦篇銀翹散、白虎湯…
- [《温病条辨》燥痉 · 第 1555 行](../../corpus/温病条辨.txt#L1555)　燥氣化火，消爍津液，亦能致痙，其治略似風溫，學者當於本論前三焦篇秋燥門中求之。但正秋之時，有伏暑內發，新涼外加之…
- [《温病条辨》内伤饮食痉 · 第 1559 行](../../corpus/温病条辨.txt#L1559)　按此證必先由於吐瀉，有脾胃兩傷者、有專傷脾陽者、有專傷胃陽者、有傷及腎陽者，參苓白朮散、四君、六君、異功、補中益…

**Lean 证据**　[`preventChecked`](../../formal/MedicalHarness/Studies/WBPassagesClosing.lean#L71)、[`preventModels`](../../formal/MedicalHarness/Studies/WBPassagesClosing.lean#L73)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)、[`not_after`](../../formal/MedicalHarness/Studies/WBPassagesClosing.lean#L80)、[`possibilities`](../../formal/MedicalHarness/Studies/WBPassagesClosing.lean#L83)、[`distinguish`](../../formal/MedicalHarness/Studies/WB06B.lean#L65)

完整引文、假设和计算结果可按 `WB06B.prevent` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 19 个不同的定理，其中 7 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 31 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB06C　《温病条辨》小儿易痉总论至疳疾论](WB06C.md)。
