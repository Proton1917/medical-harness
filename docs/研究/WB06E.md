# WB06E　《温病条辨》疹论至草木各得一太极论及结语

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB06E.lean) · [统一数据](../../data/medical-harness.json)

本批 2 个研究问题，前提不足 2 项。

[底本第 1615–1630 行](../../corpus/温病条辨.txt#L1615-L1630)共 5 个非标题行，本批直接引用其中 5 行。引用行数只供查漏。

本批有分项的正文行 5/5。共 200 个分项，其中 191 项在条件齐备时保留原语气，9 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [WBBEnd.flower](../校读/温病条辨.md#case-wbbend-flower) | 旋覆草 | 读旋覆花 |
| [WBBEnd.mulberry](../校读/温病条辨.md#case-wbbend-mulberry) | 如風寒，桑根勿取之 | 王不留行散方内的桑根，金匮另有桑东根读法 |
| [WBBEnd.rice](../校读/温病条辨.md#case-wbbend-rice) | 方用桑白皮、地骨皮、甘草、粳米 | 钱氏三味锉散另入粳米，外感禁例属吴瑭 |
| [WBBEnd.staff](../校读/温病条辨.md#case-wbbend-staff) | 仙人杖 | 本段保留仙人杖，限吴氏循枸杞根所作释名 |
| [WBBEnd.stem](../校读/温病条辨.md#case-wbbend-stem) | 凡干皆升 | 干指树干，须指形体之须 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb06e-branches"></a>

## 凡根皆降的形体论能否直接推出任一其他药物也降？

**前提不足**　两个模型同满足凡根皆降，第二对象是否降可以相反。比拟没有决定其他药物的性质。兼外感排除吴按中外感已尽一支。结语不作医学规则，个案与药性未作事实验证。

**读法和前提**

- 把根与降只作作者比拟模型中的前件和后件。固定一个根例与一个不属此前件的对象，不增加跨药物桥接。
- 泻白散按吴按分有无外感，未记不可当作已尽。末段单记著书自述。解儿难、解产难按自述顺序保留，不改实际卷次。

**原文依据**

- [《温病条辨》疹论 · 第 1615 行](../../corpus/温病条辨.txt#L1615)　疹論
- [《温病条辨》疹论 · 第 1617 行](../../corpus/温病条辨.txt#L1617)　若明六氣為病，疹不難治。但疹之限期最迫，只有三日。一以辛涼為主，如俗所用防風、廣皮、升麻、柴胡之類，皆在所禁。俗…
- [《温病条辨》泻白散不可妄用论 · 第 1619 行](../../corpus/温病条辨.txt#L1619)　瀉白散不可妄用論

其余引文　[《温病条辨》1621 行](../../corpus/温病条辨.txt#L1621)、[《温病条辨》1623–1625 行](../../corpus/温病条辨.txt#L1623-L1625)、[《温病条辨》1627–1630 行](../../corpus/温病条辨.txt#L1627-L1630)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB06E.lean#L33)、[`trials`](../../formal/MedicalHarness/Studies/WB06E.lean#L35)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`limited`](../../formal/MedicalHarness/Studies/WB06E.lean#L42)、[`excluded_when_external`](../../formal/MedicalHarness/Studies/WB06E.lean#L48)

完整引文、假设和计算结果可按 `WB06E.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb06e-commentary"></a>

## 就泻白散、偏胜与草木比拟，撤去“疹之限期”后还能单凭所选解释推出“三日”吗？

**前提不足**　本组 9 项分别有相容模型。指定分支撤去该前件后，同一组剩余证据允许判断成立或不成立。未核实所述病机、疗效或其余未拆分的说明。

**读法和前提**

- 按每一段的说话人与局部语境列单向解释。表内前件齐备时接受本行判断，未明项不按否定处理，其他条文不补入。
- 仅在第 1617 行所选读法中撤去“疹之限期”，保留同支其他证据。

**原文依据**

- [《温病条辨》疹论 · 第 1617 行](../../corpus/温病条辨.txt#L1617)　若明六氣為病，疹不難治。但疹之限期最迫，只有三日。一以辛涼為主，如俗所用防風、廣皮、升麻、柴胡之類，皆在所禁。俗…
- [《温病条辨》泻白散不可妄用论 · 第 1621 行](../../corpus/温病条辨.txt#L1621)　錢氏制瀉白散，方用桑白皮、地骨皮、甘草、粳米，治肺火皮膚蒸熱，日晡尤甚，喘咳氣急，面腫熱鬱肺逆等證。歷來注此方者…
- [《温病条辨》万物各有偏胜论 · 第 1625 行](../../corpus/温病条辨.txt#L1625)　無不偏之藥，則無統治之方。如方書內所云：某方統治四時不正之氣，甚至有兼治內傷產婦者。皆不通之論也。近日方書盛行者…
- [《温病条辨》草木各得一太极论 · 第 1629 行](../../corpus/温病条辨.txt#L1629)　古來著本草者，皆逐論其氣味性情，未嘗總論夫形體之大綱，生長化收藏之運用，茲特補之。蓋蘆主生，干與枝葉主長，花主化…

**Lean 证据**　[`ok06E`](../../formal/MedicalHarness/Studies/WBMoreNotes4.lean#L214)、[`applies06E`](../../formal/MedicalHarness/Studies/WBMoreNotes4.lean#L216)、[`border06E`](../../formal/MedicalHarness/Studies/WBMoreNotes4.lean#L221)、[`aligned`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L11)、[`outcomes`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L24)、[`checked_row`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L36)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)

完整引文、假设和计算结果可按 `WB06E.commentary` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 12 个不同的定理，其中 3 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 9 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。
