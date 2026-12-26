# WB06A　《温病条辨》题词至痉有寒热虚实四大纲论

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB06A.lean) · [统一数据](../../data/medical-harness.json)

本批 3 个研究问题，已证明 1 项，前提不足 2 项。

[底本第 1497–1529 行](../../corpus/温病条辨.txt#L1497-L1529)共 8 个非标题行，本批直接引用其中 8 行。引用行数只供查漏。

本批有分项的正文行 8/8。共 296 个分项，其中 266 项在条件齐备时保留原语气，30 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [WBBEnd.yang](../校读/温病条辨.md#case-wbbend-yang) | 小兒純陽 | 尚未破身，与稚阴稚阳相容 |
| [WBBEnd.sweet](../校读/温病条辨.md#case-wbbend-sweet) | 其他皆甘少酸少 | 甘多酸少 |
| [WBBEnd.elder](../校读/温病条辨.md#case-wbbend-elder) | 惟壯火可減 | 依底本读减 |
| [WBBEnd.wetSweat](../校读/温病条辨.md#case-wbbend-wetsweat) | 濕家禁汗 | 总述禁汗另有兼寒发汗条，不兼寒自汗多护阳 |
| [WBBEnd.spasm](../校读/温病条辨.md#case-wbbend-spasm) | 諸痙項強，皆屬於濕 | 引文用湿，风为吴氏疑改，质疑重点在诸与皆 |
| [WBBEnd.ten](../校读/温病条辨.md#case-wbbend-ten) | 風痙致痙居其十 | 依异本读风寒致痉 |
| [WBBEnd.chillWet](../校读/温病条辨.md#case-wbbend-chillwet) | 重感於寒，濕則變痙也 | 重感于寒湿，则变痉 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

对读　[X06 痉、项强与“皆”的范围](X06.md)

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb06a-branches"></a>

## 六气皆能致痉能否同时承认湿痉？排除的究竟是哪种独因说？

**已证明**　六气均可参与时湿也可参与，风提供反例，反驳只有湿能参与。另加初起湿痉不兼风才与兼风前提冲突。不能据此改字或排除所有属湿读法，详见 X06。

**读法和前提**

- 能致痉指该气可以参与成因，未规定单独足以致病。初起湿痉兼风只约束初起，不把久病后肝风内动当外风。
- 《素问》转引保留湿字，吴瑭质疑而未断。儿童纯阳与盛阳分开，苦寒警语不覆盖湿温合用例。

**原文依据**

- [《温病条辨》解儿难题词 · 第 1499 行](../../corpus/温病条辨.txt#L1499)　解兒難題詞
- [《温病条辨》解儿难题词 · 第 1501 行](../../corpus/温病条辨.txt#L1501)　兒曷為乎有難？曰：天時人事為之也，難於天者一，難於人者二。天之大德曰生，曷為乎難兒也？曰：天不能不以陰陽五行化生…
- [《温病条辨》儿科总论 · 第 1503 行](../../corpus/温病条辨.txt#L1503)　兒科總論

其余引文　[《温病条辨》1505 行](../../corpus/温病条辨.txt#L1505)、[《温病条辨》1507–1509 行](../../corpus/温病条辨.txt#L1507-L1509)、[《温病条辨》1511–1513 行](../../corpus/温病条辨.txt#L1511-L1513)、[《温病条辨》1515–1517 行](../../corpus/温病条辨.txt#L1515-L1517)、[《温病条辨》1519–1521 行](../../corpus/温病条辨.txt#L1519-L1521)、[《温病条辨》1523–1525 行](../../corpus/温病条辨.txt#L1523-L1525)、[《温病条辨》1527–1529 行](../../corpus/温病条辨.txt#L1527-L1529)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB06A.lean#L29)、[`trials`](../../formal/MedicalHarness/Studies/WB06A.lean#L31)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`compatible`](../../formal/MedicalHarness/Studies/WB06A.lean#L38)、[`not_only`](../../formal/MedicalHarness/Studies/WB06A.lean#L41)、[`acute_conflict`](../../formal/MedicalHarness/Studies/WB06A.lean#L45)

完整引文、假设和计算结果可按 `WB06A.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb06a-commentary"></a>

## 就小儿纯阳、年龄与用药限制，撤去“坚执纯阳”后还能单凭所选解释推出“不辨病邪一以寒凉为准”吗？

**前提不足**　本组 9 项分别有相容模型。指定分支撤去该前件后，同一组剩余证据允许判断成立或不成立。未核实所述病机、疗效或其余未拆分的说明。

**读法和前提**

- 按每一段的说话人与局部语境列单向解释。表内前件齐备时接受本行判断，未明项不按否定处理，其他条文不补入。
- 仅在第 1501 行所选读法中撤去“坚执纯阳”，保留同支其他证据。

**原文依据**

- [《温病条辨》解儿难题词 · 第 1501 行](../../corpus/温病条辨.txt#L1501)　兒曷為乎有難？曰：天時人事為之也，難於天者一，難於人者二。天之大德曰生，曷為乎難兒也？曰：天不能不以陰陽五行化生…
- [《温病条辨》俗传儿科为纯阳辨 · 第 1509 行](../../corpus/温病条辨.txt#L1509)　古稱小兒純陽，此丹灶家言，謂其未曾破身耳，非盛陽之謂。小兒稚陽未充，稚陰未長者也。男子生於七，成於八；故八月生乳…
- [《温病条辨》儿科用药论 · 第 1513 行](../../corpus/温病条辨.txt#L1513)　世人以小兒為純陽也，故重用苦寒。夫苦寒藥，兒科之大禁也。丹溪謂產婦用白芍，伐生生之氣，不知兒科用苦寒，最伐生生之…
- [《温病条辨》痉因质疑 · 第 1521 行](../../corpus/温病条辨.txt#L1521)　痙病之因，《素問》曰：「諸痙項強，皆屬於濕」。此濕字，大有可疑，蓋風字誤傳為濕字也。余少讀方中行先生《痙書》，一…

**Lean 证据**　[`ok06A`](../../formal/MedicalHarness/Studies/WBMoreNotes4.lean#L136)、[`applies06A`](../../formal/MedicalHarness/Studies/WBMoreNotes4.lean#L138)、[`border06A`](../../formal/MedicalHarness/Studies/WBMoreNotes4.lean#L143)、[`aligned`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L11)、[`outcomes`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L24)、[`checked_row`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L36)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)

完整引文、假设和计算结果可按 `WB06A.commentary` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb06a-pediatrics"></a>

## 儿科总论列出从业所需学问，是否等于具备这些学问就足以胜任？

**前提不足**　此读法下，胜任不能和明确缺少任一项相容。两项都有仍不能推出胜任。

**读法和前提**

- 不精于方脉妇科、透彻生化之源者暂按须兼具二者理解，若连读为一整项则不能逐项分解。
- 与成人比较及病因概括仅记录吴说，不据此排除作者未讨论的儿科病因。

**原文依据**

- [《温病条辨》儿科总论 · 第 1505 行](../../corpus/温病条辨.txt#L1505)　古稱難治者，莫如小兒，名之曰啞科。以其疾痛煩苦，不能自達；且其臟腑薄，藩籬疏，易於傳變；肌膚嫩，神氣怯，易於感觸…

**Lean 证据**　[`pediatricsChecked`](../../formal/MedicalHarness/Studies/WBPassagesClosing.lean#L41)、[`pediatricsModels`](../../formal/MedicalHarness/Studies/WBPassagesClosing.lean#L43)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)、[`no_guarantee`](../../formal/MedicalHarness/Studies/WBPassagesClosing.lean#L51)、[`prerequisite`](../../formal/MedicalHarness/Studies/WBPassagesClosing.lean#L56)

完整引文、假设和计算结果可按 `WB06A.pediatrics` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 17 个不同的定理，其中 6 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 16 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB06B　《温病条辨》九大纲论及寒痉至本脏自病痉](WB06B.md)。
