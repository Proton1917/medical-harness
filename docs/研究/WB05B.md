# WB05B　《温病条辨》产后瘀血论至产后当究奇经论

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB05B.lean) · [统一数据](../../data/medical-harness.json)

本批 2 个研究问题，已反驳 1 项，前提不足 1 项。

[底本第 1442–1464 行](../../corpus/温病条辨.txt#L1442-L1464)共 6 个非标题行，本批直接引用其中 6 行。引用行数只供查漏。

本批有分项的正文行 6/6。共 195 个分项，其中 194 项在条件齐备时保留原语气，1 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb05b-branches"></a>

## 《产后不可用白芍辨》是否把产后本身列为吴瑭的白芍禁令？

**已反驳**　产后虚热例触发吴瑭宜用之说，不触发他的虚寒禁例。非产后虚寒仍可触发禁例。归芎另辨血寒滞与血虚热。未核实诸家观点在各自原著中的版本。

**读法和前提**

- 将丹溪原说与吴瑭反驳分属两人。暂设同一辨证下虚热与虚寒不同时成立。
- 瘀血论分张石顽引文及吴按。黄氏妊娠七月属个案，不能移作所有产后病例。

**原文依据**

- [《温病条辨》产后瘀血论 · 第 1442 行](../../corpus/温病条辨.txt#L1442)　產後瘀血論
- [《温病条辨》产后瘀血论 · 第 1444 行](../../corpus/温病条辨.txt#L1444)　談笑，或怒罵坐臥，甚則逾牆上屋，此敗血衝心多死，用花蕊石散，或琥珀黑龍丹，如雖悶亂，不至癲狂者，失笑散加鬱金；若…
- [《温病条辨》产后宜补宜泻论 · 第 1446 行](../../corpus/温病条辨.txt#L1446)　產後宜補宜瀉論

其余引文　[《温病条辨》1448 行](../../corpus/温病条辨.txt#L1448)、[《温病条辨》1450–1452 行](../../corpus/温病条辨.txt#L1450-L1452)、[《温病条辨》1454–1456 行](../../corpus/温病条辨.txt#L1454-L1456)、[《温病条辨》1458–1460 行](../../corpus/温病条辨.txt#L1458-L1460)、[《温病条辨》1462–1464 行](../../corpus/温病条辨.txt#L1462-L1464)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB05B.lean#L29)、[`trials`](../../formal/MedicalHarness/Studies/WB05B.lean#L31)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`contrast`](../../formal/MedicalHarness/Studies/WB05B.lean#L36)、[`heat_precludes_cold_ban`](../../formal/MedicalHarness/Studies/WB05B.lean#L42)

完整引文、假设和计算结果可按 `WB05B.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb05b-commentary"></a>

## 就产后瘀血轻重与方下版本差异，撤去“闷乱而不至癫狂”后还能单凭所选解释推出“失笑散加郁金”吗？

**前提不足**　本组 8 项分别有相容模型。指定分支撤去该前件后，同一组剩余证据允许判断成立或不成立。未核实所述病机、疗效或其余未拆分的说明。

**读法和前提**

- 按每一段的说话人与局部语境列单向解释。表内前件齐备时接受本行判断，未明项不按否定处理，其他条文不补入。
- 仅在第 1444 行所选读法中撤去“闷乱而不至癫狂”，保留同支其他证据。

**原文依据**

- [《温病条辨》产后瘀血论 · 第 1444 行](../../corpus/温病条辨.txt#L1444)　張石頑云：「產後元氣虧損，惡露乘虛上攻，眼花頭眩，或心下滿悶，神昏口噤，或痰涎壅盛者，急用熱童便主之。或血下多而…
- [《温病条辨》产后宜补宜泻论 · 第 1448 行](../../corpus/温病条辨.txt#L1448)　朱丹溪云：「產後當大補氣血，即有雜病，從末治之；一切病多是血虛，皆不可發表。」張景岳云：「產後既有表邪，不得不解…
- [《温病条辨》产后不可用白芍辨 · 第 1456 行](../../corpus/温病条辨.txt#L1456)　朱丹溪謂產後不可用白芍，恐伐生生之氣，則大謬不然，但視其為虛寒虛熱耳。若系虛寒，雖非產後，亦不可用；如仲景有桂枝…
- [《温病条辨》产后误用归芎亦能致瘛论 · 第 1460 行](../../corpus/温病条辨.txt#L1460)　當歸、川芎，為產後要藥，然惟血寒而滯者為宜，若血虛而熱者斷不可用。蓋當歸秋分始開花，得燥金辛烈之氣，香竄異常，甚…

**Lean 证据**　[`ok05B`](../../formal/MedicalHarness/Studies/WBMoreNotes4.lean#L111)、[`applies05B`](../../formal/MedicalHarness/Studies/WBMoreNotes4.lean#L113)、[`border05B`](../../formal/MedicalHarness/Studies/WBMoreNotes4.lean#L118)、[`aligned`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L11)、[`outcomes`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L24)、[`checked_row`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L36)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)

完整引文、假设和计算结果可按 `WB05B.commentary` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 12 个不同的定理，其中 3 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 12 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB05C　《温病条辨》下死胎不可拘执论至保胎论二及附方](WB05C.md)。
