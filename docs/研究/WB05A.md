# WB05A　《温病条辨》题词至产后三大证论三

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB05A.lean) · [统一数据](../../data/medical-harness.json)

本批 2 个研究问题，已证明 1 项，前提不足 1 项。

[底本第 1420–1440 行](../../corpus/温病条辨.txt#L1420-L1440)共 5 个非标题行，本批直接引用其中 5 行。引用行数只供查漏。

本批有分项的正文行 5/5。共 99 个分项，其中 98 项在条件齐备时保留原语气，1 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [WBB.chill](../校读/温病条辨.md#case-wbb-chill) | 亡血復汗，故令鬱冒 | 转引不补，金匮原说保留寒多 |
| [WBB.triad](../校读/温病条辨.md#case-wbb-triad) | 此筋病也 | 痉为筋病，郁冒为神病，大便难为液病 |
| [WBB.six](../校读/温病条辨.md#case-wbb-six) | 此六方 | 三甲复脉合指三方，另加大小定风珠两方与专翕膏一方为六，再加增液汤为七 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

对读　[X14 产后三病与后世论述](X14.md)

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb05a-branches"></a>

## 产后三论中各自的三项能合并吗？论三明列方名足以还原所说六方、七方吗？

**已证明**　三组各三项，名称与分类对象并不完全一致。若把三甲复脉只取一方，则只能数出四方，加增液汤后五方。后文《产后虚寒虚热分别论治论》明确按三方计，正好补足差数，详见 WB05C。原书条件对照见 X14。

**读法和前提**

- 论一转引《金匮要略》妇人产后病〔21.1〕三病，郁冒支转引未写寒多。论二另说不因中风，论三引《心典》按筋、神、液分。
- 限论三按语就近列名，三甲复脉取一方，大小定风珠拆二方，专翕膏一方，再另加增液汤。

**原文依据**

- [《温病条辨》解产难题词 · 第 1422 行](../../corpus/温病条辨.txt#L1422)　解產難題詞
- [《温病条辨》解产难题词 · 第 1424 行](../../corpus/温病条辨.txt#L1424)　瑭目擊神傷，作解產難。
- [《温病条辨》产后总论 · 第 1426 行](../../corpus/温病条辨.txt#L1426)　產後總論

其余引文　[《温病条辨》1428 行](../../corpus/温病条辨.txt#L1428)、[《温病条辨》1430–1432 行](../../corpus/温病条辨.txt#L1430-L1432)、[《温病条辨》1434–1436 行](../../corpus/温病条辨.txt#L1434-L1436)、[《温病条辨》1438–1440 行](../../corpus/温病条辨.txt#L1438-L1440)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB05A.lean#L27)、[`trials`](../../formal/MedicalHarness/Studies/WB05A.lean#L29)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`distinct_counts`](../../formal/MedicalHarness/Studies/WB05A.lean#L36)、[`difference_preserved`](../../formal/MedicalHarness/Studies/WB05A.lean#L41)、[`exceptions`](../../formal/MedicalHarness/Studies/WB05A.lean#L44)

完整引文、假设和计算结果可按 `WB05A.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb05a-commentary"></a>

## 就产后郁冒与痉厥之解释，撤去“固执古人一偏之论”后还能单凭所选解释推出“作者归于人事之失”吗？

**前提不足**　本组 6 项分别有相容模型。指定分支撤去该前件后，同一组剩余证据允许判断成立或不成立。未核实所述病机、疗效或其余未拆分的说明。

**读法和前提**

- 按每一段的说话人与局部语境列单向解释。表内前件齐备时接受本行判断，未明项不按否定处理，其他条文不补入。
- 仅在第 1424 行所选读法中撤去“固执古人一偏之论”，保留同支其他证据。

**原文依据**

- [《温病条辨》解产难题词 · 第 1424 行](../../corpus/温病条辨.txt#L1424)　天地化生萬物，人為至貴，四海之大，林林總總，孰非母產。然則母之產子也，得天地、四時、日月、水火自然之氣化，而亦有…
- [《温病条辨》产后三大证论一 · 第 1432 行](../../corpus/温病条辨.txt#L1432)　產後驚風之說，由來已久，方中行先生駁之最詳，茲不復議。《金匱》謂新產婦人有三病：一者病痙，二者病鬱冒，三者大便難…
- [《温病条辨》产后三大证论二 · 第 1436 行](../../corpus/温病条辨.txt#L1436)　按產後亦有不因中風，而本臟自病鬱冒、痙厥、大便難三大證者。蓋血虛則厥，陽孤則冒，液短則大便難。冒者汗者，脈多洪大…
- [《温病条辨》产后三大证论三 · 第 1440 行](../../corpus/温病条辨.txt#L1440)　《心典》云：「血虛汗出，筋脈失養，風入而益其勁，此筋病也；亡陰血虛，陽氣遂厥，而寒復郁之，則頭眩而目瞀，此神病也…

**Lean 证据**　[`ok05A`](../../formal/MedicalHarness/Studies/WBMoreNotes4.lean#L87)、[`applies05A`](../../formal/MedicalHarness/Studies/WBMoreNotes4.lean#L89)、[`border05A`](../../formal/MedicalHarness/Studies/WBMoreNotes4.lean#L94)、[`aligned`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L11)、[`outcomes`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L24)、[`checked_row`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L36)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)

完整引文、假设和计算结果可按 `WB05A.commentary` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 13 个不同的定理，其中 5 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 10 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB05B　《温病条辨》产后瘀血论至产后当究奇经论](WB05B.md)。
