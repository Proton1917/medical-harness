# WB01A　《温病条辨》第 1–4 条及方论

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB01A.lean) · [统一数据](../../data/medical-harness.json)

本批 6 个研究问题，已证明 4 项，前提不足 2 项。

[底本第 84–105 行](../../corpus/温病条辨.txt#L84-L105)共 19 个非标题行，本批直接引用其中 18 行。引用行数只供查漏。

本批有分项的正文行 19/19。共 372 个分项，其中 360 项在条件齐备时保留原语气，12 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [WBA.96.a](../校读/温病条辨.md#case-wba-96-a) | 經謂之燥 | 据脉动数读躁 |
| [WBA.13.a](../校读/温病条辨.md#case-wba-13-a) | 第四條謂溫毒 | 温毒同暑温湿温统属例外，第四条另列温疟 |
| [WBA.97.a](../校读/温病条辨.md#case-wba-97-a) | 初起惡風寒者 | 条文层初起直限桂枝汤，银翘散另列但热不恶寒而渴 |
| [WBA.97.b](../校读/温病条辨.md#case-wba-97-b) | 桂枝湯主之 | 限初起外有风寒，取解肌微汗义，记录条辨之说 |
| [WBA.98.a](../校读/温病条辨.md#case-wba-98-a) | 溫病，桂枝湯主之 | 温病主桂枝汤仅归吴氏转引 |
| [WBA.100.a](../校读/温病条辨.md#case-wba-100-a) | 桂枝（六錢） | 吴方量依本书，仲景原文只承煎服法 |
| [WBA.156.b](../校读/温病条辨.md#case-wba-156-b) | 倍元參 | 发疹方依明列加至一两，伏暑方照记去元参，不补原方 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

对读　[X04 两书的湿温如何归类](X04.md)、[X12 温病条文中的桂枝汤转引](X12.md)

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb01a-scope"></a>

## 卷一第四条的两支如何受九类明文、渴及初起范围约束？

**已证明**　明列纳入四类，排除四类，秋燥未提。非初起的但热不恶寒而渴例仅在前一种读法下触发银翘散支。按语两时点不可合并或逆置，其转引与宋本的关系另见 X12。

**读法和前提**

- 沿用首题九类与第四条模型。第二条指起病部位，第三条可不渴，第四条银翘散支须渴。
- 初起可只限前支或兼限两支。另将按语所述先恶风寒、热后不恶风寒置于同一病程两时点，保留转引身份。

**原文依据**

- [《温病条辨》卷一·上焦篇 第 1 条 · 第 88 行](../../corpus/温病条辨.txt#L88)　一、溫病者：有風溫、有溫熱、有溫疫、有溫毒、有暑溫、有濕溫、有秋燥、有冬溫、有溫瘧。
- [《温病条辨》卷一·上焦篇 第 1 条 · 第 90 行](../../corpus/温病条辨.txt#L90)　秋燥者，秋金燥烈之氣也。
- [《温病条辨》卷一·上焦篇 第 2 条 · 第 92 行](../../corpus/温病条辨.txt#L92)　二、凡病溫者，始於上焦，在手太陰。

其余引文　[《温病条辨》95 行](../../corpus/温病条辨.txt#L95)、[《温病条辨》97–98 行](../../corpus/温病条辨.txt#L97-L98)

**Lean 证据**　[`compatible`](../../formal/MedicalHarness/Studies/WB01A.lean#L13)、[`all_nine`](../../formal/MedicalHarness/Exceptions.lean#L28)、[`fourth_lists`](../../formal/MedicalHarness/Exceptions.lean#L33)、[`branch_examples`](../../formal/MedicalHarness/Exceptions.lean#L140)、[`excluded_cannot_trigger`](../../formal/MedicalHarness/Exceptions.lean#L121)、[`autumn_models`](../../formal/MedicalHarness/Exceptions.lean#L74)、[`thirst_changes_result`](../../formal/MedicalHarness/Exceptions.lean#L146)、[`timing_changes_result`](../../formal/MedicalHarness/Exceptions.lean#L157)、[`no_collapse`](../../formal/MedicalHarness/Studies/WB01A.lean#L17)

完整引文、假设和计算结果可按 `WB01A.scope` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb01a-portions"></a>

## 两方原量如何分单位求和，银翘散轻重两支日夜合计相差几服？

**已证明**　桂枝汤共十一钱、三片、二枚。银翘散原方二两另三十六钱，轻重日夜各三、四服，任意相同正服量下重者多一服，按本方相差六钱。未换算今量，兼证加减及方论诸家论证未逐项验证。

**读法和前提**

- 原方分钱、片、枚、两求和，银翘散每服六钱另计。病不解追加与兼证加减不计入基本日夜数。
- 桂枝汤煎服法系指向他书的要求。银翘散勿过煎、初起去黄芩均限本段语境，方论所评各家不合并为禁令。

**原文依据**

- [《温病条辨》卷一·上焦篇 第 4 条 · 第 99 行](../../corpus/温病条辨.txt#L99)　桂枝湯方
- [《温病条辨》卷一·上焦篇 第 4 条 · 第 100 行](../../corpus/温病条辨.txt#L100)　桂枝（六錢）　芍藥（炒，三錢）　炙甘草（二錢）　生薑（三片）　大棗（去核，二枚）
- [《温病条辨》卷一·上焦篇 第 4 条 · 第 101 行](../../corpus/温病条辨.txt#L101)　煎法服法，必如傷寒論原文而後可，不然，不惟失桂枝湯之妙，反生他變，病必不除。

其余引文　[《温病条辨》102–105 行](../../corpus/温病条辨.txt#L102-L105)

**Lean 证据**　[`quantities`](../../formal/MedicalHarness/Studies/WB01A.lean#L31)、[`extra_portion`](../../formal/MedicalHarness/Studies/WB01A.lean#L38)

完整引文、假设和计算结果可按 `WB01A.portions` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb01a-recipes"></a>

## 本批逐味列出的方剂有几项药材或复方原料，哪些分量有明文？

**已证明**　核录 2 方、14 项主列原料。明确分量 14 项，其余 0 项无确定数值。按方逐项核验药名不重、量值有无及分量分子分母为正。方后有另加、移除或复引时以原句为限，未证明临床效果。

**读法和前提**

- 按方题与药行逐味登记。括注内炮制、代用、按语与另加的辅料不重复计为主列。按各味所注古单位分项，不折算今量。
- 桂枝汤煎法服法系引书，银翘散每服六钱另见方后，均不入方内分量合计。

**原文依据**

- [《温病条辨》卷一·上焦篇 第 4 条 · 第 99 行](../../corpus/温病条辨.txt#L99)　桂枝湯方
- [《温病条辨》卷一·上焦篇 第 4 条 · 第 100 行](../../corpus/温病条辨.txt#L100)　桂枝（六錢）　芍藥（炒，三錢）　炙甘草（二錢）　生薑（三片）　大棗（去核，二枚）
- [《温病条辨》卷一·上焦篇 第 4 条 · 第 101 行](../../corpus/温病条辨.txt#L101)　煎法服法，必如傷寒論原文而後可，不然，不惟失桂枝湯之妙，反生他變，病必不除。

其余引文　[《温病条辨》102–104 行](../../corpus/温病条辨.txt#L102-L104)

**Lean 证据**　[`check01A`](../../formal/MedicalHarness/Studies/WBMoreRecipes1.lean#L27)、[`each_recipe`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L45)、[`no_invented_amount`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L51)、[`kept_iff`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L59)、[`missing_one`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L64)

完整引文、假设和计算结果可按 `WB01A.recipes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb01a-commentary"></a>

## 就九类出处、两种来路与银翘散加减，撤去“胸膈闷”后还能单凭所选解释推出“加藿香郁金各三钱”吗？

**前提不足**　本组 17 项分别有相容模型。指定分支撤去该前件后，同一组剩余证据允许判断成立或不成立。九类出自何书仅记作者所称。未核实所述病机、疗效或其余未拆分的说明。

**读法和前提**

- 按每一段的说话人与局部语境列单向解释。表内前件齐备时接受本行判断，未明项不按否定处理，其他条文不补入。
- 仅在第 104 行所选读法中撤去“胸膈闷”，保留同支其他证据。

**原文依据**

- [《温病条辨》卷一·上焦篇 第 1 条 · 第 89 行](../../corpus/温病条辨.txt#L89)　此九條，見於王叔和《傷寒例》中居多，叔和又牽引《難經》之文以神其說。按時推病，實有是證，叔和治病時，亦實遇是證。…
- [《温病条辨》卷一·上焦篇 第 1 条 · 第 91 行](../../corpus/温病条辨.txt#L91)　按諸家論溫，有顧此失彼之病，故是編首揭諸溫之大綱，而名其書曰《溫病條辨》。
- [《温病条辨》卷一·上焦篇 第 2 条 · 第 93 行](../../corpus/温病条辨.txt#L93)　傷寒由毛竅而入，自下而上。始足太陽。足太陽膀胱屬水，寒即水之氣，同類相從，故病始於此。古來但言膀胱主表，殆未盡其…

其余引文　[《温病条辨》94 行](../../corpus/温病条辨.txt#L94)、[《温病条辨》96 行](../../corpus/温病条辨.txt#L96)、[《温病条辨》104 行](../../corpus/温病条辨.txt#L104)

**Lean 证据**　[`ok01A`](../../formal/MedicalHarness/Studies/WBMoreNotes1.lean#L88)、[`applies01A`](../../formal/MedicalHarness/Studies/WBMoreNotes1.lean#L90)、[`border01A`](../../formal/MedicalHarness/Studies/WBMoreNotes1.lean#L95)、[`aligned`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L11)、[`outcomes`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L24)、[`checked_row`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L36)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)

完整引文、假设和计算结果可按 `WB01A.commentary` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb01a-kindnotes"></a>

## 九类的随文说明会不会改变第四条按病名划定的适用范围？

**已证明**　九组解释与原名次序相合。第四条仍为四入、四出、秋燥未提。明列范围内，晚见但热不恶寒而渴的例子仍随初起管辖范围改变。

**读法和前提**

- 解释行按第一条病名次序挂接既有九类，与第四条逐名核对。多兼不读成必兼，未加按季节反推唯一病类的规则。
- 第九十七行补足句末标点。第九十八行仲景原文等为吴按的转引与解释，解肌、微汗、发汗不作同义替换。

**原文依据**

- [《温病条辨》卷一·上焦篇 第 1 条 · 第 88 行](../../corpus/温病条辨.txt#L88)　一、溫病者：有風溫、有溫熱、有溫疫、有溫毒、有暑溫、有濕溫、有秋燥、有冬溫、有溫瘧。
- [《温病条辨》卷一·上焦篇 第 1 条 · 第 90 行](../../corpus/温病条辨.txt#L90)　風溫者，初春陽氣始開，厥陰行令，風夾溫也。溫熱者，春末夏初，陽氣弛張，溫盛為熱也。溫疫者，厲氣流行，多兼穢濁，家…
- [《温病条辨》卷一·上焦篇 第 4 条 · 第 97 行](../../corpus/温病条辨.txt#L97)　四、太陰風溫、溫熱、溫疫、冬溫，初起惡風寒者，桂枝湯主之；但熱不惡寒而渴者，辛涼平劑銀翹散主之。溫毒、暑溫、濕溫…
- [《温病条辨》卷一·上焦篇 第 4 条 · 第 98 行](../../corpus/温病条辨.txt#L98)　按仲景《傷寒論》原文，太陽病（謂如太陽證，即上文頭痛身熱惡風自汗也），但惡熱不惡寒而渴者，名曰溫病，桂枝湯主之。…

**Lean 证据**　[`kindNotesChecked`](../../formal/MedicalHarness/Studies/WBPassagesUpper.lean#L24)、[`kindNotesModels`](../../formal/MedicalHarness/Studies/WBPassagesUpper.lean#L26)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)、[`joined`](../../formal/MedicalHarness/Studies/WBPassagesUpper.lean#L37)、[`timing`](../../formal/MedicalHarness/Studies/WBPassagesUpper.lean#L42)、[`all_nine`](../../formal/MedicalHarness/Exceptions.lean#L28)、[`excluded_cannot_trigger`](../../formal/MedicalHarness/Exceptions.lean#L121)

完整引文、假设和计算结果可按 `WB01A.kindNotes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb01a-yinqiao"></a>

## 银翘散方论能否单由藏精者春不病温推出凡病温者精气先虚？

**前提不足**　即使同为春温，三个引文也容许先虚与不先虚两种模型。可推出未藏精，加入单向桥接才可推出先虚。更未给出从春温推广到任意季节的前提。

**读法和前提**

- 三句引文限同人同一冬春。试将不藏精、藏精按互否处理。病温虚甚死另保留虚甚条件。
- 精气先虚与未藏精先不合并。另试仅本段由未藏精到精气先虚的单向桥接。诸家方论与作者评价分别登记。

**原文依据**

- [《温病条辨》原病篇 第 3 条 · 第 31 行](../../corpus/温病条辨.txt#L31)　三、《金匱真言論》曰：夫精者身之本也，故藏於精者，春不病溫。
- [《温病条辨》原病篇 第 3 条 · 第 32 行](../../corpus/温病条辨.txt#L32)　《易》曰：履霜堅冰至，聖人恆示戒於早，必謹於微。記曰：凡事豫則立。經曰：上工不治已病治未病，聖人不治已亂治未亂。…
- [《温病条辨》原病篇 第 18 条 · 第 79 行](../../corpus/温病条辨.txt#L79)　十八、《玉板論要》曰：病溫虛甚死。
- [《温病条辨》卷一·上焦篇 第 4 条 · 第 105 行](../../corpus/温病条辨.txt#L105)　方論按溫病忌汗，汗之不惟不解，反生他患。蓋病在手經，徒傷足太陽無益；病自口鼻吸受而生，徒發其表亦無益也。且汗為心…

**Lean 证据**　[`yinqiaoChecked`](../../formal/MedicalHarness/Studies/WBPassagesUpper.lean#L68)、[`yinqiaoModels`](../../formal/MedicalHarness/Studies/WBPassagesUpper.lean#L70)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)、[`alternate`](../../formal/MedicalHarness/Studies/WBPassagesUpper.lean#L88)、[`no_prior`](../../formal/MedicalHarness/Studies/WBPassagesUpper.lean#L91)、[`local_link`](../../formal/MedicalHarness/Studies/WBPassagesUpper.lean#L96)

完整引文、假设和计算结果可按 `WB01A.yinqiao` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 33 个不同的定理，其中 16 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 21 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB00A　《温病条辨》书名、原序与凡例](WB00A.md)。
