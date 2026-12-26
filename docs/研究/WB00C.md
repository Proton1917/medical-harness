# WB00C　《温病条辨》原病篇第 9–19 条

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB00C.lean) · [统一数据](../../data/medical-harness.json)

本批 3 个研究问题，已证明 1 项，已反驳 1 项，前提不足 1 项。

[底本第 58–82 行](../../corpus/温病条辨.txt#L58-L82)共 25 个非标题行，本批直接引用其中 25 行。引用行数只供查漏。

本批有分项的正文行 25/25。共 254 个分项，其中 247 项在条件齐备时保留原语气，7 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [WBA.59.a](../校读/温病条辨.md#case-wba-59-a) | 穀生於精 | 按谷气化精而精达为汗 |
| [WBA.82.a](../校读/温病条辨.md#case-wba-82-a) | 陽光受之 | 从阳先受之 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb00c-branches"></a>

## 原病篇第十九条呼吸脉动合计六次，能否代替呼、吸各三动？

**已反驳**　两支均要求各三动，合计为六，二加四同为六却不触发。尺热未测且脉滑也不足以判病风。五脏初候、气逆日、先赤位置分列，脏腑解释与预后真伪未验证。

**读法和前提**

- 以一呼一吸为一组，躁为共同条件，尺热分明热、明不热、未测。涩脉另列，允许另行判断。
- 吴注六七至不倒填入引文。《素问·平人气象论》第十八作“脈濇”，本书作“脈澀”，用同一显示名仅供对照。

**原文依据**

- [《温病条辨》原病篇 第 9 条 · 第 58 行](../../corpus/温病条辨.txt#L58)　九、《評熱病論》：帝曰：有病溫者，汗出輒復熱，而脈躁疾，不為汗衰，狂言不能食，病名為何？岐伯曰：病名陰陽交，交者…
- [《温病条辨》原病篇 第 9 条 · 第 59 行](../../corpus/温病条辨.txt#L59)　人所以汗出者，皆生於穀，穀生於精。今邪氣交爭於骨肉而得汗者，是邪卻而精勝也。精勝則當能食而不復熱。復熱者，邪氣也…
- [《温病条辨》原病篇 第 9 条 · 第 60 行](../../corpus/温病条辨.txt#L60)　此節語意自明，經謂必死之證，誰敢謂生，然藥之得法，有可生之理，前所謂針藥各異用也，詳見後。

其余引文　[《温病条辨》61 行](../../corpus/温病条辨.txt#L61)、[《温病条辨》63–64 行](../../corpus/温病条辨.txt#L63-L64)、[《温病条辨》66 行](../../corpus/温病条辨.txt#L66)、[《温病条辨》68 行](../../corpus/温病条辨.txt#L68)、[《温病条辨》70 行](../../corpus/温病条辨.txt#L70)、[《温病条辨》72–74 行](../../corpus/温病条辨.txt#L72-L74)、[《温病条辨》76 行](../../corpus/温病条辨.txt#L76)、[《温病条辨》78–79 行](../../corpus/温病条辨.txt#L78-L79)、[《温病条辨》81–82 行](../../corpus/温病条辨.txt#L81-L82)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB00C.lean#L37)、[`trials`](../../formal/MedicalHarness/Studies/WB00C.lean#L39)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`measured`](../../formal/MedicalHarness/Studies/WB00C.lean#L49)、[`exact_counts`](../../formal/MedicalHarness/Studies/WB00C.lean#L53)

完整引文、假设和计算结果可按 `WB00C.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb00c-commentary"></a>

## 就五脏初候解释与热退饮食，撤去“失疏泄”后还能单凭所选解释推出“小便先黄”吗？

**前提不足**　本组 14 项分别有相容模型。指定分支撤去该前件后，同一组剩余证据允许判断成立或不成立。未核实所述病机、疗效或其余未拆分的说明。

**读法和前提**

- 按每一段的说话人与局部语境列单向解释。表内前件齐备时接受本行判断，未明项不按否定处理，其他条文不补入。
- 仅在第 62 行所选读法中撤去“失疏泄”，保留同支其他证据。

**原文依据**

- [《温病条辨》原病篇 第 10 条 · 第 62 行](../../corpus/温病条辨.txt#L62)　肝病小便先黃者，肝脈絡陰器；又肝主疏泄。肝病則失其疏泄之職，故小便先黃也。腹痛多臥，木病克脾土也。熱爭，邪熱甚而…
- [《温病条辨》原病篇 第 11 条 · 第 65 行](../../corpus/温病条辨.txt#L65)　心病先不樂者，心包名膻中，居心下代君用事，經謂膻中為臣使之官，喜樂出焉，心病故不樂也。卒心痛，凡實痛，皆邪正相爭…
- [《温病条辨》原病篇 第 12 条 · 第 67 行](../../corpus/温病条辨.txt#L67)　脾病頭先重者。脾屬濕土，性重，經謂濕之中人也，首如裹，故脾病頭先重也。頰，少陽部也，土之與木，此負則彼勝，土病而…

其余引文　[《温病条辨》69 行](../../corpus/温病条辨.txt#L69)、[《温病条辨》71 行](../../corpus/温病条辨.txt#L71)、[《温病条辨》75 行](../../corpus/温病条辨.txt#L75)、[《温病条辨》77 行](../../corpus/温病条辨.txt#L77)、[《温病条辨》80 行](../../corpus/温病条辨.txt#L80)

**Lean 证据**　[`ok00C`](../../formal/MedicalHarness/Studies/WBMoreNotes1.lean#L55)、[`applies00C`](../../formal/MedicalHarness/Studies/WBMoreNotes1.lean#L57)、[`border00C`](../../formal/MedicalHarness/Studies/WBMoreNotes1.lean#L62)、[`aligned`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L11)、[`outcomes`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L24)、[`checked_row`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L36)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)

完整引文、假设和计算结果可按 `WB00C.commentary` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb00c-recurrence"></a>

## 少愈后食肉与多食的后果能互换吗？

**已证明**　少愈后食肉和多食各有独立依据。只给其中一项时不能替另一项，二者若兼见则两条依据可并存。

**读法和前提**

- 复用原病篇第十六条问答表，复与遗分开。第九条引文中的三死为叙事判断，不由此计为三名死者。第十九条保留兼涩这一项。

**原文依据**

- [《温病条辨》原病篇 第 9 条 · 第 59 行](../../corpus/温病条辨.txt#L59)　人所以汗出者，皆生於穀，穀生於精。今邪氣交爭於骨肉而得汗者，是邪卻而精勝也。精勝則當能食而不復熱。復熱者，邪氣也…
- [《温病条辨》原病篇 第 16 条 · 第 74 行](../../corpus/温病条辨.txt#L74)　十六、《熱論篇》：帝曰：熱病已愈，時有所遺者，何也？岐伯曰：諸遺者，熱甚而強食之，故有所遺也。若此者，皆病已衰而…
- [《温病条辨》原病篇 第 19 条 · 第 82 行](../../corpus/温病条辨.txt#L82)　呼吸俱三動，是六、七至脈矣，而氣象又急躁，若尺部肌肉熱，則為病溫。蓋溫病必傷金水二臟之津液，尺之脈屬腎，尺之穴屬…

**Lean 证据**　[`recurrenceChecked`](../../formal/MedicalHarness/Studies/WBPassagesOrigin.lean#L163)、[`recurrenceModels`](../../formal/MedicalHarness/Studies/WBPassagesOrigin.lean#L165)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)、[`after_food`](../../formal/MedicalHarness/Studies/WBPassagesOrigin.lean#L170)、[`trials`](../../formal/MedicalHarness/Studies/WB00C.lean#L39)

完整引文、假设和计算结果可按 `WB00C.recurrence` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 15 个不同的定理，其中 5 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 25 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB01B　《温病条辨》第 5–15 条](WB01B.md)。
