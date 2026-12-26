# WB03G　《温病条辨》湿温第 55–62 条

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB03G.lean) · [统一数据](../../data/medical-harness.json)

本批 4 个研究问题，已证明 3 项，前提不足 1 项。

[底本第 1224–1267 行](../../corpus/温病条辨.txt#L1224-L1267)共 42 个非标题行，本批直接引用其中 42 行。引用行数只供查漏。

本批有分项的正文行 42/42。共 503 个分项，其中 495 项在条件齐备时保留原语气，8 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [WBBEnd.poria](../校读/温病条辨.md#case-wbbend-poria) | 茯苓（六錢） | 依底本六钱，皂荚子去皮 |
| [WBB.wine](../校读/温病条辨.md#case-wbb-wine) | 清酒一斤五斗 | 清酒一斛五斗 |
| [WBB.glue](../校读/温病条辨.md#case-wbb-glue) | 泛爛如膠膝 | 泛烂如胶漆 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb03g-branches"></a>

## 去掉疟久不解会不会改变第五十九条的适用范围？

**已证明**　原条每次命中在宽读法下仍命中。仅见胁下成块时宽读法新增结论，故删除病程严格扩大范围。原文未定久的具体日数。

**读法和前提**

- 取胁下成块相同，分别给出病程与不提供病程。另造删去病程条件的宽读法。
- 太阴三疟不补少阴、厥阴条的久不愈。经引问答与作者解释分开，末按疟痢概括不代替分条。

**原文依据**

- [《温病条辨》湿温 第 55 条 · 第 1226 行](../../corpus/温病条辨.txt#L1226)　五十五、濕溫久羈，三焦瀰漫，神昏竅阻，少腹硬滿，大便不下，宣清導濁湯主之。
- [《温病条辨》湿温 第 56 条 · 第 1231 行](../../corpus/温病条辨.txt#L1231)　五十六、濕凝氣阻，三焦俱閉，二便不通，半硫丸主之。
- [《温病条辨》湿温 第 57 条 · 第 1236 行](../../corpus/温病条辨.txt#L1236)　五十七、濁濕久留，下注於肛，氣閉肛門墜痛，胃不喜食，舌苔腐白，朮附湯主之。

其余引文　[《温病条辨》1241 行](../../corpus/温病条辨.txt#L1241)、[《温病条辨》1246 行](../../corpus/温病条辨.txt#L1246)、[《温病条辨》1252 行](../../corpus/温病条辨.txt#L1252)、[《温病条辨》1257–1258 行](../../corpus/温病条辨.txt#L1257-L1258)、[《温病条辨》1262 行](../../corpus/温病条辨.txt#L1262)、[《温病条辨》1265 行](../../corpus/温病条辨.txt#L1265)、[《温病条辨》1267 行](../../corpus/温病条辨.txt#L1267)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB03G.lean#L20)、[`trials`](../../formal/MedicalHarness/Studies/WB03G.lean#L22)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`strictly_wider`](../../formal/MedicalHarness/Studies/WB03G.lean#L37)、[`weakened`](../../formal/MedicalHarness/Studies/WB03G.lean#L28)

完整引文、假设和计算结果可按 `WB03G.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb03g-recipes"></a>

## 本批逐味列出的方剂有几项药材或复方原料，哪些分量有明文？

**已证明**　核录 8 方、66 项主列原料。明确分量 55 项，其余 11 项无确定数值。按方逐项核验药名不重、量值有无及分量分子分母为正。方后有另加、移除或复引时以原句为限，未证明临床效果。

**读法和前提**

- 按方题与药行逐味登记。括注内炮制、代用、按语与另加的辅料不重复计为主列。按各味所注古单位分项，不折算今量。
- 鳖甲煎丸另核二十三味。减味乌梅丸法隔一行说明再列药材，未补分量。

**原文依据**

- [《温病条辨》湿温 第 55 条 · 第 1228 行](../../corpus/温病条辨.txt#L1228)　宣清導濁湯（苦辛淡法）
- [《温病条辨》湿温 第 55 条 · 第 1229 行](../../corpus/温病条辨.txt#L1229)　豬苓（五錢）　茯苓（六錢）　寒水石（六錢）　晚蠶砂（四錢）　皂莢子（去皮，三錢）
- [《温病条辨》湿温 第 55 条 · 第 1230 行](../../corpus/温病条辨.txt#L1230)　水五杯，煮成兩杯，分二次服，以大便通快為度。

其余引文　[《温病条辨》1233–1235 行](../../corpus/温病条辨.txt#L1233-L1235)、[《温病条辨》1238–1240 行](../../corpus/温病条辨.txt#L1238-L1240)、[《温病条辨》1243–1245 行](../../corpus/温病条辨.txt#L1243-L1245)、[《温病条辨》1248–1250 行](../../corpus/温病条辨.txt#L1248-L1250)、[《温病条辨》1254–1256 行](../../corpus/温病条辨.txt#L1254-L1256)、[《温病条辨》1259–1261 行](../../corpus/温病条辨.txt#L1259-L1261)、[《温病条辨》1264 行](../../corpus/温病条辨.txt#L1264)、[《温病条辨》1266 行](../../corpus/温病条辨.txt#L1266)

**Lean 证据**　[`check03G`](../../formal/MedicalHarness/Studies/WBMoreRecipes3.lean#L413)、[`each_recipe`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L45)、[`no_invented_amount`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L51)、[`kept_iff`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L59)、[`missing_one`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L64)

完整引文、假设和计算结果可按 `WB03G.recipes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb03g-commentary"></a>

## 就湿郁下焦、疟母与三疟，撤去“下焦气分”后还能单凭所选解释推出“宣湿利气”吗？

**前提不足**　本组 12 项分别有相容模型。指定分支撤去该前件后，同一组剩余证据允许判断成立或不成立。未核实所述病机、疗效或其余未拆分的说明。

**读法和前提**

- 按每一段的说话人与局部语境列单向解释。表内前件齐备时接受本行判断，未明项不按否定处理，其他条文不补入。
- 仅在第 1227 行所选读法中撤去“下焦气分”，保留同支其他证据。

**原文依据**

- [《温病条辨》湿温 第 55 条 · 第 1227 行](../../corpus/温病条辨.txt#L1227)　此濕久鬱結於下焦氣分，閉塞不通之象，故用能升、能降、苦泄滯、淡滲濕之豬苓，合甘少淡多之茯苓，以滲濕利氣；寒水石色…
- [《温病条辨》湿温 第 56 条 · 第 1232 行](../../corpus/温病条辨.txt#L1232)　熱傷氣，濕亦傷氣者何？熱傷氣者，肺主氣而屬金，火剋金則肺所主之氣傷矣。濕傷氣者，肺主天氣，脾主地氣，俱屬太陰濕土…
- [《温病条辨》湿温 第 56 条 · 第 1235 行](../../corpus/温病条辨.txt#L1235)　上二味，各等分為細末，蒸餅為丸梧子大，每服一、二錢，白開水送下（按半硫丸通虛閉，若久久便溏，服半硫丸亦能成條，皆…

其余引文　[《温病条辨》1237 行](../../corpus/温病条辨.txt#L1237)、[《温病条辨》1240 行](../../corpus/温病条辨.txt#L1240)、[《温病条辨》1242 行](../../corpus/温病条辨.txt#L1242)、[《温病条辨》1247 行](../../corpus/温病条辨.txt#L1247)、[《温病条辨》1251 行](../../corpus/温病条辨.txt#L1251)、[《温病条辨》1253 行](../../corpus/温病条辨.txt#L1253)、[《温病条辨》1263 行](../../corpus/温病条辨.txt#L1263)

**Lean 证据**　[`ok03G`](../../formal/MedicalHarness/Studies/WBMoreNotes3.lean#L214)、[`applies03G`](../../formal/MedicalHarness/Studies/WBMoreNotes3.lean#L216)、[`border03G`](../../formal/MedicalHarness/Studies/WBMoreNotes3.lean#L221)、[`aligned`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L11)、[`outcomes`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L24)、[`checked_row`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L36)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)

完整引文、假设和计算结果可按 `WB03G.commentary` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb03g-thirst"></a>

## 《疟论》所引或渴或不渴，能让少阴三疟本条省略发时不渴吗？

**已证明**　本条全给时有扶阳汤依据。撤去发时不渴或换为发时渴，原支都不再触发。并未据此推出其他疟证也须不渴。

**读法和前提**

- 两篇引文与本书少阴三疟支分开。一般有渴的可能不替代本条在发作时不渴的正面条件。
- 末按列疟痢治法有补泻通涩之别，未声称本门穷尽所有变化。

**原文依据**

- [《温病条辨》湿温 第 61 条 · 第 1257 行](../../corpus/温病条辨.txt#L1257)　六十一、少陰三瘧，久而不愈，形寒嗜臥，舌淡脈微，發時不渴，氣血兩虛，扶陽湯主之。
- [《温病条辨》湿温 第 61 条 · 第 1258 行](../../corpus/温病条辨.txt#L1258)　《瘧論》篇：黃帝問曰：時有間二日，或至數日發，或渴或不渴，其故何也？岐伯曰：其間日者，邪氣客於六腑，而有時與衛氣…
- [《温病条辨》湿温 第 61 条 · 第 1260 行](../../corpus/温病条辨.txt#L1260)　鹿茸（生銼末，先用黃酒煎得，五錢）　熟附子（三錢）　人參（二錢）　粗桂枝（三錢）　當歸（二錢）　蜀漆（炒黑，三錢…
- [《温病条辨》湿温 第 62 条 · 第 1267 行](../../corpus/温病条辨.txt#L1267)　按瘧痢兩門，日久不治，暑濕之邪，與下焦氣血混處者：或偏陰、偏陽、偏剛、偏柔；或宜補、宜瀉，宜通、宜澀；或從太陰、…

**Lean 证据**　[`thirstChecked`](../../formal/MedicalHarness/Studies/WBPassagesRecovery.lean#L63)、[`thirstModels`](../../formal/MedicalHarness/Studies/WBPassagesRecovery.lean#L65)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)、[`keep_sign`](../../formal/MedicalHarness/Studies/WBPassagesRecovery.lean#L71)、[`trials`](../../formal/MedicalHarness/Studies/WB03G.lean#L22)

完整引文、假设和计算结果可按 `WB03G.thirst` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 20 个不同的定理，其中 5 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 42 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB03H　《温病条辨》第 63–77 条](WB03H.md)。
