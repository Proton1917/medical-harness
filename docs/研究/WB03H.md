# WB03H　《温病条辨》第 63–77 条

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB03H.lean) · [统一数据](../../data/medical-harness.json)

本批 4 个研究问题，已证明 3 项，前提不足 1 项。

[底本第 1268–1333 行](../../corpus/温病条辨.txt#L1268-L1333)共 66 个非标题行，本批直接引用其中 64 行。引用行数只供查漏。

本批有分项的正文行 66/66。共 528 个分项，其中 526 项在条件齐备时保留原语气，2 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [WBB.stay](../校读/温病条辨.md#case-wbb-stay) | 陰留則陽斯變矣 | 阳斯恋，指阳得依附而留 |
| [WBBEnd.heat](../校读/温病条辨.md#case-wbbend-heat) | 溫熱著里 | 湿热着里 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb03h-branches"></a>

## 久痢时能否略去酒客、老年限制，或仅按噤口痢取方？

**已证明**　缺酒客或老年，各自路径均失据，交换人群也无效。表内仅凭久痢或噤口痢都不引出方名。未按未定分量拟造药量。

**读法和前提**

- 酒客、老年都是正面人群证据，允许同人兼有。久痢与噤口痢不相互补足。
- 噤口痢依据第七十四至七十七条分热重、湿热、虚多治中与虚多治下。休息痢之似癥瘕不作同病。

**原文依据**

- [《温病条辨》湿温 第 63 条 · 第 1268 行](../../corpus/温病条辨.txt#L1268)　六十三、酒客久痢，飲食不減，茵陳白芷湯主之。
- [《温病条辨》湿温 第 64 条 · 第 1272 行](../../corpus/温病条辨.txt#L1272)　六十四、老年久痢，脾陽受傷，食滑便溏，腎陽亦衰，雙補湯主之。
- [《温病条辨》湿温 第 65 条 · 第 1276 行](../../corpus/温病条辨.txt#L1276)　六十五、久痢小便不通，厭食欲嘔，加減理陰煎主之。

其余引文　[《温病条辨》1280 行](../../corpus/温病条辨.txt#L1280)、[《温病条辨》1285 行](../../corpus/温病条辨.txt#L1285)、[《温病条辨》1288 行](../../corpus/温病条辨.txt#L1288)、[《温病条辨》1292 行](../../corpus/温病条辨.txt#L1292)、[《温病条辨》1296 行](../../corpus/温病条辨.txt#L1296)、[《温病条辨》1300–1301 行](../../corpus/温病条辨.txt#L1300-L1301)、[《温病条辨》1306–1307 行](../../corpus/温病条辨.txt#L1306-L1307)、[《温病条辨》1312–1313 行](../../corpus/温病条辨.txt#L1312-L1313)、[《温病条辨》1316–1317 行](../../corpus/温病条辨.txt#L1316-L1317)、[《温病条辨》1319–1320 行](../../corpus/温病条辨.txt#L1319-L1320)、[《温病条辨》1323–1324 行](../../corpus/温病条辨.txt#L1323-L1324)、[《温病条辨》1329–1330 行](../../corpus/温病条辨.txt#L1329-L1330)、[《温病条辨》1333 行](../../corpus/温病条辨.txt#L1333)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB03H.lean#L29)、[`trials`](../../formal/MedicalHarness/Studies/WB03H.lean#L31)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`groups`](../../formal/MedicalHarness/Studies/WB03H.lean#L35)、[`examples`](../../formal/MedicalHarness/Studies/WB03H.lean#L40)

完整引文、假设和计算结果可按 `WB03H.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb03h-recipes"></a>

## 本批逐味列出的方剂有几项药材或复方原料，哪些分量有明文？

**已证明**　核录 13 方、90 项主列原料。明确分量 24 项，其余 66 项无确定数值。按方逐项核验药名不重、量值有无及分量分子分母为正。方后有另加、移除或复引时以原句为限，未证明临床效果。

**读法和前提**

- 按方题与药行逐味登记。括注内炮制、代用、按语与另加的辅料不重复计为主列。按各味所注古单位分项，不折算今量。
- 乌梅丸等多方未定量，保留药名、炮制原词与未知量。加味参苓白术散薏仁与桔梗按两个括注拆开。

**原文依据**

- [《温病条辨》湿温 第 63 条 · 第 1270 行](../../corpus/温病条辨.txt#L1270)　茵陳白芷湯方（苦辛淡法）
- [《温病条辨》湿温 第 63 条 · 第 1271 行](../../corpus/温病条辨.txt#L1271)　綿茵陳　白芷　北秦皮　茯苓皮　黃柏　藿香
- [《温病条辨》湿温 第 64 条 · 第 1274 行](../../corpus/温病条辨.txt#L1274)　雙補湯方（複方也，法見注中）

其余引文　[《温病条辨》1275 行](../../corpus/温病条辨.txt#L1275)、[《温病条辨》1278–1279 行](../../corpus/温病条辨.txt#L1278-L1279)、[《温病条辨》1282–1284 行](../../corpus/温病条辨.txt#L1282-L1284)、[《温病条辨》1290–1291 行](../../corpus/温病条辨.txt#L1290-L1291)、[《温病条辨》1294–1295 行](../../corpus/温病条辨.txt#L1294-L1295)、[《温病条辨》1298–1299 行](../../corpus/温病条辨.txt#L1298-L1299)、[《温病条辨》1304–1305 行](../../corpus/温病条辨.txt#L1304-L1305)、[《温病条辨》1309–1310 行](../../corpus/温病条辨.txt#L1309-L1310)、[《温病条辨》1314–1315 行](../../corpus/温病条辨.txt#L1314-L1315)、[《温病条辨》1321–1322 行](../../corpus/温病条辨.txt#L1321-L1322)、[《温病条辨》1325–1327 行](../../corpus/温病条辨.txt#L1325-L1327)、[《温病条辨》1331–1333 行](../../corpus/温病条辨.txt#L1331-L1333)

**Lean 证据**　[`check03H`](../../formal/MedicalHarness/Studies/WBMoreRecipes3.lean#L539)、[`each_recipe`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L45)、[`no_invented_amount`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L51)、[`kept_iff`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L59)、[`missing_one`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L64)

完整引文、假设和计算结果可按 `WB03H.recipes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb03h-commentary"></a>

## 就久痢阴阳受伤和噤口痢方义，撤去“饮食如故”后还能单凭所选解释推出“未伤胃土而在肠中”吗？

**前提不足**　本组 15 项分别有相容模型。指定分支撤去该前件后，同一组剩余证据允许判断成立或不成立。未核实所述病机、疗效或其余未拆分的说明。

**读法和前提**

- 按每一段的说话人与局部语境列单向解释。表内前件齐备时接受本行判断，未明项不按否定处理，其他条文不补入。
- 仅在第 1269 行所选读法中撤去“饮食如故”，保留同支其他证据。

**原文依据**

- [《温病条辨》湿温 第 63 条 · 第 1269 行](../../corpus/温病条辨.txt#L1269)　久痢無他證，而且能飲食如故，知其病之未傷臟真胃土，而在腸中也；痢久不止者，酒客濕熱下注，故以風藥之辛，佐以苦味入…
- [《温病条辨》湿温 第 64 条 · 第 1273 行](../../corpus/温病条辨.txt#L1273)　老年下虛久痢，傷脾而及腎，食滑便溏，亦系脾腎兩傷。無腹痛、肛墜、氣脹等證，邪少虛多矣。故以人參、山藥、茯苓、蓮子…
- [《温病条辨》湿温 第 65 条 · 第 1277 行](../../corpus/温病条辨.txt#L1277)　此由陽而傷及陰也。小便不通，陰液涸矣；厭食欲嘔，脾胃兩陽敗矣。故以熟地、白芍、五味收三陰之陰，附子通腎陽，炮姜理…

其余引文　[《温病条辨》1281 行](../../corpus/温病条辨.txt#L1281)、[《温病条辨》1286 行](../../corpus/温病条辨.txt#L1286)、[《温病条辨》1289 行](../../corpus/温病条辨.txt#L1289)、[《温病条辨》1293 行](../../corpus/温病条辨.txt#L1293)、[《温病条辨》1297 行](../../corpus/温病条辨.txt#L1297)、[《温病条辨》1302–1303 行](../../corpus/温病条辨.txt#L1302-L1303)、[《温病条辨》1308 行](../../corpus/温病条辨.txt#L1308)、[《温病条辨》1311 行](../../corpus/温病条辨.txt#L1311)、[《温病条辨》1328 行](../../corpus/温病条辨.txt#L1328)

**Lean 证据**　[`ok03H`](../../formal/MedicalHarness/Studies/WBMoreNotes3.lean#L245)、[`applies03H`](../../formal/MedicalHarness/Studies/WBMoreNotes3.lean#L247)、[`border03H`](../../formal/MedicalHarness/Studies/WBMoreNotes3.lean#L252)、[`aligned`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L11)、[`outcomes`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L24)、[`checked_row`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L36)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)

完整引文、假设和计算结果可按 `WB03H.commentary` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb03h-recurrent"></a>

## 仅凭休息痢时作时止，是否应按积滞腹痛的实证一路处理？

**已证明**　时作时止不够确定有积滞腹痛的实证，纯虚支也不能自动转入攻法。胃关不开同样不能单独满足肾关所致这一支。

**读法和前提**

- 依按语分虚中之实和纯虚。纯虚支似癥瘕而实非癥瘕，不将其并为器质积块。
- 噤口痢另按篇中湿热实、虚多治中、肾关所致治下分列。方行白芍有肉桂汤浸炒，药性源流及蓉名解释只按作者说。

**原文依据**

- [《温病条辨》湿温 第 73 条 · 第 1312 行](../../corpus/温病条辨.txt#L1312)　七十三、休息痢經年不愈，下焦陰陽皆短，不能收攝，少腹氣結，有似癥瘕，參芍湯主之。
- [《温病条辨》湿温 第 73 条 · 第 1313 行](../../corpus/温病条辨.txt#L1313)　休息痢者，或作或止，止而復作，故名休息，古稱難治。所以然者，正氣尚旺之人，即受暑、濕、水、谷、血、食之邪太重，必…
- [《温病条辨》湿温 第 75 条 · 第 1319 行](../../corpus/温病条辨.txt#L1319)　七十五、噤口痢，左脈細數，右手脈弦，乾嘔腹痛，裡急後重，積下不爽，加減瀉心湯主之。

其余引文　[《温病条辨》1320 行](../../corpus/温病条辨.txt#L1320)、[《温病条辨》1323–1324 行](../../corpus/温病条辨.txt#L1323-L1324)、[《温病条辨》1329–1330 行](../../corpus/温病条辨.txt#L1329-L1330)、[《温病条辨》1332 行](../../corpus/温病条辨.txt#L1332)

**Lean 证据**　[`recurrentChecked`](../../formal/MedicalHarness/Studies/WBPassagesRecovery.lean#L96)、[`recurrentModels`](../../formal/MedicalHarness/Studies/WBPassagesRecovery.lean#L98)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)、[`two_types`](../../formal/MedicalHarness/Studies/WBPassagesRecovery.lean#L103)、[`not_renal_by_default`](../../formal/MedicalHarness/Studies/WBPassagesRecovery.lean#L109)、[`groups`](../../formal/MedicalHarness/Studies/WB03H.lean#L35)

完整引文、假设和计算结果可按 `WB03H.recurrent` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 21 个不同的定理，其中 5 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 64 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB03I　《温病条辨》秋燥第 78 条及卷末](WB03I.md)。
