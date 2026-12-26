# WB01F　《温病条辨》湿温、寒湿第 43–49 条

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB01F.lean) · [统一数据](../../data/medical-harness.json)

本批 4 个研究问题，已证明 3 项，前提不足 1 项。

[底本第 294–330 行](../../corpus/温病条辨.txt#L294-L330)共 35 个非标题行，本批直接引用其中 34 行。引用行数只供查漏。

本批有分项的正文行 35/35。共 195 个分项，其中 187 项在条件齐备时保留原语气，8 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [WBA.301.a](../校读/温病条辨.md#case-wba-301-a) | 或紫雪丹亦可 | 条文列可选，注释无至宝则代用 |
| [WBA.314.a](../校读/温病条辨.md#case-wba-314-a) | 香豆豉（一錢五分） | 取一钱五分 |
| [WBA.326.a](../校读/温病条辨.md#case-wba-326-a) | 舌淡，或白滑不渴 | 舌淡或白滑，二支皆不渴 |
| [WBA.327.a](../校读/温病条辨.md#case-wba-327-a) | 白朮燥溫 | 读燥湿 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb01f-branches"></a>

## 第四十六条的俗名会多生一条病证规则吗？

**已证明**　任意输入下切换俗名只改显示，不增加判定。单有哕和太阴湿温仍缺气分痹郁，喘促也不补足该条件。第四十八条保留《金匮》转引身份。

**读法和前提**

- 仅在本条记录哕俗名呃，显示名与证据位分开。气分痹郁、喘促、心包神昏分别立条件。
- 第四十九条把不渴读为舌淡、白滑两支共有。寒湿与湿温不相互替换。

**原文依据**

- [《温病条辨》湿温、寒湿 第 43 条 · 第 296 行](../../corpus/温病条辨.txt#L296)　四三、頭痛惡寒，身重疼痛，舌白不渴，脈弦細而濡，面色淡黃，胸悶不飢，午後身熱，狀若陰虛，病難速已，名曰濕溫。汗之…
- [《温病条辨》湿温、寒湿 第 44 条 · 第 301 行](../../corpus/温病条辨.txt#L301)　四四、濕溫邪入心包，神昏肢逆，清宮湯去蓮心、麥冬，加銀花、赤小豆皮，煎送至寶丹，或紫雪丹亦可。
- [《温病条辨》湿温、寒湿 第 44 条 · 第 302 行](../../corpus/温病条辨.txt#L302)　濕溫著於經絡，多身痛身熱之候，醫者誤以為傷寒而汗之，遂成是證。仲景謂濕家忌發汗，發汗則病痙。濕熱相搏，循經入絡，…

其余引文　[《温病条辨》306 行](../../corpus/温病条辨.txt#L306)、[《温病条辨》310–311 行](../../corpus/温病条辨.txt#L310-L311)、[《温病条辨》316–317 行](../../corpus/温病条辨.txt#L316-L317)、[《温病条辨》321 行](../../corpus/温病条辨.txt#L321)、[《温病条辨》325–327 行](../../corpus/温病条辨.txt#L325-L327)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB01F.lean#L27)、[`trials`](../../formal/MedicalHarness/Studies/WB01F.lean#L29)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`alias_stable`](../../formal/MedicalHarness/Studies/WB01F.lean#L36)、[`different_site`](../../formal/MedicalHarness/Studies/WB01F.lean#L40)

完整引文、假设和计算结果可按 `WB01F.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb01f-recipes"></a>

## 本批逐味列出的方剂有几项药材或复方原料，哪些分量有明文？

**已证明**　核录 7 方、35 项主列原料。明确分量 35 项，其余 0 项无确定数值。按方逐项核验药名不重、量值有无及分量分子分母为正。方后有另加、移除或复引时以原句为限，未证明临床效果。

**读法和前提**

- 按方题与药行逐味登记。括注内炮制、代用、按语与另加的辅料不重复计为主列。按各味所注古单位分项，不折算今量。
- 清宫汤加减后的实列药名独立计，犀角不直接等同犀角尖。瓜蒂按个，未与瓜蒂散合并。

**原文依据**

- [《温病条辨》湿温、寒湿 第 43 条 · 第 298 行](../../corpus/温病条辨.txt#L298)　三仁湯方
- [《温病条辨》湿温、寒湿 第 43 条 · 第 299 行](../../corpus/温病条辨.txt#L299)　杏仁（五錢）　飛滑石（六錢）　白通草（二錢）　白蔻仁（二錢）　竹葉（二錢）　厚朴（二錢）　生薏仁（六錢）　半夏（…
- [《温病条辨》湿温、寒湿 第 43 条 · 第 300 行](../../corpus/温病条辨.txt#L300)　甘瀾水八碗，煮取三碗，每服一碗，日三服。

其余引文　[《温病条辨》303–304 行](../../corpus/温病条辨.txt#L303-L304)、[《温病条辨》308–310 行](../../corpus/温病条辨.txt#L308-L310)、[《温病条辨》313–315 行](../../corpus/温病条辨.txt#L313-L315)、[《温病条辨》318–320 行](../../corpus/温病条辨.txt#L318-L320)、[《温病条辨》323–325 行](../../corpus/温病条辨.txt#L323-L325)、[《温病条辨》328–330 行](../../corpus/温病条辨.txt#L328-L330)

**Lean 证据**　[`check01F`](../../formal/MedicalHarness/Studies/WBMoreRecipes1.lean#L307)、[`each_recipe`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L45)、[`no_invented_amount`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L51)、[`kept_iff`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L59)、[`missing_one`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L64)

完整引文、假设和计算结果可按 `WB01F.recipes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb01f-commentary"></a>

## 就湿温似阴虚、咽痛与气分闭阻，撤去“胸闷不饥”后还能单凭所选解释推出“湿闭清阳道路”吗？

**前提不足**　本组 6 项分别有相容模型。指定分支撤去该前件后，同一组剩余证据允许判断成立或不成立。未核实所述病机、疗效或其余未拆分的说明。

**读法和前提**

- 按每一段的说话人与局部语境列单向解释。表内前件齐备时接受本行判断，未明项不按否定处理，其他条文不补入。
- 仅在第 297 行所选读法中撤去“胸闷不饥”，保留同支其他证据。

**原文依据**

- [《温病条辨》湿温、寒湿 第 43 条 · 第 297 行](../../corpus/温病条辨.txt#L297)　頭痛惡寒，身重疼痛，有似傷寒，脈弦濡，則非傷寒矣。舌白不渴，面色淡黃，則非傷暑之偏於火者矣。胸悶不飢，濕閉清陽道…
- [《温病条辨》湿温、寒湿 第 45 条 · 第 307 行](../../corpus/温病条辨.txt#L307)　肺主氣，濕溫者，肺氣不化，鬱極而一陰一陽（謂心與膽也）之火俱結也。蓋金病不能平木，木反挾心火來刑肺金。喉即肺系，…
- [《温病条辨》湿温、寒湿 第 46 条 · 第 312 行](../../corpus/温病条辨.txt#L312)　上焦清陽膹郁，亦能致噦，治法故以輕宣肺痹為主。
- [《温病条辨》湿温、寒湿 第 48 条 · 第 322 行](../../corpus/温病条辨.txt#L322)　此熱少濕多，陽郁致病之方法也。瓜蒂湧吐其邪，暑濕俱解，而清陽復辟矣。

**Lean 证据**　[`ok01F`](../../formal/MedicalHarness/Studies/WBMoreNotes1.lean#L233)、[`applies01F`](../../formal/MedicalHarness/Studies/WBMoreNotes1.lean#L235)、[`border01F`](../../formal/MedicalHarness/Studies/WBMoreNotes1.lean#L240)、[`aligned`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L11)、[`outcomes`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L24)、[`checked_row`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L36)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)

完整引文、假设和计算结果可按 `WB01F.commentary` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb01f-choice"></a>

## 至宝丹与紫雪丹在条文和注文中是同一种选择关系吗？

**已证明**　条文两方并列，注文优先模型下紫雪须另有无至宝的前提。未知时不能据优先顺序选定一方，也未由此推出条文禁止紫雪。

**读法和前提**

- 条文或紫雪丹亦可沿用 WB01F 的并列读法。另在注文语境试作至宝优先，缺至宝时替代。未知只表示优先顺序尚不能执行。
- 第四十三条同法承接所列湿温证候。第四十九条节引叶案，姜附、白术和桂枝所述作用分开。

**原文依据**

- [《温病条辨》湿温、寒湿 第 43 条 · 第 296 行](../../corpus/温病条辨.txt#L296)　四三、頭痛惡寒，身重疼痛，舌白不渴，脈弦細而濡，面色淡黃，胸悶不飢，午後身熱，狀若陰虛，病難速已，名曰濕溫。汗之…
- [《温病条辨》湿温、寒湿 第 44 条 · 第 301 行](../../corpus/温病条辨.txt#L301)　四四、濕溫邪入心包，神昏肢逆，清宮湯去蓮心、麥冬，加銀花、赤小豆皮，煎送至寶丹，或紫雪丹亦可。
- [《温病条辨》湿温、寒湿 第 44 条 · 第 302 行](../../corpus/温病条辨.txt#L302)　濕溫著於經絡，多身痛身熱之候，醫者誤以為傷寒而汗之，遂成是證。仲景謂濕家忌發汗，發汗則病痙。濕熱相搏，循經入絡，…
- [《温病条辨》湿温、寒湿 第 49 条 · 第 327 行](../../corpus/温病条辨.txt#L327)　載寒濕，所以互證濕溫也。按寒濕傷表陽中經絡之證，《金匱》論之甚詳，茲不備錄。獨採葉案一條，以見濕寒、濕溫不可混也…

**Lean 证据**　[`choiceChecked`](../../formal/MedicalHarness/Studies/WBPassagesAutumn.lean#L17)、[`choiceModels`](../../formal/MedicalHarness/Studies/WBPassagesAutumn.lean#L19)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)、[`first_available`](../../formal/MedicalHarness/Studies/WBPassagesAutumn.lean#L27)、[`substitution`](../../formal/MedicalHarness/Studies/WBPassagesAutumn.lean#L32)、[`trials`](../../formal/MedicalHarness/Studies/WB01F.lean#L29)

完整引文、假设和计算结果可按 `WB01F.choice` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 21 个不同的定理，其中 6 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 34 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB01G　《温病条辨》温疟第 50–53 条](WB01G.md)。
