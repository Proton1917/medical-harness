# WB02H　《温病条辨》湿温第 54–64 条

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB02H.lean) · [统一数据](../../data/medical-harness.json)

本批 4 个研究问题，已证明 2 项，前提不足 1 项，前提矛盾 1 项。

[底本第 714–777 行](../../corpus/温病条辨.txt#L714-L777)共 62 个非标题行，本批直接引用其中 60 行。引用行数只供查漏。

本批有分项的正文行 62/62。共 342 个分项，其中 328 项在条件齐备时保留原语气，14 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [WBC.peony](../校读/温病条辨.md#case-wbc-peony) | 人參瀉心湯方 | 依条文及方中列生白芍二钱 |
| [WBC.fragrance](../校读/温病条辨.md#case-wbc-fragrance) | 栝蔞皮（三錢） | 依底本栝蒌皮三钱、香豉二钱 |
| [WBC.grain](../校读/温病条辨.md#case-wbc-grain) | 穀芽（一錢） | 底本谷芽一钱、苍术二钱 |
| [WBC.dou](../校读/温病条辨.md#case-wbc-dou) | 白蔻仁（一錢） | 底本一钱 |
| [WBC.jiang](../校读/温病条辨.md#case-wbc-jiang) | 黃連（二錢） | 读黄连、黄芩，不补姜制 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb02h-branches"></a>

## 第六十四条呕而不渴是否足以引出呕甚而痞支？

**已证明**　只见呕而不渴不足。呕甚且痞未给不渴时只有第二支。补明不渴且记录呕时两支可以并存，原句没有给优先级。

**读法和前提**

- 按条文取呕甚且痞。注文呕而兼痞省略程度，不据此放宽。重例同时记录呕与呕甚以检验方向。
- 五种正气散分列。汗出热解后复热保留先后，渴不多饮与不渴不互换。

**原文依据**

- [《温病条辨》湿温 第 54 条 · 第 717 行](../../corpus/温病条辨.txt#L717)　五四、濕熱上焦未清，裡虛內陷，神識如蒙，舌滑脈緩，人參瀉心湯加白芍主之。
- [《温病条辨》湿温 第 54 条 · 第 718 行](../../corpus/温病条辨.txt#L718)　濕在上焦，若中陽不虛者，必始終在上焦，斷不內陷；或因中陽本虛，或因誤傷於藥，其勢必致內陷。濕之中人也，首如裹，目…
- [《温病条辨》湿温 第 55 条 · 第 722 行](../../corpus/温病条辨.txt#L722)　五五、濕熱受自口鼻，由募原直走中道，不飢不食，機竅不靈，三香湯主之。

其余引文　[《温病条辨》727 行](../../corpus/温病条辨.txt#L727)、[《温病条辨》733 行](../../corpus/温病条辨.txt#L733)、[《温病条辨》738 行](../../corpus/温病条辨.txt#L738)、[《温病条辨》744 行](../../corpus/温病条辨.txt#L744)、[《温病条辨》749 行](../../corpus/温病条辨.txt#L749)、[《温病条辨》754 行](../../corpus/温病条辨.txt#L754)、[《温病条辨》759 行](../../corpus/温病条辨.txt#L759)、[《温病条辨》764–765 行](../../corpus/温病条辨.txt#L764-L765)、[《温病条辨》770–771 行](../../corpus/温病条辨.txt#L770-L771)、[《温病条辨》777 行](../../corpus/温病条辨.txt#L777)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB02H.lean#L25)、[`trials`](../../formal/MedicalHarness/Studies/WB02H.lean#L27)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`two_models`](../../formal/MedicalHarness/Studies/WB02H.lean#L32)、[`exact_second`](../../formal/MedicalHarness/Studies/WB02H.lean#L38)

完整引文、假设和计算结果可按 `WB02H.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02h-recipes"></a>

## 本批逐味列出的方剂有几项药材或复方原料，哪些分量有明文？

**已证明**　核录 12 方、75 项主列原料。明确分量 75 项，其余 0 项无确定数值。按方逐项核验药名不重、量值有无及分量分子分母为正。方后有另加、移除或复引时以原句为限，未证明临床效果。

**读法和前提**

- 按方题与药行逐味登记。括注内炮制、代用、按语与另加的辅料不重复计为主列。按各味所注古单位分项，不折算今量。
- 五种正气散分别保留梗、叶等部位。大豆黄卷与川通草、茯苓块与白通草按括注拆分。

**原文依据**

- [《温病条辨》湿温 第 54 条 · 第 719 行](../../corpus/温病条辨.txt#L719)　人參瀉心湯方（苦辛寒兼甘法）
- [《温病条辨》湿温 第 54 条 · 第 720 行](../../corpus/温病条辨.txt#L720)　人參（二錢）　乾薑（二錢）　黃連（一錢五分）　黃芩（一錢五分）　枳實（一錢）　生白芍（二錢）
- [《温病条辨》湿温 第 54 条 · 第 721 行](../../corpus/温病条辨.txt#L721)　水五杯，煮取二杯，分二次服，渣再煮一杯服。

其余引文　[《温病条辨》723–725 行](../../corpus/温病条辨.txt#L723-L725)、[《温病条辨》730–732 行](../../corpus/温病条辨.txt#L730-L732)、[《温病条辨》735–737 行](../../corpus/温病条辨.txt#L735-L737)、[《温病条辨》740–742 行](../../corpus/温病条辨.txt#L740-L742)、[《温病条辨》746–748 行](../../corpus/温病条辨.txt#L746-L748)、[《温病条辨》751–753 行](../../corpus/温病条辨.txt#L751-L753)、[《温病条辨》756–758 行](../../corpus/温病条辨.txt#L756-L758)、[《温病条辨》761–763 行](../../corpus/温病条辨.txt#L761-L763)、[《温病条辨》767–769 行](../../corpus/温病条辨.txt#L767-L769)、[《温病条辨》772–777 行](../../corpus/温病条辨.txt#L772-L777)

**Lean 证据**　[`check02H`](../../formal/MedicalHarness/Studies/WBMoreRecipes2.lean#L436)、[`each_recipe`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L45)、[`no_invented_amount`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L51)、[`kept_iff`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L59)、[`missing_one`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L64)

完整引文、假设和计算结果可按 `WB02H.recipes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02h-commentary"></a>

## 就三焦湿热及五种正气散，撤去“机尚浅”后还能单凭所选解释推出“微苦微辛开上”吗？

**前提不足**　本组 13 项分别有相容模型。指定分支撤去该前件后，同一组剩余证据允许判断成立或不成立。未核实所述病机、疗效或其余未拆分的说明。

**读法和前提**

- 按每一段的说话人与局部语境列单向解释。表内前件齐备时接受本行判断，未明项不按否定处理，其他条文不补入。
- 仅在第 726 行所选读法中撤去“机尚浅”，保留同支其他证据。

**原文依据**

- [《温病条辨》湿温 第 55 条 · 第 726 行](../../corpus/温病条辨.txt#L726)　〔方論〕按此證由上焦而來，其機尚淺，故用蔞皮、桔梗、枳殼微苦微辛開上，山梔輕浮微苦清熱，香豉、鬱金、降香化中上之…
- [《温病条辨》湿温 第 56 条 · 第 728 行](../../corpus/温病条辨.txt#L728)　按此證表裡經絡臟腑三焦，俱為濕熱所困，最畏內閉外脫，故急以牛黃丸宣竅清熱而護神明；但牛黃丸不能利濕分消，故繼以茯…
- [《温病条辨》湿温 第 57 条 · 第 734 行](../../corpus/温病条辨.txt#L734)　按《金匱》桔皮竹茹湯，乃胃虛受邪之治，今治濕熱壅遏胃氣致噦，不宜用參甘峻補，故改用柿蒂。按柿成於秋，得陽明燥金之…

其余引文　[《温病条辨》737 行](../../corpus/温病条辨.txt#L737)、[《温病条辨》739 行](../../corpus/温病条辨.txt#L739)、[《温病条辨》743 行](../../corpus/温病条辨.txt#L743)、[《温病条辨》745 行](../../corpus/温病条辨.txt#L745)、[《温病条辨》750 行](../../corpus/温病条辨.txt#L750)、[《温病条辨》755 行](../../corpus/温病条辨.txt#L755)、[《温病条辨》760 行](../../corpus/温病条辨.txt#L760)、[《温病条辨》766 行](../../corpus/温病条辨.txt#L766)

**Lean 证据**　[`ok02H`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L240)、[`applies02H`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L242)、[`border02H`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L247)、[`aligned`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L11)、[`outcomes`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L24)、[`checked_row`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L36)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)

完整引文、假设和计算结果可按 `WB02H.commentary` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02h-sinking"></a>

## 中阳不虚则不内陷，与误伤于药可致内陷能否相容？

**前提矛盾**　原本不虚、后来有虚且药伤内陷，与原本即虚的模型都相容。若再要求同一次判断既有药伤又保持中阳不虚，则推出矛盾。单凭四时感冒也不触发正气散五法。

**读法和前提**

- 固定湿在上焦。中阳本虚为原先情况，中阳不虚暂按内陷判断时仍不虚，误伤是期间事件。暂取势必为充分条件。
- 不增设药伤必然造成何种虚证。正气散五种加法按各条已有证候分别检验，黄芩滑石汤的末字接回第六十三条。

**原文依据**

- [《温病条辨》湿温 第 54 条 · 第 717 行](../../corpus/温病条辨.txt#L717)　五四、濕熱上焦未清，裡虛內陷，神識如蒙，舌滑脈緩，人參瀉心湯加白芍主之。
- [《温病条辨》湿温 第 54 条 · 第 718 行](../../corpus/温病条辨.txt#L718)　濕在上焦，若中陽不虛者，必始終在上焦，斷不內陷；或因中陽本虛，或因誤傷於藥，其勢必致內陷。濕之中人也，首如裹，目…
- [《温病条辨》湿温 第 62 条 · 第 764 行](../../corpus/温病条辨.txt#L764)　按今人以藿香正氣散，統治四時感冒，試問四時止一氣行令乎？抑各司一氣，且有兼氣乎？況受病之身軀臟腑，又各有不等乎？…
- [《温病条辨》湿温 第 63 条 · 第 765 行](../../corpus/温病条辨.txt#L765)　六三、脈緩身痛，舌淡黃而滑，渴不多飲，或竟不渴，汗出熱解，繼而復熱，內不能運水穀之濕，外復感時令之濕，發表攻裡，…

**Lean 证据**　[`sinkingChecked`](../../formal/MedicalHarness/Studies/WBPassagesMiddle.lean#L121)、[`sinkingModels`](../../formal/MedicalHarness/Studies/WBPassagesMiddle.lean#L123)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)、[`successive`](../../formal/MedicalHarness/Studies/WBPassagesMiddle.lean#L131)、[`persistence_conflict`](../../formal/MedicalHarness/Studies/WBPassagesMiddle.lean#L135)、[`five_distinct`](../../formal/MedicalHarness/Studies/WBPassagesMiddle.lean#L138)

完整引文、假设和计算结果可按 `WB02H.sinking` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 22 个不同的定理，其中 7 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 60 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB02I　《温病条辨》第 65–73 条](WB02I.md)。
