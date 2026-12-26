# WB02J　《温病条辨》第 74–84 条

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB02J.lean) · [统一数据](../../data/medical-harness.json)

本批 5 个研究问题，已证明 3 项，前提不足 2 项。

[底本第 823–880 行](../../corpus/温病条辨.txt#L823-L880)共 58 个非标题行，本批直接引用其中 57 行。引用行数只供查漏。

本批有分项的正文行 58/58。共 452 个分项，其中 446 项在条件齐备时保留原语气，6 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb02j-branches"></a>

## 少阳疟如伤寒证能据此判为《伤寒论》中的同一病类吗？

**前提不足**　同类与不同类均可满足相似和本条方证。两种加减缺各自条件时不能互推。各方药性和前人制方沿革未作证明。

**读法和前提**

- 如字只记录相似。即使附加同类者相似，也未假设其逆向。少阳疟、相似和本条方证固定。
- 渴甚与脉弦迟分别触发变化，前条偏热重不移入本条。

**原文依据**

- [《温病条辨》湿温 第 74 条 · 第 823 行](../../corpus/温病条辨.txt#L823)　七四、濕甚為熱，瘧邪痞結心下，舌白口渴。煩躁自利，初身痛，繼則心下亦痛，瀉心湯主之。
- [《温病条辨》湿温 第 75 条 · 第 826 行](../../corpus/温病条辨.txt#L826)　七五、瘡家濕瘧，忌用發散，蒼朮白虎湯加草果主之。
- [《温病条辨》湿温 第 76 条 · 第 830 行](../../corpus/温病条辨.txt#L830)　七六、背寒，胸中痞結，瘧來日晏，邪漸入陰，草果知母湯主之。

其余引文　[《温病条辨》835 行](../../corpus/温病条辨.txt#L835)、[《温病条辨》837 行](../../corpus/温病条辨.txt#L837)、[《温病条辨》843 行](../../corpus/温病条辨.txt#L843)、[《温病条辨》848 行](../../corpus/温病条辨.txt#L848)、[《温病条辨》853 行](../../corpus/温病条辨.txt#L853)、[《温病条辨》858 行](../../corpus/温病条辨.txt#L858)、[《温病条辨》863 行](../../corpus/温病条辨.txt#L863)、[《温病条辨》868 行](../../corpus/温病条辨.txt#L868)、[《温病条辨》870–871 行](../../corpus/温病条辨.txt#L870-L871)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB02J.lean#L25)、[`trials`](../../formal/MedicalHarness/Studies/WB02J.lean#L27)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`no_identification`](../../formal/MedicalHarness/Studies/WB02J.lean#L35)、[`changed`](../../formal/MedicalHarness/Studies/WB02J.lean#L40)

完整引文、假设和计算结果可按 `WB02J.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02j-recipes"></a>

## 本批逐味列出的方剂有几项药材或复方原料，哪些分量有明文？

**已证明**　核录 9 方、57 项主列原料。明确分量 57 项，其余 0 项无确定数值。按方逐项核验药名不重、量值有无及分量分子分母为正。方后有另加、移除或复引时以原句为限，未证明临床效果。

**读法和前提**

- 按方题与药行逐味登记。括注内炮制、代用、按语与另加的辅料不重复计为主列。按各味所注古单位分项，不折算今量。
- 小柴胡汤人参与炙甘草之间无空格，据独立括注拆开。露姜饮与加味露姜饮不按题名求并。

**原文依据**

- [《温病条辨》湿温 第 76 条 · 第 832 行](../../corpus/温病条辨.txt#L832)　草果知母湯方（苦辛寒兼酸法）
- [《温病条辨》湿温 第 76 条 · 第 833 行](../../corpus/温病条辨.txt#L833)　草果（一錢五分）　知母（二錢）　半夏（三錢）　厚朴（二錢）　黃芩（一錢五分）　烏梅（一錢五分）　花粉（一錢五分）…
- [《温病条辨》湿温 第 76 条 · 第 834 行](../../corpus/温病条辨.txt#L834)　水五杯，煮取二杯，分二次溫服。

其余引文　[《温病条辨》839–841 行](../../corpus/温病条辨.txt#L839-L841)、[《温病条辨》845–847 行](../../corpus/温病条辨.txt#L845-L847)、[《温病条辨》850–852 行](../../corpus/温病条辨.txt#L850-L852)、[《温病条辨》855–857 行](../../corpus/温病条辨.txt#L855-L857)、[《温病条辨》860–862 行](../../corpus/温病条辨.txt#L860-L862)、[《温病条辨》865–867 行](../../corpus/温病条辨.txt#L865-L867)、[《温病条辨》872–877 行](../../corpus/温病条辨.txt#L872-L877)

**Lean 证据**　[`check02J`](../../formal/MedicalHarness/Studies/WBMoreRecipes2.lean#L606)、[`each_recipe`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L45)、[`no_invented_amount`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L51)、[`kept_iff`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L59)、[`missing_one`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L64)

完整引文、假设和计算结果可按 `WB02J.recipes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02j-changes"></a>

## 本批方后增删逐项对照所指底方，能否按原名直接处理？

**已证明**　明列的新增名目与底方主列没有同名项，未把原方外的兼证加味一并加入。

**读法和前提**

- 只比对主列原词。去药只移走同名项，新增同名项不重复计数。计算结果是文字差异，不能据此拼制完整处方。

**原文依据**

- [《温病条辨》卷一·上焦篇 第 7 条 · 第 116 行](../../corpus/温病条辨.txt#L116)　辛涼重劑白虎湯方
- [《温病条辨》卷一·上焦篇 第 7 条 · 第 117 行](../../corpus/温病条辨.txt#L117)　生石膏（研，一兩）　知母（五錢）　生甘草（三錢）　白粳米（一合）
- [《温病条辨》湿温 第 75 条 · 第 828 行](../../corpus/温病条辨.txt#L828)　蒼朮白虎湯加草果方（辛涼復苦溫法）

其余引文　[《温病条辨》829 行](../../corpus/温病条辨.txt#L829)、[《温病条辨》875–876 行](../../corpus/温病条辨.txt#L875-L876)、[《温病条辨》878–880 行](../../corpus/温病条辨.txt#L878-L880)

**Lean 证据**　[`compare02J`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L90)、[`membership`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L22)、[`absent_iff`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L26)、[`duplicate_iff`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L29)

完整引文、假设和计算结果可按 `WB02J.changes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02j-commentary"></a>

## 就疟伤胃阳、胃阴及少阳治则，撤去“再发汗”后还能单凭所选解释推出“伤心液而致痉”吗？

**前提不足**　本组 13 项分别有相容模型。指定分支撤去该前件后，同一组剩余证据允许判断成立或不成立。未核实所述病机、疗效或其余未拆分的说明。

**读法和前提**

- 按每一段的说话人与局部语境列单向解释。表内前件齐备时接受本行判断，未明项不按否定处理，其他条文不补入。
- 仅在第 827 行所选读法中撤去“再发汗”，保留同支其他证据。

**原文依据**

- [《温病条辨》湿温 第 74 条 · 第 824 行](../../corpus/温病条辨.txt#L824)　此瘧邪結心下氣分之方也。
- [《温病条辨》湿温 第 75 条 · 第 827 行](../../corpus/温病条辨.txt#L827)　《金匱》謂瘡家忌汗，發汗則病痙。蓋以瘡者血脈間病，心主血脈，血脈必虛而熱，然後成瘡；既成瘡以後，瘡膿又系血液所化…
- [《温病条辨》湿温 第 76 条 · 第 831 行](../../corpus/温病条辨.txt#L831)　此素積煩勞，未病先虛，故伏邪不肯解散，正陽餒弱，邪熱固結。是以草果溫太陰獨勝之寒，知母瀉陽明獨勝之熱，厚朴佐草果…

其余引文　[《温病条辨》836 行](../../corpus/温病条辨.txt#L836)、[《温病条辨》838 行](../../corpus/温病条辨.txt#L838)、[《温病条辨》842 行](../../corpus/温病条辨.txt#L842)、[《温病条辨》844 行](../../corpus/温病条辨.txt#L844)、[《温病条辨》849 行](../../corpus/温病条辨.txt#L849)、[《温病条辨》854 行](../../corpus/温病条辨.txt#L854)、[《温病条辨》859 行](../../corpus/温病条辨.txt#L859)、[《温病条辨》864 行](../../corpus/温病条辨.txt#L864)、[《温病条辨》869 行](../../corpus/温病条辨.txt#L869)

**Lean 证据**　[`ok02J`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L300)、[`applies02J`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L302)、[`border02J`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L307)、[`aligned`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L11)、[`outcomes`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L24)、[`checked_row`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L36)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)

完整引文、假设和计算结果可按 `WB02J.commentary` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02j-drugpair"></a>

## 少阳疟两处加减是一组药并加到原方吗？

**已证明**　渴甚一支去半夏加栝蒌根，弦迟支仍列半夏，另有生姜和干姜两个原名。未证明兼见两项时应如何合方。

**读法和前提**

- 条文和方下按渴甚、脉弦迟分别登记。原方生姜与加味干姜须按炮制名称分开。仅按明文增删，不默认另换生姜。

**原文依据**

- [《温病条辨》湿温 第 84 条 · 第 870 行](../../corpus/温病条辨.txt#L870)　八四、少陽瘧如傷寒證者，小柴胡湯主之。渴甚者去半夏，加栝蔞根；脈弦遲者，小柴胡加乾薑陳皮湯主之。
- [《温病条辨》湿温 第 84 条 · 第 871 行](../../corpus/温病条辨.txt#L871)　少陽瘧如傷寒少陽證，乃偏於寒重而熱輕，故仍從小柴胡法。若內躁渴甚，則去半夏之燥，加栝蔞根生津止渴。脈弦遲則寒更重…
- [《温病条辨》湿温 第 84 条 · 第 875 行](../../corpus/温病条辨.txt#L875)　小柴胡湯方（苦辛甘溫法）

其余引文　[《温病条辨》876–879 行](../../corpus/温病条辨.txt#L876-L879)

**Lean 证据**　[`drugPairChecked`](../../formal/MedicalHarness/Studies/WBPassagesMiddle.lean#L192)、[`drugPairModels`](../../formal/MedicalHarness/Studies/WBPassagesMiddle.lean#L194)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)、[`retained_ginger`](../../formal/MedicalHarness/Studies/WBPassagesMiddle.lean#L202)、[`membership`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L22)

完整引文、假设和计算结果可按 `WB02J.drugPair` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 24 个不同的定理，其中 4 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 59 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB02K　《温病条辨》第 85–99 条](WB02K.md)。
