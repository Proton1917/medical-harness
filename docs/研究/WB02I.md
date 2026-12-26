# WB02I　《温病条辨》第 65–73 条

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB02I.lean) · [统一数据](../../data/medical-harness.json)

本批 5 个研究问题，已证明 2 项，已反驳 1 项，前提不足 2 项。

[底本第 778–822 行](../../corpus/温病条辨.txt#L778-L822)共 45 个非标题行，本批直接引用其中 45 行。引用行数只供查漏。

本批有分项的正文行 45/45。共 348 个分项，其中 338 项在条件齐备时保留原语气，10 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [WBC.selection](../校读/温病条辨.md#case-wbc-selection) | 不及備載 | 古有成法，吴氏只选数则示例，疟痢等同此编排 |
| [WBC.jaundice](../校读/温病条辨.md#case-wbc-jaundice) | 知病有不之因 | 病因不一，治法不紊 |
| [WBC.soil](../校读/温病条辨.md#case-wbc-soil) | 卑監之土 | 读卑滥之土 |
| [WBC.count](../校读/温病条辨.md#case-wbc-count) | 辨證三十五條 | 吴氏引述辨证三十五条、出治十二方 |
| [WBC.yinchen](../校读/温病条辨.md#case-wbc-yinchen) | 茵陳末（十分） | 保留十分，与五苓散五分配列 |
| [WBC.radish](../校读/温病条辨.md#case-wbc-radish) | 匐子 | 读蔔子，参照同方莱菔子 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb02i-branches"></a>

## 第七十三条由他病变黄的经历可以省略或交换吗？

**已证明**　既往劳倦在变黄之前且不能与再感湿温互换。撤去劳倦史即使其余四项齐备仍缺本条依据。未详载的方法没有补入。

**读法和前提**

- 将素积、再感、误用、身面俱黄按叙述顺序放在四个严格递增时点，不指定间隔。
- 第六十九条只取湿热不解久酿成疸，“不及備載”表示吴氏只举数则，未列方法不作本文证据。第七十条从黄转肿另列。

**原文依据**

- [《温病条辨》湿温 第 65 条 · 第 778 行](../../corpus/温病条辨.txt#L778)　六五、濕聚熱蒸，蘊於經絡，寒戰熱熾，骨骱煩疼，舌色灰滯，面目萎黃，病名濕痹，宣痹湯主之。
- [《温病条辨》湿温 第 65 条 · 第 782 行](../../corpus/温病条辨.txt#L782)　水八杯，煮取三杯，分溫三服。痛甚加片子薑黃二錢，海桐皮三錢。
- [《温病条辨》湿温 第 66 条 · 第 783 行](../../corpus/温病条辨.txt#L783)　六六、濕鬱經脈，身熱身痛，汗多自利，胸腹白疹，內外合邪，純辛走表，純苦清熱，皆在所忌，辛涼淡法，薏苡竹葉散主之。

其余引文　[《温病条辨》788 行](../../corpus/温病条辨.txt#L788)、[《温病条辨》793 行](../../corpus/温病条辨.txt#L793)、[《温病条辨》798–800 行](../../corpus/温病条辨.txt#L798-L800)、[《温病条辨》805–806 行](../../corpus/温病条辨.txt#L805-L806)、[《温病条辨》810–811 行](../../corpus/温病条辨.txt#L810-L811)、[《温病条辨》816–817 行](../../corpus/温病条辨.txt#L816-L817)、[《温病条辨》820 行](../../corpus/温病条辨.txt#L820)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB02I.lean#L23)、[`trials`](../../formal/MedicalHarness/Studies/WB02I.lean#L25)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`prior_required`](../../formal/MedicalHarness/Studies/WB02I.lean#L36)、[`order`](../../formal/MedicalHarness/Studies/WB02I.lean#L32)

完整引文、假设和计算结果可按 `WB02I.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02i-recipes"></a>

## 本批逐味列出的方剂有几项药材或复方原料，哪些分量有明文？

**已证明**　核录 9 方、59 项主列原料。明确分量 52 项，其余 7 项无确定数值。按方逐项核验药名不重、量值有无及分量分子分母为正。方后有另加、移除或复引时以原句为限，未证明临床效果。

**读法和前提**

- 按方题与药行逐味登记。括注内炮制、代用、按语与另加的辅料不重复计为主列。按各味所注古单位分项，不折算今量。
- 茵陈五苓散将五苓散作为一项复方原料。保和丸本段未定量，前文三钱是所送成方量。

**原文依据**

- [《温病条辨》湿温 第 65 条 · 第 780 行](../../corpus/温病条辨.txt#L780)　宣痹湯方（苦辛通法）
- [《温病条辨》湿温 第 65 条 · 第 781 行](../../corpus/温病条辨.txt#L781)　防己（五錢）　杏仁（五錢）　滑石（五錢）　連翹（三錢）　山梔（三錢）　薏苡（五錢）　半夏（醋炒，三錢）　晚蠶砂（…
- [《温病条辨》湿温 第 65 条 · 第 782 行](../../corpus/温病条辨.txt#L782)　水八杯，煮取三杯，分溫三服。痛甚加片子薑黃二錢，海桐皮三錢。

其余引文　[《温病条辨》785–787 行](../../corpus/温病条辨.txt#L785-L787)、[《温病条辨》790–792 行](../../corpus/温病条辨.txt#L790-L792)、[《温病条辨》795–797 行](../../corpus/温病条辨.txt#L795-L797)、[《温病条辨》802–804 行](../../corpus/温病条辨.txt#L802-L804)、[《温病条辨》807–809 行](../../corpus/温病条辨.txt#L807-L809)、[《温病条辨》813–815 行](../../corpus/温病条辨.txt#L813-L815)、[《温病条辨》818–822 行](../../corpus/温病条辨.txt#L818-L822)

**Lean 证据**　[`check02I`](../../formal/MedicalHarness/Studies/WBMoreRecipes2.lean#L522)、[`each_recipe`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L45)、[`no_invented_amount`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L51)、[`kept_iff`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L59)、[`missing_one`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L64)

完整引文、假设和计算结果可按 `WB02I.recipes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02i-commentary"></a>

## 就痹、湿胜与疸病兼证，撤去“表阳开而表邪未解”后还能单凭所选解释推出“本段辨风湿”吗？

**前提不足**　本组 15 项分别有相容模型。指定分支撤去该前件后，同一组剩余证据允许判断成立或不成立。未核实所述病机、疗效或其余未拆分的说明。

**读法和前提**

- 按每一段的说话人与局部语境列单向解释。表内前件齐备时接受本行判断，未明项不按否定处理，其他条文不补入。
- 仅在第 784 行所选读法中撤去“表阳开而表邪未解”，保留同支其他证据。

**原文依据**

- [《温病条辨》湿温 第 65 条 · 第 779 行](../../corpus/温病条辨.txt#L779)　經謂：風寒濕三者合而為痹。《金匱》謂：經熱則痹。蓋《金匱》誠補《內經》之不足。痹之因於寒者固多，痹之兼乎熱者，亦…
- [《温病条辨》湿温 第 66 条 · 第 784 行](../../corpus/温病条辨.txt#L784)　上條但痹在經脈，此則臟腑亦有邪矣，故又立一法。汗多則表陽開，身痛則表邪郁，表陽開而不解表邪，其為風濕無疑，蓋汗之…
- [《温病条辨》湿温 第 67 条 · 第 789 行](../../corpus/温病条辨.txt#L789)　雜感混淆，病非一端，乃以氣不主宣四字為扼要。故以宣氣之藥為君。既兼雨濕中寒邪，自當變辛涼為辛溫。此條應入寒濕類中…

其余引文　[《温病条辨》794 行](../../corpus/温病条辨.txt#L794)、[《温病条辨》797 行](../../corpus/温病条辨.txt#L797)、[《温病条辨》801 行](../../corpus/温病条辨.txt#L801)、[《温病条辨》812 行](../../corpus/温病条辨.txt#L812)

**Lean 证据**　[`ok02I`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L271)、[`applies02I`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L273)、[`border02I`](../../formal/MedicalHarness/Studies/WBMoreNotes2.lean#L278)、[`aligned`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L11)、[`outcomes`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L24)、[`checked_row`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L36)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)

完整引文、假设和计算结果可按 `WB02I.commentary` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02i-sametitle"></a>

## 同书同名方的实列药味能否自动继承？

**已反驳**　上、中焦宣痹汤分别列五、九项，按原词无交集。中焦青蒿鳖甲汤多列桑叶、花粉，下焦独列细生地。因此即便方名相同也不能移用整张组成。

**读法和前提**

- 宣痹汤两题相差一个方字，按上焦第四十六及中焦第六十五条所列方名比较。青蒿鳖甲汤两题相同。仅以主列原词比较，不作同物异名推定。

**原文依据**

- [《温病条辨》湿温、寒湿 第 46 条 · 第 311 行](../../corpus/温病条辨.txt#L311)　四六、太陰濕溫，氣分痹鬱而噦者（俗名為呃），宣痹湯主之。
- [《温病条辨》湿温、寒湿 第 46 条 · 第 313 行](../../corpus/温病条辨.txt#L313)　宣痹湯（苦辛通法）
- [《温病条辨》湿温、寒湿 第 46 条 · 第 314 行](../../corpus/温病条辨.txt#L314)　枇杷葉（二錢）　鬱金（一錢五分）　射干（一錢）　白通草（一錢）　香豆豉（一錢五分）

其余引文　[《温病条辨》778 行](../../corpus/温病条辨.txt#L778)、[《温病条辨》780–781 行](../../corpus/温病条辨.txt#L780-L781)、[《温病条辨》868 行](../../corpus/温病条辨.txt#L868)、[《温病条辨》872–873 行](../../corpus/温病条辨.txt#L872-L873)、[《温病条辨》1010 行](../../corpus/温病条辨.txt#L1010)、[《温病条辨》1012–1013 行](../../corpus/温病条辨.txt#L1012-L1013)

**Lean 证据**　[`same_title_different`](../../formal/MedicalHarness/Studies/WBMoreReadings.lean#L64)

完整引文、假设和计算结果可按 `WB02I.sameTitle` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb02i-jaundice"></a>

## 阴黄起初寒湿相搏，能直接推出后来必须从阳黄例吗？

**前提不足**　保持初病、阳气与既服经历相同，有转阳而从阳黄例的模型，也有未转而未从该例的模型。作者对劳病皆补阴的批评限于所论两感。

**读法和前提**

- 间有读为存在这种转变，未将服药与转阳写成必然因果。适用阳黄例还须实际见转为阳证。
- 金匮条方数、丹溪五疸说、喻氏亡失说与罗氏辨阴阳均作吴瑭转述，未按本地金匮的条号重排。第七十三条的劳倦史仍用原证据。

**原文依据**

- [《温病条辨》湿温 第 69 条 · 第 798 行](../../corpus/温病条辨.txt#L798)　六九、濕熱不解，久釀成疸，古有成法，不及備載，聊列數則，以備規矩（下瘧、痢等證仿此）。
- [《温病条辨》湿温 第 69 条 · 第 799 行](../../corpus/温病条辨.txt#L799)　本論之作，原補前人之未備，已有成法可循者，安能盡錄。因橫列四時雜感，不能不列濕溫，連類而及，又不能不列黃疸、瘧、…
- [《温病条辨》湿温 第 73 条 · 第 816 行](../../corpus/温病条辨.txt#L816)　七三、素積勞倦，再感濕溫，誤用發表，身面俱黃，不飢溺赤，連翹赤豆飲煎送保和丸。
- [《温病条辨》湿温 第 73 条 · 第 817 行](../../corpus/温病条辨.txt#L817)　前第七十條，由黃而變他病，此則由他病而變黃，亦遙相對待。證系兩感，故方用連翹赤豆飲以解其外，保和丸以和其中，俾濕…

**Lean 证据**　[`jaundiceChecked`](../../formal/MedicalHarness/Studies/WBPassagesMiddle.lean#L165)、[`jaundiceModels`](../../formal/MedicalHarness/Studies/WBPassagesMiddle.lean#L167)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)、[`not_automatic`](../../formal/MedicalHarness/Studies/WBPassagesMiddle.lean#L175)、[`change_required`](../../formal/MedicalHarness/Studies/WBPassagesMiddle.lean#L181)、[`prior_required`](../../formal/MedicalHarness/Studies/WB02I.lean#L36)

完整引文、假设和计算结果可按 `WB02I.jaundice` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 22 个不同的定理，其中 7 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 54 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB02J　《温病条辨》第 74–84 条](WB02J.md)。
