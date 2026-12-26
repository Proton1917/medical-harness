# WB03A　《温病条辨》第 1–10 条

[全部报告](目录.md) · [核验方法](../形式化方法.md) · [分批源码](../../formal/MedicalHarness/Studies/WB03A.lean) · [统一数据](../../data/medical-harness.json)

本批 5 个研究问题，已证明 3 项，前提不足 1 项，前提矛盾 1 项。

[底本第 969–1004 行](../../corpus/温病条辨.txt#L969-L1004)共 33 个非标题行，本批直接引用其中 32 行。引用行数只供查漏。

本批有分项的正文行 33/33。共 240 个分项，其中 229 项在条件齐备时保留原语气，11 项仅供回查。涉及未决校读 0 行。逐项检查见[语义审计](../语义膨胀检查.md)。

### 本批原文涉及的校读

| 案号 | 题引 | 采用读法或未决问题 |
| --- | --- | --- |
| [WBB.dihuang](../校读/温病条辨.md#case-wbb-dihuang) | 乃生地曬乾 | 生地指未晒干的鲜品，干地黄指晒干品 |
| [WBB.hemp](../校读/温病条辨.md#case-wbb-hemp) | 故仍從麻仁 | 加减复脉汤仍用麻仁 |

表中列本轮校读。下文分别核验各题列明的读法，保留底本分支和反例。

正文、转引与解释各有范围。条件表核查整组需要哪些证据，多个可选分支不表示需要同时采用。

<a id="study-wb03a-branches"></a>

## 第一条已下与未下是否都可成立？第九、十条的复脉条件能否合并？

**已证明**　两种病史都允许第一条两种脉证。第十条最低证据不足以触发第九条，后者初态也不足以推出后续用方。地黄三种制法保留原辨，未作跨书药名替换。

**读法和前提**

- 五温限本条列名。已下或未下作为可变病史，齿黑唇裂只作甚者。
- 第九条未经一甲煎后复查不套用后句。第十条依自注不必等待三四行。

**原文依据**

- [《温病条辨》卷三·下焦篇 第 1 条 · 第 973 行](../../corpus/温病条辨.txt#L973)　一、風溫、溫熱、溫疫、溫毒、冬溫，邪在陽明久羈，或已下，或未下，身熱面赤，口乾舌燥，甚則齒黑唇裂，脈沉實者，仍可…
- [《温病条辨》卷三·下焦篇 第 2 条 · 第 975 行](../../corpus/温病条辨.txt#L975)　二、溫病誤表，津液被劫，心中震震，舌強神昏，宜復脈法復其津液，舌上津回則生；汗自出，中無所主者，救逆湯主之。
- [《温病条辨》卷三·下焦篇 第 3 条 · 第 977 行](../../corpus/温病条辨.txt#L977)　三、溫病耳聾，病系少陰，與柴胡湯者必死，六、七日以後，宜復脈輩復其精。

其余引文　[《温病条辨》979 行](../../corpus/温病条辨.txt#L979)、[《温病条辨》981 行](../../corpus/温病条辨.txt#L981)、[《温病条辨》983 行](../../corpus/温病条辨.txt#L983)、[《温病条辨》985 行](../../corpus/温病条辨.txt#L985)、[《温病条辨》987 行](../../corpus/温病条辨.txt#L987)、[《温病条辨》991 行](../../corpus/温病条辨.txt#L991)、[《温病条辨》995–997 行](../../corpus/温病条辨.txt#L995-L997)、[《温病条辨》1002–1004 行](../../corpus/温病条辨.txt#L1002-L1004)

**Lean 证据**　[`checked`](../../formal/MedicalHarness/Studies/WB03A.lean#L26)、[`trials`](../../formal/MedicalHarness/Studies/WB03A.lean#L28)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`optional_history`](../../formal/MedicalHarness/Studies/WB03A.lean#L34)、[`distinct_stages`](../../formal/MedicalHarness/Studies/WB03A.lean#L39)

完整引文、假设和计算结果可按 `WB03A.branches` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb03a-recipes"></a>

## 本批逐味列出的方剂有几项药材或复方原料，哪些分量有明文？

**已证明**　核录 2 方、7 项主列原料。明确分量 7 项，其余 0 项无确定数值。按方逐项核验药名不重、量值有无及分量分子分母为正。方后有另加、移除或复引时以原句为限，未证明临床效果。

**读法和前提**

- 按方题与药行逐味登记。括注内炮制、代用、按语与另加的辅料不重复计为主列。按各味所注古单位分项，不折算今量。
- 加减复脉汤的药味行被地黄按语隔开，合并两行。方中仍用麻仁，枣仁之说列作异读。

**原文依据**

- [《温病条辨》卷三·下焦篇 第 8 条 · 第 989 行](../../corpus/温病条辨.txt#L989)　加減復脈湯方（甘潤存津法）
- [《温病条辨》卷三·下焦篇 第 8 条 · 第 990 行](../../corpus/温病条辨.txt#L990)　炙甘草（六錢）　乾地黃（六錢）
- [《温病条辨》卷三·下焦篇 第 8 条 · 第 992 行](../../corpus/温病条辨.txt#L992)　生白芍（六錢）　麥冬（不去心，五錢）　阿膠（三錢）　麻仁（三錢，按柯韻伯謂：舊傳麻仁者誤，當系棗仁。彼從心悸動三…

其余引文　[《温病条辨》993 行](../../corpus/温病条辨.txt#L993)、[《温病条辨》998–1000 行](../../corpus/温病条辨.txt#L998-L1000)

**Lean 证据**　[`check03A`](../../formal/MedicalHarness/Studies/WBMoreRecipes3.lean#L20)、[`each_recipe`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L45)、[`no_invented_amount`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L51)、[`kept_iff`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L59)、[`missing_one`](../../formal/MedicalHarness/Studies/WBMoreCore.lean#L64)

完整引文、假设和计算结果可按 `WB03A.recipes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb03a-changes"></a>

## 本批方后增删逐项对照所指底方，能否按原名直接处理？

**已证明**　两支均去麻仁，加生牡蛎和加牡蛎仍分写，脉虚大欲散的人参加味另有条件。

**读法和前提**

- 只比对主列原词。去药只移走同名项，新增同名项不重复计数。计算结果是文字差异，不能据此拼制完整处方。

**原文依据**

- [《温病条辨》卷三·下焦篇 第 8 条 · 第 989 行](../../corpus/温病条辨.txt#L989)　加減復脈湯方（甘潤存津法）
- [《温病条辨》卷三·下焦篇 第 8 条 · 第 990 行](../../corpus/温病条辨.txt#L990)　炙甘草（六錢）　乾地黃（六錢）
- [《温病条辨》卷三·下焦篇 第 8 条 · 第 992 行](../../corpus/温病条辨.txt#L992)　生白芍（六錢）　麥冬（不去心，五錢）　阿膠（三錢）　麻仁（三錢，按柯韻伯謂：舊傳麻仁者誤，當系棗仁。彼從心悸動三…

其余引文　[《温病条辨》994–995 行](../../corpus/温病条辨.txt#L994-L995)、[《温病条辨》1001–1002 行](../../corpus/温病条辨.txt#L1001-L1002)

**Lean 证据**　[`compare03A`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L97)、[`membership`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L22)、[`absent_iff`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L26)、[`duplicate_iff`](../../formal/MedicalHarness/Studies/WBMoreChanges.lean#L29)

完整引文、假设和计算结果可按 `WB03A.changes` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb03a-commentary"></a>

## 就阳明久羁、误表及复脉后加味，撤去“脉沉实有力”后还能单凭所选解释推出“仍可下以存津液”吗？

**前提不足**　本组 12 项分别有相容模型。指定分支撤去该前件后，同一组剩余证据允许判断成立或不成立。未核实所述病机、疗效或其余未拆分的说明。

**读法和前提**

- 按每一段的说话人与局部语境列单向解释。表内前件齐备时接受本行判断，未明项不按否定处理，其他条文不补入。
- 仅在第 974 行所选读法中撤去“脉沉实有力”，保留同支其他证据。

**原文依据**

- [《温病条辨》卷三·下焦篇 第 1 条 · 第 974 行](../../corpus/温病条辨.txt#L974)　溫邪久羈中焦，陽明陽土，未有不克少陰癸水者，或已下而陰傷，或未下而陰竭。若實證居多，正氣未至潰敗，脈來沉實有力，…
- [《温病条辨》卷三·下焦篇 第 2 条 · 第 976 行](../../corpus/温病条辨.txt#L976)　誤表動陽，心氣傷則心震，心液傷則舌蹇，故宜復脈其津液也。若傷之太甚，陰陽有脫離之象，復脈亦不勝任，則非救逆不可。
- [《温病条辨》卷三·下焦篇 第 3 条 · 第 978 行](../../corpus/温病条辨.txt#L978)　溫病無三陽經證，卻有陽明腑證（中焦篇已申明腑證之由矣）三陰臟證。蓋臟者藏也，藏精者也。溫病最善傷精，三陰實當其衝…

其余引文　[《温病条辨》980 行](../../corpus/温病条辨.txt#L980)、[《温病条辨》982 行](../../corpus/温病条辨.txt#L982)、[《温病条辨》984 行](../../corpus/温病条辨.txt#L984)、[《温病条辨》986 行](../../corpus/温病条辨.txt#L986)、[《温病条辨》988 行](../../corpus/温病条辨.txt#L988)、[《温病条辨》993 行](../../corpus/温病条辨.txt#L993)、[《温病条辨》995 行](../../corpus/温病条辨.txt#L995)

**Lean 证据**　[`ok03A`](../../formal/MedicalHarness/Studies/WBMoreNotes3.lean#L21)、[`applies03A`](../../formal/MedicalHarness/Studies/WBMoreNotes3.lean#L23)、[`border03A`](../../formal/MedicalHarness/Studies/WBMoreNotes3.lean#L28)、[`aligned`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L11)、[`outcomes`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L24)、[`checked_row`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L36)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)

完整引文、假设和计算结果可按 `WB03A.commentary` [回查](../形式化方法.md#按问题和原文回查)。

<a id="study-wb03a-preparation"></a>

## 本段把干地黄叫作生地的俗称，能保留作者对制法与性味的三分吗？

**前提矛盾**　三种原名的对应相容。并名后生地与干地黄共用一键，若仍要求一名一性味，就必须把甘凉与甘平相等，产生冲突。加减复脉汤药行原字为“乾地黃”。

**读法和前提**

- 按本段限定，生地指未晒干，干地黄指晒干，熟地另有制法。另试把干地黄统一写作生地并强求每名只有一个性味。
- 一甲煎一物三用指一项主列与三种解释，未从作用数增加药味数。

**原文依据**

- [《温病条辨》卷三·下焦篇 第 8 条 · 第 990 行](../../corpus/温病条辨.txt#L990)　炙甘草（六錢）　乾地黃（六錢）
- [《温病条辨》卷三·下焦篇 第 8 条 · 第 991 行](../../corpus/温病条辨.txt#L991)　按地黃三種用法：生地者，鮮地黃未曬乾者也，可入藥煮用，可取汁用，其性甘涼，上中焦用以退熱存津；乾地黃者，乃生地曬…
- [《温病条辨》卷三·下焦篇 第 8 条 · 第 992 行](../../corpus/温病条辨.txt#L992)　生白芍（六錢）　麥冬（不去心，五錢）　阿膠（三錢）　麻仁（三錢，按柯韻伯謂：舊傳麻仁者誤，當系棗仁。彼從心悸動三…

其余引文　[《温病条辨》997–999 行](../../corpus/温病条辨.txt#L997-L999)

**Lean 证据**　[`preparationChecked`](../../formal/MedicalHarness/Studies/WBPassagesLower.lean#L19)、[`preparationModels`](../../formal/MedicalHarness/Studies/WBPassagesLower.lean#L21)、[`answers_iff`](../../formal/MedicalHarness/Studies/WBCore.lean#L25)、[`missing_evidence`](../../formal/MedicalHarness/Studies/WBMoreLogic.lean#L28)、[`distinct_labels`](../../formal/MedicalHarness/Studies/WBPassagesLower.lean#L30)、[`ambiguity`](../../formal/MedicalHarness/Studies/WBPassagesLower.lean#L35)

完整引文、假设和计算结果可按 `WB03A.preparation` [回查](../形式化方法.md#按问题和原文回查)。

## 验收记录

本批引用 25 个不同的定理，其中 6 个无公理依赖。其余仅用 Lean 标准公理。全工程严格构建、内核重放、原文定位、[公理审阅](../../formal/Audit.lean)及 JSON 独立读回通过。

共涉及 32 个直接引文位置，另有 0 个只供查表的出处。同一处可供多题复用。逐字底本与摘录在统一数据中保留，报告只展示短句。

下一批可查 [WB03B　《温病条辨》第 11–18 条](WB03B.md)。
