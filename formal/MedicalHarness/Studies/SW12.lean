import MedicalHarness.Research
import MedicalHarness.Studies.SWCore

namespace MedicalHarness.Studies.SW12
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.SWCore

def rules : List Rule := [
  ⟨242, [⟨.direction, "东方"⟩, ⟨.context, "滨水食鱼嗜咸"⟩], ⟨.sign, "痈疡"⟩⟩,
  ⟨242, [⟨.direction, "东方"⟩, ⟨.context, "滨水食鱼嗜咸"⟩], ⟨.advice, "砭石"⟩⟩,
  ⟨243, [⟨.direction, "西方"⟩, ⟨.context, "陵居多风华食脂肥"⟩], ⟨.sign, "病生于内"⟩⟩,
  ⟨243, [⟨.direction, "西方"⟩, ⟨.context, "陵居多风华食脂肥"⟩], ⟨.advice, "毒药"⟩⟩,
  ⟨244, [⟨.direction, "北方"⟩, ⟨.context, "高陵风寒乳食"⟩], ⟨.sign, "脏寒生满病"⟩⟩,
  ⟨244, [⟨.direction, "北方"⟩, ⟨.context, "高陵风寒乳食"⟩], ⟨.advice, "灸焫"⟩⟩,
  ⟨245, [⟨.direction, "南方"⟩, ⟨.context, "地下多雾露嗜酸食胕"⟩], ⟨.sign, "挛痹"⟩⟩,
  ⟨245, [⟨.direction, "南方"⟩, ⟨.context, "地下多雾露嗜酸食胕"⟩], ⟨.advice, "微针"⟩⟩,
  ⟨246, [⟨.direction, "中央"⟩, ⟨.context, "地平湿食杂不劳"⟩], ⟨.expected, "多痿厥寒热"⟩⟩,
  ⟨246, [⟨.direction, "中央"⟩, ⟨.context, "地平湿食杂不劳"⟩], ⟨.advice, "导引按蹻"⟩⟩,
  ⟨265, [⟨.context, "问情"⟩], ⟨.advice, "数问其情以从其意"⟩⟩,
  ⟨275, [⟨.time, "上古"⟩, ⟨.subject, "汤液"⟩], ⟨.action, "作"⟩⟩,
  ⟨275, [⟨.time, "上古"⟩, ⟨.subject, "汤液"⟩], ⟨.absence, "服"⟩⟩,
  ⟨292, [⟨.context, "容色"⟩, ⟨.degree, "浅"⟩], ⟨.advice, "汤液"⟩⟩,
  ⟨292, [⟨.context, "容色"⟩, ⟨.degree, "浅"⟩], ⟨.expected, "十日已"⟩⟩,
  ⟨292, [⟨.context, "容色"⟩, ⟨.degree, "深"⟩], ⟨.advice, "必齐"⟩⟩,
  ⟨292, [⟨.context, "容色"⟩, ⟨.degree, "深"⟩], ⟨.expected, "二十一日已"⟩⟩,
  ⟨292, [⟨.context, "容色"⟩, ⟨.degree, "大深"⟩], ⟨.advice, "醪酒"⟩⟩,
  ⟨292, [⟨.context, "容色"⟩, ⟨.degree, "大深"⟩], ⟨.expected, "百日已"⟩⟩,
  ⟨293, [⟨.context, "容色"⟩, ⟨.group, "女子"⟩, ⟨.side, "右"⟩], ⟨.kind, "逆"⟩⟩,
  ⟨293, [⟨.context, "容色"⟩, ⟨.group, "女子"⟩, ⟨.side, "左"⟩], ⟨.kind, "从"⟩⟩,
  ⟨293, [⟨.context, "容色"⟩, ⟨.group, "男子"⟩, ⟨.side, "左"⟩], ⟨.kind, "逆"⟩⟩,
  ⟨293, [⟨.context, "容色"⟩, ⟨.group, "男子"⟩, ⟨.side, "右"⟩], ⟨.kind, "从"⟩⟩,
  ⟨309, [⟨.stage, "经终"⟩, ⟨.subject, "太阳"⟩], ⟨.sign, "戴眼反折瘈瘲"⟩⟩,
  ⟨309, [⟨.stage, "经终"⟩, ⟨.subject, "少阳"⟩], ⟨.sign, "耳聋百节纵"⟩⟩,
  ⟨310, [⟨.stage, "经终"⟩, ⟨.subject, "阳明"⟩], ⟨.sign, "口目动善惊妄言"⟩⟩,
  ⟨310, [⟨.stage, "经终"⟩, ⟨.subject, "少阴"⟩], ⟨.sign, "面黑齿长而垢"⟩⟩,
  ⟨310, [⟨.stage, "经终"⟩, ⟨.subject, "太阴"⟩], ⟨.sign, "腹胀闭不得息"⟩⟩,
  ⟨311, [⟨.stage, "经终"⟩, ⟨.subject, "厥阴"⟩], ⟨.sign, "中热嗌干善溺心烦"⟩⟩]

theorem origin :
    (∀ m, Valid rules [⟨.direction, "东方"⟩, ⟨.context, "滨水食鱼嗜咸"⟩] m → m ⟨.advice, "砭石"⟩) ∧
    OpenAt rules [⟨.sign, "痈疡"⟩, ⟨.advice, "砭石"⟩] ⟨.direction, "东方"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem drink :
    (∀ m, Valid rules [⟨.context, "容色"⟩, ⟨.degree, "浅"⟩] m → m ⟨.advice, "汤液"⟩) ∧
    OpenAt rules [⟨.time, "上古"⟩, ⟨.subject, "汤液"⟩] ⟨.advice, "汤液"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem reverse :
    (∀ m, Valid rules [⟨.context, "容色"⟩, ⟨.group, "女子"⟩, ⟨.side, "右"⟩] m → m ⟨.kind, "逆"⟩) ∧
    OpenAt rules [⟨.context, "容色"⟩, ⟨.group, "男子"⟩, ⟨.side, "右"⟩] ⟨.kind, "逆"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem terminal :
    (∀ m, Valid rules [⟨.stage, "经终"⟩, ⟨.subject, "少阳"⟩] m → m ⟨.sign, "耳聋百节纵"⟩) ∧
    OpenAt rules [⟨.subject, "少阳"⟩] ⟨.sign, "耳聋百节纵"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

def examples := records rules [
  [⟨.direction, "东方"⟩, ⟨.context, "滨水食鱼嗜咸"⟩],
  [⟨.sign, "痈疡"⟩, ⟨.advice, "砭石"⟩],
  [⟨.context, "容色"⟩, ⟨.degree, "浅"⟩],
  [⟨.time, "上古"⟩, ⟨.subject, "汤液"⟩],
  [⟨.context, "容色"⟩, ⟨.group, "女子"⟩, ⟨.side, "右"⟩],
  [⟨.context, "容色"⟩, ⟨.group, "男子"⟩, ⟨.side, "右"⟩],
  [⟨.stage, "经终"⟩, ⟨.subject, "少阳"⟩],
  [⟨.subject, "少阳"⟩]]

def findings : List Finding := [
  { id := "SW12.region"
    question := "由痈疡和宜砭石可唯一推出东方来源吗？"
    evidence := [⟨"SW12", 241, "黃帝問曰：「醫之治病也，一病而治各不同，皆愈，何也？」"⟩,
      ⟨"SW12", 242, "歧伯對曰：「地勢使然也。故東方之域，天地之所始生也。魚鹽之地，海濱傍水。其民食魚而嗜鹹，皆安其處，美其食。魚者使人熱中，鹽者勝血。故其民皆黑色疏理，其病皆為癰瘍。其治宜砭石。故砭石者亦從東方來。"⟩,
      ⟨"SW12", 243, "「西方者，金玉之域，沙石之處，天地之所收引也。其民陵居而多風，水土剛強。其民不衣而褐薦，其民華食而脂肥。故邪不能傷其形體，其病生於內。其治宜毒藥。故毒藥者亦從西方來。"⟩,
      ⟨"SW12", 244, "「北方者，天地所閉藏之域也。其地高陵居，風寒冰冽。其民樂野處而乳食，藏寒生滿病。其治宜灸焫。故灸焫者亦從北方來。"⟩,
      ⟨"SW12", 245, "「南方者，天地所長養，陽之所盛處也。其地下水土弱，霧露之所聚也。其民嗜酸而食胕。故其民皆緻理而赤色，其病攣痹。其治宜微鍼。故九鍼者亦從南方來。"⟩,
      ⟨"SW12", 246, "「中央者，其地平以濕，天地所以生萬物也眾。其民食雜而不勞。故其病多痿厥寒熱。其治宜導引按蹻。故導引按蹻者，亦從中央出也。"⟩,
      ⟨"SW12", 247, "「故聖人雜合以治，各得其所宜。故治所以異而病皆愈者，得病之情，知治之大體也。」"⟩]
    premises := ["将地势及居民习惯合读为地域描述前提。",
      "宜治、发生、疗效三者分开。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "给定痈疡和宜砭石，东方来源有真有假。中央原句只说多，保留倾向。"
    status := .insufficient
    proofs := [``SWCore.coherent, ``SWCore.entails, ``origin]
    data := examples },
  { id := "SW12.subjects"
    question := "相同的汤液、右侧或经名在不同主语下如何判断？"
    evidence := [⟨"SW12", 265, "歧伯曰：「閉戶塞牖，繫之病者，數問其情，以從其意。得神者昌，失神者亡。」"⟩,
      ⟨"SW12", 275, "歧伯曰：「自古聖人之作湯液醪醴者，以為備耳。夫上古作湯液，故為而弗服也。中古之世，道德稍衰，邪氣時至，服之萬全。」"⟩,
      ⟨"SW12", 292, "「容色見上下左右，各在其要。其色見淺者，湯液主治，十日已。其見深者，必齊主治，二十一日已。其見大深者，醪酒主治，百日已。色夭面脫不治。百日盡已。脈短，氣絕，死。病溫，虛甚，死。"⟩,
      ⟨"SW12", 293, "「色見上下左右，各在其要，上為逆，下為從。女子右為逆，左為從。男子左為逆，右為從。易，重陽死，重陰死。陰陽反他，治在權衡相奪。奇恆，事也。揆度，事也。"⟩,
      ⟨"SW12", 308, "帝曰：「願聞十二經脈之終奈何？」"⟩,
      ⟨"SW12", 309, "歧伯曰：「太陽之脈，其終也，戴眼、反折、瘈瘲，其色白，絕汗乃出，出則死矣。少陽終者，耳聾、百節皆縱，目瞏絕系，絕系一日半死，其死也，色先青白乃死矣。"⟩,
      ⟨"SW12", 310, "「陽明終者，口目動作，善驚，妄言，色黃，其上下經盛，不仁則終矣。少陰終者，面黑齒長而垢，腹脹閉，上下不通而終矣。太陰終者，腹脹閉不得息，善噫，善嘔。嘔則逆，逆則面赤。不逆則上下不通，不通則面黑、皮毛焦而終矣。"⟩,
      ⟨"SW12", 311, "「厥陰終者，中熱，嗌乾，善溺，心煩，甚則舌卷卵上縮而終矣。此十二經之所敗也。」"⟩]
    premises := ["保留上古制作、问情、容色、经终各自语境。经终每经仅摘首组表现。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "上古制而弗服的记述不推出容色浅时的主治。容色右在女子属逆，男子属从。经终表现仍需阶段前提。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``drink, ``reverse, ``terminal]
    data := examples }]

end MedicalHarness.Studies.SW12

