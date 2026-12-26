import MedicalHarness.Research
import MedicalHarness.Studies.SWCore

namespace MedicalHarness.Studies.SW21
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.SWCore

def rules : List Rule := [
  ⟨486, [⟨.subject, "肝病"⟩, ⟨.time, "平旦"⟩], ⟨.expected, "慧"⟩⟩,
  ⟨486, [⟨.subject, "肝病"⟩, ⟨.time, "下晡"⟩], ⟨.expected, "甚"⟩⟩,
  ⟨486, [⟨.subject, "肝病"⟩, ⟨.time, "夜半"⟩], ⟨.expected, "静"⟩⟩,
  ⟨486, [⟨.subject, "肝"⟩], ⟨.advice, "辛补"⟩⟩,
  ⟨502, [⟨.subject, "酸"⟩], ⟨.relation, "入肝"⟩⟩,
  ⟨505, [⟨.subject, "肝"⟩], ⟨.relation, "恶风"⟩⟩,
  ⟨466, [⟨.context, "惊而夺精"⟩], ⟨.site, "汗出于心"⟩⟩,
  ⟨487, [⟨.subject, "心病"⟩, ⟨.time, "日中"⟩], ⟨.expected, "慧"⟩⟩,
  ⟨487, [⟨.subject, "心病"⟩, ⟨.time, "夜半"⟩], ⟨.expected, "甚"⟩⟩,
  ⟨487, [⟨.subject, "心病"⟩, ⟨.time, "平旦"⟩], ⟨.expected, "静"⟩⟩,
  ⟨487, [⟨.subject, "心"⟩], ⟨.advice, "咸补"⟩⟩,
  ⟨502, [⟨.subject, "苦"⟩], ⟨.relation, "入心"⟩⟩,
  ⟨505, [⟨.subject, "心"⟩], ⟨.relation, "恶热"⟩⟩,
  ⟨466, [⟨.context, "持重远行"⟩], ⟨.site, "汗出于肾"⟩⟩,
  ⟨488, [⟨.subject, "脾病"⟩, ⟨.time, "日昳"⟩], ⟨.expected, "慧"⟩⟩,
  ⟨488, [⟨.subject, "脾病"⟩, ⟨.time, "日出"⟩], ⟨.expected, "甚"⟩⟩,
  ⟨488, [⟨.subject, "脾病"⟩, ⟨.time, "下晡"⟩], ⟨.expected, "静"⟩⟩,
  ⟨488, [⟨.subject, "脾"⟩], ⟨.advice, "甘补"⟩⟩,
  ⟨502, [⟨.subject, "甘"⟩], ⟨.relation, "入脾"⟩⟩,
  ⟨505, [⟨.subject, "脾"⟩], ⟨.relation, "恶湿"⟩⟩,
  ⟨466, [⟨.context, "疾走恐惧"⟩], ⟨.site, "汗出于肝"⟩⟩,
  ⟨489, [⟨.subject, "肺病"⟩, ⟨.time, "下晡"⟩], ⟨.expected, "慧"⟩⟩,
  ⟨489, [⟨.subject, "肺病"⟩, ⟨.time, "日中"⟩], ⟨.expected, "甚"⟩⟩,
  ⟨489, [⟨.subject, "肺病"⟩, ⟨.time, "夜半"⟩], ⟨.expected, "静"⟩⟩,
  ⟨489, [⟨.subject, "肺"⟩], ⟨.advice, "酸补"⟩⟩,
  ⟨502, [⟨.subject, "辛"⟩], ⟨.relation, "入肺"⟩⟩,
  ⟨505, [⟨.subject, "肺"⟩], ⟨.relation, "恶寒"⟩⟩,
  ⟨466, [⟨.context, "摇体劳苦"⟩], ⟨.site, "汗出于脾"⟩⟩,
  ⟨490, [⟨.subject, "肾病"⟩, ⟨.time, "夜半"⟩], ⟨.expected, "慧"⟩⟩,
  ⟨490, [⟨.subject, "肾病"⟩, ⟨.time, "四季"⟩], ⟨.expected, "甚"⟩⟩,
  ⟨490, [⟨.subject, "肾病"⟩, ⟨.time, "下晡"⟩], ⟨.expected, "静"⟩⟩,
  ⟨490, [⟨.subject, "肾"⟩], ⟨.advice, "苦补"⟩⟩,
  ⟨502, [⟨.subject, "咸"⟩], ⟨.relation, "入肾"⟩⟩,
  ⟨505, [⟨.subject, "肾"⟩], ⟨.relation, "恶燥"⟩⟩,
  ⟨466, [⟨.context, "饮食饱甚"⟩], ⟨.site, "汗出于胃"⟩⟩,
  ⟨486, [⟨.subject, "肝病"⟩, ⟨.absence, "夏愈"⟩], ⟨.expected, "秋甚"⟩⟩,
  ⟨520, [⟨.context, "形乐"⟩, ⟨.context, "志苦"⟩], ⟨.site, "脉"⟩⟩,
  ⟨520, [⟨.context, "形乐"⟩, ⟨.context, "志乐"⟩], ⟨.site, "肉"⟩⟩,
  ⟨520, [⟨.context, "形苦"⟩, ⟨.context, "志乐"⟩], ⟨.site, "筋"⟩⟩,
  ⟨520, [⟨.context, "形苦"⟩, ⟨.context, "志苦"⟩], ⟨.site, "咽嗌"⟩⟩,
  ⟨520, [⟨.context, "形数惊恐"⟩, ⟨.context, "经络不通"⟩], ⟨.site, "不仁"⟩⟩]

theorem period1 :
    (∀ m, Valid rules [⟨.subject, "肝病"⟩, ⟨.time, "平旦"⟩] m → m ⟨.expected, "慧"⟩) ∧
    OpenAt rules [⟨.subject, "肝病"⟩, ⟨.time, "下晡"⟩] ⟨.expected, "慧"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem period2 :
    (∀ m, Valid rules [⟨.subject, "心病"⟩, ⟨.time, "日中"⟩] m → m ⟨.expected, "慧"⟩) ∧
    OpenAt rules [⟨.subject, "心病"⟩, ⟨.time, "夜半"⟩] ⟨.expected, "慧"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem period3 :
    (∀ m, Valid rules [⟨.subject, "脾病"⟩, ⟨.time, "日昳"⟩] m → m ⟨.expected, "慧"⟩) ∧
    OpenAt rules [⟨.subject, "脾病"⟩, ⟨.time, "日出"⟩] ⟨.expected, "慧"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem period4 :
    (∀ m, Valid rules [⟨.subject, "肺病"⟩, ⟨.time, "下晡"⟩] m → m ⟨.expected, "慧"⟩) ∧
    OpenAt rules [⟨.subject, "肺病"⟩, ⟨.time, "日中"⟩] ⟨.expected, "慧"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem period5 :
    (∀ m, Valid rules [⟨.subject, "肾病"⟩, ⟨.time, "夜半"⟩] m → m ⟨.expected, "慧"⟩) ∧
    OpenAt rules [⟨.subject, "肾病"⟩, ⟨.time, "四季"⟩] ⟨.expected, "慧"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem flavour :
    (∀ m, Valid rules [⟨.subject, "肝"⟩] m → m ⟨.advice, "辛补"⟩) ∧
    OpenAt rules [⟨.subject, "辛"⟩] ⟨.advice, "辛补"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem wind :
    (∀ m, Valid rules [⟨.subject, "肝"⟩] m → m ⟨.relation, "恶风"⟩) ∧
    OpenAt rules [⟨.subject, "肝"⟩] ⟨.event, "当风"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem summer :
    (∀ m, Valid rules [⟨.subject, "肝病"⟩, ⟨.absence, "夏愈"⟩] m → m ⟨.expected, "秋甚"⟩) ∧
    OpenAt rules [⟨.subject, "肝病"⟩] ⟨.expected, "秋甚"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem mind :
    (∀ m, Valid rules [⟨.context, "形乐"⟩, ⟨.context, "志苦"⟩] m → m ⟨.site, "脉"⟩) ∧
    OpenAt rules [⟨.context, "形乐"⟩, ⟨.context, "志乐"⟩] ⟨.site, "脉"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem sweat :
    (∀ m, Valid rules [⟨.context, "持重远行"⟩] m → m ⟨.site, "汗出于肾"⟩) ∧
    OpenAt rules [⟨.context, "疾走恐惧"⟩] ⟨.site, "汗出于肾"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

def examples := records rules [
  [⟨.subject, "肝病"⟩, ⟨.time, "平旦"⟩],
  [⟨.subject, "肝病"⟩, ⟨.time, "下晡"⟩],
  [⟨.subject, "心病"⟩, ⟨.time, "日中"⟩],
  [⟨.subject, "心病"⟩, ⟨.time, "夜半"⟩],
  [⟨.subject, "脾病"⟩, ⟨.time, "日昳"⟩],
  [⟨.subject, "脾病"⟩, ⟨.time, "日出"⟩],
  [⟨.subject, "肺病"⟩, ⟨.time, "下晡"⟩],
  [⟨.subject, "肺病"⟩, ⟨.time, "日中"⟩],
  [⟨.subject, "肾病"⟩, ⟨.time, "夜半"⟩],
  [⟨.subject, "肾病"⟩, ⟨.time, "四季"⟩],
  [⟨.subject, "肝"⟩],
  [⟨.subject, "辛"⟩],
  [⟨.subject, "肝病"⟩, ⟨.absence, "夏愈"⟩],
  [⟨.subject, "肝病"⟩],
  [⟨.context, "形乐"⟩, ⟨.context, "志苦"⟩],
  [⟨.context, "形乐"⟩, ⟨.context, "志乐"⟩],
  [⟨.context, "持重远行"⟩],
  [⟨.context, "疾走恐惧"⟩]]

def findings : List Finding := [
  { id := "SW21.hours"
    question := "慧、甚、静是否能从脏名直接推出？"
    evidence := [⟨"SW21", 486, "病在肝，愈於夏，夏不愈，甚於秋，秋不死，持於冬，起於春。禁當風。肝病者，愈在丙丁，丙丁不愈，加於庚辛，庚辛不死，持於壬癸，起於甲乙。肝病者，平旦慧，下晡甚，夜半靜。肝欲散，急食辛以散之。用辛補之，酸寫之。"⟩,
      ⟨"SW21", 487, "病在心，愈在長夏，長夏不愈，甚於冬，冬不死，持於春，起於夏。禁溫食，熱衣。心病者，愈在戊己，戊己不愈，加於壬癸，壬癸不死，持於甲乙，起於丙丁。心病者，日中慧，夜半甚，平旦靜。心欲耎，急食鹹以耎之。用鹹補之，甘寫之。"⟩,
      ⟨"SW21", 488, "病在脾，愈在秋，秋不愈，甚於春，春不死，持於夏，起於長夏，禁溫食，飽食，濕地，濡衣。脾病者，愈在庚辛，庚辛不愈，加於甲乙，甲乙不死，持於丙丁，起於戊己。脾病者，日昳慧，日出甚，下晡靜。脾欲緩，急食甘以緩之。用苦寫之，甘補之。"⟩,
      ⟨"SW21", 489, "病在肺，愈在冬，冬不愈，甚於夏，夏不死，持於長夏，起於秋。禁寒飲食，寒衣。肺病者，愈在壬癸，壬癸不愈，加於丙丁，丙丁不死，持於戊已，起於庚辛。肺病者，下晡慧，日中甚，夜半靜。肺欲收，急食酸以收之。用酸補之，辛寫之。"⟩,
      ⟨"SW21", 490, "病在腎，愈在春，春不愈，甚於長夏，長夏不死，持於秋，起於冬。禁犯焠㶼熱食，溫炙衣。腎病者，愈在甲乙，甲乙不愈，甚於戊已，戊已不死，持於庚辛，起於壬癸。腎病者，夜半慧，四季甚，下晡靜。腎欲堅，急食苦以堅之，用苦補之，鹹寫之。"⟩]
    premises := ["五脏各按日内原词分段，四季不另释。",
      "夏不愈作为秋甚分支的明确条件。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "五组各有不同的慧时，将时段换为所列甚时均不能原样推出慧。肝病单项不足以推出秋甚。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``period1, ``period2, ``period3, ``period4, ``period5, ``summer]
    data := examples },
  { id := "SW21.roles"
    question := "补味、所入、所恶、汗出和形志能否跨表相推？"
    evidence := [⟨"SW21", 466, "故飲食飽甚，汗出於胃。驚而奪精，汗出於心。持重遠行，汗出於腎。疾走恐懼，汗出於肝。搖體勞苦，汗出於脾。故春秋冬夏，四時陰陽，生病起於過用，此為常也。"⟩,
      ⟨"SW21", 486, "病在肝，愈於夏，夏不愈，甚於秋，秋不死，持於冬，起於春。禁當風。肝病者，愈在丙丁，丙丁不愈，加於庚辛，庚辛不死，持於壬癸，起於甲乙。肝病者，平旦慧，下晡甚，夜半靜。肝欲散，急食辛以散之。用辛補之，酸寫之。"⟩,
      ⟨"SW21", 487, "病在心，愈在長夏，長夏不愈，甚於冬，冬不死，持於春，起於夏。禁溫食，熱衣。心病者，愈在戊己，戊己不愈，加於壬癸，壬癸不死，持於甲乙，起於丙丁。心病者，日中慧，夜半甚，平旦靜。心欲耎，急食鹹以耎之。用鹹補之，甘寫之。"⟩,
      ⟨"SW21", 488, "病在脾，愈在秋，秋不愈，甚於春，春不死，持於夏，起於長夏，禁溫食，飽食，濕地，濡衣。脾病者，愈在庚辛，庚辛不愈，加於甲乙，甲乙不死，持於丙丁，起於戊己。脾病者，日昳慧，日出甚，下晡靜。脾欲緩，急食甘以緩之。用苦寫之，甘補之。"⟩,
      ⟨"SW21", 489, "病在肺，愈在冬，冬不愈，甚於夏，夏不死，持於長夏，起於秋。禁寒飲食，寒衣。肺病者，愈在壬癸，壬癸不愈，加於丙丁，丙丁不死，持於戊已，起於庚辛。肺病者，下晡慧，日中甚，夜半靜。肺欲收，急食酸以收之。用酸補之，辛寫之。"⟩,
      ⟨"SW21", 490, "病在腎，愈在春，春不愈，甚於長夏，長夏不死，持於秋，起於冬。禁犯焠㶼熱食，溫炙衣。腎病者，愈在甲乙，甲乙不愈，甚於戊已，戊已不死，持於庚辛，起於壬癸。腎病者，夜半慧，四季甚，下晡靜。腎欲堅，急食苦以堅之，用苦補之，鹹寫之。"⟩,
      ⟨"SW21", 502, "五味所入，酸入肝。辛入肺。苦入心。鹹入腎。甘入脾。是謂五入。"⟩,
      ⟨"SW21", 505, "五藏所惡，心惡熱。肺惡寒。肝惡風。脾惡濕。腎惡燥。是謂五惡。"⟩,
      ⟨"SW21", 520, "形樂志苦，病生於脈，治之以灸刺。形樂志樂，病生於肉，治之以鍼石。形苦志樂，病生於筋，治之以熨引。形苦志苦，病生於咽嗌，治之以百藥。形數驚恐，經絡不通，病生於不仁，治之以按摩醪藥。是謂五形志也。"⟩]
    premises := ["各表各记原关系。肝恶风不等于遭遇风，辛入肺与辛补肝分属两种关系。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "只有辛入肺的味项不能推出辛补肝。固定形乐而改变志的苦乐会改变所列病位。持重远行和疾走恐惧分指肾、肝。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``flavour, ``wind, ``mind, ``sweat]
    data := examples }]

end MedicalHarness.Studies.SW21

