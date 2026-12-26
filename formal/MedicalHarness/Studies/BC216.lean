import MedicalHarness.Studies.BCCore

namespace MedicalHarness.Studies.BC216
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.MateriaMedica
open MedicalHarness.Studies.BCCore

def rows : List Drug := [
  ⟨216, 689, "二一六", "石硫黃",
    "石硫黃　味酸，溫，有毒。治婦人陰蝕，疽，痔，惡瘡，堅筋骨，除頭禿，能化金銀銅鐵奇物。青白色。主益肝明月。生東海、生谷中。",
    ⟨.main, "石硫黃", [
      ⟨.name, "", "", "石硫黃", "石硫黃　"⟩,
      ⟨.taste, "", "", "酸", "味酸，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "婦人陰蝕", "治婦人陰蝕，"⟩,
      ⟨.indication, "", "", "疽", "疽，"⟩,
      ⟨.indication, "", "", "痔", "痔，"⟩,
      ⟨.indication, "", "", "惡瘡", "惡瘡，"⟩,
      ⟨.effect, "", "堅", "筋骨", "堅筋骨，"⟩,
      ⟨.effect, "", "除", "頭禿", "除頭禿，"⟩,
      ⟨.description, "", "", "能化金銀銅鐵奇物", "能化金銀銅鐵奇物。"⟩,
      ⟨.description, "", "", "青白色", "青白色。"⟩,
      ⟨.uncertain, "", "", "主益肝明月", "主益肝明月。"⟩,
      ⟨.habitat, "", "", "東海、生谷中", "生東海、生谷中。"⟩]⟩,
    []⟩,
  ⟨217, 692, "二一七", "石膏",
    "石膏　味辛，微寒，無毒。治中風寒熱，心下逆氣，驚喘，口乾，舌焦，不能息，腹中堅痛，除邪鬼，產乳，金瘡。生山谷。",
    ⟨.main, "石膏", [
      ⟨.name, "", "", "石膏", "石膏　"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "微寒", "微寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "中風寒熱", "治中風寒熱，"⟩,
      ⟨.indication, "", "", "心下逆氣", "心下逆氣，"⟩,
      ⟨.indication, "", "", "驚喘", "驚喘，"⟩,
      ⟨.indication, "", "", "口乾", "口乾，"⟩,
      ⟨.indication, "", "", "舌焦", "舌焦，"⟩,
      ⟨.indication, "", "", "不能息", "不能息，"⟩,
      ⟨.indication, "", "", "腹中堅痛", "腹中堅痛，"⟩,
      ⟨.effect, "", "除", "邪鬼", "除邪鬼，"⟩,
      ⟨.indication, "", "", "產乳", "產乳，"⟩,
      ⟨.indication, "", "", "金瘡", "金瘡。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨218, 695, "二一八", "磁石",
    "磁石　一名玄石。味辛，寒，無毒。治周痹，風濕，肢節中痛，不可持物，洒洒酸痟，除大熱煩滿及耳聾，生川谷及山陰，有鐵處則生其陽。",
    ⟨.main, "磁石", [
      ⟨.name, "", "", "磁石", "磁石　"⟩,
      ⟨.alias, "", "", "玄石", "一名玄石。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "周痹", "治周痹，"⟩,
      ⟨.indication, "", "", "風濕", "風濕，"⟩,
      ⟨.indication, "", "", "肢節中痛", "肢節中痛，"⟩,
      ⟨.indication, "", "", "不可持物", "不可持物，"⟩,
      ⟨.indication, "", "", "洒洒酸痟", "洒洒酸痟，"⟩,
      ⟨.effect, "", "除", "大熱煩滿及耳聾", "除大熱煩滿及耳聾，"⟩,
      ⟨.habitat, "", "", "川谷及山陰", "生川谷及山陰，"⟩,
      ⟨.condition, "", "", "有鐵處", "有鐵處"⟩,
      ⟨.habitat, "有鐵處", "", "其陽", "則生其陽。"⟩]⟩,
    []⟩,
  ⟨219, 698, "二一九", "陽起石",
    "陽起石　一名白石。味鹹，微溫，無毒。治崩中漏下，破子臟中血，癓瘕結氣，寒熱，腹痛，無子，陰痿不起，補不足。生山谷。",
    ⟨.main, "陽起石", [
      ⟨.name, "", "", "陽起石", "陽起石　"⟩,
      ⟨.alias, "", "", "白石", "一名白石。"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "微溫", "微溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "崩中漏下", "治崩中漏下，"⟩,
      ⟨.effect, "", "破", "子臟中血", "破子臟中血，"⟩,
      ⟨.indication, "", "", "癓瘕結氣", "癓瘕結氣，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.indication, "", "", "腹痛", "腹痛，"⟩,
      ⟨.indication, "", "", "無子", "無子，"⟩,
      ⟨.indication, "", "", "陰痿不起", "陰痿不起，"⟩,
      ⟨.effect, "", "補", "不足", "補不足。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨220, 701, "二二〇", "理石",
    "理石　一名立制石。味辛，寒，無毒。治身熱，利胃，解煩，益精，明目，破積聚，去三蟲。生山谷。",
    ⟨.main, "理石", [
      ⟨.name, "", "", "理石", "理石　"⟩,
      ⟨.alias, "", "", "立制石", "一名立制石。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "身熱", "治身熱，"⟩,
      ⟨.effect, "", "利", "胃", "利胃，"⟩,
      ⟨.effect, "", "解", "煩", "解煩，"⟩,
      ⟨.effect, "", "益", "精", "益精，"⟩,
      ⟨.effect, "", "明", "目", "明目，"⟩,
      ⟨.effect, "", "破", "積聚", "破積聚，"⟩,
      ⟨.effect, "", "去", "三蟲", "去三蟲。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨221, 704, "二二一", "長石",
    "長石　一名方石。味辛，寒，無毒。治身熱，四肢寒厥，利小便，通血脈，明目，去瞖眇，下三蟲，殺蠱毒。久服不饑。生山谷。",
    ⟨.main, "長石", [
      ⟨.name, "", "", "長石", "長石　"⟩,
      ⟨.alias, "", "", "方石", "一名方石。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "身熱", "治身熱，"⟩,
      ⟨.indication, "", "", "四肢寒厥", "四肢寒厥，"⟩,
      ⟨.effect, "", "利", "小便", "利小便，"⟩,
      ⟨.effect, "", "通", "血脈", "通血脈，"⟩,
      ⟨.effect, "", "明", "目", "明目，"⟩,
      ⟨.effect, "", "去", "瞖眇", "去瞖眇，"⟩,
      ⟨.effect, "", "下", "三蟲", "下三蟲，"⟩,
      ⟨.effect, "", "殺", "蠱毒", "殺蠱毒。"⟩,
      ⟨.effect, "久服", "", "不饑", "久服不饑。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨222, 707, "二二二", "孔公孽",
    "孔公孽　一名通石。味辛，溫，無毒。治傷食不化，邪結氣，惡瘡，疽，瘻，痔，利九竅，下乳汁。生山谷。",
    ⟨.main, "孔公孽", [
      ⟨.name, "", "", "孔公孽", "孔公孽　"⟩,
      ⟨.alias, "", "", "通石", "一名通石。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "傷食不化", "治傷食不化，"⟩,
      ⟨.indication, "", "", "邪結氣", "邪結氣，"⟩,
      ⟨.indication, "", "", "惡瘡", "惡瘡，"⟩,
      ⟨.indication, "", "", "疽", "疽，"⟩,
      ⟨.indication, "", "", "瘻", "瘻，"⟩,
      ⟨.indication, "", "", "痔", "痔，"⟩,
      ⟨.effect, "", "利", "九竅", "利九竅，"⟩,
      ⟨.effect, "", "下", "乳汁", "下乳汁。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨223, 710, "二二三", "殷孽",
    "殷孽　一名薑石。味辛，溫，無毒。治爛傷，治瘀血，泄利，寒熱，鼠瘻，癓瘕，結氣。生山谷及南海。",
    ⟨.main, "殷孽", [
      ⟨.name, "", "", "殷孽", "殷孽　"⟩,
      ⟨.alias, "", "", "薑石", "一名薑石。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "爛傷", "治爛傷，"⟩,
      ⟨.indication, "", "", "瘀血", "治瘀血，"⟩,
      ⟨.indication, "", "", "泄利", "泄利，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.indication, "", "", "鼠瘻", "鼠瘻，"⟩,
      ⟨.indication, "", "", "癓瘕", "癓瘕，"⟩,
      ⟨.indication, "", "", "結氣", "結氣。"⟩,
      ⟨.habitat, "", "", "山谷及南海", "生山谷及南海。"⟩]⟩,
    []⟩]

#guard rows.all Drug.wellFormed

theorem ordered : rows.map Drug.number = List.range' 216 8 ∧
    rows.map Drug.line = List.range' 689 8 3 := ⟨rfl, rfl⟩

theorem consistent : ∃ m, Fits rows m := ⟨_, compatible rows⟩

theorem magnetRecorded1 : has rows ⟨218, .main, "磁石", .habitat, "", "", "川谷及山陰"⟩ = true := by decide

theorem magnetRecorded1InModel : ∀ m, Fits rows m → m ⟨218, .main, "磁石", .habitat, "", "", "川谷及山陰"⟩ :=
  entails rows _ magnetRecorded1

theorem magnetRecorded2 : has rows ⟨218, .main, "磁石", .habitat, "有鐵處", "", "其陽"⟩ = true := by decide

theorem magnetRecorded2InModel : ∀ m, Fits rows m → m ⟨218, .main, "磁石", .habitat, "有鐵處", "", "其陽"⟩ :=
  entails rows _ magnetRecorded2

theorem magnetMissing1 : has rows ⟨218, .main, "磁石", .habitat, "", "", "其陽"⟩ = false := by decide

theorem magnetOpen1 :
    (∃ m, Fits rows m ∧ m ⟨218, .main, "磁石", .habitat, "", "", "其陽"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨218, .main, "磁石", .habitat, "", "", "其陽"⟩) :=
  blocked rows _ magnetMissing1

theorem magnetMissing2 : has rows ⟨218, .main, "磁石", .nature, "", "", "其陽"⟩ = false := by decide

theorem magnetOpen2 :
    (∃ m, Fits rows m ∧ m ⟨218, .main, "磁石", .nature, "", "", "其陽"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨218, .main, "磁石", .nature, "", "", "其陽"⟩) :=
  blocked rows _ magnetMissing2

theorem gypsumRecorded1 : has rows ⟨217, .main, "石膏", .taste, "", "", "辛"⟩ = true := by decide

theorem gypsumRecorded1InModel : ∀ m, Fits rows m → m ⟨217, .main, "石膏", .taste, "", "", "辛"⟩ :=
  entails rows _ gypsumRecorded1

theorem gypsumRecorded2 : has rows ⟨217, .main, "石膏", .nature, "", "", "微寒"⟩ = true := by decide

theorem gypsumRecorded2InModel : ∀ m, Fits rows m → m ⟨217, .main, "石膏", .nature, "", "", "微寒"⟩ :=
  entails rows _ gypsumRecorded2

theorem gypsumRecorded3 : has rows ⟨217, .main, "石膏", .habitat, "", "", "山谷"⟩ = true := by decide

theorem gypsumRecorded3InModel : ∀ m, Fits rows m → m ⟨217, .main, "石膏", .habitat, "", "", "山谷"⟩ :=
  entails rows _ gypsumRecorded3

theorem gypsumRecorded4 : has rows ⟨218, .main, "磁石", .nature, "", "", "寒"⟩ = true := by decide

theorem gypsumRecorded4InModel : ∀ m, Fits rows m → m ⟨218, .main, "磁石", .nature, "", "", "寒"⟩ :=
  entails rows _ gypsumRecorded4

theorem gypsumRecorded5 : has rows ⟨218, .main, "磁石", .alias, "", "", "玄石"⟩ = true := by decide

theorem gypsumRecorded5InModel : ∀ m, Fits rows m → m ⟨218, .main, "磁石", .alias, "", "", "玄石"⟩ :=
  entails rows _ gypsumRecorded5

theorem gypsumMissing1 : has rows ⟨217, .main, "石膏", .habitat, "有鐵處", "", "其陽"⟩ = false := by decide

theorem gypsumOpen1 :
    (∃ m, Fits rows m ∧ m ⟨217, .main, "石膏", .habitat, "有鐵處", "", "其陽"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨217, .main, "石膏", .habitat, "有鐵處", "", "其陽"⟩) :=
  blocked rows _ gypsumMissing1

def findings : List Finding := [
  table "BC216" rows [``consistent, ``ordered]
    "石硫黄的益肝明月原样存疑，不校作明目。磁石的有铁处、其阳按条件和产地区分，未解释阴阳的地理方向。",
  { id := "BC216.magnet"
    question := "磁石生其阳能否去掉有铁处？"
    evidence := [⟨"BC216", 696, "生川谷及山陰，有鐵處則生其陽"⟩]
    premises := ["则字连接环境条件与所在，其阳不作药性。"]
    result := "可查到川谷及山阴。有铁处限定下才列其阳，去掉条件或把其阳改为性都无据。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``magnetRecorded1InModel, ``magnetRecorded1, ``magnetRecorded2InModel, ``magnetRecorded2, ``magnetOpen1, ``magnetMissing1, ``magnetOpen2, ``magnetMissing2]
    data := Json.obj [("check1", checkClaim rows ⟨218, .main, "磁石", .habitat, "", "", "川谷及山陰"⟩), ("check2", checkClaim rows ⟨218, .main, "磁石", .habitat, "有鐵處", "", "其陽"⟩), ("check3", checkClaim rows ⟨218, .main, "磁石", .habitat, "", "", "其陽"⟩), ("check4", checkClaim rows ⟨218, .main, "磁石", .nature, "", "", "其陽"⟩)] },
  { id := "BC216.gypsum"
    question := "石膏与磁石的性、产地是否分别可查？"
    evidence := [⟨"BC216", 693, "石膏　味辛，微寒"⟩, ⟨"BC216", 693, "生山谷"⟩, ⟨"BC216", 696, "磁石　一名玄石。味辛，寒"⟩]
    premises := ["主条按题号相邻但各自起句。"]
    result := "石膏辛微寒，生山谷。磁石别名玄石，辛寒。不能给石膏补写磁石的环境限定。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``gypsumRecorded1InModel, ``gypsumRecorded1, ``gypsumRecorded2InModel, ``gypsumRecorded2, ``gypsumRecorded3InModel, ``gypsumRecorded3, ``gypsumRecorded4InModel, ``gypsumRecorded4, ``gypsumRecorded5InModel, ``gypsumRecorded5, ``gypsumOpen1, ``gypsumMissing1]
    data := Json.obj [("check1", checkClaim rows ⟨217, .main, "石膏", .taste, "", "", "辛"⟩), ("check2", checkClaim rows ⟨217, .main, "石膏", .nature, "", "", "微寒"⟩), ("check3", checkClaim rows ⟨217, .main, "石膏", .habitat, "", "", "山谷"⟩), ("check4", checkClaim rows ⟨218, .main, "磁石", .nature, "", "", "寒"⟩), ("check5", checkClaim rows ⟨218, .main, "磁石", .alias, "", "", "玄石"⟩), ("check6", checkClaim rows ⟨217, .main, "石膏", .habitat, "有鐵處", "", "其陽"⟩)] }]

end MedicalHarness.Studies.BC216
