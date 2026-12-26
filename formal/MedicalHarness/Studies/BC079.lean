import MedicalHarness.Studies.BCCore

namespace MedicalHarness.Studies.BC079
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.MateriaMedica
open MedicalHarness.Studies.BCCore

def rows : List Drug := [
  ⟨79, 276, "七十九", "橘柚",
    "橘柚　一名橘皮。味辛，溫，無毒。治胸中瘕熱，逆氣，利水穀。久服去口臭，下氣，通神明。生川谷。",
    ⟨.main, "橘柚", [
      ⟨.name, "", "", "橘柚", "橘柚　"⟩,
      ⟨.alias, "", "", "橘皮", "一名橘皮。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "胸中瘕熱", "治胸中瘕熱，"⟩,
      ⟨.indication, "", "", "逆氣", "逆氣，"⟩,
      ⟨.effect, "", "利", "水穀", "利水穀。"⟩,
      ⟨.effect, "久服", "去", "口臭", "久服去口臭，"⟩,
      ⟨.effect, "久服", "下", "氣", "下氣，"⟩,
      ⟨.effect, "久服", "通", "神明", "通神明。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨80, 279, "八十", "大棗",
    "大棗　味甘，平，無毒。治心腹邪氣，安中養脾，助十二經，平胃氣，通九竅，補少氣，少津液，身中不足，大驚，四肢重，和百藥。久服輕身，長年。葉，覆麻黃能令出汗。生平澤。",
    ⟨.main, "大棗", [
      ⟨.name, "", "", "大棗", "大棗　"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "心腹邪氣", "治心腹邪氣，"⟩,
      ⟨.effect, "", "", "安中養脾", "安中養脾，"⟩,
      ⟨.effect, "", "助", "十二經", "助十二經，"⟩,
      ⟨.effect, "", "平", "胃氣", "平胃氣，"⟩,
      ⟨.effect, "", "通", "九竅", "通九竅，"⟩,
      ⟨.effect, "", "補", "少氣", "補少氣，"⟩,
      ⟨.indication, "", "", "少津液", "少津液，"⟩,
      ⟨.indication, "", "", "身中不足", "身中不足，"⟩,
      ⟨.indication, "", "", "大驚", "大驚，"⟩,
      ⟨.indication, "", "", "四肢重", "四肢重，"⟩,
      ⟨.pairing, "", "", "和百藥", "和百藥。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "長", "年", "長年。"⟩]⟩,
    [⟨.part, "葉", [
      ⟨.name, "", "", "葉", "葉，"⟩,
      ⟨.pairing, "", "", "覆麻黃", "覆麻黃"⟩,
      ⟨.effect, "覆麻黃", "能令", "出汗", "能令出汗。"⟩]⟩,
    ⟨.context, "大棗", [
      ⟨.habitat, "", "", "平澤", "生平澤。"⟩]⟩]⟩,
  ⟨81, 282, "八十一", "葡萄",
    "葡萄　味甘，平，無毒。治筋骨濕痹，益氣，倍力，強志，令人肥健，耐饑，忍風寒。久食輕身，不老，延年。可作酒。生山谷。",
    ⟨.main, "葡萄", [
      ⟨.name, "", "", "葡萄", "葡萄　"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "筋骨濕痹", "治筋骨濕痹，"⟩,
      ⟨.effect, "", "益", "氣", "益氣，"⟩,
      ⟨.effect, "", "倍", "力", "倍力，"⟩,
      ⟨.effect, "", "強", "志", "強志，"⟩,
      ⟨.effect, "", "令人", "肥健", "令人肥健，"⟩,
      ⟨.effect, "", "", "耐饑", "耐饑，"⟩,
      ⟨.effect, "", "", "忍風寒", "忍風寒。"⟩,
      ⟨.effect, "久食", "", "輕身", "久食輕身，"⟩,
      ⟨.effect, "久食", "", "不老", "不老，"⟩,
      ⟨.effect, "久食", "延", "年", "延年。"⟩,
      ⟨.preparation, "", "", "可作酒", "可作酒。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨82, 285, "八十二", "蓬虆",
    "蓬虆　一名覆盆。味酸，平，無毒。主安五臟，益精氣，長陰令堅，強志，倍力，有子。久服輕身，不老。生平澤。",
    ⟨.main, "蓬虆", [
      ⟨.name, "", "", "蓬虆", "蓬虆　"⟩,
      ⟨.alias, "", "", "覆盆", "一名覆盆。"⟩,
      ⟨.taste, "", "", "酸", "味酸，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "安", "五臟", "主安五臟，"⟩,
      ⟨.effect, "", "益", "精氣", "益精氣，"⟩,
      ⟨.effect, "", "", "長陰令堅", "長陰令堅，"⟩,
      ⟨.effect, "", "強", "志", "強志，"⟩,
      ⟨.effect, "", "倍", "力", "倍力，"⟩,
      ⟨.effect, "", "", "有子", "有子。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "", "不老", "不老。"⟩,
      ⟨.habitat, "", "", "平澤", "生平澤。"⟩]⟩,
    []⟩,
  ⟨83, 288, "八十三", "藕實莖",
    "藕實莖　一名水芝。味甘，平，無毒。主補中，養神，益氣力，除百疾。久服輕身，耐老，不饑，延年。生池澤。",
    ⟨.main, "藕實莖", [
      ⟨.name, "", "", "藕實莖", "藕實莖　"⟩,
      ⟨.alias, "", "", "水芝", "一名水芝。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "補", "中", "主補中，"⟩,
      ⟨.effect, "", "養", "神", "養神，"⟩,
      ⟨.effect, "", "益", "氣力", "益氣力，"⟩,
      ⟨.effect, "", "除", "百疾", "除百疾。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "", "耐老", "耐老，"⟩,
      ⟨.effect, "久服", "", "不饑", "不饑，"⟩,
      ⟨.effect, "久服", "延", "年", "延年。"⟩,
      ⟨.habitat, "", "", "池澤", "生池澤。"⟩]⟩,
    []⟩,
  ⟨84, 291, "八十四", "雞頭實",
    "雞頭實　一名鴈喙實。味甘，平，無毒。治濕痹，腰脊膝痛，補中，除暴疾，益精氣，強志，令人耳目聰明。久服輕身，不饑，耐老，神仙。生池澤。",
    ⟨.main, "雞頭實", [
      ⟨.name, "", "", "雞頭實", "雞頭實　"⟩,
      ⟨.alias, "", "", "鴈喙實", "一名鴈喙實。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "濕痹", "治濕痹，"⟩,
      ⟨.indication, "", "", "腰脊膝痛", "腰脊膝痛，"⟩,
      ⟨.effect, "", "補", "中", "補中，"⟩,
      ⟨.effect, "", "除", "暴疾", "除暴疾，"⟩,
      ⟨.effect, "", "益", "精氣", "益精氣，"⟩,
      ⟨.effect, "", "強", "志", "強志，"⟩,
      ⟨.effect, "", "令人", "耳目聰明", "令人耳目聰明。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "", "不饑", "不饑，"⟩,
      ⟨.effect, "久服", "", "耐老", "耐老，"⟩,
      ⟨.effect, "久服", "", "神仙", "神仙。"⟩,
      ⟨.habitat, "", "", "池澤", "生池澤。"⟩]⟩,
    []⟩,
  ⟨85, 294, "八十五", "冬葵子",
    "冬葵子　味甘，寒，無毒。治五臟六腑寒熱，羸瘦，五癃，利小便。久服堅骨，長肌肉，輕身，延年。",
    ⟨.main, "冬葵子", [
      ⟨.name, "", "", "冬葵子", "冬葵子　"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "五臟六腑寒熱", "治五臟六腑寒熱，"⟩,
      ⟨.indication, "", "", "羸瘦", "羸瘦，"⟩,
      ⟨.indication, "", "", "五癃", "五癃，"⟩,
      ⟨.effect, "", "利", "小便", "利小便。"⟩,
      ⟨.effect, "久服", "堅", "骨", "久服堅骨，"⟩,
      ⟨.effect, "久服", "長", "肌肉", "長肌肉，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身，"⟩,
      ⟨.effect, "久服", "延", "年", "延年。"⟩]⟩,
    []⟩,
  ⟨86, 297, "八十六", "莧實",
    "莧實　一名馬莧。味甘，寒，無毒。治青盲，明目，除邪，利大小便，去寒熱。久服益氣力，不饑，輕身。生川澤及田中。",
    ⟨.main, "莧實", [
      ⟨.name, "", "", "莧實", "莧實　"⟩,
      ⟨.alias, "", "", "馬莧", "一名馬莧。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "青盲", "治青盲，"⟩,
      ⟨.effect, "", "明", "目", "明目，"⟩,
      ⟨.effect, "", "除", "邪", "除邪，"⟩,
      ⟨.effect, "", "利", "大小便", "利大小便，"⟩,
      ⟨.effect, "", "去", "寒熱", "去寒熱。"⟩,
      ⟨.effect, "久服", "益", "氣力", "久服益氣力，"⟩,
      ⟨.effect, "久服", "", "不饑", "不饑，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身。"⟩,
      ⟨.habitat, "", "", "川澤及田中", "生川澤及田中。"⟩]⟩,
    []⟩,
  ⟨87, 300, "八十七", "白瓜子",
    "白瓜子　一名水芝。味甘，平，無毒。主令人悅澤，好顏色，益氣，不饑。久服輕身，耐老。生平澤。",
    ⟨.main, "白瓜子", [
      ⟨.name, "", "", "白瓜子", "白瓜子　"⟩,
      ⟨.alias, "", "", "水芝", "一名水芝。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "令人", "悅澤", "主令人悅澤，"⟩,
      ⟨.effect, "", "", "好顏色", "好顏色，"⟩,
      ⟨.effect, "", "益", "氣", "益氣，"⟩,
      ⟨.effect, "", "", "不饑", "不饑。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "", "耐老", "耐老。"⟩,
      ⟨.habitat, "", "", "平澤", "生平澤。"⟩]⟩,
    []⟩,
  ⟨88, 303, "八十八", "苦菜",
    "苦菜　一名荼草，一名選。味苦，寒，無毒。治五臟邪氣，厭穀，胃痹。久服安心，益氣，聰察，少臥，輕身，耐老。生川谷、山陵、道傍。",
    ⟨.main, "苦菜", [
      ⟨.name, "", "", "苦菜", "苦菜　"⟩,
      ⟨.alias, "", "", "荼草", "一名荼草，"⟩,
      ⟨.alias, "", "", "選", "一名選。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "五臟邪氣", "治五臟邪氣，"⟩,
      ⟨.indication, "", "", "厭穀", "厭穀，"⟩,
      ⟨.indication, "", "", "胃痹", "胃痹。"⟩,
      ⟨.effect, "久服", "安", "心", "久服安心，"⟩,
      ⟨.effect, "久服", "益", "氣", "益氣，"⟩,
      ⟨.effect, "久服", "", "聰察", "聰察，"⟩,
      ⟨.effect, "久服", "", "少臥", "少臥，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身，"⟩,
      ⟨.effect, "久服", "", "耐老", "耐老。"⟩,
      ⟨.habitat, "", "", "川谷、山陵、道傍", "生川谷、山陵、道傍。"⟩]⟩,
    []⟩,
  ⟨89, 306, "八十九", "胡麻",
    "胡麻　一名巨勝，一名鴻藏。味甘，平，無毒。治傷中虛羸，補五內，益氣力，長肌肉，填髓腦。久服輕身，不老。生川澤。葉，名青蘘。味甘，寒，無毒。主五臟邪氣，風寒濕痹，益氣，補腦髓，堅筋骨。久服耳目聰明，不饑，不老，增壽，生川谷。",
    ⟨.main, "胡麻", [
      ⟨.name, "", "", "胡麻", "胡麻　"⟩,
      ⟨.alias, "", "", "巨勝", "一名巨勝，"⟩,
      ⟨.alias, "", "", "鴻藏", "一名鴻藏。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "傷中虛羸", "治傷中虛羸，"⟩,
      ⟨.effect, "", "補", "五內", "補五內，"⟩,
      ⟨.effect, "", "益", "氣力", "益氣力，"⟩,
      ⟨.effect, "", "長", "肌肉", "長肌肉，"⟩,
      ⟨.effect, "", "填", "髓腦", "填髓腦。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "", "不老", "不老。"⟩,
      ⟨.habitat, "", "", "川澤", "生川澤。"⟩]⟩,
    [⟨.part, "葉", [
      ⟨.name, "", "", "葉", "葉，"⟩,
      ⟨.alias, "", "", "青蘘", "名青蘘。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "五臟邪氣", "主五臟邪氣，"⟩,
      ⟨.indication, "", "", "風寒濕痹", "風寒濕痹，"⟩,
      ⟨.effect, "", "益", "氣", "益氣，"⟩,
      ⟨.effect, "", "補", "腦髓", "補腦髓，"⟩,
      ⟨.effect, "", "堅", "筋骨", "堅筋骨。"⟩,
      ⟨.effect, "久服", "", "耳目聰明", "久服耳目聰明，"⟩,
      ⟨.effect, "久服", "", "不饑", "不饑，"⟩,
      ⟨.effect, "久服", "", "不老", "不老，"⟩,
      ⟨.effect, "久服", "增", "壽", "增壽，"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩]⟩]

#guard rows.all Drug.wellFormed

theorem ordered : rows.map Drug.number = List.range' 79 11 ∧
    rows.map Drug.line = List.range' 276 11 3 := ⟨rfl, rfl⟩

theorem consistent : ∃ m, Fits rows m := ⟨_, compatible rows⟩

theorem sesameRecorded1 : has rows ⟨89, .part, "葉", .alias, "", "", "青蘘"⟩ = true := by decide

theorem sesameRecorded1InModel : ∀ m, Fits rows m → m ⟨89, .part, "葉", .alias, "", "", "青蘘"⟩ :=
  entails rows _ sesameRecorded1

theorem sesameRecorded2 : has rows ⟨89, .part, "葉", .nature, "", "", "寒"⟩ = true := by decide

theorem sesameRecorded2InModel : ∀ m, Fits rows m → m ⟨89, .part, "葉", .nature, "", "", "寒"⟩ :=
  entails rows _ sesameRecorded2

theorem sesameRecorded3 : has rows ⟨89, .main, "胡麻", .alias, "", "", "巨勝"⟩ = true := by decide

theorem sesameRecorded3InModel : ∀ m, Fits rows m → m ⟨89, .main, "胡麻", .alias, "", "", "巨勝"⟩ :=
  entails rows _ sesameRecorded3

theorem sesameRecorded4 : has rows ⟨89, .main, "胡麻", .nature, "", "", "平"⟩ = true := by decide

theorem sesameRecorded4InModel : ∀ m, Fits rows m → m ⟨89, .main, "胡麻", .nature, "", "", "平"⟩ :=
  entails rows _ sesameRecorded4

theorem sesameMissing1 : has rows ⟨89, .main, "胡麻", .alias, "", "", "青蘘"⟩ = false := by decide

theorem sesameOpen1 :
    (∃ m, Fits rows m ∧ m ⟨89, .main, "胡麻", .alias, "", "", "青蘘"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨89, .main, "胡麻", .alias, "", "", "青蘘"⟩) :=
  blocked rows _ sesameMissing1

theorem sesameMissing2 : has rows ⟨89, .main, "胡麻", .nature, "", "", "寒"⟩ = false := by decide

theorem sesameOpen2 :
    (∃ m, Fits rows m ∧ m ⟨89, .main, "胡麻", .nature, "", "", "寒"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨89, .main, "胡麻", .nature, "", "", "寒"⟩) :=
  blocked rows _ sesameMissing2

theorem jujubeRecorded1 : has rows ⟨80, .part, "葉", .pairing, "", "", "覆麻黃"⟩ = true := by decide

theorem jujubeRecorded1InModel : ∀ m, Fits rows m → m ⟨80, .part, "葉", .pairing, "", "", "覆麻黃"⟩ :=
  entails rows _ jujubeRecorded1

theorem jujubeRecorded2 : has rows ⟨80, .part, "葉", .effect, "覆麻黃", "能令", "出汗"⟩ = true := by decide

theorem jujubeRecorded2InModel : ∀ m, Fits rows m → m ⟨80, .part, "葉", .effect, "覆麻黃", "能令", "出汗"⟩ :=
  entails rows _ jujubeRecorded2

theorem jujubeMissing1 : has rows ⟨80, .part, "葉", .effect, "", "能令", "出汗"⟩ = false := by decide

theorem jujubeOpen1 :
    (∃ m, Fits rows m ∧ m ⟨80, .part, "葉", .effect, "", "能令", "出汗"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨80, .part, "葉", .effect, "", "能令", "出汗"⟩) :=
  blocked rows _ jujubeMissing1

theorem jujubeMissing2 : has rows ⟨80, .main, "大棗", .effect, "", "能令", "出汗"⟩ = false := by decide

theorem jujubeOpen2 :
    (∃ m, Fits rows m ∧ m ⟨80, .main, "大棗", .effect, "", "能令", "出汗"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨80, .main, "大棗", .effect, "", "能令", "出汗"⟩) :=
  blocked rows _ jujubeMissing2

def findings : List Finding := [
  table "BC079" rows [``consistent, ``ordered]
    "藕实茎仍为一个题名。胡麻叶在目录括注与正文的名字不尽相同，按各自出处保留。大枣叶覆麻黄不省略配伍。",
  { id := "BC079.sesame"
    question := "胡麻叶名和性味能否覆盖主药？"
    evidence := [⟨"BC079", 307, "葉，名青蘘。味甘，寒，無毒"⟩, ⟨"BC079", 307, "一名巨勝，一名鴻藏。味甘，平，無毒"⟩]
    premises := ["正文叶名按名青蘘读。前后分属两主体。"]
    result := "胡麻主药平，叶寒。青蘘为叶名，不据此另加主药别名。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``sesameRecorded1InModel, ``sesameRecorded1, ``sesameRecorded2InModel, ``sesameRecorded2, ``sesameRecorded3InModel, ``sesameRecorded3, ``sesameRecorded4InModel, ``sesameRecorded4, ``sesameOpen1, ``sesameMissing1, ``sesameOpen2, ``sesameMissing2]
    data := Json.obj [("check1", checkClaim rows ⟨89, .part, "葉", .alias, "", "", "青蘘"⟩), ("check2", checkClaim rows ⟨89, .part, "葉", .nature, "", "", "寒"⟩), ("check3", checkClaim rows ⟨89, .main, "胡麻", .alias, "", "", "巨勝"⟩), ("check4", checkClaim rows ⟨89, .main, "胡麻", .nature, "", "", "平"⟩), ("check5", checkClaim rows ⟨89, .main, "胡麻", .alias, "", "", "青蘘"⟩), ("check6", checkClaim rows ⟨89, .main, "胡麻", .nature, "", "", "寒"⟩)] },
  { id := "BC079.jujube"
    question := "大枣的叶与麻黄的关系可以删去吗？"
    evidence := [⟨"BC079", 280, "葉，覆麻黃能令出汗"⟩]
    premises := ["覆麻黄作能令出汗的限定。"]
    result := "仅在大枣叶、覆麻黄两项限定下有此记录。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``jujubeRecorded1InModel, ``jujubeRecorded1, ``jujubeRecorded2InModel, ``jujubeRecorded2, ``jujubeOpen1, ``jujubeMissing1, ``jujubeOpen2, ``jujubeMissing2]
    data := Json.obj [("check1", checkClaim rows ⟨80, .part, "葉", .pairing, "", "", "覆麻黃"⟩), ("check2", checkClaim rows ⟨80, .part, "葉", .effect, "覆麻黃", "能令", "出汗"⟩), ("check3", checkClaim rows ⟨80, .part, "葉", .effect, "", "能令", "出汗"⟩), ("check4", checkClaim rows ⟨80, .main, "大棗", .effect, "", "能令", "出汗"⟩)] }]

end MedicalHarness.Studies.BC079
