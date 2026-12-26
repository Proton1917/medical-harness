import MedicalHarness.Studies.BCCore

namespace MedicalHarness.Studies.BC001
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.MateriaMedica
open MedicalHarness.Studies.BCCore

def rows : List Drug := [
  ⟨1, 42, "一", "菖蒲",
    "菖蒲　一名昌陽。味辛，溫，無毒。治風寒濕痹，欬逆上氣。開心孔，補五臟，通九竅，明耳目，出音聲。久服輕身，不忘，不迷惑，延年。生池澤。",
    ⟨.main, "菖蒲", [
      ⟨.name, "", "", "菖蒲", "菖蒲　"⟩,
      ⟨.alias, "", "", "昌陽", "一名昌陽。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "風寒濕痹", "治風寒濕痹，"⟩,
      ⟨.indication, "", "", "欬逆上氣", "欬逆上氣。"⟩,
      ⟨.effect, "", "開", "心孔", "開心孔，"⟩,
      ⟨.effect, "", "補", "五臟", "補五臟，"⟩,
      ⟨.effect, "", "通", "九竅", "通九竅，"⟩,
      ⟨.effect, "", "明", "耳目", "明耳目，"⟩,
      ⟨.effect, "", "出", "音聲", "出音聲。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "", "不忘", "不忘，"⟩,
      ⟨.effect, "久服", "", "不迷惑", "不迷惑，"⟩,
      ⟨.effect, "久服", "延", "年", "延年。"⟩,
      ⟨.habitat, "", "", "池澤", "生池澤。"⟩]⟩,
    []⟩,
  ⟨2, 45, "二", "菊花",
    "菊花　一名節華。味苦，平，無毒。治風頭頭眩，腫痛，目欲脫，淚出，皮膚死肌，惡風，濕痹。久服利血氣，輕身，耐老，延年。生川澤及田野。",
    ⟨.main, "菊花", [
      ⟨.name, "", "", "菊花", "菊花　"⟩,
      ⟨.alias, "", "", "節華", "一名節華。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "風頭頭眩", "治風頭頭眩，"⟩,
      ⟨.indication, "", "", "腫痛", "腫痛，"⟩,
      ⟨.indication, "", "", "目欲脫", "目欲脫，"⟩,
      ⟨.indication, "", "", "淚出", "淚出，"⟩,
      ⟨.indication, "", "", "皮膚死肌", "皮膚死肌，"⟩,
      ⟨.indication, "", "", "惡風", "惡風，"⟩,
      ⟨.indication, "", "", "濕痹", "濕痹。"⟩,
      ⟨.effect, "久服", "利", "血氣", "久服利血氣，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身，"⟩,
      ⟨.effect, "久服", "", "耐老", "耐老，"⟩,
      ⟨.effect, "久服", "延", "年", "延年。"⟩,
      ⟨.habitat, "", "", "川澤及田野", "生川澤及田野。"⟩]⟩,
    []⟩,
  ⟨3, 48, "三", "人參",
    "人參　一名人銜。一名鬼蓋。味甘，微寒。無毒。主補五臟，安精神，定魂魄，止驚悸，除邪氣，明目，開心益智。久服輕身，延年。生山谷。",
    ⟨.main, "人參", [
      ⟨.name, "", "", "人參", "人參　"⟩,
      ⟨.alias, "", "", "人銜", "一名人銜。"⟩,
      ⟨.alias, "", "", "鬼蓋", "一名鬼蓋。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "微寒", "微寒。"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "補", "五臟", "主補五臟，"⟩,
      ⟨.effect, "", "安", "精神", "安精神，"⟩,
      ⟨.effect, "", "定", "魂魄", "定魂魄，"⟩,
      ⟨.effect, "", "止", "驚悸", "止驚悸，"⟩,
      ⟨.effect, "", "除", "邪氣", "除邪氣，"⟩,
      ⟨.effect, "", "明", "目", "明目，"⟩,
      ⟨.effect, "", "", "開心益智", "開心益智。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "延", "年", "延年。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨4, 51, "四", "天門冬",
    "天門冬　一名顛勒。味苦，平。無毒。治諸暴風濕偏痹。強骨髓，殺三蟲，去伏屍。久服輕身，益氣，延年。生山谷。",
    ⟨.main, "天門冬", [
      ⟨.name, "", "", "天門冬", "天門冬　"⟩,
      ⟨.alias, "", "", "顛勒", "一名顛勒。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平。"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "諸暴風濕偏痹", "治諸暴風濕偏痹。"⟩,
      ⟨.effect, "", "強", "骨髓", "強骨髓，"⟩,
      ⟨.effect, "", "殺", "三蟲", "殺三蟲，"⟩,
      ⟨.effect, "", "去", "伏屍", "去伏屍。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "益", "氣", "益氣，"⟩,
      ⟨.effect, "久服", "延", "年", "延年。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨5, 54, "五", "甘草",
    "甘草　一名美草。一名蜜甘。味甘，平，無毒。治五臟六腑寒熱邪氣。堅筋骨，長肌肉。倍力，金瘡，尰，解毒。久服輕身，延年。",
    ⟨.main, "甘草", [
      ⟨.name, "", "", "甘草", "甘草　"⟩,
      ⟨.alias, "", "", "美草", "一名美草。"⟩,
      ⟨.alias, "", "", "蜜甘", "一名蜜甘。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "五臟六腑寒熱邪氣", "治五臟六腑寒熱邪氣。"⟩,
      ⟨.effect, "", "堅", "筋骨", "堅筋骨，"⟩,
      ⟨.effect, "", "長", "肌肉", "長肌肉。"⟩,
      ⟨.effect, "", "倍", "力", "倍力，"⟩,
      ⟨.indication, "", "", "金瘡", "金瘡，"⟩,
      ⟨.indication, "", "", "尰", "尰，"⟩,
      ⟨.effect, "", "解", "毒", "解毒。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "延", "年", "延年。"⟩]⟩,
    []⟩,
  ⟨6, 57, "六", "乾地黃",
    "乾地黃　一名地髓。味甘，寒，無毒。治折跌絕筋，傷中。逐血痹，填骨髓，長肌肉。作湯，除寒熱、積聚。除痹。生者，尤良。久服輕身，不老。生川澤。",
    ⟨.main, "乾地黃", [
      ⟨.name, "", "", "乾地黃", "乾地黃　"⟩,
      ⟨.alias, "", "", "地髓", "一名地髓。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "折跌絕筋", "治折跌絕筋，"⟩,
      ⟨.indication, "", "", "傷中", "傷中。"⟩,
      ⟨.effect, "", "逐", "血痹", "逐血痹，"⟩,
      ⟨.effect, "", "填", "骨髓", "填骨髓，"⟩,
      ⟨.effect, "", "長", "肌肉", "長肌肉。"⟩,
      ⟨.preparation, "", "", "作湯", "作湯，"⟩,
      ⟨.effect, "作湯", "除", "寒熱、積聚", "除寒熱、積聚。"⟩,
      ⟨.uncertain, "", "", "除痹", "除痹。"⟩]⟩,
    [⟨.state, "生者", [
      ⟨.name, "", "", "生者", "生者，"⟩,
      ⟨.description, "", "", "尤良", "尤良。"⟩]⟩,
    ⟨.context, "乾地黃", [
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "", "不老", "不老。"⟩]⟩,
    ⟨.context, "乾地黃", [
      ⟨.habitat, "", "", "川澤", "生川澤。"⟩]⟩]⟩,
  ⟨7, 60, "七", "朮",
    "朮　一名山薊。味苦，溫，無毒。治風寒濕痹，死肌，痙、疸。止汗，除熱，消食。作煎餌，久服輕身，延年，不饑。生山谷。",
    ⟨.main, "朮", [
      ⟨.name, "", "", "朮", "朮　"⟩,
      ⟨.alias, "", "", "山薊", "一名山薊。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "風寒濕痹", "治風寒濕痹，"⟩,
      ⟨.indication, "", "", "死肌", "死肌，"⟩,
      ⟨.indication, "", "", "痙、疸", "痙、疸。"⟩,
      ⟨.effect, "", "止", "汗", "止汗，"⟩,
      ⟨.effect, "", "除", "熱", "除熱，"⟩,
      ⟨.effect, "", "消", "食", "消食。"⟩,
      ⟨.preparation, "", "", "作煎餌", "作煎餌，"⟩,
      ⟨.effect, "作煎餌，久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "作煎餌，久服", "延", "年", "延年，"⟩,
      ⟨.effect, "作煎餌，久服", "", "不饑", "不饑。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨8, 63, "八", "菟絲子",
    "菟絲子　一名菟蘆。味辛，平，無毒。主續絕傷，補不足，益氣力，肥健。汁，去面䵟。久服明目，輕身，延年。生川澤田野，蔓延草木之上。",
    ⟨.main, "菟絲子", [
      ⟨.name, "", "", "菟絲子", "菟絲子　"⟩,
      ⟨.alias, "", "", "菟蘆", "一名菟蘆。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "續", "絕傷", "主續絕傷，"⟩,
      ⟨.effect, "", "補", "不足", "補不足，"⟩,
      ⟨.effect, "", "益", "氣力", "益氣力，"⟩,
      ⟨.effect, "", "", "肥健", "肥健。"⟩]⟩,
    [⟨.part, "汁", [
      ⟨.name, "", "", "汁", "汁，"⟩,
      ⟨.effect, "", "去", "面䵟", "去面䵟。"⟩]⟩,
    ⟨.context, "菟絲子", [
      ⟨.effect, "久服", "明", "目", "久服明目，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身，"⟩,
      ⟨.effect, "久服", "延", "年", "延年。"⟩]⟩,
    ⟨.context, "菟絲子", [
      ⟨.habitat, "", "", "川澤田野", "生川澤田野，"⟩]⟩,
    ⟨.context, "菟絲子", [
      ⟨.habitat, "", "", "蔓延草木之上", "蔓延草木之上。"⟩]⟩]⟩,
  ⟨9, 66, "九", "牛膝",
    "牛膝　一名百倍。味苦，平，無毒。治寒濕痿痹，四肢拘攣，膝痛不可屈伸。逐血氣，傷熱，火爛，墮胎。久服輕身，耐老。生川谷。",
    ⟨.main, "牛膝", [
      ⟨.name, "", "", "牛膝", "牛膝　"⟩,
      ⟨.alias, "", "", "百倍", "一名百倍。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "寒濕痿痹", "治寒濕痿痹，"⟩,
      ⟨.indication, "", "", "四肢拘攣", "四肢拘攣，"⟩,
      ⟨.indication, "", "", "膝痛不可屈伸", "膝痛不可屈伸。"⟩,
      ⟨.effect, "", "逐", "血氣", "逐血氣，"⟩,
      ⟨.uncertain, "", "", "傷熱", "傷熱，"⟩,
      ⟨.uncertain, "", "", "火爛", "火爛，"⟩,
      ⟨.effect, "", "墮", "胎", "墮胎。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "", "耐老", "耐老。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨10, 69, "十", "茺蔚子",
    "茺蔚子　一名益母，一名益明，一名大札。味辛，微溫，無毒。主明目，益精，除水氣。久服輕身。莖，治癮疹癢，可作浴湯。生海濱、池澤。",
    ⟨.main, "茺蔚子", [
      ⟨.name, "", "", "茺蔚子", "茺蔚子　"⟩,
      ⟨.alias, "", "", "益母", "一名益母，"⟩,
      ⟨.alias, "", "", "益明", "一名益明，"⟩,
      ⟨.alias, "", "", "大札", "一名大札。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "微溫", "微溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "明", "目", "主明目，"⟩,
      ⟨.effect, "", "益", "精", "益精，"⟩,
      ⟨.effect, "", "除", "水氣", "除水氣。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身。"⟩]⟩,
    [⟨.part, "莖", [
      ⟨.name, "", "", "莖", "莖，"⟩,
      ⟨.indication, "", "", "癮疹癢", "治癮疹癢，"⟩,
      ⟨.preparation, "", "", "可作浴湯", "可作浴湯。"⟩]⟩,
    ⟨.context, "茺蔚子", [
      ⟨.habitat, "", "", "海濱、池澤", "生海濱、池澤。"⟩]⟩]⟩]

#guard rows.all Drug.wellFormed

theorem ordered : rows.map Drug.number = List.range' 1 10 ∧
    rows.map Drug.line = List.range' 42 10 3 := ⟨rfl, rfl⟩

theorem consistent : ∃ m, Fits rows m := ⟨_, compatible rows⟩

theorem changpuRecorded1 : has rows ⟨1, .main, "菖蒲", .alias, "", "", "昌陽"⟩ = true := by decide

theorem changpuRecorded1InModel : ∀ m, Fits rows m → m ⟨1, .main, "菖蒲", .alias, "", "", "昌陽"⟩ :=
  entails rows _ changpuRecorded1

theorem changpuRecorded2 : has rows ⟨1, .main, "菖蒲", .taste, "", "", "辛"⟩ = true := by decide

theorem changpuRecorded2InModel : ∀ m, Fits rows m → m ⟨1, .main, "菖蒲", .taste, "", "", "辛"⟩ :=
  entails rows _ changpuRecorded2

theorem changpuRecorded3 : has rows ⟨1, .main, "菖蒲", .nature, "", "", "溫"⟩ = true := by decide

theorem changpuRecorded3InModel : ∀ m, Fits rows m → m ⟨1, .main, "菖蒲", .nature, "", "", "溫"⟩ :=
  entails rows _ changpuRecorded3

theorem changpuRecorded4 : has rows ⟨1, .main, "菖蒲", .toxicity, "", "", "無毒"⟩ = true := by decide

theorem changpuRecorded4InModel : ∀ m, Fits rows m → m ⟨1, .main, "菖蒲", .toxicity, "", "", "無毒"⟩ :=
  entails rows _ changpuRecorded4

theorem changpuRecorded5 : has rows ⟨1, .main, "菖蒲", .habitat, "", "", "池澤"⟩ = true := by decide

theorem changpuRecorded5InModel : ∀ m, Fits rows m → m ⟨1, .main, "菖蒲", .habitat, "", "", "池澤"⟩ :=
  entails rows _ changpuRecorded5

theorem changpuRecorded6 : has rows ⟨1, .main, "菖蒲", .effect, "久服", "", "輕身"⟩ = true := by decide

theorem changpuRecorded6InModel : ∀ m, Fits rows m → m ⟨1, .main, "菖蒲", .effect, "久服", "", "輕身"⟩ :=
  entails rows _ changpuRecorded6

theorem changpuRecorded7 : has rows ⟨1, .main, "菖蒲", .effect, "久服", "", "不忘"⟩ = true := by decide

theorem changpuRecorded7InModel : ∀ m, Fits rows m → m ⟨1, .main, "菖蒲", .effect, "久服", "", "不忘"⟩ :=
  entails rows _ changpuRecorded7

theorem changpuRecorded8 : has rows ⟨1, .main, "菖蒲", .effect, "久服", "", "不迷惑"⟩ = true := by decide

theorem changpuRecorded8InModel : ∀ m, Fits rows m → m ⟨1, .main, "菖蒲", .effect, "久服", "", "不迷惑"⟩ :=
  entails rows _ changpuRecorded8

theorem changpuRecorded9 : has rows ⟨1, .main, "菖蒲", .effect, "久服", "延", "年"⟩ = true := by decide

theorem changpuRecorded9InModel : ∀ m, Fits rows m → m ⟨1, .main, "菖蒲", .effect, "久服", "延", "年"⟩ :=
  entails rows _ changpuRecorded9

theorem changpuMissing1 : has rows ⟨1, .main, "菖蒲", .effect, "", "延", "年"⟩ = false := by decide

theorem changpuOpen1 :
    (∃ m, Fits rows m ∧ m ⟨1, .main, "菖蒲", .effect, "", "延", "年"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨1, .main, "菖蒲", .effect, "", "延", "年"⟩) :=
  blocked rows _ changpuMissing1

theorem punctuationRecorded1 : has rows ⟨3, .main, "人參", .taste, "", "", "甘"⟩ = true := by decide

theorem punctuationRecorded1InModel : ∀ m, Fits rows m → m ⟨3, .main, "人參", .taste, "", "", "甘"⟩ :=
  entails rows _ punctuationRecorded1

theorem punctuationRecorded2 : has rows ⟨3, .main, "人參", .nature, "", "", "微寒"⟩ = true := by decide

theorem punctuationRecorded2InModel : ∀ m, Fits rows m → m ⟨3, .main, "人參", .nature, "", "", "微寒"⟩ :=
  entails rows _ punctuationRecorded2

theorem punctuationRecorded3 : has rows ⟨3, .main, "人參", .toxicity, "", "", "無毒"⟩ = true := by decide

theorem punctuationRecorded3InModel : ∀ m, Fits rows m → m ⟨3, .main, "人參", .toxicity, "", "", "無毒"⟩ :=
  entails rows _ punctuationRecorded3

theorem punctuationRecorded4 : has rows ⟨4, .main, "天門冬", .taste, "", "", "苦"⟩ = true := by decide

theorem punctuationRecorded4InModel : ∀ m, Fits rows m → m ⟨4, .main, "天門冬", .taste, "", "", "苦"⟩ :=
  entails rows _ punctuationRecorded4

theorem punctuationRecorded5 : has rows ⟨4, .main, "天門冬", .nature, "", "", "平"⟩ = true := by decide

theorem punctuationRecorded5InModel : ∀ m, Fits rows m → m ⟨4, .main, "天門冬", .nature, "", "", "平"⟩ :=
  entails rows _ punctuationRecorded5

theorem punctuationRecorded6 : has rows ⟨4, .main, "天門冬", .toxicity, "", "", "無毒"⟩ = true := by decide

theorem punctuationRecorded6InModel : ∀ m, Fits rows m → m ⟨4, .main, "天門冬", .toxicity, "", "", "無毒"⟩ :=
  entails rows _ punctuationRecorded6

theorem stemRecorded1 : has rows ⟨10, .main, "茺蔚子", .alias, "", "", "益母"⟩ = true := by decide

theorem stemRecorded1InModel : ∀ m, Fits rows m → m ⟨10, .main, "茺蔚子", .alias, "", "", "益母"⟩ :=
  entails rows _ stemRecorded1

theorem stemRecorded2 : has rows ⟨10, .main, "茺蔚子", .alias, "", "", "益明"⟩ = true := by decide

theorem stemRecorded2InModel : ∀ m, Fits rows m → m ⟨10, .main, "茺蔚子", .alias, "", "", "益明"⟩ :=
  entails rows _ stemRecorded2

theorem stemRecorded3 : has rows ⟨10, .main, "茺蔚子", .alias, "", "", "大札"⟩ = true := by decide

theorem stemRecorded3InModel : ∀ m, Fits rows m → m ⟨10, .main, "茺蔚子", .alias, "", "", "大札"⟩ :=
  entails rows _ stemRecorded3

theorem stemRecorded4 : has rows ⟨10, .part, "莖", .indication, "", "", "癮疹癢"⟩ = true := by decide

theorem stemRecorded4InModel : ∀ m, Fits rows m → m ⟨10, .part, "莖", .indication, "", "", "癮疹癢"⟩ :=
  entails rows _ stemRecorded4

theorem stemRecorded5 : has rows ⟨10, .part, "莖", .preparation, "", "", "可作浴湯"⟩ = true := by decide

theorem stemRecorded5InModel : ∀ m, Fits rows m → m ⟨10, .part, "莖", .preparation, "", "", "可作浴湯"⟩ :=
  entails rows _ stemRecorded5

theorem stemMissing1 : has rows ⟨10, .main, "茺蔚子", .indication, "", "", "癮疹癢"⟩ = false := by decide

theorem stemOpen1 :
    (∃ m, Fits rows m ∧ m ⟨10, .main, "茺蔚子", .indication, "", "", "癮疹癢"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨10, .main, "茺蔚子", .indication, "", "", "癮疹癢"⟩) :=
  blocked rows _ stemMissing1

theorem stemMissing2 : has rows ⟨10, .main, "茺蔚子", .preparation, "", "", "可作浴湯"⟩ = false := by decide

theorem stemOpen2 :
    (∃ m, Fits rows m ∧ m ⟨10, .main, "茺蔚子", .preparation, "", "", "可作浴湯"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨10, .main, "茺蔚子", .preparation, "", "", "可作浴湯"⟩) :=
  blocked rows _ stemMissing2

def findings : List Finding := [
  table "BC001" rows [``consistent, ``ordered]
    "干地黄、菟丝子的后段久服句在生者、汁之后，暂留条内待定归属。术按作煎饵后久服连读。",
  { id := "BC001.changpu"
    question := "菖蒲有哪些明载属性？延年能否脱离久服来读？"
    evidence := [⟨"BC001", 43, "一名昌陽"⟩, ⟨"BC001", 43, "久服輕身，不忘，不迷惑，延年"⟩]
    premises := ["别名从一名句。久服统领本句四项，后面的产地另起。"]
    result := "昌阳是别名。辛、温、无毒与生池泽各有出处。久服的四项陈述均可检出，去掉久服后，延年不再由此条保证。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``changpuRecorded1InModel, ``changpuRecorded1, ``changpuRecorded2InModel, ``changpuRecorded2, ``changpuRecorded3InModel, ``changpuRecorded3, ``changpuRecorded4InModel, ``changpuRecorded4, ``changpuRecorded5InModel, ``changpuRecorded5, ``changpuRecorded6InModel, ``changpuRecorded6, ``changpuRecorded7InModel, ``changpuRecorded7, ``changpuRecorded8InModel, ``changpuRecorded8, ``changpuRecorded9InModel, ``changpuRecorded9, ``changpuOpen1, ``changpuMissing1]
    data := Json.obj [("check1", checkClaim rows ⟨1, .main, "菖蒲", .alias, "", "", "昌陽"⟩), ("check2", checkClaim rows ⟨1, .main, "菖蒲", .taste, "", "", "辛"⟩), ("check3", checkClaim rows ⟨1, .main, "菖蒲", .nature, "", "", "溫"⟩), ("check4", checkClaim rows ⟨1, .main, "菖蒲", .toxicity, "", "", "無毒"⟩), ("check5", checkClaim rows ⟨1, .main, "菖蒲", .habitat, "", "", "池澤"⟩), ("check6", checkClaim rows ⟨1, .main, "菖蒲", .effect, "久服", "", "輕身"⟩), ("check7", checkClaim rows ⟨1, .main, "菖蒲", .effect, "久服", "", "不忘"⟩), ("check8", checkClaim rows ⟨1, .main, "菖蒲", .effect, "久服", "", "不迷惑"⟩), ("check9", checkClaim rows ⟨1, .main, "菖蒲", .effect, "久服", "延", "年"⟩), ("check10", checkClaim rows ⟨1, .main, "菖蒲", .effect, "", "延", "年"⟩)] },
  { id := "BC001.punctuation"
    question := "人参另起一句的无毒是否仍属主药？"
    evidence := [⟨"BC001", 49, "味甘，微寒。無毒。"⟩, ⟨"BC001", 52, "味苦，平。無毒。"⟩]
    premises := ["在主药性味后未出现新主体，两条均将无毒接到本药。"]
    result := "人参与天门冬都有无毒，人参为甘、微寒，天门冬为苦、平。"
    status := .proved
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``punctuationRecorded1InModel, ``punctuationRecorded1, ``punctuationRecorded2InModel, ``punctuationRecorded2, ``punctuationRecorded3InModel, ``punctuationRecorded3, ``punctuationRecorded4InModel, ``punctuationRecorded4, ``punctuationRecorded5InModel, ``punctuationRecorded5, ``punctuationRecorded6InModel, ``punctuationRecorded6]
    data := Json.obj [("check1", checkClaim rows ⟨3, .main, "人參", .taste, "", "", "甘"⟩), ("check2", checkClaim rows ⟨3, .main, "人參", .nature, "", "", "微寒"⟩), ("check3", checkClaim rows ⟨3, .main, "人參", .toxicity, "", "", "無毒"⟩), ("check4", checkClaim rows ⟨4, .main, "天門冬", .taste, "", "", "苦"⟩), ("check5", checkClaim rows ⟨4, .main, "天門冬", .nature, "", "", "平"⟩), ("check6", checkClaim rows ⟨4, .main, "天門冬", .toxicity, "", "", "無毒"⟩)] },
  { id := "BC001.stem"
    question := "茺蔚子茎的主治与浴汤制法可以移给主药吗？"
    evidence := [⟨"BC001", 69, "十　茺蔚子"⟩, ⟨"BC001", 70, "莖，治癮疹癢，可作浴湯"⟩]
    premises := ["第十条保留原序号。三个一名归主药，茎另起主体。"]
    result := "茎可查到治瘾疹痒和可作浴汤，移到主药时两项都缺少依据。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``stemRecorded1InModel, ``stemRecorded1, ``stemRecorded2InModel, ``stemRecorded2, ``stemRecorded3InModel, ``stemRecorded3, ``stemRecorded4InModel, ``stemRecorded4, ``stemRecorded5InModel, ``stemRecorded5, ``stemOpen1, ``stemMissing1, ``stemOpen2, ``stemMissing2]
    data := Json.obj [("check1", checkClaim rows ⟨10, .main, "茺蔚子", .alias, "", "", "益母"⟩), ("check2", checkClaim rows ⟨10, .main, "茺蔚子", .alias, "", "", "益明"⟩), ("check3", checkClaim rows ⟨10, .main, "茺蔚子", .alias, "", "", "大札"⟩), ("check4", checkClaim rows ⟨10, .part, "莖", .indication, "", "", "癮疹癢"⟩), ("check5", checkClaim rows ⟨10, .part, "莖", .preparation, "", "", "可作浴湯"⟩), ("check6", checkClaim rows ⟨10, .main, "茺蔚子", .indication, "", "", "癮疹癢"⟩), ("check7", checkClaim rows ⟨10, .main, "茺蔚子", .preparation, "", "", "可作浴湯"⟩)] }]

end MedicalHarness.Studies.BC001
