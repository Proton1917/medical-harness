import MedicalHarness.Studies.BCCore

namespace MedicalHarness.Studies.BC111
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.MateriaMedica
open MedicalHarness.Studies.BCCore

def rows : List Drug := [
  ⟨111, 372, "一一一", "龍骨",
    "龍骨　味甘，平，無毒。治心腹鬼疰，精物老魅，欬逆泄利膿血，女子漏下，癥瘕堅結，小兒熱氣驚癇。龍齒，平。治小兒、大人驚癇，癲疾，狂走，心下結氣，不能喘息，諸痙，殺精物。久服輕身，通神明，延年。生川谷及巖水岸土穴中死龍處。",
    ⟨.main, "龍骨", [
      ⟨.name, "", "", "龍骨", "龍骨　"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "心腹鬼疰", "治心腹鬼疰，"⟩,
      ⟨.indication, "", "", "精物老魅", "精物老魅，"⟩,
      ⟨.indication, "", "", "欬逆泄利膿血", "欬逆泄利膿血，"⟩,
      ⟨.indication, "", "", "女子漏下", "女子漏下，"⟩,
      ⟨.indication, "", "", "癥瘕堅結", "癥瘕堅結，"⟩,
      ⟨.indication, "", "", "小兒熱氣驚癇", "小兒熱氣驚癇。"⟩]⟩,
    [⟨.added, "龍齒", [
      ⟨.name, "", "", "龍齒", "龍齒，"⟩,
      ⟨.nature, "", "", "平", "平。"⟩,
      ⟨.indication, "", "", "小兒、大人驚癇", "治小兒、大人驚癇，"⟩,
      ⟨.indication, "", "", "癲疾", "癲疾，"⟩,
      ⟨.indication, "", "", "狂走", "狂走，"⟩,
      ⟨.indication, "", "", "心下結氣", "心下結氣，"⟩,
      ⟨.indication, "", "", "不能喘息", "不能喘息，"⟩,
      ⟨.indication, "", "", "諸痙", "諸痙，"⟩,
      ⟨.effect, "", "殺", "精物", "殺精物。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "通", "神明", "通神明，"⟩,
      ⟨.effect, "久服", "延", "年", "延年。"⟩]⟩,
    ⟨.context, "龍骨", [
      ⟨.habitat, "", "", "川谷及巖水岸土穴中死龍處", "生川谷及巖水岸土穴中死龍處。"⟩]⟩]⟩,
  ⟨112, 375, "一一二", "熊脂",
    "熊脂　一名熊白。味甘，微寒，無毒。治風痹不仁，筋急，五臟腹中積聚，寒熱，羸瘦，頭瘍，白禿，面䵟皰。久服強志，不饑，輕身，生山谷。",
    ⟨.main, "熊脂", [
      ⟨.name, "", "", "熊脂", "熊脂　"⟩,
      ⟨.alias, "", "", "熊白", "一名熊白。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "微寒", "微寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "風痹不仁", "治風痹不仁，"⟩,
      ⟨.indication, "", "", "筋急", "筋急，"⟩,
      ⟨.indication, "", "", "五臟腹中積聚", "五臟腹中積聚，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.indication, "", "", "羸瘦", "羸瘦，"⟩,
      ⟨.indication, "", "", "頭瘍", "頭瘍，"⟩,
      ⟨.indication, "", "", "白禿", "白禿，"⟩,
      ⟨.indication, "", "", "面䵟皰", "面䵟皰。"⟩,
      ⟨.effect, "久服", "強", "志", "久服強志，"⟩,
      ⟨.effect, "久服", "", "不饑", "不饑，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身，"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨113, 378, "一一三", "白膠",
    "白膠　一名鹿角膠。味甘，平，無毒。治傷中，勞絕，腰痛，羸瘦，補中益氣，婦人血閉，無子，止痛，安胎，久服輕身，延年。",
    ⟨.main, "白膠", [
      ⟨.name, "", "", "白膠", "白膠　"⟩,
      ⟨.alias, "", "", "鹿角膠", "一名鹿角膠。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "傷中", "治傷中，"⟩,
      ⟨.indication, "", "", "勞絕", "勞絕，"⟩,
      ⟨.indication, "", "", "腰痛", "腰痛，"⟩,
      ⟨.indication, "", "", "羸瘦", "羸瘦，"⟩,
      ⟨.effect, "", "", "補中益氣", "補中益氣，"⟩,
      ⟨.indication, "", "", "婦人血閉", "婦人血閉，"⟩,
      ⟨.indication, "", "", "無子", "無子，"⟩,
      ⟨.effect, "", "止", "痛", "止痛，"⟩,
      ⟨.effect, "", "安", "胎", "安胎，"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "延", "年", "延年。"⟩]⟩,
    []⟩,
  ⟨114, 381, "一一四", "阿膠",
    "阿膠　一名傅致膠。味甘，平，無毒。治心腹內崩，勞極，洒洒如瘧狀，腰腹痛，四肢酸疼，女子下血，安胎。久服輕身，益氣。",
    ⟨.main, "阿膠", [
      ⟨.name, "", "", "阿膠", "阿膠　"⟩,
      ⟨.alias, "", "", "傅致膠", "一名傅致膠。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "心腹內崩", "治心腹內崩，"⟩,
      ⟨.indication, "", "", "勞極", "勞極，"⟩,
      ⟨.indication, "", "", "洒洒如瘧狀", "洒洒如瘧狀，"⟩,
      ⟨.indication, "", "", "腰腹痛", "腰腹痛，"⟩,
      ⟨.indication, "", "", "四肢酸疼", "四肢酸疼，"⟩,
      ⟨.indication, "", "", "女子下血", "女子下血，"⟩,
      ⟨.effect, "", "安", "胎", "安胎。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "益", "氣", "益氣。"⟩]⟩,
    []⟩,
  ⟨115, 384, "一一五", "丹雄雞",
    "丹雄雞　一名載丹。味甘，微溫，無毒。治女人崩中，漏下，赤白沃。補虛，溫中，止血，通神，殺毒，辟不祥。頭，主殺鬼。東門上者尤良。肪，治耳聾。腸，治遺溺。肶胵裡黃皮。治泄利。屎白。治消渴，傷寒，寒熱。黑雌雞，治風寒濕痹，溫，五緩，六急，安胎。翮羽，主下血閉。雞子，主除熱，火瘡，癇，痙。可作琥珀神物。雞白蠹，能肥豬。生平澤。",
    ⟨.main, "丹雄雞", [
      ⟨.name, "", "", "丹雄雞", "丹雄雞　"⟩,
      ⟨.alias, "", "", "載丹", "一名載丹。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "微溫", "微溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "女人崩中", "治女人崩中，"⟩,
      ⟨.indication, "", "", "漏下", "漏下，"⟩,
      ⟨.indication, "", "", "赤白沃", "赤白沃。"⟩,
      ⟨.effect, "", "補", "虛", "補虛，"⟩,
      ⟨.effect, "", "溫", "中", "溫中，"⟩,
      ⟨.effect, "", "止", "血", "止血，"⟩,
      ⟨.effect, "", "通", "神", "通神，"⟩,
      ⟨.effect, "", "殺", "毒", "殺毒，"⟩,
      ⟨.effect, "", "辟", "不祥", "辟不祥。"⟩]⟩,
    [⟨.part, "頭", [
      ⟨.name, "", "", "頭", "頭，"⟩,
      ⟨.effect, "", "殺", "鬼", "主殺鬼。"⟩,
      ⟨.description, "東門上者", "", "尤良", "東門上者尤良。"⟩]⟩,
    ⟨.part, "肪", [
      ⟨.name, "", "", "肪", "肪，"⟩,
      ⟨.indication, "", "", "耳聾", "治耳聾。"⟩]⟩,
    ⟨.part, "腸", [
      ⟨.name, "", "", "腸", "腸，"⟩,
      ⟨.indication, "", "", "遺溺", "治遺溺。"⟩]⟩,
    ⟨.part, "肶胵裡黃皮", [
      ⟨.name, "", "", "肶胵裡黃皮", "肶胵裡黃皮。"⟩,
      ⟨.indication, "", "", "泄利", "治泄利。"⟩]⟩,
    ⟨.part, "屎白", [
      ⟨.name, "", "", "屎白", "屎白。"⟩,
      ⟨.indication, "", "", "消渴", "治消渴，"⟩,
      ⟨.indication, "", "", "傷寒", "傷寒，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱。"⟩]⟩,
    ⟨.added, "黑雌雞", [
      ⟨.name, "", "", "黑雌雞", "黑雌雞，"⟩,
      ⟨.indication, "", "", "風寒濕痹", "治風寒濕痹，"⟩,
      ⟨.uncertain, "", "", "溫", "溫，"⟩,
      ⟨.indication, "", "", "五緩", "五緩，"⟩,
      ⟨.indication, "", "", "六急", "六急，"⟩,
      ⟨.effect, "", "安", "胎", "安胎。"⟩]⟩,
    ⟨.part, "翮羽", [
      ⟨.name, "", "", "翮羽", "翮羽，"⟩,
      ⟨.effect, "", "下", "血閉", "主下血閉。"⟩]⟩,
    ⟨.added, "雞子", [
      ⟨.name, "", "", "雞子", "雞子，"⟩,
      ⟨.effect, "", "除", "熱", "主除熱，"⟩,
      ⟨.indication, "", "", "火瘡", "火瘡，"⟩,
      ⟨.indication, "", "", "癇", "癇，"⟩,
      ⟨.indication, "", "", "痙", "痙。"⟩,
      ⟨.description, "", "", "可作琥珀神物", "可作琥珀神物。"⟩]⟩,
    ⟨.added, "雞白蠹", [
      ⟨.name, "", "", "雞白蠹", "雞白蠹，"⟩,
      ⟨.effect, "", "", "能肥豬", "能肥豬。"⟩]⟩,
    ⟨.context, "丹雄雞", [
      ⟨.habitat, "", "", "平澤", "生平澤。"⟩]⟩]⟩,
  ⟨116, 387, "一一六", "鴈肪",
    "鴈肪　一名鶩肪。味甘，平，無毒。治風攣拘急，偏枯，氣不通利。肉，味甘，平，無毒。久服長毛髮鬚眉，益氣，不饑，輕身，耐老。生池澤。",
    ⟨.main, "鴈肪", [
      ⟨.name, "", "", "鴈肪", "鴈肪　"⟩,
      ⟨.alias, "", "", "鶩肪", "一名鶩肪。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "風攣拘急", "治風攣拘急，"⟩,
      ⟨.indication, "", "", "偏枯", "偏枯，"⟩,
      ⟨.indication, "", "", "氣不通利", "氣不通利。"⟩]⟩,
    [⟨.part, "肉", [
      ⟨.name, "", "", "肉", "肉，"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "久服", "長", "毛髮鬚眉", "久服長毛髮鬚眉，"⟩,
      ⟨.effect, "久服", "益", "氣", "益氣，"⟩,
      ⟨.effect, "久服", "", "不饑", "不饑，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身，"⟩,
      ⟨.effect, "久服", "", "耐老", "耐老。"⟩]⟩,
    ⟨.context, "鴈肪", [
      ⟨.habitat, "", "", "池澤", "生池澤。"⟩]⟩]⟩,
  ⟨117, 390, "一一七", "石蜜",
    "石蜜　一名石飴。味甘，平，無毒。治心腹邪氣，諸驚，癇，痙，安五臟，諸不足，益氣補中，止痛，解毒，除眾病，和百藥。久服強志，輕身，不饑，不老。生山谷及諸山石中。",
    ⟨.main, "石蜜", [
      ⟨.name, "", "", "石蜜", "石蜜　"⟩,
      ⟨.alias, "", "", "石飴", "一名石飴。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "心腹邪氣", "治心腹邪氣，"⟩,
      ⟨.indication, "", "", "諸驚", "諸驚，"⟩,
      ⟨.indication, "", "", "癇", "癇，"⟩,
      ⟨.indication, "", "", "痙", "痙，"⟩,
      ⟨.effect, "", "安", "五臟", "安五臟，"⟩,
      ⟨.indication, "", "", "諸不足", "諸不足，"⟩,
      ⟨.effect, "", "", "益氣補中", "益氣補中，"⟩,
      ⟨.effect, "", "止", "痛", "止痛，"⟩,
      ⟨.effect, "", "解", "毒", "解毒，"⟩,
      ⟨.effect, "", "除", "眾病", "除眾病，"⟩,
      ⟨.pairing, "", "", "和百藥", "和百藥。"⟩,
      ⟨.effect, "久服", "強", "志", "久服強志，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身，"⟩,
      ⟨.effect, "久服", "", "不饑", "不饑，"⟩,
      ⟨.effect, "久服", "", "不老", "不老。"⟩,
      ⟨.habitat, "", "", "山谷及諸山石中", "生山谷及諸山石中。"⟩]⟩,
    []⟩,
  ⟨118, 393, "一一八", "蜂子",
    "蜂子　一名蜚零。味甘，平，無毒。治風頭，除蠱毒，補虛羸，傷中。久服令人光澤，好顏色，不老。大黃蜂子，主心腹脹滿痛，輕身，益氣。土蜂子，平。治癰腫。生山谷。",
    ⟨.main, "蜂子", [
      ⟨.name, "", "", "蜂子", "蜂子　"⟩,
      ⟨.alias, "", "", "蜚零", "一名蜚零。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "風頭", "治風頭，"⟩,
      ⟨.effect, "", "除", "蠱毒", "除蠱毒，"⟩,
      ⟨.effect, "", "補", "虛羸", "補虛羸，"⟩,
      ⟨.indication, "", "", "傷中", "傷中。"⟩,
      ⟨.effect, "久服", "令人", "光澤", "久服令人光澤，"⟩,
      ⟨.effect, "久服", "", "好顏色", "好顏色，"⟩,
      ⟨.effect, "久服", "", "不老", "不老。"⟩]⟩,
    [⟨.added, "大黃蜂子", [
      ⟨.name, "", "", "大黃蜂子", "大黃蜂子，"⟩,
      ⟨.indication, "", "", "心腹脹滿痛", "主心腹脹滿痛，"⟩,
      ⟨.effect, "", "", "輕身", "輕身，"⟩,
      ⟨.effect, "", "益", "氣", "益氣。"⟩]⟩,
    ⟨.added, "土蜂子", [
      ⟨.name, "", "", "土蜂子", "土蜂子，"⟩,
      ⟨.nature, "", "", "平", "平。"⟩,
      ⟨.indication, "", "", "癰腫", "治癰腫。"⟩]⟩,
    ⟨.context, "蜂子", [
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩]⟩,
  ⟨119, 396, "一一九", "蜜蠟",
    "蜜蠟　味甘，微溫，無毒。治下利膿血，補中，續絕傷，金瘡，益氣，不饑，耐老。生山谷蜜房、木石間。",
    ⟨.main, "蜜蠟", [
      ⟨.name, "", "", "蜜蠟", "蜜蠟　"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "微溫", "微溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "下利膿血", "治下利膿血，"⟩,
      ⟨.effect, "", "補", "中", "補中，"⟩,
      ⟨.effect, "", "續", "絕傷", "續絕傷，"⟩,
      ⟨.indication, "", "", "金瘡", "金瘡，"⟩,
      ⟨.effect, "", "益", "氣", "益氣，"⟩,
      ⟨.effect, "", "", "不饑", "不饑，"⟩,
      ⟨.effect, "", "", "耐老", "耐老。"⟩,
      ⟨.habitat, "", "", "山谷蜜房、木石間", "生山谷蜜房、木石間。"⟩]⟩,
    []⟩,
  ⟨120, 399, "一二〇", "牡蠣",
    "牡蠣　一名蠣蛤。味鹹，平，無毒。治傷寒寒熱、溫瘧洒洒，驚恚怒氣除拘緩，鼠瘻，女子帶下赤白。久服強骨節，殺鬼，延年。生東海池澤。",
    ⟨.main, "牡蠣", [
      ⟨.name, "", "", "牡蠣", "牡蠣　"⟩,
      ⟨.alias, "", "", "蠣蛤", "一名蠣蛤。"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "傷寒寒熱、溫瘧洒洒", "治傷寒寒熱、溫瘧洒洒，"⟩,
      ⟨.indication, "", "", "驚恚怒氣", "驚恚怒氣"⟩,
      ⟨.effect, "", "除", "拘緩", "除拘緩，"⟩,
      ⟨.indication, "", "", "鼠瘻", "鼠瘻，"⟩,
      ⟨.indication, "", "", "女子帶下赤白", "女子帶下赤白。"⟩,
      ⟨.effect, "久服", "強", "骨節", "久服強骨節，"⟩,
      ⟨.effect, "久服", "殺", "鬼", "殺鬼，"⟩,
      ⟨.effect, "久服", "延", "年", "延年。"⟩,
      ⟨.habitat, "", "", "東海池澤", "生東海池澤。"⟩]⟩,
    []⟩]

#guard rows.all Drug.wellFormed

theorem ordered : rows.map Drug.number = List.range' 111 10 ∧
    rows.map Drug.line = List.range' 372 10 3 := ⟨rfl, rfl⟩

theorem consistent : ∃ m, Fits rows m := ⟨_, compatible rows⟩

theorem dragonRecorded1 : has rows ⟨111, .main, "龍骨", .taste, "", "", "甘"⟩ = true := by decide

theorem dragonRecorded1InModel : ∀ m, Fits rows m → m ⟨111, .main, "龍骨", .taste, "", "", "甘"⟩ :=
  entails rows _ dragonRecorded1

theorem dragonRecorded2 : has rows ⟨111, .added, "龍齒", .nature, "", "", "平"⟩ = true := by decide

theorem dragonRecorded2InModel : ∀ m, Fits rows m → m ⟨111, .added, "龍齒", .nature, "", "", "平"⟩ :=
  entails rows _ dragonRecorded2

theorem dragonRecorded3 : has rows ⟨111, .added, "龍齒", .indication, "", "", "小兒、大人驚癇"⟩ = true := by decide

theorem dragonRecorded3InModel : ∀ m, Fits rows m → m ⟨111, .added, "龍齒", .indication, "", "", "小兒、大人驚癇"⟩ :=
  entails rows _ dragonRecorded3

theorem dragonMissing1 : has rows ⟨111, .added, "龍齒", .taste, "", "", "甘"⟩ = false := by decide

theorem dragonOpen1 :
    (∃ m, Fits rows m ∧ m ⟨111, .added, "龍齒", .taste, "", "", "甘"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨111, .added, "龍齒", .taste, "", "", "甘"⟩) :=
  blocked rows _ dragonMissing1

theorem dragonMissing2 : has rows ⟨111, .added, "龍齒", .toxicity, "", "", "無毒"⟩ = false := by decide

theorem dragonOpen2 :
    (∃ m, Fits rows m ∧ m ⟨111, .added, "龍齒", .toxicity, "", "", "無毒"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨111, .added, "龍齒", .toxicity, "", "", "無毒"⟩) :=
  blocked rows _ dragonMissing2

theorem beeRecorded1 : has rows ⟨118, .added, "大黃蜂子", .indication, "", "", "心腹脹滿痛"⟩ = true := by decide

theorem beeRecorded1InModel : ∀ m, Fits rows m → m ⟨118, .added, "大黃蜂子", .indication, "", "", "心腹脹滿痛"⟩ :=
  entails rows _ beeRecorded1

theorem beeRecorded2 : has rows ⟨118, .added, "土蜂子", .nature, "", "", "平"⟩ = true := by decide

theorem beeRecorded2InModel : ∀ m, Fits rows m → m ⟨118, .added, "土蜂子", .nature, "", "", "平"⟩ :=
  entails rows _ beeRecorded2

theorem beeRecorded3 : has rows ⟨118, .added, "土蜂子", .indication, "", "", "癰腫"⟩ = true := by decide

theorem beeRecorded3InModel : ∀ m, Fits rows m → m ⟨118, .added, "土蜂子", .indication, "", "", "癰腫"⟩ :=
  entails rows _ beeRecorded3

theorem beeMissing1 : has rows ⟨118, .added, "大黃蜂子", .nature, "", "", "平"⟩ = false := by decide

theorem beeOpen1 :
    (∃ m, Fits rows m ∧ m ⟨118, .added, "大黃蜂子", .nature, "", "", "平"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨118, .added, "大黃蜂子", .nature, "", "", "平"⟩) :=
  blocked rows _ beeMissing1

theorem beeMissing2 : has rows ⟨118, .added, "大黃蜂子", .indication, "", "", "癰腫"⟩ = false := by decide

theorem beeOpen2 :
    (∃ m, Fits rows m ∧ m ⟨118, .added, "大黃蜂子", .indication, "", "", "癰腫"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨118, .added, "大黃蜂子", .indication, "", "", "癰腫"⟩) :=
  blocked rows _ beeMissing2

def findings : List Finding := [
  table "BC111" rows [``consistent, ``ordered]
    "龙齿、黑雌鸡及蜂子条内多种附名独立。丹雄鸡条中黑雌鸡之后的温在主治列中，未强定为性。龙齿后的久服暂从就近读。",
  { id := "BC111.dragon"
    question := "龙齿有平字，能否由龙骨补出味甘、无毒？"
    evidence := [⟨"BC111", 373, "龍骨　味甘，平，無毒"⟩, ⟨"BC111", 373, "龍齒，平。治小兒、大人驚癇"⟩]
    premises := ["龙骨和龙齿各自取本段，平与甘、无毒分属不同字段。"]
    result := "龙齿明记平，不足以得出甘或无毒。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``dragonRecorded1InModel, ``dragonRecorded1, ``dragonRecorded2InModel, ``dragonRecorded2, ``dragonRecorded3InModel, ``dragonRecorded3, ``dragonOpen1, ``dragonMissing1, ``dragonOpen2, ``dragonMissing2]
    data := Json.obj [("check1", checkClaim rows ⟨111, .main, "龍骨", .taste, "", "", "甘"⟩), ("check2", checkClaim rows ⟨111, .added, "龍齒", .nature, "", "", "平"⟩), ("check3", checkClaim rows ⟨111, .added, "龍齒", .indication, "", "", "小兒、大人驚癇"⟩), ("check4", checkClaim rows ⟨111, .added, "龍齒", .taste, "", "", "甘"⟩), ("check5", checkClaim rows ⟨111, .added, "龍齒", .toxicity, "", "", "無毒"⟩)] },
  { id := "BC111.bee"
    question := "大黄蜂子与土蜂子的记录能否彼此补足？"
    evidence := [⟨"BC111", 394, "大黃蜂子，主心腹脹滿痛，輕身，益氣。土蜂子，平。治癰腫。"⟩]
    premises := ["两个附名分段。主条始终只有一个编号。"]
    result := "心腹胀满痛见大黄蜂子，平、治痈肿见土蜂子。后者的平不转给前者。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``beeRecorded1InModel, ``beeRecorded1, ``beeRecorded2InModel, ``beeRecorded2, ``beeRecorded3InModel, ``beeRecorded3, ``beeOpen1, ``beeMissing1, ``beeOpen2, ``beeMissing2]
    data := Json.obj [("check1", checkClaim rows ⟨118, .added, "大黃蜂子", .indication, "", "", "心腹脹滿痛"⟩), ("check2", checkClaim rows ⟨118, .added, "土蜂子", .nature, "", "", "平"⟩), ("check3", checkClaim rows ⟨118, .added, "土蜂子", .indication, "", "", "癰腫"⟩), ("check4", checkClaim rows ⟨118, .added, "大黃蜂子", .nature, "", "", "平"⟩), ("check5", checkClaim rows ⟨118, .added, "大黃蜂子", .indication, "", "", "癰腫"⟩)] }]

end MedicalHarness.Studies.BC111
