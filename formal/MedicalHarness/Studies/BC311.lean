import MedicalHarness.Studies.BCCore

namespace MedicalHarness.Studies.BC311
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.MateriaMedica
open MedicalHarness.Studies.BCCore

def rows : List Drug := [
  ⟨311, 976, "三一一", "石膽",
    "石膽　一名畢石。味酸，寒，有毒。主明目，目痛，金瘡，諸癇、痙，女子陰蝕痛，石淋，寒熱，崩中下血，諸邪毒氣，令人有子。鍊餌服之，不老。久服增壽，神仙。能化鐵為銅，成金銀。生山谷大石間。",
    ⟨.main, "石膽", [
      ⟨.name, "", "", "石膽", "石膽　"⟩,
      ⟨.alias, "", "", "畢石", "一名畢石。"⟩,
      ⟨.taste, "", "", "酸", "味酸，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.effect, "", "明", "目", "主明目，"⟩,
      ⟨.indication, "", "", "目痛", "目痛，"⟩,
      ⟨.indication, "", "", "金瘡", "金瘡，"⟩,
      ⟨.indication, "", "", "諸癇、痙", "諸癇、痙，"⟩,
      ⟨.indication, "", "", "女子陰蝕痛", "女子陰蝕痛，"⟩,
      ⟨.indication, "", "", "石淋", "石淋，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.indication, "", "", "崩中下血", "崩中下血，"⟩,
      ⟨.indication, "", "", "諸邪毒氣", "諸邪毒氣，"⟩,
      ⟨.effect, "", "令人", "有子", "令人有子。"⟩,
      ⟨.preparation, "", "", "鍊餌服之", "鍊餌服之，"⟩,
      ⟨.effect, "鍊餌服之", "", "不老", "不老。"⟩,
      ⟨.effect, "久服", "增", "壽", "久服增壽，"⟩,
      ⟨.effect, "久服", "", "神仙", "神仙。"⟩,
      ⟨.description, "", "", "能化鐵為銅", "能化鐵為銅，"⟩,
      ⟨.description, "", "", "成金銀", "成金銀。"⟩,
      ⟨.habitat, "", "", "山谷大石間", "生山谷大石間。"⟩]⟩,
    []⟩,
  ⟨312, 979, "三一二", "雄黃",
    "雄黃　一名黃食石。味苦，平，有毒。治寒熱，鼠瘻，惡瘡，疽，痔，死肌，殺精物、惡鬼，邪氣，百蟲毒腫，勝五兵，鍊食之，輕身，神仙。生山谷山之陽。",
    ⟨.main, "雄黃", [
      ⟨.name, "", "", "雄黃", "雄黃　"⟩,
      ⟨.alias, "", "", "黃食石", "一名黃食石。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "寒熱", "治寒熱，"⟩,
      ⟨.indication, "", "", "鼠瘻", "鼠瘻，"⟩,
      ⟨.indication, "", "", "惡瘡", "惡瘡，"⟩,
      ⟨.indication, "", "", "疽", "疽，"⟩,
      ⟨.indication, "", "", "痔", "痔，"⟩,
      ⟨.indication, "", "", "死肌", "死肌，"⟩,
      ⟨.effect, "", "殺", "精物、惡鬼", "殺精物、惡鬼，"⟩,
      ⟨.indication, "", "", "邪氣", "邪氣，"⟩,
      ⟨.indication, "", "", "百蟲毒腫", "百蟲毒腫，"⟩,
      ⟨.effect, "", "勝", "五兵", "勝五兵，"⟩,
      ⟨.preparation, "", "", "鍊食之", "鍊食之，"⟩,
      ⟨.effect, "鍊食之", "", "輕身", "輕身，"⟩,
      ⟨.effect, "鍊食之", "", "神仙", "神仙。"⟩,
      ⟨.habitat, "", "", "山谷山之陽", "生山谷山之陽。"⟩]⟩,
    []⟩,
  ⟨313, 982, "三一三", "雌黃",
    "雌黃　味辛，平，有毒。治惡瘡，頭禿，痂疥，殺毒蟲、蝨，身癢，邪氣，諸毒。鍊之，久服輕身，增年，不老。生山谷。",
    ⟨.main, "雌黃", [
      ⟨.name, "", "", "雌黃", "雌黃　"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "惡瘡", "治惡瘡，"⟩,
      ⟨.indication, "", "", "頭禿", "頭禿，"⟩,
      ⟨.indication, "", "", "痂疥", "痂疥，"⟩,
      ⟨.effect, "", "殺", "毒蟲、蝨", "殺毒蟲、蝨，"⟩,
      ⟨.indication, "", "", "身癢", "身癢，"⟩,
      ⟨.indication, "", "", "邪氣", "邪氣，"⟩,
      ⟨.indication, "", "", "諸毒", "諸毒。"⟩,
      ⟨.preparation, "", "", "鍊之", "鍊之，"⟩,
      ⟨.effect, "鍊之，久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "鍊之，久服", "增", "年", "增年，"⟩,
      ⟨.effect, "鍊之，久服", "", "不老", "不老。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨314, 985, "三一四", "水銀",
    "水銀　味辛，寒，有毒。治疥瘙痂瘍，白禿，殺皮膚中蟲、蝨，墮胎，除熱，殺金、銀、銅、錫毒，鎔化還復為丹。久服神仙，不死。生平土，出於丹砂。",
    ⟨.main, "水銀", [
      ⟨.name, "", "", "水銀", "水銀　"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "疥瘙痂瘍", "治疥瘙痂瘍，"⟩,
      ⟨.indication, "", "", "白禿", "白禿，"⟩,
      ⟨.effect, "", "殺", "皮膚中蟲、蝨", "殺皮膚中蟲、蝨，"⟩,
      ⟨.effect, "", "墮", "胎", "墮胎，"⟩,
      ⟨.effect, "", "除", "熱", "除熱，"⟩,
      ⟨.effect, "", "殺", "金、銀、銅、錫毒", "殺金、銀、銅、錫毒，"⟩,
      ⟨.description, "", "", "鎔化還復為丹", "鎔化還復為丹。"⟩,
      ⟨.effect, "久服", "", "神仙", "久服神仙，"⟩,
      ⟨.effect, "久服", "", "不死", "不死。"⟩,
      ⟨.habitat, "", "", "平土", "生平土，"⟩,
      ⟨.habitat, "", "", "出於丹砂", "出於丹砂。"⟩]⟩,
    []⟩,
  ⟨315, 988, "三一五", "膚",
    "青膚青　一名推青。味辛，平，無毒。治蠱毒，及蛇、菜、肉諸毒，惡瘡。生川谷。",
    ⟨.main, "青膚青", [
      ⟨.name, "", "", "青膚青", "青膚青　"⟩,
      ⟨.alias, "", "", "推青", "一名推青。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "蠱毒", "治蠱毒，"⟩,
      ⟨.indication, "", "", "及蛇、菜、肉諸毒", "及蛇、菜、肉諸毒，"⟩,
      ⟨.indication, "", "", "惡瘡", "惡瘡。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨316, 991, "三一六", "凝水石",
    "凝水石　一名白水石。味辛，寒，無毒。治身熱，腹中積聚，邪氣，皮中如火燒，煩滿。水飲之，久服不饑。生山谷。",
    ⟨.main, "凝水石", [
      ⟨.name, "", "", "凝水石", "凝水石　"⟩,
      ⟨.alias, "", "", "白水石", "一名白水石。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "身熱", "治身熱，"⟩,
      ⟨.indication, "", "", "腹中積聚", "腹中積聚，"⟩,
      ⟨.indication, "", "", "邪氣", "邪氣，"⟩,
      ⟨.indication, "", "", "皮中如火燒", "皮中如火燒，"⟩,
      ⟨.indication, "", "", "煩滿", "煩滿。"⟩,
      ⟨.preparation, "", "", "水飲之", "水飲之，"⟩,
      ⟨.effect, "水飲之，久服", "", "不饑", "久服不饑。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨317, 994, "三一七", "鐵落",
    "鐵落　味辛，平，無毒。治風熱，惡瘡，瘍疽瘡，痂疥，氣在皮膚中。鐵精，平。主明目，化銅。鐵，主堅肌，耐痛。生平澤。",
    ⟨.main, "鐵落", [
      ⟨.name, "", "", "鐵落", "鐵落　"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "風熱", "治風熱，"⟩,
      ⟨.indication, "", "", "惡瘡", "惡瘡，"⟩,
      ⟨.indication, "", "", "瘍疽瘡", "瘍疽瘡，"⟩,
      ⟨.indication, "", "", "痂疥", "痂疥，"⟩,
      ⟨.indication, "", "", "氣在皮膚中", "氣在皮膚中。"⟩]⟩,
    [⟨.added, "鐵精", [
      ⟨.name, "", "", "鐵精", "鐵精，"⟩,
      ⟨.nature, "", "", "平", "平。"⟩,
      ⟨.effect, "", "明", "目", "主明目，"⟩,
      ⟨.description, "", "", "化銅", "化銅。"⟩]⟩,
    ⟨.added, "鐵", [
      ⟨.name, "", "", "鐵", "鐵，"⟩,
      ⟨.effect, "", "堅", "肌", "主堅肌，"⟩,
      ⟨.effect, "", "", "耐痛", "耐痛。"⟩]⟩,
    ⟨.context, "鐵落", [
      ⟨.habitat, "", "", "平澤", "生平澤。"⟩]⟩]⟩,
  ⟨318, 997, "三一八", "鉛丹",
    "鉛丹　味辛，微寒，治吐逆，胃反，驚癇，癲疾，除熱，下氣，鍊化還成九光，久服通神明。生平澤。",
    ⟨.main, "鉛丹", [
      ⟨.name, "", "", "鉛丹", "鉛丹　"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "微寒", "微寒，"⟩,
      ⟨.indication, "", "", "吐逆", "治吐逆，"⟩,
      ⟨.indication, "", "", "胃反", "胃反，"⟩,
      ⟨.indication, "", "", "驚癇", "驚癇，"⟩,
      ⟨.indication, "", "", "癲疾", "癲疾，"⟩,
      ⟨.effect, "", "除", "熱", "除熱，"⟩,
      ⟨.effect, "", "下", "氣", "下氣，"⟩,
      ⟨.description, "", "", "鍊化還成九光", "鍊化還成九光，"⟩,
      ⟨.effect, "久服", "通", "神明", "久服通神明。"⟩,
      ⟨.habitat, "", "", "平澤", "生平澤。"⟩]⟩,
    []⟩,
  ⟨319, 1000, "三一九", "粉錫",
    "粉錫　一名解錫。味辛，寒，無毒。治伏屍，毒螫，殺三蟲。錫鏡鼻，平。治女子血閉，癥瘕，伏腸，絕孕。生山谷。",
    ⟨.main, "粉錫", [
      ⟨.name, "", "", "粉錫", "粉錫　"⟩,
      ⟨.alias, "", "", "解錫", "一名解錫。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "伏屍", "治伏屍，"⟩,
      ⟨.indication, "", "", "毒螫", "毒螫，"⟩,
      ⟨.effect, "", "殺", "三蟲", "殺三蟲。"⟩]⟩,
    [⟨.added, "錫鏡鼻", [
      ⟨.name, "", "", "錫鏡鼻", "錫鏡鼻，"⟩,
      ⟨.nature, "", "", "平", "平。"⟩,
      ⟨.indication, "", "", "女子血閉", "治女子血閉，"⟩,
      ⟨.indication, "", "", "癥瘕", "癥瘕，"⟩,
      ⟨.indication, "", "", "伏腸", "伏腸，"⟩,
      ⟨.indication, "", "", "絕孕", "絕孕。"⟩]⟩,
    ⟨.context, "粉錫", [
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩]⟩,
  ⟨320, 1003, "三二〇", "代赭",
    "代赭　一名須丸。味苦，寒，無毒。治鬼疰，賊風，蠱毒，殺精物惡鬼，腹中毒，邪氣，女子赤沃漏下。生山谷。",
    ⟨.main, "代赭", [
      ⟨.name, "", "", "代赭", "代赭　"⟩,
      ⟨.alias, "", "", "須丸", "一名須丸。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "鬼疰", "治鬼疰，"⟩,
      ⟨.indication, "", "", "賊風", "賊風，"⟩,
      ⟨.indication, "", "", "蠱毒", "蠱毒，"⟩,
      ⟨.effect, "", "殺", "精物惡鬼", "殺精物惡鬼，"⟩,
      ⟨.indication, "", "", "腹中毒", "腹中毒，"⟩,
      ⟨.indication, "", "", "邪氣", "邪氣，"⟩,
      ⟨.indication, "", "", "女子赤沃漏下", "女子赤沃漏下。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨321, 1006, "三二一", "鹵鹹",
    "鹵鹹　一名寒石。味苦，寒，無毒。治大熱，消渴，狂煩，除邪及吐下蠱毒，柔肌膚。生鹽池。大鹽，一名胡鹽。寒，無毒。治腸胃結熱，令人吐。生池澤。戎鹽。主明目，目痛，益氣，堅肌骨，去毒蠱。生北地。",
    ⟨.main, "鹵鹹", [
      ⟨.name, "", "", "鹵鹹", "鹵鹹　"⟩,
      ⟨.alias, "", "", "寒石", "一名寒石。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "大熱", "治大熱，"⟩,
      ⟨.indication, "", "", "消渴", "消渴，"⟩,
      ⟨.indication, "", "", "狂煩", "狂煩，"⟩,
      ⟨.effect, "", "", "除邪及吐下蠱毒", "除邪及吐下蠱毒，"⟩,
      ⟨.effect, "", "柔", "肌膚", "柔肌膚。"⟩,
      ⟨.habitat, "", "", "鹽池", "生鹽池。"⟩]⟩,
    [⟨.added, "大鹽", [
      ⟨.name, "", "", "大鹽", "大鹽，"⟩,
      ⟨.alias, "", "", "胡鹽", "一名胡鹽。"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "腸胃結熱", "治腸胃結熱，"⟩,
      ⟨.effect, "", "令人", "吐", "令人吐。"⟩,
      ⟨.habitat, "", "", "池澤", "生池澤。"⟩]⟩,
    ⟨.added, "戎鹽", [
      ⟨.name, "", "", "戎鹽", "戎鹽。"⟩,
      ⟨.effect, "", "明", "目", "主明目，"⟩,
      ⟨.indication, "", "", "目痛", "目痛，"⟩,
      ⟨.effect, "", "益", "氣", "益氣，"⟩,
      ⟨.effect, "", "堅", "肌骨", "堅肌骨，"⟩,
      ⟨.effect, "", "去", "毒蠱", "去毒蠱。"⟩,
      ⟨.habitat, "", "", "北地", "生北地。"⟩]⟩]⟩,
  ⟨322, 1009, "三二二", "青琅玕",
    "青琅玕　一名石珠。味辛，平，無毒。治身癢，火瘡，癰傷，白禿，疥瘙，死肌。生平澤。",
    ⟨.main, "青琅玕", [
      ⟨.name, "", "", "青琅玕", "青琅玕　"⟩,
      ⟨.alias, "", "", "石珠", "一名石珠。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "身癢", "治身癢，"⟩,
      ⟨.indication, "", "", "火瘡", "火瘡，"⟩,
      ⟨.indication, "", "", "癰傷", "癰傷，"⟩,
      ⟨.indication, "", "", "白禿", "白禿，"⟩,
      ⟨.indication, "", "", "疥瘙", "疥瘙，"⟩,
      ⟨.indication, "", "", "死肌", "死肌。"⟩,
      ⟨.habitat, "", "", "平澤", "生平澤。"⟩]⟩,
    []⟩,
  ⟨323, 1012, "三二三", "礜石",
    "礜石　一名青分石，一名立制石，一名固羊石。味辛，大熱，有毒。治寒熱，鼠瘻，蝕瘡，死肌，風痹，腹中堅癖，邪氣，除熱。生山谷。",
    ⟨.main, "礜石", [
      ⟨.name, "", "", "礜石", "礜石　"⟩,
      ⟨.alias, "", "", "青分石", "一名青分石，"⟩,
      ⟨.alias, "", "", "立制石", "一名立制石，"⟩,
      ⟨.alias, "", "", "固羊石", "一名固羊石。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "大熱", "大熱，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "寒熱", "治寒熱，"⟩,
      ⟨.indication, "", "", "鼠瘻", "鼠瘻，"⟩,
      ⟨.indication, "", "", "蝕瘡", "蝕瘡，"⟩,
      ⟨.indication, "", "", "死肌", "死肌，"⟩,
      ⟨.indication, "", "", "風痹", "風痹，"⟩,
      ⟨.indication, "", "", "腹中堅癖", "腹中堅癖，"⟩,
      ⟨.indication, "", "", "邪氣", "邪氣，"⟩,
      ⟨.effect, "", "除", "熱", "除熱。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨324, 1015, "三二四", "石灰",
    "石灰　一名惡灰。味辛，溫。治疽，瘍，疥瘙，熱氣，惡瘡，癩疾，死肌，墮眉，殺痔蟲，去黑子、息肉。生川谷。",
    ⟨.main, "石灰", [
      ⟨.name, "", "", "石灰", "石灰　"⟩,
      ⟨.alias, "", "", "惡灰", "一名惡灰。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫。"⟩,
      ⟨.indication, "", "", "疽", "治疽，"⟩,
      ⟨.indication, "", "", "瘍", "瘍，"⟩,
      ⟨.indication, "", "", "疥瘙", "疥瘙，"⟩,
      ⟨.indication, "", "", "熱氣", "熱氣，"⟩,
      ⟨.indication, "", "", "惡瘡", "惡瘡，"⟩,
      ⟨.indication, "", "", "癩疾", "癩疾，"⟩,
      ⟨.indication, "", "", "死肌", "死肌，"⟩,
      ⟨.indication, "", "", "墮眉", "墮眉，"⟩,
      ⟨.effect, "", "殺", "痔蟲", "殺痔蟲，"⟩,
      ⟨.effect, "", "去", "黑子、息肉", "去黑子、息肉。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨325, 1018, "三二五", "白堊",
    "白堊。味苦，溫，無毒。治女子寒熱，癥瘕，月閉，積聚，陰腫痛，漏下，無子。生山谷。",
    ⟨.main, "白堊", [
      ⟨.name, "", "", "白堊", "白堊。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "女子寒熱", "治女子寒熱，"⟩,
      ⟨.indication, "", "", "癥瘕", "癥瘕，"⟩,
      ⟨.indication, "", "", "月閉", "月閉，"⟩,
      ⟨.indication, "", "", "積聚", "積聚，"⟩,
      ⟨.indication, "", "", "陰腫痛", "陰腫痛，"⟩,
      ⟨.indication, "", "", "漏下", "漏下，"⟩,
      ⟨.indication, "", "", "無子", "無子。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨326, 1021, "三二六", "冬灰",
    "冬灰　一名藜灰。味辛，微溫。治黑子，去肬，息肉，疽蝕，疥瘙。生川澤。",
    ⟨.main, "冬灰", [
      ⟨.name, "", "", "冬灰", "冬灰　"⟩,
      ⟨.alias, "", "", "藜灰", "一名藜灰。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "微溫", "微溫。"⟩,
      ⟨.indication, "", "", "黑子", "治黑子，"⟩,
      ⟨.effect, "", "去", "肬", "去肬，"⟩,
      ⟨.indication, "", "", "息肉", "息肉，"⟩,
      ⟨.indication, "", "", "疽蝕", "疽蝕，"⟩,
      ⟨.indication, "", "", "疥瘙", "疥瘙。"⟩,
      ⟨.habitat, "", "", "川澤", "生川澤。"⟩]⟩,
    []⟩]

#guard rows.all Drug.wellFormed

theorem ordered : rows.map Drug.number = List.range' 311 16 ∧
    rows.map Drug.line = List.range' 976 16 3 := ⟨rfl, rfl⟩

theorem consistent : ∃ m, Fits rows m := ⟨_, compatible rows⟩

set_option maxRecDepth 4000 in
theorem bridge : rows.map projection = ((entries.drop 70).take 16).map prior := rfl

theorem saltMarks :
    rows[10]?.map (fun d => d.all.map Subject.tox) =
      some [.nonToxic, .nonToxic, .unrecorded] ∧
    rows[10]?.map (·.main.tox) = some .nonToxic := ⟨rfl, rfl⟩

theorem ironRecorded1 : has rows ⟨317, .added, "鐵精", .effect, "", "明", "目"⟩ = true := by decide

theorem ironRecorded1InModel : ∀ m, Fits rows m → m ⟨317, .added, "鐵精", .effect, "", "明", "目"⟩ :=
  entails rows _ ironRecorded1

theorem ironRecorded2 : has rows ⟨317, .added, "鐵", .effect, "", "堅", "肌"⟩ = true := by decide

theorem ironRecorded2InModel : ∀ m, Fits rows m → m ⟨317, .added, "鐵", .effect, "", "堅", "肌"⟩ :=
  entails rows _ ironRecorded2

theorem ironRecorded3 : has rows ⟨317, .added, "鐵", .effect, "", "", "耐痛"⟩ = true := by decide

theorem ironRecorded3InModel : ∀ m, Fits rows m → m ⟨317, .added, "鐵", .effect, "", "", "耐痛"⟩ :=
  entails rows _ ironRecorded3

theorem ironMissing1 : has rows ⟨317, .main, "鐵落", .effect, "", "明", "目"⟩ = false := by decide

theorem ironOpen1 :
    (∃ m, Fits rows m ∧ m ⟨317, .main, "鐵落", .effect, "", "明", "目"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨317, .main, "鐵落", .effect, "", "明", "目"⟩) :=
  blocked rows _ ironMissing1

theorem ironMissing2 : has rows ⟨317, .added, "鐵精", .effect, "", "", "耐痛"⟩ = false := by decide

theorem ironOpen2 :
    (∃ m, Fits rows m ∧ m ⟨317, .added, "鐵精", .effect, "", "", "耐痛"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨317, .added, "鐵精", .effect, "", "", "耐痛"⟩) :=
  blocked rows _ ironMissing2

theorem saltsRecorded1 : has rows ⟨321, .main, "鹵鹹", .toxicity, "", "", "無毒"⟩ = true := by decide

theorem saltsRecorded1InModel : ∀ m, Fits rows m → m ⟨321, .main, "鹵鹹", .toxicity, "", "", "無毒"⟩ :=
  entails rows _ saltsRecorded1

theorem saltsRecorded2 : has rows ⟨321, .added, "大鹽", .toxicity, "", "", "無毒"⟩ = true := by decide

theorem saltsRecorded2InModel : ∀ m, Fits rows m → m ⟨321, .added, "大鹽", .toxicity, "", "", "無毒"⟩ :=
  entails rows _ saltsRecorded2

theorem saltsRecorded3 : has rows ⟨321, .main, "鹵鹹", .habitat, "", "", "鹽池"⟩ = true := by decide

theorem saltsRecorded3InModel : ∀ m, Fits rows m → m ⟨321, .main, "鹵鹹", .habitat, "", "", "鹽池"⟩ :=
  entails rows _ saltsRecorded3

theorem saltsRecorded4 : has rows ⟨321, .added, "大鹽", .habitat, "", "", "池澤"⟩ = true := by decide

theorem saltsRecorded4InModel : ∀ m, Fits rows m → m ⟨321, .added, "大鹽", .habitat, "", "", "池澤"⟩ :=
  entails rows _ saltsRecorded4

theorem saltsRecorded5 : has rows ⟨321, .added, "戎鹽", .habitat, "", "", "北地"⟩ = true := by decide

theorem saltsRecorded5InModel : ∀ m, Fits rows m → m ⟨321, .added, "戎鹽", .habitat, "", "", "北地"⟩ :=
  entails rows _ saltsRecorded5

theorem saltsMissing1 : has rows ⟨321, .added, "戎鹽", .toxicity, "", "", "無毒"⟩ = false := by decide

theorem saltsOpen1 :
    (∃ m, Fits rows m ∧ m ⟨321, .added, "戎鹽", .toxicity, "", "", "無毒"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨321, .added, "戎鹽", .toxicity, "", "", "無毒"⟩) :=
  blocked rows _ saltsMissing1

theorem titleRecorded1 : has rows ⟨315, .main, "青膚青", .name, "", "", "青膚青"⟩ = true := by decide

theorem titleRecorded1InModel : ∀ m, Fits rows m → m ⟨315, .main, "青膚青", .name, "", "", "青膚青"⟩ :=
  entails rows _ titleRecorded1

theorem titleRecorded2 : has rows ⟨315, .main, "青膚青", .alias, "", "", "推青"⟩ = true := by decide

theorem titleRecorded2InModel : ∀ m, Fits rows m → m ⟨315, .main, "青膚青", .alias, "", "", "推青"⟩ :=
  entails rows _ titleRecorded2

theorem titleRecorded3 : has rows ⟨315, .main, "青膚青", .toxicity, "", "", "無毒"⟩ = true := by decide

theorem titleRecorded3InModel : ∀ m, Fits rows m → m ⟨315, .main, "青膚青", .toxicity, "", "", "無毒"⟩ :=
  entails rows _ titleRecorded3

theorem titleRecorded4 : has rows ⟨315, .main, "青膚青", .indication, "", "", "蠱毒"⟩ = true := by decide

theorem titleRecorded4InModel : ∀ m, Fits rows m → m ⟨315, .main, "青膚青", .indication, "", "", "蠱毒"⟩ :=
  entails rows _ titleRecorded4

theorem titleMissing1 : has rows ⟨315, .main, "青膚青", .toxicity, "", "", "有毒"⟩ = false := by decide

theorem titleOpen1 :
    (∃ m, Fits rows m ∧ m ⟨315, .main, "青膚青", .toxicity, "", "", "有毒"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨315, .main, "青膚青", .toxicity, "", "", "有毒"⟩) :=
  blocked rows _ titleMissing1

def findings : List Finding := [
  table "BC311" rows [``consistent, ``ordered, ``bridge, ``MedicalHarness.MateriaMedica.majority_stable, ``MedicalHarness.MateriaMedica.dahuang_refutes_every_completion, ``MedicalHarness.MateriaMedica.exact_endpoints, ``saltMarks]
    "第 315 条题名肤、正文青肤青，目录肤青。第 318、324、326 条未记毒性。第 321 条的两处无毒分别跟随所在主体。 按下品主条与原表逐一核对编号、题名、行号和毒性，原表疑点及两种计数读法保留。",
  { id := "BC311.iron"
    question := "铁落条附载的铁精、铁各有哪些独有判断？"
    evidence := [⟨"BC311", 995, "鐵精，平。主明目，化銅。鐵，主堅肌，耐痛"⟩]
    premises := ["化铜按物性叙述保存。铁精与铁各为单独的附载名。"]
    result := "明目见铁精，坚肌、耐痛见铁。不能移到铁落或另一个附载名下。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``ironRecorded1InModel, ``ironRecorded1, ``ironRecorded2InModel, ``ironRecorded2, ``ironRecorded3InModel, ``ironRecorded3, ``ironOpen1, ``ironMissing1, ``ironOpen2, ``ironMissing2]
    data := Json.obj [("check1", checkClaim rows ⟨317, .added, "鐵精", .effect, "", "明", "目"⟩), ("check2", checkClaim rows ⟨317, .added, "鐵", .effect, "", "堅", "肌"⟩), ("check3", checkClaim rows ⟨317, .added, "鐵", .effect, "", "", "耐痛"⟩), ("check4", checkClaim rows ⟨317, .main, "鐵落", .effect, "", "明", "目"⟩), ("check5", checkClaim rows ⟨317, .added, "鐵精", .effect, "", "", "耐痛"⟩)] },
  { id := "BC311.salts"
    question := "第 321 条两处无毒能否给戎盐也补出无毒？"
    evidence := [⟨"BC311", 1007, "鹵鹹　一名寒石。味苦，寒，無毒。治大熱，消渴，狂煩，除邪及吐下蠱毒，柔肌膚。生鹽池。大鹽，一名胡鹽。寒，無毒。治腸胃結熱，令人吐。生池澤。戎鹽。主明目，目痛，益氣，堅肌骨，去毒蠱。生北地。"⟩]
    premises := ["先分卤咸、大盐、戎盐三段，再分别核对性味、毒性与产地。"]
    result := "两处无毒分别归卤咸和大盐，戎盐未记。三处产地分别为盐池、池泽、北地。下品主条只计一条。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``saltsRecorded1InModel, ``saltsRecorded1, ``saltsRecorded2InModel, ``saltsRecorded2, ``saltsRecorded3InModel, ``saltsRecorded3, ``saltsRecorded4InModel, ``saltsRecorded4, ``saltsRecorded5InModel, ``saltsRecorded5, ``saltsOpen1, ``saltsMissing1, ``saltMarks]
    data := Json.obj [("check1", checkClaim rows ⟨321, .main, "鹵鹹", .toxicity, "", "", "無毒"⟩), ("check2", checkClaim rows ⟨321, .added, "大鹽", .toxicity, "", "", "無毒"⟩), ("check3", checkClaim rows ⟨321, .main, "鹵鹹", .habitat, "", "", "鹽池"⟩), ("check4", checkClaim rows ⟨321, .added, "大鹽", .habitat, "", "", "池澤"⟩), ("check5", checkClaim rows ⟨321, .added, "戎鹽", .habitat, "", "", "北地"⟩), ("check6", checkClaim rows ⟨321, .added, "戎鹽", .toxicity, "", "", "無毒"⟩)] },
  { id := "BC311.title"
    question := "第 315 条能否由正文所治诸毒推成有毒？"
    evidence := [⟨"BC311", 988, "三一五　膚"⟩, ⟨"BC311", 989, "青膚青　一名推青。味辛，平，無毒。治蠱毒"⟩]
    premises := ["题名与正文有异仍按一条处理，明文无毒单列。"]
    result := "青肤青为正文首称，推青为别名。所治含蛊毒，药性明写无毒。"
    status := .refuted
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``titleRecorded1InModel, ``titleRecorded1, ``titleRecorded2InModel, ``titleRecorded2, ``titleRecorded3InModel, ``titleRecorded3, ``titleRecorded4InModel, ``titleRecorded4, ``titleOpen1, ``titleMissing1]
    data := Json.obj [("check1", checkClaim rows ⟨315, .main, "青膚青", .name, "", "", "青膚青"⟩), ("check2", checkClaim rows ⟨315, .main, "青膚青", .alias, "", "", "推青"⟩), ("check3", checkClaim rows ⟨315, .main, "青膚青", .toxicity, "", "", "無毒"⟩), ("check4", checkClaim rows ⟨315, .main, "青膚青", .indication, "", "", "蠱毒"⟩), ("check5", checkClaim rows ⟨315, .main, "青膚青", .toxicity, "", "", "有毒"⟩)] }]

end MedicalHarness.Studies.BC311
