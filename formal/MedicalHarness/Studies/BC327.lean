import MedicalHarness.Studies.BCCore

namespace MedicalHarness.Studies.BC327
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.MateriaMedica
open MedicalHarness.Studies.BCCore

def rows : List Drug := [
  ⟨327, 1024, "三二七", "六畜毛蹄甲",
    "六畜毛蹄甲　味鹹，平，有毒。治鬼疰，蠱毒，寒熱，驚癇，癲，痙，狂走。駱駝毛，尤良。",
    ⟨.main, "六畜毛蹄甲", [
      ⟨.name, "", "", "六畜毛蹄甲", "六畜毛蹄甲　"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "鬼疰", "治鬼疰，"⟩,
      ⟨.indication, "", "", "蠱毒", "蠱毒，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.indication, "", "", "驚癇", "驚癇，"⟩,
      ⟨.indication, "", "", "癲", "癲，"⟩,
      ⟨.indication, "", "", "痙", "痙，"⟩,
      ⟨.indication, "", "", "狂走", "狂走。"⟩]⟩,
    [⟨.added, "駱駝毛", [
      ⟨.name, "", "", "駱駝毛", "駱駝毛，"⟩,
      ⟨.description, "", "", "尤良", "尤良。"⟩]⟩]⟩,
  ⟨328, 1027, "三二八", "犀角",
    "犀角　味苦，寒，無毒。治百毒，蠱疰，邪鬼，瘴氣，殺鉤吻、鴆羽、蛇毒，除邪，不迷惑，魘寐，外服輕身。生山谷。",
    ⟨.main, "犀角", [
      ⟨.name, "", "", "犀角", "犀角　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "百毒", "治百毒，"⟩,
      ⟨.indication, "", "", "蠱疰", "蠱疰，"⟩,
      ⟨.indication, "", "", "邪鬼", "邪鬼，"⟩,
      ⟨.indication, "", "", "瘴氣", "瘴氣，"⟩,
      ⟨.effect, "", "殺", "鉤吻、鴆羽、蛇毒", "殺鉤吻、鴆羽、蛇毒，"⟩,
      ⟨.effect, "", "除", "邪", "除邪，"⟩,
      ⟨.effect, "", "", "不迷惑", "不迷惑，"⟩,
      ⟨.indication, "", "", "魘寐", "魘寐，"⟩,
      ⟨.effect, "外服", "", "輕身", "外服輕身。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨329, 1030, "三二九", "豚卵",
    "豚卵　一名豚顛。味甘，溫，無毒。治驚癇，癲疾，鬼疰，蠱毒，除寒熱，賁豚，五癃，邪氣，攣縮。懸蹄，平。主五痔，伏熱在腸，腸癰內蝕。",
    ⟨.main, "豚卵", [
      ⟨.name, "", "", "豚卵", "豚卵　"⟩,
      ⟨.alias, "", "", "豚顛", "一名豚顛。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "驚癇", "治驚癇，"⟩,
      ⟨.indication, "", "", "癲疾", "癲疾，"⟩,
      ⟨.indication, "", "", "鬼疰", "鬼疰，"⟩,
      ⟨.indication, "", "", "蠱毒", "蠱毒，"⟩,
      ⟨.effect, "", "除", "寒熱", "除寒熱，"⟩,
      ⟨.indication, "", "", "賁豚", "賁豚，"⟩,
      ⟨.indication, "", "", "五癃", "五癃，"⟩,
      ⟨.indication, "", "", "邪氣", "邪氣，"⟩,
      ⟨.indication, "", "", "攣縮", "攣縮。"⟩]⟩,
    [⟨.part, "懸蹄", [
      ⟨.name, "", "", "懸蹄", "懸蹄，"⟩,
      ⟨.nature, "", "", "平", "平。"⟩,
      ⟨.indication, "", "", "五痔", "主五痔，"⟩,
      ⟨.indication, "", "", "伏熱在腸", "伏熱在腸，"⟩,
      ⟨.indication, "", "", "腸癰內蝕", "腸癰內蝕。"⟩]⟩]⟩,
  ⟨330, 1033, "三三〇", "麋脂",
    "麋脂　一名官脂。味辛，溫，無毒。治癰腫，惡瘡，死肌，風寒濕痹，四肢拘緩不收，風頭腫，氣通腠理。生山谷及淮海邊。",
    ⟨.main, "麋脂", [
      ⟨.name, "", "", "麋脂", "麋脂　"⟩,
      ⟨.alias, "", "", "官脂", "一名官脂。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "癰腫", "治癰腫，"⟩,
      ⟨.indication, "", "", "惡瘡", "惡瘡，"⟩,
      ⟨.indication, "", "", "死肌", "死肌，"⟩,
      ⟨.indication, "", "", "風寒濕痹", "風寒濕痹，"⟩,
      ⟨.indication, "", "", "四肢拘緩不收", "四肢拘緩不收，"⟩,
      ⟨.indication, "", "", "風頭腫", "風頭腫，"⟩,
      ⟨.uncertain, "", "", "氣通腠理", "氣通腠理。"⟩,
      ⟨.habitat, "", "", "山谷及淮海邊", "生山谷及淮海邊。"⟩]⟩,
    []⟩,
  ⟨331, 1036, "三三一", "鼺（鼯）鼠",
    "鼺鼠　微溫。主墮胎，令產易。生平谷。",
    ⟨.main, "鼺鼠", [
      ⟨.name, "", "", "鼺鼠", "鼺鼠　"⟩,
      ⟨.nature, "", "", "微溫", "微溫。"⟩,
      ⟨.effect, "", "墮", "胎", "主墮胎，"⟩,
      ⟨.effect, "", "令", "產易", "令產易。"⟩,
      ⟨.habitat, "", "", "平谷", "生平谷。"⟩]⟩,
    []⟩,
  ⟨332, 1039, "三三二", "燕屎",
    "燕屎　味辛，平，有毒。治蠱毒，鬼疰，逐不祥邪氣，破五癃，利小便。生高山平谷。",
    ⟨.main, "燕屎", [
      ⟨.name, "", "", "燕屎", "燕屎　"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "蠱毒", "治蠱毒，"⟩,
      ⟨.indication, "", "", "鬼疰", "鬼疰，"⟩,
      ⟨.effect, "", "逐", "不祥邪氣", "逐不祥邪氣，"⟩,
      ⟨.effect, "", "破", "五癃", "破五癃，"⟩,
      ⟨.effect, "", "利", "小便", "利小便。"⟩,
      ⟨.habitat, "", "", "高山平谷", "生高山平谷。"⟩]⟩,
    []⟩,
  ⟨333, 1042, "三三三", "龜甲",
    "龜甲　一名神屋。味鹹，平，有毒。治漏下赤白，破癥瘕，痎瘧，五痔，陰蝕，濕痹，四肢重弱，小兒顖不合，外服輕身，不饑。生南海、池澤及湖水中。",
    ⟨.main, "龜甲", [
      ⟨.name, "", "", "龜甲", "龜甲　"⟩,
      ⟨.alias, "", "", "神屋", "一名神屋。"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "漏下赤白", "治漏下赤白，"⟩,
      ⟨.effect, "", "破", "癥瘕", "破癥瘕，"⟩,
      ⟨.indication, "", "", "痎瘧", "痎瘧，"⟩,
      ⟨.indication, "", "", "五痔", "五痔，"⟩,
      ⟨.indication, "", "", "陰蝕", "陰蝕，"⟩,
      ⟨.indication, "", "", "濕痹", "濕痹，"⟩,
      ⟨.indication, "", "", "四肢重弱", "四肢重弱，"⟩,
      ⟨.indication, "", "", "小兒顖不合", "小兒顖不合，"⟩,
      ⟨.effect, "外服", "", "輕身", "外服輕身，"⟩,
      ⟨.effect, "外服", "", "不饑", "不饑。"⟩,
      ⟨.habitat, "", "", "南海、池澤及湖水中", "生南海、池澤及湖水中。"⟩]⟩,
    []⟩,
  ⟨334, 1045, "三三四", "蝦蟇",
    "蝦蟇　味辛，寒，有毒。治邪氣，破癥堅血，癰腫，陰瘡，服之不患熱病。生江湖池澤。",
    ⟨.main, "蝦蟇", [
      ⟨.name, "", "", "蝦蟇", "蝦蟇　"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "邪氣", "治邪氣，"⟩,
      ⟨.effect, "", "破", "癥堅血", "破癥堅血，"⟩,
      ⟨.indication, "", "", "癰腫", "癰腫，"⟩,
      ⟨.indication, "", "", "陰瘡", "陰瘡，"⟩,
      ⟨.effect, "服之", "", "不患熱病", "服之不患熱病。"⟩,
      ⟨.habitat, "", "", "江湖池澤", "生江湖池澤。"⟩]⟩,
    []⟩,
  ⟨335, 1048, "三三五", "鮀魚甲",
    "鮀魚甲　味辛，微溫，有毒。治心腹癥瘕，伏堅積聚，寒熱，女子崩中下血五色，小腹陰中相引痛，瘡疥死肌。生南海池澤。",
    ⟨.main, "鮀魚甲", [
      ⟨.name, "", "", "鮀魚甲", "鮀魚甲　"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "微溫", "微溫，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "心腹癥瘕", "治心腹癥瘕，"⟩,
      ⟨.indication, "", "", "伏堅積聚", "伏堅積聚，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.indication, "", "", "女子崩中下血五色", "女子崩中下血五色，"⟩,
      ⟨.indication, "", "", "小腹陰中相引痛", "小腹陰中相引痛，"⟩,
      ⟨.indication, "", "", "瘡疥死肌", "瘡疥死肌。"⟩,
      ⟨.habitat, "", "", "南海池澤", "生南海池澤。"⟩]⟩,
    []⟩,
  ⟨336, 1051, "三三六", "鱉甲",
    "鱉甲　味鹹，平，無毒。治心腹癥瘕堅積，寒熱，去痞，息肉，陰蝕，痔，惡肉。生池澤。",
    ⟨.main, "鱉甲", [
      ⟨.name, "", "", "鱉甲", "鱉甲　"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "心腹癥瘕堅積", "治心腹癥瘕堅積，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.effect, "", "去", "痞", "去痞，"⟩,
      ⟨.indication, "", "", "息肉", "息肉，"⟩,
      ⟨.indication, "", "", "陰蝕", "陰蝕，"⟩,
      ⟨.indication, "", "", "痔", "痔，"⟩,
      ⟨.indication, "", "", "惡肉", "惡肉。"⟩,
      ⟨.habitat, "", "", "池澤", "生池澤。"⟩]⟩,
    []⟩,
  ⟨337, 1054, "三三七", "蚱蟬",
    "蚱蟬　味鹹，寒，無毒。治小兒驚癇，夜啼，癲病，寒熱。生楊柳上。",
    ⟨.main, "蚱蟬", [
      ⟨.name, "", "", "蚱蟬", "蚱蟬　"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "小兒驚癇", "治小兒驚癇，"⟩,
      ⟨.indication, "", "", "夜啼", "夜啼，"⟩,
      ⟨.indication, "", "", "癲病", "癲病，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱。"⟩,
      ⟨.habitat, "", "", "楊柳上", "生楊柳上。"⟩]⟩,
    []⟩,
  ⟨338, 1057, "三三八", "露蜂房",
    "露蜂房　一名蜂腸。味苦，平，有毒。治驚癇，瘛瘲，寒熱，邪氣，癲疾，鬼精，蠱毒，腸痔。生山谷。",
    ⟨.main, "露蜂房", [
      ⟨.name, "", "", "露蜂房", "露蜂房　"⟩,
      ⟨.alias, "", "", "蜂腸", "一名蜂腸。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "驚癇", "治驚癇，"⟩,
      ⟨.indication, "", "", "瘛瘲", "瘛瘲，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.indication, "", "", "邪氣", "邪氣，"⟩,
      ⟨.indication, "", "", "癲疾", "癲疾，"⟩,
      ⟨.indication, "", "", "鬼精", "鬼精，"⟩,
      ⟨.indication, "", "", "蠱毒", "蠱毒，"⟩,
      ⟨.indication, "", "", "腸痔", "腸痔。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨339, 1060, "三三九", "馬刀",
    "馬刀　味辛，微寒，有毒。治漏下赤白，寒熱，破石淋，殺禽獸、賊鼠。生江湖池澤及東海。",
    ⟨.main, "馬刀", [
      ⟨.name, "", "", "馬刀", "馬刀　"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "微寒", "微寒，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "漏下赤白", "治漏下赤白，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.effect, "", "破", "石淋", "破石淋，"⟩,
      ⟨.effect, "", "殺", "禽獸、賊鼠", "殺禽獸、賊鼠。"⟩,
      ⟨.habitat, "", "", "江湖池澤及東海", "生江湖池澤及東海。"⟩]⟩,
    []⟩,
  ⟨340, 1063, "三四〇", "蟹",
    "蟹　味鹹，寒，有毒。治胸中邪氣，熱結痛，喎僻，面腫，敗漆。燒之致鼠。生池澤諸水中。",
    ⟨.main, "蟹", [
      ⟨.name, "", "", "蟹", "蟹　"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "胸中邪氣", "治胸中邪氣，"⟩,
      ⟨.indication, "", "", "熱結痛", "熱結痛，"⟩,
      ⟨.indication, "", "", "喎僻", "喎僻，"⟩,
      ⟨.indication, "", "", "面腫", "面腫，"⟩,
      ⟨.uncertain, "", "", "敗漆", "敗漆。"⟩,
      ⟨.preparation, "", "", "燒之", "燒之"⟩,
      ⟨.effect, "燒之", "", "致鼠", "致鼠。"⟩,
      ⟨.habitat, "", "", "池澤諸水中", "生池澤諸水中。"⟩]⟩,
    []⟩,
  ⟨341, 1066, "三四一", "蛇蛻",
    "蛇蛻　一名龍子衣，一名蛇符，一名龍子單衣，一名弓皮。味鹹，平，無毒。治小兒百二十種驚癇，瘛瘲，癲疾，寒熱，腸痔，蟲毒，蛇癇。生川谷及田野。",
    ⟨.main, "蛇蛻", [
      ⟨.name, "", "", "蛇蛻", "蛇蛻　"⟩,
      ⟨.alias, "", "", "龍子衣", "一名龍子衣，"⟩,
      ⟨.alias, "", "", "蛇符", "一名蛇符，"⟩,
      ⟨.alias, "", "", "龍子單衣", "一名龍子單衣，"⟩,
      ⟨.alias, "", "", "弓皮", "一名弓皮。"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "小兒百二十種驚癇", "治小兒百二十種驚癇，"⟩,
      ⟨.indication, "", "", "瘛瘲", "瘛瘲，"⟩,
      ⟨.indication, "", "", "癲疾", "癲疾，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.indication, "", "", "腸痔", "腸痔，"⟩,
      ⟨.indication, "", "", "蟲毒", "蟲毒，"⟩,
      ⟨.indication, "", "", "蛇癇", "蛇癇。"⟩,
      ⟨.habitat, "", "", "川谷及田野", "生川谷及田野。"⟩]⟩,
    []⟩,
  ⟨342, 1069, "三四二", "蝟皮",
    "蝟皮　味苦，平，無毒。治五痔，陰蝕，下血赤白，五色血汁不止，陰腫痛引腰背。酒者殺之。生川谷、田野。",
    ⟨.main, "蝟皮", [
      ⟨.name, "", "", "蝟皮", "蝟皮　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "五痔", "治五痔，"⟩,
      ⟨.indication, "", "", "陰蝕", "陰蝕，"⟩,
      ⟨.uncertain, "", "", "下血赤白", "下血赤白，"⟩,
      ⟨.indication, "", "", "五色血汁不止", "五色血汁不止，"⟩,
      ⟨.indication, "", "", "陰腫痛引腰背", "陰腫痛引腰背。"⟩,
      ⟨.uncertain, "", "", "酒者殺之", "酒者殺之。"⟩,
      ⟨.habitat, "", "", "川谷、田野", "生川谷、田野。"⟩]⟩,
    []⟩,
  ⟨343, 1072, "三四三", "蠮螉",
    "蠮螉　味辛，平，無毒。治久聾，欬逆，毒氣，出刺，出汗。生川谷或人屋閒。",
    ⟨.main, "蠮螉", [
      ⟨.name, "", "", "蠮螉", "蠮螉　"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "久聾", "治久聾，"⟩,
      ⟨.indication, "", "", "欬逆", "欬逆，"⟩,
      ⟨.indication, "", "", "毒氣", "毒氣，"⟩,
      ⟨.effect, "", "出", "刺", "出刺，"⟩,
      ⟨.effect, "", "出", "汗", "出汗。"⟩,
      ⟨.habitat, "", "", "川谷或人屋閒", "生川谷或人屋閒。"⟩]⟩,
    []⟩,
  ⟨344, 1075, "三四四", "蜣螂",
    "蜣蜋　一名蛣蜣。味鹹，寒，有毒。治小兒驚癇，瘛瘲，腹脹，寒熱，大人癲疾，狂昜。生池澤。",
    ⟨.main, "蜣蜋", [
      ⟨.name, "", "", "蜣蜋", "蜣蜋　"⟩,
      ⟨.alias, "", "", "蛣蜣", "一名蛣蜣。"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "小兒驚癇", "治小兒驚癇，"⟩,
      ⟨.indication, "", "", "瘛瘲", "瘛瘲，"⟩,
      ⟨.indication, "", "", "腹脹", "腹脹，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.indication, "", "", "大人癲疾", "大人癲疾，"⟩,
      ⟨.indication, "", "", "狂昜", "狂昜。"⟩,
      ⟨.habitat, "", "", "池澤", "生池澤。"⟩]⟩,
    []⟩,
  ⟨345, 1078, "三四五", "蛞蝓",
    "蛞蝓　一名陵蠡。味鹹，寒，無毒。治賊風喎僻，胅筋及脫肛，驚癇，攣縮。生池澤及陰地、沙石、垣下。",
    ⟨.main, "蛞蝓", [
      ⟨.name, "", "", "蛞蝓", "蛞蝓　"⟩,
      ⟨.alias, "", "", "陵蠡", "一名陵蠡。"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "賊風喎僻", "治賊風喎僻，"⟩,
      ⟨.indication, "", "", "胅筋及脫肛", "胅筋及脫肛，"⟩,
      ⟨.indication, "", "", "驚癇", "驚癇，"⟩,
      ⟨.indication, "", "", "攣縮", "攣縮。"⟩,
      ⟨.habitat, "", "", "池澤及陰地、沙石、垣下", "生池澤及陰地、沙石、垣下。"⟩]⟩,
    []⟩]

#guard rows.all Drug.wellFormed

theorem ordered : rows.map Drug.number = List.range' 327 19 ∧
    rows.map Drug.line = List.range' 1024 19 3 := ⟨rfl, rfl⟩

theorem consistent : ∃ m, Fits rows m := ⟨_, compatible rows⟩

set_option maxRecDepth 4000 in
theorem bridge : rows.map projection = ((entries.drop 86).take 19).map prior := rfl

theorem rejectDefault :
    rows[4]?.map (·.main.tox.assertion) = some none ∧
    rows[4]?.map (·.main.tox.assertion) ≠ some (some false) := by decide

theorem camelRecorded1 : has rows ⟨327, .added, "駱駝毛", .description, "", "", "尤良"⟩ = true := by decide

theorem camelRecorded1InModel : ∀ m, Fits rows m → m ⟨327, .added, "駱駝毛", .description, "", "", "尤良"⟩ :=
  entails rows _ camelRecorded1

theorem camelRecorded2 : has rows ⟨327, .main, "六畜毛蹄甲", .toxicity, "", "", "有毒"⟩ = true := by decide

theorem camelRecorded2InModel : ∀ m, Fits rows m → m ⟨327, .main, "六畜毛蹄甲", .toxicity, "", "", "有毒"⟩ :=
  entails rows _ camelRecorded2

theorem camelMissing1 : has rows ⟨327, .main, "六畜毛蹄甲", .description, "", "", "尤良"⟩ = false := by decide

theorem camelOpen1 :
    (∃ m, Fits rows m ∧ m ⟨327, .main, "六畜毛蹄甲", .description, "", "", "尤良"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨327, .main, "六畜毛蹄甲", .description, "", "", "尤良"⟩) :=
  blocked rows _ camelMissing1

theorem camelMissing2 : has rows ⟨327, .added, "駱駝毛", .toxicity, "", "", "有毒"⟩ = false := by decide

theorem camelOpen2 :
    (∃ m, Fits rows m ∧ m ⟨327, .added, "駱駝毛", .toxicity, "", "", "有毒"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨327, .added, "駱駝毛", .toxicity, "", "", "有毒"⟩) :=
  blocked rows _ camelMissing2

theorem silenceRecorded1 : has rows ⟨331, .main, "鼺鼠", .nature, "", "", "微溫"⟩ = true := by decide

theorem silenceRecorded1InModel : ∀ m, Fits rows m → m ⟨331, .main, "鼺鼠", .nature, "", "", "微溫"⟩ :=
  entails rows _ silenceRecorded1

theorem silenceMissing1 : has rows ⟨331, .main, "鼺鼠", .toxicity, "", "", "無毒"⟩ = false := by decide

theorem silenceOpen1 :
    (∃ m, Fits rows m ∧ m ⟨331, .main, "鼺鼠", .toxicity, "", "", "無毒"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨331, .main, "鼺鼠", .toxicity, "", "", "無毒"⟩) :=
  blocked rows _ silenceMissing1

theorem silenceMissing2 : has rows ⟨331, .main, "鼺鼠", .toxicity, "", "", "有毒"⟩ = false := by decide

theorem silenceOpen2 :
    (∃ m, Fits rows m ∧ m ⟨331, .main, "鼺鼠", .toxicity, "", "", "有毒"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨331, .main, "鼺鼠", .toxicity, "", "", "有毒"⟩) :=
  blocked rows _ silenceMissing2

def findings : List Finding := [
  table "BC327" rows [``consistent, ``ordered, ``bridge, ``MedicalHarness.MateriaMedica.majority_stable, ``MedicalHarness.MateriaMedica.dahuang_refutes_every_completion, ``MedicalHarness.MateriaMedica.exact_endpoints, ``rejectDefault]
    "骆驼毛保留特指。第 331 条题头括注与正文分别存录，未记毒性。第 342 条酒者杀之的指代存疑。第 344 条题文异形不改。 按下品主条与原表逐一核对编号、题名、行号和毒性，原表疑点及两种计数读法保留。",
  { id := "BC327.camel"
    question := "骆驼毛尤良能否推广给六畜毛蹄甲？"
    evidence := [⟨"BC327", 1025, "六畜毛蹄甲　味鹹，平，有毒"⟩, ⟨"BC327", 1025, "駱駝毛，尤良"⟩]
    premises := ["泛称和特指分别取各自段落，不预设动物来源的包含关系。"]
    result := "尤良只接骆驼毛。不能把这一限定推广到泛称，或把主条的有毒转给特指项。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``camelRecorded1InModel, ``camelRecorded1, ``camelRecorded2InModel, ``camelRecorded2, ``camelOpen1, ``camelMissing1, ``camelOpen2, ``camelMissing2]
    data := Json.obj [("check1", checkClaim rows ⟨327, .added, "駱駝毛", .description, "", "", "尤良"⟩), ("check2", checkClaim rows ⟨327, .main, "六畜毛蹄甲", .toxicity, "", "", "有毒"⟩), ("check3", checkClaim rows ⟨327, .main, "六畜毛蹄甲", .description, "", "", "尤良"⟩), ("check4", checkClaim rows ⟨327, .added, "駱駝毛", .toxicity, "", "", "有毒"⟩)] },
  { id := "BC327.silence"
    question := "第 331 条的微温能否补出无毒？"
    evidence := [⟨"BC327", 1036, "鼺（鼯）鼠"⟩, ⟨"BC327", 1037, "鼺鼠　微溫。主墮胎，令產易"⟩]
    premises := ["括注保留在题名。微温为性，毒性没有对应措辞。"]
    result := "微温可查，毒性未定。若把未记替换为无毒，新投影会与原表冲突。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``silenceRecorded1InModel, ``silenceRecorded1, ``silenceOpen1, ``silenceMissing1, ``silenceOpen2, ``silenceMissing2, ``rejectDefault]
    data := Json.obj [("check1", checkClaim rows ⟨331, .main, "鼺鼠", .nature, "", "", "微溫"⟩), ("check2", checkClaim rows ⟨331, .main, "鼺鼠", .toxicity, "", "", "無毒"⟩), ("check3", checkClaim rows ⟨331, .main, "鼺鼠", .toxicity, "", "", "有毒"⟩)] }]

end MedicalHarness.Studies.BC327
