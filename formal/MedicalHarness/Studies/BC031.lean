import MedicalHarness.Studies.BCCore

namespace MedicalHarness.Studies.BC031
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.MateriaMedica
open MedicalHarness.Studies.BCCore

def rows : List Drug := [
  ⟨31, 132, "三十一", "蓍實",
    "蓍實　味苦，平，無毒。主益氣，充肌膚，明目，聰慧先知。久服不饑，不老，輕身。生山谷。",
    ⟨.main, "蓍實", [
      ⟨.name, "", "", "蓍實", "蓍實　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "益", "氣", "主益氣，"⟩,
      ⟨.effect, "", "充", "肌膚", "充肌膚，"⟩,
      ⟨.effect, "", "明", "目", "明目，"⟩,
      ⟨.effect, "", "", "聰慧先知", "聰慧先知。"⟩,
      ⟨.effect, "久服", "", "不饑", "久服不饑，"⟩,
      ⟨.effect, "久服", "", "不老", "不老，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨32, 135, "三十二", "赤芝",
    "赤芝　一名丹芝味苦，平，無毒。治胸中結，益心氣，補中，增智慧，不忘。久食輕身，不老，延年，神仙。生山谷。",
    ⟨.main, "赤芝", [
      ⟨.name, "", "", "赤芝", "赤芝　"⟩,
      ⟨.alias, "", "", "丹芝", "一名丹芝"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "胸中結", "治胸中結，"⟩,
      ⟨.effect, "", "益", "心氣", "益心氣，"⟩,
      ⟨.effect, "", "補", "中", "補中，"⟩,
      ⟨.effect, "", "增", "智慧", "增智慧，"⟩,
      ⟨.effect, "", "", "不忘", "不忘。"⟩,
      ⟨.effect, "久食", "", "輕身", "久食輕身，"⟩,
      ⟨.effect, "久食", "", "不老", "不老，"⟩,
      ⟨.effect, "久食", "延", "年", "延年，"⟩,
      ⟨.effect, "久食", "", "神仙", "神仙。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨33, 138, "三十三", "黑芝",
    "黑芝　一名玄芝。味鹹，平，無毒。治癃，利水道，益腎氣，通九竅，聰察。久食輕身，不老，延年，神仙。生山谷。",
    ⟨.main, "黑芝", [
      ⟨.name, "", "", "黑芝", "黑芝　"⟩,
      ⟨.alias, "", "", "玄芝", "一名玄芝。"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "癃", "治癃，"⟩,
      ⟨.effect, "", "利", "水道", "利水道，"⟩,
      ⟨.effect, "", "益", "腎氣", "益腎氣，"⟩,
      ⟨.effect, "", "通", "九竅", "通九竅，"⟩,
      ⟨.effect, "", "", "聰察", "聰察。"⟩,
      ⟨.effect, "久食", "", "輕身", "久食輕身，"⟩,
      ⟨.effect, "久食", "", "不老", "不老，"⟩,
      ⟨.effect, "久食", "延", "年", "延年，"⟩,
      ⟨.effect, "久食", "", "神仙", "神仙。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨34, 141, "三十四", "青芝",
    "青芝　一名龍芝。味酸，平，無毒。主明目，補肝氣，安精魂，仁恕。久食輕身，不老，延年，神仙。生山谷。",
    ⟨.main, "青芝", [
      ⟨.name, "", "", "青芝", "青芝　"⟩,
      ⟨.alias, "", "", "龍芝", "一名龍芝。"⟩,
      ⟨.taste, "", "", "酸", "味酸，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "明", "目", "主明目，"⟩,
      ⟨.effect, "", "補", "肝氣", "補肝氣，"⟩,
      ⟨.effect, "", "安", "精魂", "安精魂，"⟩,
      ⟨.effect, "", "", "仁恕", "仁恕。"⟩,
      ⟨.effect, "久食", "", "輕身", "久食輕身，"⟩,
      ⟨.effect, "久食", "", "不老", "不老，"⟩,
      ⟨.effect, "久食", "延", "年", "延年，"⟩,
      ⟨.effect, "久食", "", "神仙", "神仙。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨35, 144, "三十五", "白芝",
    "白芝　一名玉芝。味辛，平，無毒。治欬逆上氣，益肺氣，通利口鼻，強志意，勇悍，安魂。久食輕身，不老，延年，神仙。生山谷。",
    ⟨.main, "白芝", [
      ⟨.name, "", "", "白芝", "白芝　"⟩,
      ⟨.alias, "", "", "玉芝", "一名玉芝。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "欬逆上氣", "治欬逆上氣，"⟩,
      ⟨.effect, "", "益", "肺氣", "益肺氣，"⟩,
      ⟨.effect, "", "通利", "口鼻", "通利口鼻，"⟩,
      ⟨.effect, "", "強", "志意", "強志意，"⟩,
      ⟨.effect, "", "", "勇悍", "勇悍，"⟩,
      ⟨.effect, "", "安", "魂", "安魂。"⟩,
      ⟨.effect, "久食", "", "輕身", "久食輕身，"⟩,
      ⟨.effect, "久食", "", "不老", "不老，"⟩,
      ⟨.effect, "久食", "延", "年", "延年，"⟩,
      ⟨.effect, "久食", "", "神仙", "神仙。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨36, 147, "三十六", "黃芝",
    "黃芝　一名金芝。味甘，平，無毒。治心腹五邪，益脾氣，安神，忠信和樂。久食輕身，不老，延年，神仙。生山谷中。",
    ⟨.main, "黃芝", [
      ⟨.name, "", "", "黃芝", "黃芝　"⟩,
      ⟨.alias, "", "", "金芝", "一名金芝。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "心腹五邪", "治心腹五邪，"⟩,
      ⟨.effect, "", "益", "脾氣", "益脾氣，"⟩,
      ⟨.effect, "", "安", "神", "安神，"⟩,
      ⟨.effect, "", "", "忠信和樂", "忠信和樂。"⟩,
      ⟨.effect, "久食", "", "輕身", "久食輕身，"⟩,
      ⟨.effect, "久食", "", "不老", "不老，"⟩,
      ⟨.effect, "久食", "延", "年", "延年，"⟩,
      ⟨.effect, "久食", "", "神仙", "神仙。"⟩,
      ⟨.habitat, "", "", "山谷中", "生山谷中。"⟩]⟩,
    []⟩,
  ⟨37, 150, "三十七", "紫芝",
    "紫芝　一名木芝。味甘，溫，無毒。治耳聾，利關節，保神，益精氣，堅筋骨，好顏色。久服輕身，不老，延年。生山谷。",
    ⟨.main, "紫芝", [
      ⟨.name, "", "", "紫芝", "紫芝　"⟩,
      ⟨.alias, "", "", "木芝", "一名木芝。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "耳聾", "治耳聾，"⟩,
      ⟨.effect, "", "利", "關節", "利關節，"⟩,
      ⟨.effect, "", "保", "神", "保神，"⟩,
      ⟨.effect, "", "益", "精氣", "益精氣，"⟩,
      ⟨.effect, "", "堅", "筋骨", "堅筋骨，"⟩,
      ⟨.effect, "", "", "好顏色", "好顏色。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "", "不老", "不老，"⟩,
      ⟨.effect, "久服", "延", "年", "延年。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨38, 153, "三十八", "卷柏",
    "卷柏　一名萬歲。味辛，溫，無毒。治五臟邪氣，女子陰中寒熱痛，癥瘕，血閉，絕子。久服輕身，和顏色。生山谷石間。",
    ⟨.main, "卷柏", [
      ⟨.name, "", "", "卷柏", "卷柏　"⟩,
      ⟨.alias, "", "", "萬歲", "一名萬歲。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "五臟邪氣", "治五臟邪氣，"⟩,
      ⟨.indication, "", "", "女子陰中寒熱痛", "女子陰中寒熱痛，"⟩,
      ⟨.indication, "", "", "癥瘕", "癥瘕，"⟩,
      ⟨.indication, "", "", "血閉", "血閉，"⟩,
      ⟨.indication, "", "", "絕子", "絕子。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "和", "顏色", "和顏色。"⟩,
      ⟨.habitat, "", "", "山谷石間", "生山谷石間。"⟩]⟩,
    []⟩,
  ⟨39, 156, "三十九", "藍實",
    "藍實　味苦，寒，無毒。主解諸毒，殺蠱，疰鬼，螫毒。久服頭不白，輕身。生平澤。",
    ⟨.main, "藍實", [
      ⟨.name, "", "", "藍實", "藍實　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "解", "諸毒", "主解諸毒，"⟩,
      ⟨.effect, "", "殺", "蠱", "殺蠱，"⟩,
      ⟨.indication, "", "", "疰鬼", "疰鬼，"⟩,
      ⟨.indication, "", "", "螫毒", "螫毒。"⟩,
      ⟨.effect, "久服", "", "頭不白", "久服頭不白，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身。"⟩,
      ⟨.habitat, "", "", "平澤", "生平澤。"⟩]⟩,
    []⟩,
  ⟨40, 159, "四十", "蘪蕪",
    "蘪蕪　一名薇蕪。味辛，溫，無毒。治欬逆，定驚氣，辟邪惡，除蟲毒，鬼疰，去三蟲。久服通神。生川澤。",
    ⟨.main, "蘪蕪", [
      ⟨.name, "", "", "蘪蕪", "蘪蕪　"⟩,
      ⟨.alias, "", "", "薇蕪", "一名薇蕪。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "欬逆", "治欬逆，"⟩,
      ⟨.effect, "", "定", "驚氣", "定驚氣，"⟩,
      ⟨.effect, "", "辟", "邪惡", "辟邪惡，"⟩,
      ⟨.effect, "", "除", "蟲毒", "除蟲毒，"⟩,
      ⟨.indication, "", "", "鬼疰", "鬼疰，"⟩,
      ⟨.effect, "", "去", "三蟲", "去三蟲。"⟩,
      ⟨.effect, "久服", "通", "神", "久服通神。"⟩,
      ⟨.habitat, "", "", "川澤", "生川澤。"⟩]⟩,
    []⟩,
  ⟨41, 162, "四十一", "丹參",
    "丹參　一名郄蟬草。味苦，微寒，無毒。治心腹邪氣，腸鳴幽幽如走水，寒熱積聚，破癥，除瘕，止煩滿，益氣。生川谷。",
    ⟨.main, "丹參", [
      ⟨.name, "", "", "丹參", "丹參　"⟩,
      ⟨.alias, "", "", "郄蟬草", "一名郄蟬草。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "微寒", "微寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "心腹邪氣", "治心腹邪氣，"⟩,
      ⟨.indication, "", "", "腸鳴幽幽如走水", "腸鳴幽幽如走水，"⟩,
      ⟨.indication, "", "", "寒熱積聚", "寒熱積聚，"⟩,
      ⟨.effect, "", "破", "癥", "破癥，"⟩,
      ⟨.effect, "", "除", "瘕", "除瘕，"⟩,
      ⟨.effect, "", "止", "煩滿", "止煩滿，"⟩,
      ⟨.effect, "", "益", "氣", "益氣。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨42, 165, "四十二", "絡石",
    "絡石　一名鯪石。味苦，溫，無毒。治風熱，死肌，癰傷，口乾，舌焦，癰腫不消，喉舌腫，水漿不下。久服輕身，明目，潤澤，好顏色，不老，延年。生川谷。",
    ⟨.main, "絡石", [
      ⟨.name, "", "", "絡石", "絡石　"⟩,
      ⟨.alias, "", "", "鯪石", "一名鯪石。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "風熱", "治風熱，"⟩,
      ⟨.indication, "", "", "死肌", "死肌，"⟩,
      ⟨.indication, "", "", "癰傷", "癰傷，"⟩,
      ⟨.indication, "", "", "口乾", "口乾，"⟩,
      ⟨.indication, "", "", "舌焦", "舌焦，"⟩,
      ⟨.indication, "", "", "癰腫不消", "癰腫不消，"⟩,
      ⟨.indication, "", "", "喉舌腫", "喉舌腫，"⟩,
      ⟨.indication, "", "", "水漿不下", "水漿不下。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "明", "目", "明目，"⟩,
      ⟨.effect, "久服", "", "潤澤", "潤澤，"⟩,
      ⟨.effect, "久服", "", "好顏色", "好顏色，"⟩,
      ⟨.effect, "久服", "", "不老", "不老，"⟩,
      ⟨.effect, "久服", "延", "年", "延年。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨43, 168, "四十三", "蒺䔧子肉",
    "蒺䔧子　一名旁通，一名屈人，一名止行，一名升推，一名犲羽。味苦，溫，無毒。治惡血，破癥結積聚，喉痹，乳難。久服長肌肉，明目，輕身。生平澤或道傍。",
    ⟨.main, "蒺䔧子", [
      ⟨.name, "", "", "蒺䔧子", "蒺䔧子　"⟩,
      ⟨.alias, "", "", "旁通", "一名旁通，"⟩,
      ⟨.alias, "", "", "屈人", "一名屈人，"⟩,
      ⟨.alias, "", "", "止行", "一名止行，"⟩,
      ⟨.alias, "", "", "升推", "一名升推，"⟩,
      ⟨.alias, "", "", "犲羽", "一名犲羽。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "惡血", "治惡血，"⟩,
      ⟨.effect, "", "破", "癥結積聚", "破癥結積聚，"⟩,
      ⟨.indication, "", "", "喉痹", "喉痹，"⟩,
      ⟨.indication, "", "", "乳難", "乳難。"⟩,
      ⟨.effect, "久服", "長", "肌肉", "久服長肌肉，"⟩,
      ⟨.effect, "久服", "明", "目", "明目，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身。"⟩,
      ⟨.habitat, "", "", "平澤或道傍", "生平澤或道傍。"⟩]⟩,
    []⟩,
  ⟨44, 171, "四十四", "蓯蓉",
    "肉蓯蓉　味甘，微溫，無毒。治五勞七傷，補中，除莖中寒熱痛，養五臟，強陰，益精氣，多子。婦人癥瘕。久服輕身，生山谷。",
    ⟨.main, "肉蓯蓉", [
      ⟨.name, "", "", "肉蓯蓉", "肉蓯蓉　"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "微溫", "微溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "五勞七傷", "治五勞七傷，"⟩,
      ⟨.effect, "", "補", "中", "補中，"⟩,
      ⟨.effect, "", "除", "莖中寒熱痛", "除莖中寒熱痛，"⟩,
      ⟨.effect, "", "養", "五臟", "養五臟，"⟩,
      ⟨.effect, "", "強", "陰", "強陰，"⟩,
      ⟨.effect, "", "益", "精氣", "益精氣，"⟩,
      ⟨.effect, "", "", "多子", "多子。"⟩,
      ⟨.indication, "", "", "婦人癥瘕", "婦人癥瘕。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨45, 174, "四十五", "防風",
    "防風　一名銅芸。味甘，溫，無毒。。治大風，頭眩痛，惡風，風邪，目盲無所見，風行周身，骨節疼痹，煩滿。久服輕身。生川澤。",
    ⟨.main, "防風", [
      ⟨.name, "", "", "防風", "防風　"⟩,
      ⟨.alias, "", "", "銅芸", "一名銅芸。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。。"⟩,
      ⟨.indication, "", "", "大風", "治大風，"⟩,
      ⟨.indication, "", "", "頭眩痛", "頭眩痛，"⟩,
      ⟨.indication, "", "", "惡風", "惡風，"⟩,
      ⟨.indication, "", "", "風邪", "風邪，"⟩,
      ⟨.indication, "", "", "目盲無所見", "目盲無所見，"⟩,
      ⟨.indication, "", "", "風行周身", "風行周身，"⟩,
      ⟨.indication, "", "", "骨節疼痹", "骨節疼痹，"⟩,
      ⟨.indication, "", "", "煩滿", "煩滿。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身。"⟩,
      ⟨.habitat, "", "", "川澤", "生川澤。"⟩]⟩,
    []⟩]

#guard rows.all Drug.wellFormed

theorem ordered : rows.map Drug.number = List.range' 31 15 ∧
    rows.map Drug.line = List.range' 132 15 3 := ⟨rfl, rfl⟩

theorem consistent : ∃ m, Fits rows m := ⟨_, compatible rows⟩

theorem zhiRecorded1 : has rows ⟨32, .main, "赤芝", .effect, "久食", "", "輕身"⟩ = true := by decide

theorem zhiRecorded1InModel : ∀ m, Fits rows m → m ⟨32, .main, "赤芝", .effect, "久食", "", "輕身"⟩ :=
  entails rows _ zhiRecorded1

theorem zhiRecorded2 : has rows ⟨33, .main, "黑芝", .effect, "久食", "", "輕身"⟩ = true := by decide

theorem zhiRecorded2InModel : ∀ m, Fits rows m → m ⟨33, .main, "黑芝", .effect, "久食", "", "輕身"⟩ :=
  entails rows _ zhiRecorded2

theorem zhiRecorded3 : has rows ⟨34, .main, "青芝", .effect, "久食", "", "輕身"⟩ = true := by decide

theorem zhiRecorded3InModel : ∀ m, Fits rows m → m ⟨34, .main, "青芝", .effect, "久食", "", "輕身"⟩ :=
  entails rows _ zhiRecorded3

theorem zhiRecorded4 : has rows ⟨35, .main, "白芝", .effect, "久食", "", "輕身"⟩ = true := by decide

theorem zhiRecorded4InModel : ∀ m, Fits rows m → m ⟨35, .main, "白芝", .effect, "久食", "", "輕身"⟩ :=
  entails rows _ zhiRecorded4

theorem zhiRecorded5 : has rows ⟨36, .main, "黃芝", .effect, "久食", "", "輕身"⟩ = true := by decide

theorem zhiRecorded5InModel : ∀ m, Fits rows m → m ⟨36, .main, "黃芝", .effect, "久食", "", "輕身"⟩ :=
  entails rows _ zhiRecorded5

theorem zhiRecorded6 : has rows ⟨37, .main, "紫芝", .effect, "久服", "", "輕身"⟩ = true := by decide

theorem zhiRecorded6InModel : ∀ m, Fits rows m → m ⟨37, .main, "紫芝", .effect, "久服", "", "輕身"⟩ :=
  entails rows _ zhiRecorded6

theorem zhiMissing1 : has rows ⟨37, .main, "紫芝", .effect, "久食", "", "輕身"⟩ = false := by decide

theorem zhiOpen1 :
    (∃ m, Fits rows m ∧ m ⟨37, .main, "紫芝", .effect, "久食", "", "輕身"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨37, .main, "紫芝", .effect, "久食", "", "輕身"⟩) :=
  blocked rows _ zhiMissing1

theorem redRecorded1 : has rows ⟨32, .main, "赤芝", .alias, "", "", "丹芝"⟩ = true := by decide

theorem redRecorded1InModel : ∀ m, Fits rows m → m ⟨32, .main, "赤芝", .alias, "", "", "丹芝"⟩ :=
  entails rows _ redRecorded1

theorem redRecorded2 : has rows ⟨32, .main, "赤芝", .taste, "", "", "苦"⟩ = true := by decide

theorem redRecorded2InModel : ∀ m, Fits rows m → m ⟨32, .main, "赤芝", .taste, "", "", "苦"⟩ :=
  entails rows _ redRecorded2

theorem redRecorded3 : has rows ⟨33, .main, "黑芝", .alias, "", "", "玄芝"⟩ = true := by decide

theorem redRecorded3InModel : ∀ m, Fits rows m → m ⟨33, .main, "黑芝", .alias, "", "", "玄芝"⟩ :=
  entails rows _ redRecorded3

theorem redRecorded4 : has rows ⟨33, .main, "黑芝", .taste, "", "", "鹹"⟩ = true := by decide

theorem redRecorded4InModel : ∀ m, Fits rows m → m ⟨33, .main, "黑芝", .taste, "", "", "鹹"⟩ :=
  entails rows _ redRecorded4

theorem redMissing1 : has rows ⟨32, .main, "赤芝", .alias, "", "", "玄芝"⟩ = false := by decide

theorem redOpen1 :
    (∃ m, Fits rows m ∧ m ⟨32, .main, "赤芝", .alias, "", "", "玄芝"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨32, .main, "赤芝", .alias, "", "", "玄芝"⟩) :=
  blocked rows _ redMissing1

def findings : List Finding := [
  table "BC031" rows [``consistent, ``ordered]
    "第 32 条依前后五芝的一名与味的结构在丹芝后分读，不改原字。第 43、44 条题名与正文交界有异，保留两边原样，不移字。",
  { id := "BC031.zhi"
    question := "六芝都可以按久食轻身来读吗？"
    evidence := [⟨"BC031", 136, "赤芝　一名丹芝味苦，平，無毒。治胸中結，益心氣，補中，增智慧，不忘。久食輕身，不老，延年，神仙。生山谷。"⟩, ⟨"BC031", 139, "黑芝　一名玄芝。味鹹，平，無毒。治癃，利水道，益腎氣，通九竅，聰察。久食輕身，不老，延年，神仙。生山谷。"⟩, ⟨"BC031", 142, "青芝　一名龍芝。味酸，平，無毒。主明目，補肝氣，安精魂，仁恕。久食輕身，不老，延年，神仙。生山谷。"⟩, ⟨"BC031", 145, "白芝　一名玉芝。味辛，平，無毒。治欬逆上氣，益肺氣，通利口鼻，強志意，勇悍，安魂。久食輕身，不老，延年，神仙。生山谷。"⟩, ⟨"BC031", 148, "黃芝　一名金芝。味甘，平，無毒。治心腹五邪，益脾氣，安神，忠信和樂。久食輕身，不老，延年，神仙。生山谷中。"⟩, ⟨"BC031", 151, "紫芝　一名木芝。味甘，溫，無毒。治耳聾，利關節，保神，益精氣，堅筋骨，好顏色。久服輕身，不老，延年。生山谷。"⟩]
    premises := ["第 32 至 36 条按久食分读，第 37 条保留久服，两词不自动替换。"]
    result := "前五芝列久食轻身，紫芝列久服轻身。名称末字相同不能把六条的条件或性味合并。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``zhiRecorded1InModel, ``zhiRecorded1, ``zhiRecorded2InModel, ``zhiRecorded2, ``zhiRecorded3InModel, ``zhiRecorded3, ``zhiRecorded4InModel, ``zhiRecorded4, ``zhiRecorded5InModel, ``zhiRecorded5, ``zhiRecorded6InModel, ``zhiRecorded6, ``zhiOpen1, ``zhiMissing1]
    data := Json.obj [("check1", checkClaim rows ⟨32, .main, "赤芝", .effect, "久食", "", "輕身"⟩), ("check2", checkClaim rows ⟨33, .main, "黑芝", .effect, "久食", "", "輕身"⟩), ("check3", checkClaim rows ⟨34, .main, "青芝", .effect, "久食", "", "輕身"⟩), ("check4", checkClaim rows ⟨35, .main, "白芝", .effect, "久食", "", "輕身"⟩), ("check5", checkClaim rows ⟨36, .main, "黃芝", .effect, "久食", "", "輕身"⟩), ("check6", checkClaim rows ⟨37, .main, "紫芝", .effect, "久服", "", "輕身"⟩), ("check7", checkClaim rows ⟨37, .main, "紫芝", .effect, "久食", "", "輕身"⟩)] },
  { id := "BC031.red"
    question := "赤芝连写处能否保留丹芝、苦两个字段，并与黑芝区分？"
    evidence := [⟨"BC031", 136, "一名丹芝味苦，平，無毒"⟩, ⟨"BC031", 139, "一名玄芝。味鹹，平，無毒"⟩]
    premises := ["以邻条平行句式为分读根据。这一解析假设可以替换。"]
    result := "赤芝别名丹芝，味苦。黑芝别名玄芝，味咸。共同的平、无毒不足以转移别名。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``redRecorded1InModel, ``redRecorded1, ``redRecorded2InModel, ``redRecorded2, ``redRecorded3InModel, ``redRecorded3, ``redRecorded4InModel, ``redRecorded4, ``redOpen1, ``redMissing1]
    data := Json.obj [("check1", checkClaim rows ⟨32, .main, "赤芝", .alias, "", "", "丹芝"⟩), ("check2", checkClaim rows ⟨32, .main, "赤芝", .taste, "", "", "苦"⟩), ("check3", checkClaim rows ⟨33, .main, "黑芝", .alias, "", "", "玄芝"⟩), ("check4", checkClaim rows ⟨33, .main, "黑芝", .taste, "", "", "鹹"⟩), ("check5", checkClaim rows ⟨32, .main, "赤芝", .alias, "", "", "玄芝"⟩)] }]

end MedicalHarness.Studies.BC031
