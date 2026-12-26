import MedicalHarness.Studies.BCCore

namespace MedicalHarness.Studies.BC241
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.MateriaMedica
open MedicalHarness.Studies.BCCore

def rows : List Drug := [
  ⟨241, 766, "二四一", "附子",
    "附子　一名茛。味辛，溫，有大毒。治風寒，欬逆，邪氣，溫中，金瘡，破癥堅，積聚，血瘕，寒濕痿躄，拘孿，膝痛，不能行步。生山谷。",
    ⟨.main, "附子", [
      ⟨.name, "", "", "附子", "附子　"⟩,
      ⟨.alias, "", "", "茛", "一名茛。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "有大毒", "有大毒。"⟩,
      ⟨.indication, "", "", "風寒", "治風寒，"⟩,
      ⟨.indication, "", "", "欬逆", "欬逆，"⟩,
      ⟨.indication, "", "", "邪氣", "邪氣，"⟩,
      ⟨.effect, "", "溫", "中", "溫中，"⟩,
      ⟨.indication, "", "", "金瘡", "金瘡，"⟩,
      ⟨.effect, "", "破", "癥堅", "破癥堅，"⟩,
      ⟨.indication, "", "", "積聚", "積聚，"⟩,
      ⟨.indication, "", "", "血瘕", "血瘕，"⟩,
      ⟨.indication, "", "", "寒濕痿躄", "寒濕痿躄，"⟩,
      ⟨.indication, "", "", "拘孿", "拘孿，"⟩,
      ⟨.indication, "", "", "膝痛", "膝痛，"⟩,
      ⟨.indication, "", "", "不能行步", "不能行步。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨242, 769, "二四二", "烏頭",
    "烏頭　一名奚毒，一名即子，一名烏喙。味辛，溫，有大毒。治中風，惡風洒洒，出汗，除寒濕痹，欬逆上氣，破積聚，寒熱。其汁，煎之名射罔。殺禽獸。生山谷。",
    ⟨.main, "烏頭", [
      ⟨.name, "", "", "烏頭", "烏頭　"⟩,
      ⟨.alias, "", "", "奚毒", "一名奚毒，"⟩,
      ⟨.alias, "", "", "即子", "一名即子，"⟩,
      ⟨.alias, "", "", "烏喙", "一名烏喙。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "有大毒", "有大毒。"⟩,
      ⟨.indication, "", "", "中風", "治中風，"⟩,
      ⟨.indication, "", "", "惡風洒洒", "惡風洒洒，"⟩,
      ⟨.effect, "", "出", "汗", "出汗，"⟩,
      ⟨.effect, "", "除", "寒濕痹", "除寒濕痹，"⟩,
      ⟨.indication, "", "", "欬逆上氣", "欬逆上氣，"⟩,
      ⟨.effect, "", "破", "積聚", "破積聚，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱。"⟩]⟩,
    [⟨.part, "其汁", [
      ⟨.name, "", "", "其汁", "其汁，"⟩,
      ⟨.preparation, "", "", "煎之", "煎之"⟩,
      ⟨.alias, "煎之", "", "射罔", "名射罔。"⟩,
      ⟨.effect, "煎之", "殺", "禽獸", "殺禽獸。"⟩]⟩,
    ⟨.context, "烏頭", [
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩]⟩,
  ⟨243, 772, "二四三", "天雄",
    "天雄　一名白幕。味辛，溫，有大毒。治大風，寒濕痹，歷節痛，拘孿緩急，破積聚、邪氣，金瘡，強筋骨，輕身，健行。生山谷。",
    ⟨.main, "天雄", [
      ⟨.name, "", "", "天雄", "天雄　"⟩,
      ⟨.alias, "", "", "白幕", "一名白幕。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "有大毒", "有大毒。"⟩,
      ⟨.indication, "", "", "大風", "治大風，"⟩,
      ⟨.indication, "", "", "寒濕痹", "寒濕痹，"⟩,
      ⟨.indication, "", "", "歷節痛", "歷節痛，"⟩,
      ⟨.indication, "", "", "拘孿緩急", "拘孿緩急，"⟩,
      ⟨.effect, "", "破", "積聚、邪氣", "破積聚、邪氣，"⟩,
      ⟨.indication, "", "", "金瘡", "金瘡，"⟩,
      ⟨.effect, "", "強", "筋骨", "強筋骨，"⟩,
      ⟨.effect, "", "", "輕身", "輕身，"⟩,
      ⟨.effect, "", "", "健行", "健行。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨244, 775, "二四四", "半夏",
    "半夏　一名地文，一名水玉。味辛，平，有毒。治傷寒，寒熱，心下堅，下氣，喉咽腫痛，頭眩，胸脹，欬逆，腸鳴，止汗。生山谷。",
    ⟨.main, "半夏", [
      ⟨.name, "", "", "半夏", "半夏　"⟩,
      ⟨.alias, "", "", "地文", "一名地文，"⟩,
      ⟨.alias, "", "", "水玉", "一名水玉。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "傷寒", "治傷寒，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.indication, "", "", "心下堅", "心下堅，"⟩,
      ⟨.effect, "", "下", "氣", "下氣，"⟩,
      ⟨.indication, "", "", "喉咽腫痛", "喉咽腫痛，"⟩,
      ⟨.indication, "", "", "頭眩", "頭眩，"⟩,
      ⟨.indication, "", "", "胸脹", "胸脹，"⟩,
      ⟨.indication, "", "", "欬逆", "欬逆，"⟩,
      ⟨.indication, "", "", "腸鳴", "腸鳴，"⟩,
      ⟨.effect, "", "止", "汗", "止汗。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨245, 778, "二四五", "虎掌",
    "虎掌　味苦，溫，有大毒。治心痛，寒熱，結氣，積聚，伏梁，傷筋，痿，拘緩，利水道。生山谷。",
    ⟨.main, "虎掌", [
      ⟨.name, "", "", "虎掌", "虎掌　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "有大毒", "有大毒。"⟩,
      ⟨.indication, "", "", "心痛", "治心痛，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.indication, "", "", "結氣", "結氣，"⟩,
      ⟨.indication, "", "", "積聚", "積聚，"⟩,
      ⟨.indication, "", "", "伏梁", "伏梁，"⟩,
      ⟨.indication, "", "", "傷筋", "傷筋，"⟩,
      ⟨.indication, "", "", "痿", "痿，"⟩,
      ⟨.indication, "", "", "拘緩", "拘緩，"⟩,
      ⟨.effect, "", "利", "水道", "利水道。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨246, 781, "二四六", "鳶尾",
    "鳶尾。味苦，平，有毒。治蠱毒，邪氣，鬼疰，諸毒。破癥瘕，積聚。去水，下三蟲。生山谷。",
    ⟨.main, "鳶尾", [
      ⟨.name, "", "", "鳶尾", "鳶尾。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "蠱毒", "治蠱毒，"⟩,
      ⟨.indication, "", "", "邪氣", "邪氣，"⟩,
      ⟨.indication, "", "", "鬼疰", "鬼疰，"⟩,
      ⟨.indication, "", "", "諸毒", "諸毒。"⟩,
      ⟨.effect, "", "破", "癥瘕", "破癥瘕，"⟩,
      ⟨.indication, "", "", "積聚", "積聚。"⟩,
      ⟨.effect, "", "去", "水", "去水，"⟩,
      ⟨.effect, "", "下", "三蟲", "下三蟲。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨247, 784, "二四七", "大黃",
    "大黃。味苦，寒，無毒。主下瘀血，血閉，寒熱，破癥瘕積聚，留飲，宿食，蕩滌腸胃，推陳致新，通利水穀，調中化食，安和五臟。生山谷。",
    ⟨.main, "大黃", [
      ⟨.name, "", "", "大黃", "大黃。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "下", "瘀血", "主下瘀血，"⟩,
      ⟨.indication, "", "", "血閉", "血閉，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.effect, "", "破", "癥瘕積聚", "破癥瘕積聚，"⟩,
      ⟨.indication, "", "", "留飲", "留飲，"⟩,
      ⟨.indication, "", "", "宿食", "宿食，"⟩,
      ⟨.effect, "", "蕩滌", "腸胃", "蕩滌腸胃，"⟩,
      ⟨.effect, "", "", "推陳致新", "推陳致新，"⟩,
      ⟨.effect, "", "通利", "水穀", "通利水穀，"⟩,
      ⟨.effect, "", "", "調中化食", "調中化食，"⟩,
      ⟨.effect, "", "安和", "五臟", "安和五臟。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨248, 787, "二四八", "葶藶",
    "葶藶　一名大室，一名大適。味辛，寒，無毒。治癥瘕，積聚，結氣，飲食寒熱，破堅，逐邪，通利水道。生平澤及田野。",
    ⟨.main, "葶藶", [
      ⟨.name, "", "", "葶藶", "葶藶　"⟩,
      ⟨.alias, "", "", "大室", "一名大室，"⟩,
      ⟨.alias, "", "", "大適", "一名大適。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "癥瘕", "治癥瘕，"⟩,
      ⟨.indication, "", "", "積聚", "積聚，"⟩,
      ⟨.indication, "", "", "結氣", "結氣，"⟩,
      ⟨.indication, "", "", "飲食寒熱", "飲食寒熱，"⟩,
      ⟨.effect, "", "破", "堅", "破堅，"⟩,
      ⟨.effect, "", "逐", "邪", "逐邪，"⟩,
      ⟨.effect, "", "通利", "水道", "通利水道。"⟩,
      ⟨.habitat, "", "", "平澤及田野", "生平澤及田野。"⟩]⟩,
    []⟩,
  ⟨249, 790, "二四九", "草蒿",
    "草蒿　一名青蒿，一名方潰。味苦，寒，無毒。治疥瘙痂癢，惡瘡，殺蝨，留熱在骨節間，明目。生川澤。",
    ⟨.main, "草蒿", [
      ⟨.name, "", "", "草蒿", "草蒿　"⟩,
      ⟨.alias, "", "", "青蒿", "一名青蒿，"⟩,
      ⟨.alias, "", "", "方潰", "一名方潰。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "疥瘙痂癢", "治疥瘙痂癢，"⟩,
      ⟨.indication, "", "", "惡瘡", "惡瘡，"⟩,
      ⟨.effect, "", "殺", "蝨", "殺蝨，"⟩,
      ⟨.indication, "", "", "留熱在骨節間", "留熱在骨節間，"⟩,
      ⟨.effect, "", "明", "目", "明目。"⟩,
      ⟨.habitat, "", "", "川澤", "生川澤。"⟩]⟩,
    []⟩,
  ⟨250, 793, "二五〇", "旋覆花",
    "旋覆花　一名金沸草，一名盛椹。味鹹，溫，有小毒。治結氣，脅下滿，驚悸，除水，去五臟間寒熱，補中，下氣。生平澤川谷。",
    ⟨.main, "旋覆花", [
      ⟨.name, "", "", "旋覆花", "旋覆花　"⟩,
      ⟨.alias, "", "", "金沸草", "一名金沸草，"⟩,
      ⟨.alias, "", "", "盛椹", "一名盛椹。"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "有小毒", "有小毒。"⟩,
      ⟨.indication, "", "", "結氣", "治結氣，"⟩,
      ⟨.indication, "", "", "脅下滿", "脅下滿，"⟩,
      ⟨.indication, "", "", "驚悸", "驚悸，"⟩,
      ⟨.effect, "", "除", "水", "除水，"⟩,
      ⟨.effect, "", "去", "五臟間寒熱", "去五臟間寒熱，"⟩,
      ⟨.effect, "", "補", "中", "補中，"⟩,
      ⟨.effect, "", "下", "氣", "下氣。"⟩,
      ⟨.habitat, "", "", "平澤川谷", "生平澤川谷。"⟩]⟩,
    []⟩,
  ⟨251, 796, "二五一", "藜蘆",
    "藜蘆　一名蔥苒。味辛，寒，有毒。治蠱毒，欬逆，泄利，腸澼，頭瘍，疥瘙，惡瘡，殺諸蟲毒，去死肌。生山谷。",
    ⟨.main, "藜蘆", [
      ⟨.name, "", "", "藜蘆", "藜蘆　"⟩,
      ⟨.alias, "", "", "蔥苒", "一名蔥苒。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "蠱毒", "治蠱毒，"⟩,
      ⟨.indication, "", "", "欬逆", "欬逆，"⟩,
      ⟨.indication, "", "", "泄利", "泄利，"⟩,
      ⟨.indication, "", "", "腸澼", "腸澼，"⟩,
      ⟨.indication, "", "", "頭瘍", "頭瘍，"⟩,
      ⟨.indication, "", "", "疥瘙", "疥瘙，"⟩,
      ⟨.indication, "", "", "惡瘡", "惡瘡，"⟩,
      ⟨.effect, "", "殺", "諸蟲毒", "殺諸蟲毒，"⟩,
      ⟨.effect, "", "去", "死肌", "去死肌。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨252, 799, "二五二", "鉤吻",
    "鉤吻　一名野葛。味辛，溫，有大毒。治金瘡，乳痙，中惡風，欬逆上氣，水腫，殺鬼疰，蠱毒。生山谷。",
    ⟨.main, "鉤吻", [
      ⟨.name, "", "", "鉤吻", "鉤吻　"⟩,
      ⟨.alias, "", "", "野葛", "一名野葛。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "有大毒", "有大毒。"⟩,
      ⟨.indication, "", "", "金瘡", "治金瘡，"⟩,
      ⟨.indication, "", "", "乳痙", "乳痙，"⟩,
      ⟨.indication, "", "", "中惡風", "中惡風，"⟩,
      ⟨.indication, "", "", "欬逆上氣", "欬逆上氣，"⟩,
      ⟨.indication, "", "", "水腫", "水腫，"⟩,
      ⟨.effect, "", "殺", "鬼疰", "殺鬼疰，"⟩,
      ⟨.indication, "", "", "蠱毒", "蠱毒。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨253, 802, "二五三", "射干",
    "射干　一名烏扇，一名烏蒲。味苦，平，有毒。治欬逆上氣，喉痹，咽痛，不得消息，散結氣，腹中邪逆，食飲大熱。生川谷田野。",
    ⟨.main, "射干", [
      ⟨.name, "", "", "射干", "射干　"⟩,
      ⟨.alias, "", "", "烏扇", "一名烏扇，"⟩,
      ⟨.alias, "", "", "烏蒲", "一名烏蒲。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "欬逆上氣", "治欬逆上氣，"⟩,
      ⟨.indication, "", "", "喉痹", "喉痹，"⟩,
      ⟨.indication, "", "", "咽痛", "咽痛，"⟩,
      ⟨.indication, "", "", "不得消息", "不得消息，"⟩,
      ⟨.effect, "", "散", "結氣", "散結氣，"⟩,
      ⟨.indication, "", "", "腹中邪逆", "腹中邪逆，"⟩,
      ⟨.indication, "", "", "食飲大熱", "食飲大熱。"⟩,
      ⟨.habitat, "", "", "川谷田野", "生川谷田野。"⟩]⟩,
    []⟩,
  ⟨254, 805, "二五四", "蛇含",
    "蛇含　一名蛇銜。味苦，微寒，無毒。治驚癇，寒熱邪氣，除熱，金瘡，疽，痔，鼠瘻，惡瘡，頭瘍。生山谷。",
    ⟨.main, "蛇含", [
      ⟨.name, "", "", "蛇含", "蛇含　"⟩,
      ⟨.alias, "", "", "蛇銜", "一名蛇銜。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "微寒", "微寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "驚癇", "治驚癇，"⟩,
      ⟨.indication, "", "", "寒熱邪氣", "寒熱邪氣，"⟩,
      ⟨.effect, "", "除", "熱", "除熱，"⟩,
      ⟨.indication, "", "", "金瘡", "金瘡，"⟩,
      ⟨.indication, "", "", "疽", "疽，"⟩,
      ⟨.indication, "", "", "痔", "痔，"⟩,
      ⟨.indication, "", "", "鼠瘻", "鼠瘻，"⟩,
      ⟨.indication, "", "", "惡瘡", "惡瘡，"⟩,
      ⟨.indication, "", "", "頭瘍", "頭瘍。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨255, 808, "二五五", "恆山",
    "恆山　一名玄草。味苦，寒，有毒。治傷寒寒熱，發溫瘧，鬼毒，胸中痰結，吐逆。生川谷。",
    ⟨.main, "恆山", [
      ⟨.name, "", "", "恆山", "恆山　"⟩,
      ⟨.alias, "", "", "玄草", "一名玄草。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "傷寒寒熱", "治傷寒寒熱，"⟩,
      ⟨.uncertain, "", "", "發溫瘧", "發溫瘧，"⟩,
      ⟨.indication, "", "", "鬼毒", "鬼毒，"⟩,
      ⟨.indication, "", "", "胸中痰結", "胸中痰結，"⟩,
      ⟨.indication, "", "", "吐逆", "吐逆。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨256, 811, "二五六", "蜀漆",
    "蜀漆　味辛，平，有毒。治瘧，及欬逆，寒熱，腹中癥堅，痞結，積聚，邪氣，蠱毒。鬼疰。生川谷。",
    ⟨.main, "蜀漆", [
      ⟨.name, "", "", "蜀漆", "蜀漆　"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "瘧", "治瘧，"⟩,
      ⟨.indication, "", "", "及欬逆", "及欬逆，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.indication, "", "", "腹中癥堅", "腹中癥堅，"⟩,
      ⟨.indication, "", "", "痞結", "痞結，"⟩,
      ⟨.indication, "", "", "積聚", "積聚，"⟩,
      ⟨.indication, "", "", "邪氣", "邪氣，"⟩,
      ⟨.indication, "", "", "蠱毒", "蠱毒。"⟩,
      ⟨.indication, "", "", "鬼疰", "鬼疰。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨257, 814, "二五七", "甘遂",
    "甘遂　一名主田。味苦，寒，有毒。治大腹疝瘕，腹滿，面目浮腫，留飲，宿食，破癥堅積聚，利水、穀道。生川谷。",
    ⟨.main, "甘遂", [
      ⟨.name, "", "", "甘遂", "甘遂　"⟩,
      ⟨.alias, "", "", "主田", "一名主田。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "大腹疝瘕", "治大腹疝瘕，"⟩,
      ⟨.indication, "", "", "腹滿", "腹滿，"⟩,
      ⟨.indication, "", "", "面目浮腫", "面目浮腫，"⟩,
      ⟨.indication, "", "", "留飲", "留飲，"⟩,
      ⟨.indication, "", "", "宿食", "宿食，"⟩,
      ⟨.effect, "", "破", "癥堅積聚", "破癥堅積聚，"⟩,
      ⟨.effect, "", "利", "水、穀道", "利水、穀道。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨258, 817, "二五八", "白蘝",
    "白蘝　一名菟核，一名白草。味苦，平，無毒。治癰腫，疽，瘡，散結氣，止痛，除熱，目中赤，小兒驚癇，溫瘧，女子陰中腫痛。生山谷。",
    ⟨.main, "白蘝", [
      ⟨.name, "", "", "白蘝", "白蘝　"⟩,
      ⟨.alias, "", "", "菟核", "一名菟核，"⟩,
      ⟨.alias, "", "", "白草", "一名白草。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "癰腫", "治癰腫，"⟩,
      ⟨.indication, "", "", "疽", "疽，"⟩,
      ⟨.indication, "", "", "瘡", "瘡，"⟩,
      ⟨.effect, "", "散", "結氣", "散結氣，"⟩,
      ⟨.effect, "", "止", "痛", "止痛，"⟩,
      ⟨.effect, "", "除", "熱", "除熱，"⟩,
      ⟨.indication, "", "", "目中赤", "目中赤，"⟩,
      ⟨.indication, "", "", "小兒驚癇", "小兒驚癇，"⟩,
      ⟨.indication, "", "", "溫瘧", "溫瘧，"⟩,
      ⟨.indication, "", "", "女子陰中腫痛", "女子陰中腫痛。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨259, 820, "二五九", "青葙子",
    "青葙子　一名草蒿，一名萋蒿。味苦，微寒，無毒。治邪氣，皮膚中熱，風瘙身癢，殺三蟲。子，名草決明，治唇口青，生平谷道傍。",
    ⟨.main, "青葙子", [
      ⟨.name, "", "", "青葙子", "青葙子　"⟩,
      ⟨.alias, "", "", "草蒿", "一名草蒿，"⟩,
      ⟨.alias, "", "", "萋蒿", "一名萋蒿。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "微寒", "微寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "邪氣", "治邪氣，"⟩,
      ⟨.indication, "", "", "皮膚中熱", "皮膚中熱，"⟩,
      ⟨.indication, "", "", "風瘙身癢", "風瘙身癢，"⟩,
      ⟨.effect, "", "殺", "三蟲", "殺三蟲。"⟩]⟩,
    [⟨.part, "子", [
      ⟨.name, "", "", "子", "子，"⟩,
      ⟨.alias, "", "", "草決明", "名草決明，"⟩,
      ⟨.indication, "", "", "唇口青", "治唇口青，"⟩]⟩,
    ⟨.context, "青葙子", [
      ⟨.habitat, "", "", "平谷道傍", "生平谷道傍。"⟩]⟩]⟩,
  ⟨260, 823, "二六〇", "雚菌",
    "雚菌　一名雚盧。味鹹，平，有小毒。治心痛，溫中，去長蟲，白癬，蟯蟲，蛇螫毒，癥瘕，諸蟲。生東海池澤及渤海。",
    ⟨.main, "雚菌", [
      ⟨.name, "", "", "雚菌", "雚菌　"⟩,
      ⟨.alias, "", "", "雚盧", "一名雚盧。"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "有小毒", "有小毒。"⟩,
      ⟨.indication, "", "", "心痛", "治心痛，"⟩,
      ⟨.effect, "", "溫", "中", "溫中，"⟩,
      ⟨.effect, "", "去", "長蟲", "去長蟲，"⟩,
      ⟨.indication, "", "", "白癬", "白癬，"⟩,
      ⟨.indication, "", "", "蟯蟲", "蟯蟲，"⟩,
      ⟨.indication, "", "", "蛇螫毒", "蛇螫毒，"⟩,
      ⟨.indication, "", "", "癥瘕", "癥瘕，"⟩,
      ⟨.indication, "", "", "諸蟲", "諸蟲。"⟩,
      ⟨.habitat, "", "", "東海池澤及渤海", "生東海池澤及渤海。"⟩]⟩,
    []⟩]

#guard rows.all Drug.wellFormed

theorem ordered : rows.map Drug.number = List.range' 241 20 ∧
    rows.map Drug.line = List.range' 766 20 3 := ⟨rfl, rfl⟩

theorem consistent : ∃ m, Fits rows m := ⟨_, compatible rows⟩

set_option maxRecDepth 4000 in
theorem bridge : rows.map projection = ((entries.drop 0).take 20).map prior := rfl

theorem rhubarbRecorded1 : has rows ⟨247, .main, "大黃", .taste, "", "", "苦"⟩ = true := by decide

theorem rhubarbRecorded1InModel : ∀ m, Fits rows m → m ⟨247, .main, "大黃", .taste, "", "", "苦"⟩ :=
  entails rows _ rhubarbRecorded1

theorem rhubarbRecorded2 : has rows ⟨247, .main, "大黃", .nature, "", "", "寒"⟩ = true := by decide

theorem rhubarbRecorded2InModel : ∀ m, Fits rows m → m ⟨247, .main, "大黃", .nature, "", "", "寒"⟩ :=
  entails rows _ rhubarbRecorded2

theorem rhubarbRecorded3 : has rows ⟨247, .main, "大黃", .toxicity, "", "", "無毒"⟩ = true := by decide

theorem rhubarbRecorded3InModel : ∀ m, Fits rows m → m ⟨247, .main, "大黃", .toxicity, "", "", "無毒"⟩ :=
  entails rows _ rhubarbRecorded3

theorem rhubarbRecorded4 : has rows ⟨247, .main, "大黃", .effect, "", "下", "瘀血"⟩ = true := by decide

theorem rhubarbRecorded4InModel : ∀ m, Fits rows m → m ⟨247, .main, "大黃", .effect, "", "下", "瘀血"⟩ :=
  entails rows _ rhubarbRecorded4

theorem rhubarbRecorded5 : has rows ⟨247, .main, "大黃", .effect, "", "破", "癥瘕積聚"⟩ = true := by decide

theorem rhubarbRecorded5InModel : ∀ m, Fits rows m → m ⟨247, .main, "大黃", .effect, "", "破", "癥瘕積聚"⟩ :=
  entails rows _ rhubarbRecorded5

theorem rhubarbRecorded6 : has rows ⟨247, .main, "大黃", .effect, "", "通利", "水穀"⟩ = true := by decide

theorem rhubarbRecorded6InModel : ∀ m, Fits rows m → m ⟨247, .main, "大黃", .effect, "", "通利", "水穀"⟩ :=
  entails rows _ rhubarbRecorded6

theorem rhubarbRecorded7 : has rows ⟨247, .main, "大黃", .effect, "", "安和", "五臟"⟩ = true := by decide

theorem rhubarbRecorded7InModel : ∀ m, Fits rows m → m ⟨247, .main, "大黃", .effect, "", "安和", "五臟"⟩ :=
  entails rows _ rhubarbRecorded7

theorem homonymRecorded1 : has rows ⟨249, .main, "草蒿", .name, "", "", "草蒿"⟩ = true := by decide

theorem homonymRecorded1InModel : ∀ m, Fits rows m → m ⟨249, .main, "草蒿", .name, "", "", "草蒿"⟩ :=
  entails rows _ homonymRecorded1

theorem homonymRecorded2 : has rows ⟨259, .main, "青葙子", .alias, "", "", "草蒿"⟩ = true := by decide

theorem homonymRecorded2InModel : ∀ m, Fits rows m → m ⟨259, .main, "青葙子", .alias, "", "", "草蒿"⟩ :=
  entails rows _ homonymRecorded2

theorem homonymRecorded3 : has rows ⟨249, .main, "草蒿", .nature, "", "", "寒"⟩ = true := by decide

theorem homonymRecorded3InModel : ∀ m, Fits rows m → m ⟨249, .main, "草蒿", .nature, "", "", "寒"⟩ :=
  entails rows _ homonymRecorded3

theorem homonymRecorded4 : has rows ⟨259, .main, "青葙子", .nature, "", "", "微寒"⟩ = true := by decide

theorem homonymRecorded4InModel : ∀ m, Fits rows m → m ⟨259, .main, "青葙子", .nature, "", "", "微寒"⟩ :=
  entails rows _ homonymRecorded4

theorem homonymMissing1 : has rows ⟨259, .main, "青葙子", .nature, "", "", "寒"⟩ = false := by decide

theorem homonymOpen1 :
    (∃ m, Fits rows m ∧ m ⟨259, .main, "青葙子", .nature, "", "", "寒"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨259, .main, "青葙子", .nature, "", "", "寒"⟩) :=
  blocked rows _ homonymMissing1

theorem homonymMissing2 : has rows ⟨249, .main, "草蒿", .nature, "", "", "微寒"⟩ = false := by decide

theorem homonymOpen2 :
    (∃ m, Fits rows m ∧ m ⟨249, .main, "草蒿", .nature, "", "", "微寒"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨249, .main, "草蒿", .nature, "", "", "微寒"⟩) :=
  blocked rows _ homonymMissing2

def findings : List Finding := [
  table "BC241" rows [``consistent, ``ordered, ``bridge, ``MedicalHarness.MateriaMedica.majority_stable, ``MedicalHarness.MateriaMedica.dahuang_refutes_every_completion, ``MedicalHarness.MateriaMedica.exact_endpoints]
    "大黄的下、破分别接原词对象。血闭、寒热、留饮、宿食列作主治，不假定上一个动词全部统领。第 255 条目录、题名用字各存。 按下品主条与原表逐一核对编号、题名、行号和毒性，原表疑点及两种计数读法保留。",
  { id := "BC241.rhubarb"
    question := "第 247 条能否排除下品全有毒的读法？"
    evidence := [⟨"BC241", 785, "大黃。味苦，寒，無毒。主下瘀血，血閉，寒熱，破癥瘕積聚，留飲，宿食，蕩滌腸胃，推陳致新，通利水穀，調中化食，安和五臟。生山谷。"⟩]
    premises := ["沿用卷四主条为总体的原表。待定项可以逐条任意补值，已定明文不改变。"]
    result := "大黄味苦、寒、无毒，为任意补值下的固定反例。下瘀血、破癥瘕积聚等各依本条，未据此增列方证。"
    status := .proved
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``rhubarbRecorded1InModel, ``rhubarbRecorded1, ``rhubarbRecorded2InModel, ``rhubarbRecorded2, ``rhubarbRecorded3InModel, ``rhubarbRecorded3, ``rhubarbRecorded4InModel, ``rhubarbRecorded4, ``rhubarbRecorded5InModel, ``rhubarbRecorded5, ``rhubarbRecorded6InModel, ``rhubarbRecorded6, ``rhubarbRecorded7InModel, ``rhubarbRecorded7, ``MedicalHarness.MateriaMedica.dahuang_record, ``MedicalHarness.MateriaMedica.dahuang_refutes_every_completion]
    data := Json.obj [("check1", checkClaim rows ⟨247, .main, "大黃", .taste, "", "", "苦"⟩), ("check2", checkClaim rows ⟨247, .main, "大黃", .nature, "", "", "寒"⟩), ("check3", checkClaim rows ⟨247, .main, "大黃", .toxicity, "", "", "無毒"⟩), ("check4", checkClaim rows ⟨247, .main, "大黃", .effect, "", "下", "瘀血"⟩), ("check5", checkClaim rows ⟨247, .main, "大黃", .effect, "", "破", "癥瘕積聚"⟩), ("check6", checkClaim rows ⟨247, .main, "大黃", .effect, "", "通利", "水穀"⟩), ("check7", checkClaim rows ⟨247, .main, "大黃", .effect, "", "安和", "五臟"⟩)] },
  { id := "BC241.homonym"
    question := "草蒿同见于主名和别名，足以合并第 249、259 条吗？"
    evidence := [⟨"BC241", 791, "草蒿　一名青蒿，一名方潰。味苦，寒"⟩, ⟨"BC241", 821, "青葙子　一名草蒿，一名萋蒿。味苦，微寒"⟩]
    premises := ["别名只在各自条内使用。寒与微寒分读。"]
    result := "草蒿为第 249 条首称，也是第 259 条别名。两条分别明记寒、微寒，不能沿别名转抄性。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``homonymRecorded1InModel, ``homonymRecorded1, ``homonymRecorded2InModel, ``homonymRecorded2, ``homonymRecorded3InModel, ``homonymRecorded3, ``homonymRecorded4InModel, ``homonymRecorded4, ``homonymOpen1, ``homonymMissing1, ``homonymOpen2, ``homonymMissing2]
    data := Json.obj [("check1", checkClaim rows ⟨249, .main, "草蒿", .name, "", "", "草蒿"⟩), ("check2", checkClaim rows ⟨259, .main, "青葙子", .alias, "", "", "草蒿"⟩), ("check3", checkClaim rows ⟨249, .main, "草蒿", .nature, "", "", "寒"⟩), ("check4", checkClaim rows ⟨259, .main, "青葙子", .nature, "", "", "微寒"⟩), ("check5", checkClaim rows ⟨259, .main, "青葙子", .nature, "", "", "寒"⟩), ("check6", checkClaim rows ⟨249, .main, "草蒿", .nature, "", "", "微寒"⟩)] }]

end MedicalHarness.Studies.BC241
