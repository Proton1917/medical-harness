import MedicalHarness.Studies.BCCore

namespace MedicalHarness.Studies.BC141
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.MateriaMedica
open MedicalHarness.Studies.BCCore

def rows : List Drug := [
  ⟨141, 464, "一四一", "石龍芮",
    "石龍芮　一名魯果能。一名地椹。味苦，平，無毒。治風寒濕痹，心腹邪氣，利關節，止煩滿。久服輕身、明目、不老。生川澤石邊。",
    ⟨.main, "石龍芮", [
      ⟨.name, "", "", "石龍芮", "石龍芮　"⟩,
      ⟨.alias, "", "", "魯果能", "一名魯果能。"⟩,
      ⟨.alias, "", "", "地椹", "一名地椹。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "風寒濕痹", "治風寒濕痹，"⟩,
      ⟨.indication, "", "", "心腹邪氣", "心腹邪氣，"⟩,
      ⟨.effect, "", "利", "關節", "利關節，"⟩,
      ⟨.effect, "", "止", "煩滿", "止煩滿。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身、"⟩,
      ⟨.effect, "久服", "明", "目", "明目、"⟩,
      ⟨.effect, "久服", "", "不老", "不老。"⟩,
      ⟨.habitat, "", "", "川澤石邊", "生川澤石邊。"⟩]⟩,
    []⟩,
  ⟨142, 467, "一四二", "茅根",
    "茅根　一名蘭根。一名茹根。味甘，寒，無毒。治勞傷、虛羸，補中益氣，除瘀血、血閉、寒熱，利小便。其苗，主下水。生山谷、田野。",
    ⟨.main, "茅根", [
      ⟨.name, "", "", "茅根", "茅根　"⟩,
      ⟨.alias, "", "", "蘭根", "一名蘭根。"⟩,
      ⟨.alias, "", "", "茹根", "一名茹根。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "勞傷、虛羸", "治勞傷、虛羸，"⟩,
      ⟨.effect, "", "", "補中益氣", "補中益氣，"⟩,
      ⟨.effect, "", "除", "瘀血、血閉、寒熱", "除瘀血、血閉、寒熱，"⟩,
      ⟨.effect, "", "利", "小便", "利小便。"⟩]⟩,
    [⟨.part, "其苗", [
      ⟨.name, "", "", "其苗", "其苗，"⟩,
      ⟨.effect, "", "下", "水", "主下水。"⟩]⟩,
    ⟨.context, "茅根", [
      ⟨.habitat, "", "", "山谷、田野", "生山谷、田野。"⟩]⟩]⟩,
  ⟨143, 470, "一四三", "紫苑",
    "紫菀　一名青菀。味苦，溫，無毒。治欬逆上氣，胸中寒熱結氣，去蠱毒，痿厥，安五臟。生山谷。",
    ⟨.main, "紫菀", [
      ⟨.name, "", "", "紫菀", "紫菀　"⟩,
      ⟨.alias, "", "", "青菀", "一名青菀。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "欬逆上氣", "治欬逆上氣，"⟩,
      ⟨.indication, "", "", "胸中寒熱結氣", "胸中寒熱結氣，"⟩,
      ⟨.effect, "", "去", "蠱毒", "去蠱毒，"⟩,
      ⟨.indication, "", "", "痿厥", "痿厥，"⟩,
      ⟨.effect, "", "安", "五臟", "安五臟。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨144, 473, "一四四", "紫草",
    "紫草　一名紫丹。一名紫芺。味苦，寒，無毒。治心腹邪氣，五疸，補中益氣，利九竅，通水道。生山谷。",
    ⟨.main, "紫草", [
      ⟨.name, "", "", "紫草", "紫草　"⟩,
      ⟨.alias, "", "", "紫丹", "一名紫丹。"⟩,
      ⟨.alias, "", "", "紫芺", "一名紫芺。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "心腹邪氣", "治心腹邪氣，"⟩,
      ⟨.indication, "", "", "五疸", "五疸，"⟩,
      ⟨.effect, "", "", "補中益氣", "補中益氣，"⟩,
      ⟨.effect, "", "利", "九竅", "利九竅，"⟩,
      ⟨.effect, "", "通", "水道", "通水道。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨145, 476, "一四五", "茜根",
    "茜根　味苦，寒，無毒。治寒濕風痹，黃疸，補中。生川谷。",
    ⟨.main, "茜根", [
      ⟨.name, "", "", "茜根", "茜根　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "寒濕風痹", "治寒濕風痹，"⟩,
      ⟨.indication, "", "", "黃疸", "黃疸，"⟩,
      ⟨.effect, "", "補", "中", "補中。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨146, 479, "一四六", "白鮮皮",
    "白鮮　味苦，寒，無毒。治頭風，黃疸，欬逆，淋瀝，女子陰中腫痛，濕痹，死肌不可屈伸、起止、行步。生川谷。",
    ⟨.main, "白鮮", [
      ⟨.name, "", "", "白鮮", "白鮮　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "頭風", "治頭風，"⟩,
      ⟨.indication, "", "", "黃疸", "黃疸，"⟩,
      ⟨.indication, "", "", "欬逆", "欬逆，"⟩,
      ⟨.indication, "", "", "淋瀝", "淋瀝，"⟩,
      ⟨.indication, "", "", "女子陰中腫痛", "女子陰中腫痛，"⟩,
      ⟨.indication, "", "", "濕痹", "濕痹，"⟩,
      ⟨.indication, "", "", "死肌不可屈伸、起止、行步", "死肌不可屈伸、起止、行步。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨147, 482, "一四七", "酸漿",
    "酸漿　一名醋漿。味酸，平，無毒。治熱，煩滿，定志，益氣，利水道。產難，吞其實立產。生川澤及人家田園中。",
    ⟨.main, "酸漿", [
      ⟨.name, "", "", "酸漿", "酸漿　"⟩,
      ⟨.alias, "", "", "醋漿", "一名醋漿。"⟩,
      ⟨.taste, "", "", "酸", "味酸，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "熱", "治熱，"⟩,
      ⟨.indication, "", "", "煩滿", "煩滿，"⟩,
      ⟨.effect, "", "定", "志", "定志，"⟩,
      ⟨.effect, "", "益", "氣", "益氣，"⟩,
      ⟨.effect, "", "利", "水道", "利水道。"⟩]⟩,
    [⟨.part, "其實", [
      ⟨.indication, "", "", "產難", "產難，"⟩,
      ⟨.preparation, "產難", "", "吞", "吞"⟩,
      ⟨.name, "", "", "其實", "其實"⟩,
      ⟨.effect, "產難，吞其實", "", "立產", "立產。"⟩]⟩,
    ⟨.context, "酸漿", [
      ⟨.habitat, "", "", "川澤及人家田園中", "生川澤及人家田園中。"⟩]⟩]⟩,
  ⟨148, 485, "一四八", "紫參",
    "紫參　一名牡蒙。味苦，寒，無毒。治心腹積聚，寒熱邪氣。通九竅，利大小便。治牛病。生山谷。",
    ⟨.main, "紫參", [
      ⟨.name, "", "", "紫參", "紫參　"⟩,
      ⟨.alias, "", "", "牡蒙", "一名牡蒙。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "心腹積聚", "治心腹積聚，"⟩,
      ⟨.indication, "", "", "寒熱邪氣", "寒熱邪氣。"⟩,
      ⟨.effect, "", "通", "九竅", "通九竅，"⟩,
      ⟨.effect, "", "利", "大小便", "利大小便。"⟩,
      ⟨.indication, "", "", "牛病", "治牛病。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨149, 488, "一四九", "藁本",
    "藁本　一名鬼卿。一名地新。味辛，溫，無毒。治婦人疝瘕，陰中寒腫痛；腹中急除風頭痛，長肌膚，悅顏色。生山谷。",
    ⟨.main, "藁本", [
      ⟨.name, "", "", "藁本", "藁本　"⟩,
      ⟨.alias, "", "", "鬼卿", "一名鬼卿。"⟩,
      ⟨.alias, "", "", "地新", "一名地新。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "婦人疝瘕", "治婦人疝瘕，"⟩,
      ⟨.indication, "", "", "陰中寒腫痛", "陰中寒腫痛；"⟩,
      ⟨.uncertain, "", "", "腹中急", "腹中急"⟩,
      ⟨.effect, "", "除", "風頭痛", "除風頭痛，"⟩,
      ⟨.effect, "", "長", "肌膚", "長肌膚，"⟩,
      ⟨.effect, "", "悅", "顏色", "悅顏色。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨150, 491, "一五〇", "狗脊",
    "狗脊　一名百枝。味苦，平，無毒。治腰背強，關機緩急，周痹，寒濕膝痛。頗利老人。生川谷。",
    ⟨.main, "狗脊", [
      ⟨.name, "", "", "狗脊", "狗脊　"⟩,
      ⟨.alias, "", "", "百枝", "一名百枝。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "腰背強", "治腰背強，"⟩,
      ⟨.indication, "", "", "關機緩急", "關機緩急，"⟩,
      ⟨.indication, "", "", "周痹", "周痹，"⟩,
      ⟨.indication, "", "", "寒濕膝痛", "寒濕膝痛。"⟩,
      ⟨.effect, "", "頗利", "老人", "頗利老人。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨151, 494, "一五一", "萆薢",
    "萆薢　味苦，平，無毒。治腰背痛，強骨節，風寒濕周痹，惡瘡不瘳，熱氣。生山谷。",
    ⟨.main, "萆薢", [
      ⟨.name, "", "", "萆薢", "萆薢　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "腰背痛", "治腰背痛，"⟩,
      ⟨.effect, "", "強", "骨節", "強骨節，"⟩,
      ⟨.indication, "", "", "風寒濕周痹", "風寒濕周痹，"⟩,
      ⟨.indication, "", "", "惡瘡不瘳", "惡瘡不瘳，"⟩,
      ⟨.indication, "", "", "熱氣", "熱氣。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨152, 497, "一五二", "白兔藿",
    "白兔藿　一名白葛。味苦，平，無毒。治蛇、虺、蜂、蠆、猘狗、菜、肉、蠱毒，鬼疰。生山谷。",
    ⟨.main, "白兔藿", [
      ⟨.name, "", "", "白兔藿", "白兔藿　"⟩,
      ⟨.alias, "", "", "白葛", "一名白葛。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "蛇、虺、蜂、蠆、猘狗、菜、肉、蠱毒", "治蛇、虺、蜂、蠆、猘狗、菜、肉、蠱毒，"⟩,
      ⟨.indication, "", "", "鬼疰", "鬼疰。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨153, 500, "一五三", "營實",
    "營實　一名牆薇。一名牆麻。一名牛棘。味酸，溫，無毒。治癰，疽，惡瘡，結肉胅筋，敗瘡，熱氣，陰蝕不瘳，利關節。生川谷。",
    ⟨.main, "營實", [
      ⟨.name, "", "", "營實", "營實　"⟩,
      ⟨.alias, "", "", "牆薇", "一名牆薇。"⟩,
      ⟨.alias, "", "", "牆麻", "一名牆麻。"⟩,
      ⟨.alias, "", "", "牛棘", "一名牛棘。"⟩,
      ⟨.taste, "", "", "酸", "味酸，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "癰", "治癰，"⟩,
      ⟨.indication, "", "", "疽", "疽，"⟩,
      ⟨.indication, "", "", "惡瘡", "惡瘡，"⟩,
      ⟨.indication, "", "", "結肉胅筋", "結肉胅筋，"⟩,
      ⟨.indication, "", "", "敗瘡", "敗瘡，"⟩,
      ⟨.indication, "", "", "熱氣", "熱氣，"⟩,
      ⟨.indication, "", "", "陰蝕不瘳", "陰蝕不瘳，"⟩,
      ⟨.effect, "", "利", "關節", "利關節。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨154, 503, "一五四", "薇⿱艹⿲彳缶亍",
    "薇銜　一名麋銜。味苦，平，無毒。治風濕痹，歷節痛，驚癇，吐舌，悸氣，賊風，鼠瘻，癰腫。生川澤。",
    ⟨.main, "薇銜", [
      ⟨.name, "", "", "薇銜", "薇銜　"⟩,
      ⟨.alias, "", "", "麋銜", "一名麋銜。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "風濕痹", "治風濕痹，"⟩,
      ⟨.indication, "", "", "歷節痛", "歷節痛，"⟩,
      ⟨.indication, "", "", "驚癇", "驚癇，"⟩,
      ⟨.indication, "", "", "吐舌", "吐舌，"⟩,
      ⟨.indication, "", "", "悸氣", "悸氣，"⟩,
      ⟨.indication, "", "", "賊風", "賊風，"⟩,
      ⟨.indication, "", "", "鼠瘻", "鼠瘻，"⟩,
      ⟨.indication, "", "", "癰腫", "癰腫。"⟩,
      ⟨.habitat, "", "", "川澤", "生川澤。"⟩]⟩,
    []⟩,
  ⟨155, 506, "一五五", "水萍",
    "水萍　一名水花。味辛，寒，無毒。治暴熱身癢，下水氣，勝酒，長鬚髮，止消渴。久服輕身。生池澤水上。",
    ⟨.main, "水萍", [
      ⟨.name, "", "", "水萍", "水萍　"⟩,
      ⟨.alias, "", "", "水花", "一名水花。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "暴熱身癢", "治暴熱身癢，"⟩,
      ⟨.effect, "", "下", "水氣", "下水氣，"⟩,
      ⟨.effect, "", "勝", "酒", "勝酒，"⟩,
      ⟨.effect, "", "長", "鬚髮", "長鬚髮，"⟩,
      ⟨.effect, "", "止", "消渴", "止消渴。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身。"⟩,
      ⟨.habitat, "", "", "池澤水上", "生池澤水上。"⟩]⟩,
    []⟩,
  ⟨156, 509, "一五六", "王瓜",
    "王瓜　一名土瓜。味苦，寒，無毒。治消渴，內痹，瘀血，月閉，寒熱，酸疼。益氣，愈聾。生平澤田野及人家垣牆間。",
    ⟨.main, "王瓜", [
      ⟨.name, "", "", "王瓜", "王瓜　"⟩,
      ⟨.alias, "", "", "土瓜", "一名土瓜。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "消渴", "治消渴，"⟩,
      ⟨.indication, "", "", "內痹", "內痹，"⟩,
      ⟨.indication, "", "", "瘀血", "瘀血，"⟩,
      ⟨.indication, "", "", "月閉", "月閉，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.indication, "", "", "酸疼", "酸疼。"⟩,
      ⟨.effect, "", "益", "氣", "益氣，"⟩,
      ⟨.effect, "", "愈", "聾", "愈聾。"⟩,
      ⟨.habitat, "", "", "平澤田野及人家垣牆間", "生平澤田野及人家垣牆間。"⟩]⟩,
    []⟩,
  ⟨157, 512, "一五七", "地榆",
    "地榆　味苦，微寒，無毒。治婦人乳痙痛、七傷、帶下十二病，止痛，除惡肉，止汗氣，消酒，明目，治金瘡。生山谷。",
    ⟨.main, "地榆", [
      ⟨.name, "", "", "地榆", "地榆　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "微寒", "微寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "婦人乳痙痛、七傷、帶下十二病", "治婦人乳痙痛、七傷、帶下十二病，"⟩,
      ⟨.effect, "", "止", "痛", "止痛，"⟩,
      ⟨.effect, "", "除", "惡肉", "除惡肉，"⟩,
      ⟨.effect, "", "止", "汗氣", "止汗氣，"⟩,
      ⟨.effect, "", "消", "酒", "消酒，"⟩,
      ⟨.effect, "", "明", "目", "明目，"⟩,
      ⟨.indication, "", "", "金瘡", "治金瘡。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨158, 515, "一五八", "海藻",
    "海藻　一名落首。味苦，寒，無毒。治癭瘤氣，頸下核，破散結氣，癰腫，癥瘕，堅氣，腹中上下鳴，下十二水腫。生東海池澤。",
    ⟨.main, "海藻", [
      ⟨.name, "", "", "海藻", "海藻　"⟩,
      ⟨.alias, "", "", "落首", "一名落首。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "癭瘤氣", "治癭瘤氣，"⟩,
      ⟨.indication, "", "", "頸下核", "頸下核，"⟩,
      ⟨.effect, "", "破散", "結氣", "破散結氣，"⟩,
      ⟨.indication, "", "", "癰腫", "癰腫，"⟩,
      ⟨.indication, "", "", "癥瘕", "癥瘕，"⟩,
      ⟨.indication, "", "", "堅氣", "堅氣，"⟩,
      ⟨.indication, "", "", "腹中上下鳴", "腹中上下鳴，"⟩,
      ⟨.effect, "", "下", "十二水腫", "下十二水腫。"⟩,
      ⟨.habitat, "", "", "東海池澤", "生東海池澤。"⟩]⟩,
    []⟩,
  ⟨159, 518, "一五九", "澤蘭",
    "澤蘭　一名虎蘭。一名龍棗。味苦，微溫，無毒。治乳婦衄血，中風餘疾，大腹水腫，身面四肢浮腫，骨節中水，金瘡，癰腫瘡膿。生諸大澤旁。",
    ⟨.main, "澤蘭", [
      ⟨.name, "", "", "澤蘭", "澤蘭　"⟩,
      ⟨.alias, "", "", "虎蘭", "一名虎蘭。"⟩,
      ⟨.alias, "", "", "龍棗", "一名龍棗。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "微溫", "微溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "乳婦衄血", "治乳婦衄血，"⟩,
      ⟨.indication, "", "", "中風餘疾", "中風餘疾，"⟩,
      ⟨.indication, "", "", "大腹水腫", "大腹水腫，"⟩,
      ⟨.indication, "", "", "身面四肢浮腫", "身面四肢浮腫，"⟩,
      ⟨.indication, "", "", "骨節中水", "骨節中水，"⟩,
      ⟨.indication, "", "", "金瘡", "金瘡，"⟩,
      ⟨.indication, "", "", "癰腫瘡膿", "癰腫瘡膿。"⟩,
      ⟨.habitat, "", "", "諸大澤旁", "生諸大澤旁。"⟩]⟩,
    []⟩,
  ⟨160, 521, "一六〇", "防己",
    "防己　一名解離。味辛，平，無毒。治風寒，溫瘧，熱氣，諸癇，除邪，利大小便，通腠理，利九竅。生川谷。",
    ⟨.main, "防己", [
      ⟨.name, "", "", "防己", "防己　"⟩,
      ⟨.alias, "", "", "解離", "一名解離。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "風寒", "治風寒，"⟩,
      ⟨.indication, "", "", "溫瘧", "溫瘧，"⟩,
      ⟨.indication, "", "", "熱氣", "熱氣，"⟩,
      ⟨.indication, "", "", "諸癇", "諸癇，"⟩,
      ⟨.effect, "", "除", "邪", "除邪，"⟩,
      ⟨.effect, "", "利", "大小便", "利大小便，"⟩,
      ⟨.effect, "", "通", "腠理", "通腠理，"⟩,
      ⟨.effect, "", "利", "九竅", "利九竅。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩]

#guard rows.all Drug.wellFormed

theorem ordered : rows.map Drug.number = List.range' 141 20 ∧
    rows.map Drug.line = List.range' 464 20 3 := ⟨rfl, rfl⟩

theorem consistent : ∃ m, Fits rows m := ⟨_, compatible rows⟩

theorem glyphs : rows[13]?.map Drug.title = some "薇⿱艹⿲彳缶亍" ∧
    rows[13]?.map (·.main.name) = some "薇銜" := ⟨rfl, rfl⟩

theorem shootRecorded1 : has rows ⟨142, .main, "茅根", .effect, "", "利", "小便"⟩ = true := by decide

theorem shootRecorded1InModel : ∀ m, Fits rows m → m ⟨142, .main, "茅根", .effect, "", "利", "小便"⟩ :=
  entails rows _ shootRecorded1

theorem shootRecorded2 : has rows ⟨142, .part, "其苗", .effect, "", "下", "水"⟩ = true := by decide

theorem shootRecorded2InModel : ∀ m, Fits rows m → m ⟨142, .part, "其苗", .effect, "", "下", "水"⟩ :=
  entails rows _ shootRecorded2

theorem shootMissing1 : has rows ⟨142, .main, "茅根", .effect, "", "下", "水"⟩ = false := by decide

theorem shootOpen1 :
    (∃ m, Fits rows m ∧ m ⟨142, .main, "茅根", .effect, "", "下", "水"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨142, .main, "茅根", .effect, "", "下", "水"⟩) :=
  blocked rows _ shootMissing1

theorem shootMissing2 : has rows ⟨142, .part, "其苗", .effect, "", "利", "小便"⟩ = false := by decide

theorem shootOpen2 :
    (∃ m, Fits rows m ∧ m ⟨142, .part, "其苗", .effect, "", "利", "小便"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨142, .part, "其苗", .effect, "", "利", "小便"⟩) :=
  blocked rows _ shootMissing2

theorem pathRecorded1 : has rows ⟨144, .main, "紫草", .effect, "", "通", "水道"⟩ = true := by decide

theorem pathRecorded1InModel : ∀ m, Fits rows m → m ⟨144, .main, "紫草", .effect, "", "通", "水道"⟩ :=
  entails rows _ pathRecorded1

theorem pathRecorded2 : has rows ⟨144, .main, "紫草", .effect, "", "利", "九竅"⟩ = true := by decide

theorem pathRecorded2InModel : ∀ m, Fits rows m → m ⟨144, .main, "紫草", .effect, "", "利", "九竅"⟩ :=
  entails rows _ pathRecorded2

theorem pathRecorded3 : has rows ⟨147, .main, "酸漿", .effect, "", "利", "水道"⟩ = true := by decide

theorem pathRecorded3InModel : ∀ m, Fits rows m → m ⟨147, .main, "酸漿", .effect, "", "利", "水道"⟩ :=
  entails rows _ pathRecorded3

theorem pathMissing1 : has rows ⟨144, .main, "紫草", .effect, "", "利", "水道"⟩ = false := by decide

theorem pathOpen1 :
    (∃ m, Fits rows m ∧ m ⟨144, .main, "紫草", .effect, "", "利", "水道"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨144, .main, "紫草", .effect, "", "利", "水道"⟩) :=
  blocked rows _ pathMissing1

theorem glyphRecorded1 : has rows ⟨154, .main, "薇銜", .name, "", "", "薇銜"⟩ = true := by decide

theorem glyphRecorded1InModel : ∀ m, Fits rows m → m ⟨154, .main, "薇銜", .name, "", "", "薇銜"⟩ :=
  entails rows _ glyphRecorded1

theorem glyphRecorded2 : has rows ⟨154, .main, "薇銜", .alias, "", "", "麋銜"⟩ = true := by decide

theorem glyphRecorded2InModel : ∀ m, Fits rows m → m ⟨154, .main, "薇銜", .alias, "", "", "麋銜"⟩ :=
  entails rows _ glyphRecorded2

theorem fruitUse : has rows ⟨147, .part, "其實", .preparation, "產難", "", "吞"⟩ = true ∧
    has rows ⟨147, .part, "其實", .effect, "產難，吞其實", "", "立產"⟩ = true := by decide

theorem fruitScope :
    ∃ m, Fits rows m ∧ ¬m ⟨147, .main, "酸漿", .preparation, "產難", "", "吞"⟩ :=
  (blocked rows _ (by decide)).2

def findings : List Finding := [
  { id := "BC141.fruit"
    question := "酸浆条的吞字能否越过其实而作用于未分部位的主药？"
    evidence := [⟨"BC141", 483, "產難，吞其實立產。"⟩]
    premises := ["依吞的宾语确定所用部位，立产为该句在产难、吞其实限定下的预期。"]
    result := "所吞为果实，不能由这句推至未分部位的主药。这里仅说明经文的条件与指代。"
    status := .insufficient
    proofs := [``consistent, ``fruitUse, ``fruitScope]
    data := Json.array [checkClaim rows ⟨147, .part, "其實", .preparation, "產難", "", "吞"⟩,
      checkClaim rows ⟨147, .part, "其實", .effect, "產難，吞其實", "", "立產"⟩,
      checkClaim rows ⟨147, .main, "酸漿", .preparation, "產難", "", "吞"⟩] },
  table "BC141" rows [``consistent, ``ordered, ``glyphs]
    "第 143、146、154 条题文名称有异，分别保留。第 147 条将产难、吞其实作为立产的条件。第 149 条腹中急与除风头痛的分界存疑。",
  { id := "BC141.shoot"
    question := "茅根的利小便与其苗的下水可以互换主体吗？"
    evidence := [⟨"BC141", 468, "利小便。其苗，主下水。"⟩]
    premises := ["其苗引入新主体，动作与对象也按原词区分。"]
    result := "利小便归茅根，下水归其苗。两个方向的移用均无依据。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``shootRecorded1InModel, ``shootRecorded1, ``shootRecorded2InModel, ``shootRecorded2, ``shootOpen1, ``shootMissing1, ``shootOpen2, ``shootMissing2]
    data := Json.obj [("check1", checkClaim rows ⟨142, .main, "茅根", .effect, "", "利", "小便"⟩), ("check2", checkClaim rows ⟨142, .part, "其苗", .effect, "", "下", "水"⟩), ("check3", checkClaim rows ⟨142, .main, "茅根", .effect, "", "下", "水"⟩), ("check4", checkClaim rows ⟨142, .part, "其苗", .effect, "", "利", "小便"⟩)] },
  { id := "BC141.path"
    question := "紫草通水道与酸浆利水道属于同一明载动作吗？"
    evidence := [⟨"BC141", 474, "利九竅，通水道"⟩, ⟨"BC141", 483, "利水道。產難"⟩]
    premises := ["利字与通字先按原文分别取动作，不因对象相同而换字。"]
    result := "紫草有利九窍、通水道。酸浆有利水道。给紫草写利水道仍缺同义依据。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``pathRecorded1InModel, ``pathRecorded1, ``pathRecorded2InModel, ``pathRecorded2, ``pathRecorded3InModel, ``pathRecorded3, ``pathOpen1, ``pathMissing1]
    data := Json.obj [("check1", checkClaim rows ⟨144, .main, "紫草", .effect, "", "通", "水道"⟩), ("check2", checkClaim rows ⟨144, .main, "紫草", .effect, "", "利", "九竅"⟩), ("check3", checkClaim rows ⟨147, .main, "酸漿", .effect, "", "利", "水道"⟩), ("check4", checkClaim rows ⟨144, .main, "紫草", .effect, "", "利", "水道"⟩)] },
  { id := "BC141.glyph"
    question := "第 154 条组字题名和正文药名能否原样并存？"
    evidence := [⟨"BC141", 503, "一五四　薇⿱艹⿲彳缶亍"⟩, ⟨"BC141", 504, "薇銜　一名麋銜"⟩]
    premises := ["题头、正文首称、别名为三处不同的位置。"]
    result := "正文首称薇衔，别名麋衔。题头保留组字描述，未改字或新增主条。"
    status := .proved
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``glyphRecorded1InModel, ``glyphRecorded1, ``glyphRecorded2InModel, ``glyphRecorded2, ``glyphs]
    data := Json.obj [("check1", checkClaim rows ⟨154, .main, "薇銜", .name, "", "", "薇銜"⟩), ("check2", checkClaim rows ⟨154, .main, "薇銜", .alias, "", "", "麋銜"⟩)] }]

end MedicalHarness.Studies.BC141
