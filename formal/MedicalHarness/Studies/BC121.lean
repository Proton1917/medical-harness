import MedicalHarness.Studies.BCCore

namespace MedicalHarness.Studies.BC121
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.MateriaMedica
open MedicalHarness.Studies.BCCore

def rows : List Drug := [
  ⟨121, 404, "一二一", "乾薑",
    "乾薑　味辛，溫，無毒。治胸滿，欬逆上氣。溫中，止血，出汗，逐風，濕痹，腸澼下利。生者，尤良。味辛，微溫。久服去臭氣，通神明。生川谷。",
    ⟨.main, "乾薑", [
      ⟨.name, "", "", "乾薑", "乾薑　"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "胸滿", "治胸滿，"⟩,
      ⟨.indication, "", "", "欬逆上氣", "欬逆上氣。"⟩,
      ⟨.effect, "", "溫", "中", "溫中，"⟩,
      ⟨.effect, "", "止", "血", "止血，"⟩,
      ⟨.effect, "", "出", "汗", "出汗，"⟩,
      ⟨.effect, "", "逐", "風", "逐風，"⟩,
      ⟨.indication, "", "", "濕痹", "濕痹，"⟩,
      ⟨.indication, "", "", "腸澼下利", "腸澼下利。"⟩]⟩,
    [⟨.state, "生者", [
      ⟨.name, "", "", "生者", "生者，"⟩,
      ⟨.description, "", "", "尤良", "尤良。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "微溫", "微溫。"⟩,
      ⟨.effect, "久服", "去", "臭氣", "久服去臭氣，"⟩,
      ⟨.effect, "久服", "通", "神明", "通神明。"⟩]⟩,
    ⟨.context, "乾薑", [
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩]⟩,
  ⟨122, 407, "一二二", "葈耳實",
    "葈耳實　一名胡葈，一名地葵。味甘，溫，有小毒。治風頭寒痛，風濕周痹，四肢拘攣痛，惡肉死肌。久服益氣、耳目聰明、強志，輕身。生川谷及田野。",
    ⟨.main, "葈耳實", [
      ⟨.name, "", "", "葈耳實", "葈耳實　"⟩,
      ⟨.alias, "", "", "胡葈", "一名胡葈，"⟩,
      ⟨.alias, "", "", "地葵", "一名地葵。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "有小毒", "有小毒。"⟩,
      ⟨.indication, "", "", "風頭寒痛", "治風頭寒痛，"⟩,
      ⟨.indication, "", "", "風濕周痹", "風濕周痹，"⟩,
      ⟨.indication, "", "", "四肢拘攣痛", "四肢拘攣痛，"⟩,
      ⟨.indication, "", "", "惡肉死肌", "惡肉死肌。"⟩,
      ⟨.effect, "久服", "益", "氣", "久服益氣、"⟩,
      ⟨.effect, "久服", "", "耳目聰明", "耳目聰明、"⟩,
      ⟨.effect, "久服", "強", "志", "強志，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身。"⟩,
      ⟨.habitat, "", "", "川谷及田野", "生川谷及田野。"⟩]⟩,
    []⟩,
  ⟨123, 410, "一二三", "葛根",
    "葛根　一名雞齊根。味甘，平，無毒。治消渴，身大熱，嘔吐，諸痹。起陰氣，解諸毒。葛穀，治下利十歲以上。生川谷。",
    ⟨.main, "葛根", [
      ⟨.name, "", "", "葛根", "葛根　"⟩,
      ⟨.alias, "", "", "雞齊根", "一名雞齊根。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "消渴", "治消渴，"⟩,
      ⟨.indication, "", "", "身大熱", "身大熱，"⟩,
      ⟨.indication, "", "", "嘔吐", "嘔吐，"⟩,
      ⟨.indication, "", "", "諸痹", "諸痹。"⟩,
      ⟨.effect, "", "起", "陰氣", "起陰氣，"⟩,
      ⟨.effect, "", "解", "諸毒", "解諸毒。"⟩]⟩,
    [⟨.added, "葛穀", [
      ⟨.name, "", "", "葛穀", "葛穀，"⟩,
      ⟨.indication, "", "", "下利十歲以上", "治下利十歲以上。"⟩]⟩,
    ⟨.context, "葛根", [
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩]⟩,
  ⟨124, 413, "一二四", "栝樓根",
    "栝樓根　一名地樓。味苦，寒，無毒。治消渴，身熱，煩滿，大熱，補虛，安中，續絕傷。生川谷及山陰地。",
    ⟨.main, "栝樓根", [
      ⟨.name, "", "", "栝樓根", "栝樓根　"⟩,
      ⟨.alias, "", "", "地樓", "一名地樓。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "消渴", "治消渴，"⟩,
      ⟨.indication, "", "", "身熱", "身熱，"⟩,
      ⟨.indication, "", "", "煩滿", "煩滿，"⟩,
      ⟨.indication, "", "", "大熱", "大熱，"⟩,
      ⟨.effect, "", "補", "虛", "補虛，"⟩,
      ⟨.effect, "", "安", "中", "安中，"⟩,
      ⟨.effect, "", "續", "絕傷", "續絕傷。"⟩,
      ⟨.habitat, "", "", "川谷及山陰地", "生川谷及山陰地。"⟩]⟩,
    []⟩,
  ⟨125, 416, "一二五", "苦參",
    "苦參　一名水槐。一名苦𧄹。味苦，寒，無毒。治心腹結氣，癥瘕積聚，黃疸，溺有餘瀝。逐水，除癰腫，補中，明目，止淚。生山谷及田野。",
    ⟨.main, "苦參", [
      ⟨.name, "", "", "苦參", "苦參　"⟩,
      ⟨.alias, "", "", "水槐", "一名水槐。"⟩,
      ⟨.alias, "", "", "苦𧄹", "一名苦𧄹。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "心腹結氣", "治心腹結氣，"⟩,
      ⟨.indication, "", "", "癥瘕積聚", "癥瘕積聚，"⟩,
      ⟨.indication, "", "", "黃疸", "黃疸，"⟩,
      ⟨.indication, "", "", "溺有餘瀝", "溺有餘瀝。"⟩,
      ⟨.effect, "", "逐", "水", "逐水，"⟩,
      ⟨.effect, "", "除", "癰腫", "除癰腫，"⟩,
      ⟨.effect, "", "補", "中", "補中，"⟩,
      ⟨.effect, "", "明", "目", "明目，"⟩,
      ⟨.effect, "", "止", "淚", "止淚。"⟩,
      ⟨.habitat, "", "", "山谷及田野", "生山谷及田野。"⟩]⟩,
    []⟩,
  ⟨126, 419, "一二六", "芎藭",
    "芎藭　味辛，溫，無毒。治中風入腦，頭痛，寒痹，筋攣緩急，金瘡，婦人血閉，無子。生川谷。",
    ⟨.main, "芎藭", [
      ⟨.name, "", "", "芎藭", "芎藭　"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "中風入腦", "治中風入腦，"⟩,
      ⟨.indication, "", "", "頭痛", "頭痛，"⟩,
      ⟨.indication, "", "", "寒痹", "寒痹，"⟩,
      ⟨.indication, "", "", "筋攣緩急", "筋攣緩急，"⟩,
      ⟨.indication, "", "", "金瘡", "金瘡，"⟩,
      ⟨.indication, "", "", "婦人血閉", "婦人血閉，"⟩,
      ⟨.indication, "", "", "無子", "無子。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨127, 422, "一二七", "當歸",
    "當歸　一名乾歸。味甘，溫，無毒。治欬逆上氣，溫瘧，寒熱洒洒在皮膚中。婦人漏下，絕子。諸惡瘡瘍，金瘡。煮飲之。生川谷。",
    ⟨.main, "當歸", [
      ⟨.name, "", "", "當歸", "當歸　"⟩,
      ⟨.alias, "", "", "乾歸", "一名乾歸。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "欬逆上氣", "治欬逆上氣，"⟩,
      ⟨.indication, "", "", "溫瘧", "溫瘧，"⟩,
      ⟨.indication, "", "", "寒熱洒洒在皮膚中", "寒熱洒洒在皮膚中。"⟩,
      ⟨.indication, "", "", "婦人漏下", "婦人漏下，"⟩,
      ⟨.indication, "", "", "絕子", "絕子。"⟩,
      ⟨.indication, "", "", "諸惡瘡瘍", "諸惡瘡瘍，"⟩,
      ⟨.indication, "", "", "金瘡", "金瘡。"⟩,
      ⟨.preparation, "", "", "煮飲之", "煮飲之。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨128, 425, "一二八", "麻黃",
    "麻黃　一名龍沙。味甘，溫，無毒。治中風，傷寒，頭痛。溫瘧，發表出汗，去邪熱氣，止欬逆上氣，除寒熱，破癥堅積聚。生川谷。",
    ⟨.main, "麻黃", [
      ⟨.name, "", "", "麻黃", "麻黃　"⟩,
      ⟨.alias, "", "", "龍沙", "一名龍沙。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "中風", "治中風，"⟩,
      ⟨.indication, "", "", "傷寒", "傷寒，"⟩,
      ⟨.indication, "", "", "頭痛", "頭痛。"⟩,
      ⟨.indication, "", "", "溫瘧", "溫瘧，"⟩,
      ⟨.effect, "", "", "發表出汗", "發表出汗，"⟩,
      ⟨.effect, "", "去", "邪熱氣", "去邪熱氣，"⟩,
      ⟨.effect, "", "止", "欬逆上氣", "止欬逆上氣，"⟩,
      ⟨.effect, "", "除", "寒熱", "除寒熱，"⟩,
      ⟨.effect, "", "破", "癥堅積聚", "破癥堅積聚。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨129, 428, "一二九", "通草",
    "通草　一名附支。味辛，平，無毒。主去惡蟲，除脾胃寒熱，通利九竅、血脈、關節，令人不忘。生山谷及山陽。",
    ⟨.main, "通草", [
      ⟨.name, "", "", "通草", "通草　"⟩,
      ⟨.alias, "", "", "附支", "一名附支。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "去", "惡蟲", "主去惡蟲，"⟩,
      ⟨.effect, "", "除", "脾胃寒熱", "除脾胃寒熱，"⟩,
      ⟨.effect, "", "通利", "九竅、血脈、關節", "通利九竅、血脈、關節，"⟩,
      ⟨.effect, "", "令人", "不忘", "令人不忘。"⟩,
      ⟨.habitat, "", "", "山谷及山陽", "生山谷及山陽。"⟩]⟩,
    []⟩,
  ⟨130, 431, "一三〇", "芍藥",
    "芍藥　一名白木。味苦，平，有小毒。治邪氣腹痛，除血痹，破堅積，寒熱，疝瘕，止痛，利小便，益氣。生川谷及丘陵。",
    ⟨.main, "芍藥", [
      ⟨.name, "", "", "芍藥", "芍藥　"⟩,
      ⟨.alias, "", "", "白木", "一名白木。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "有小毒", "有小毒。"⟩,
      ⟨.indication, "", "", "邪氣腹痛", "治邪氣腹痛，"⟩,
      ⟨.effect, "", "除", "血痹", "除血痹，"⟩,
      ⟨.effect, "", "破", "堅積", "破堅積，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.indication, "", "", "疝瘕", "疝瘕，"⟩,
      ⟨.effect, "", "止", "痛", "止痛，"⟩,
      ⟨.effect, "", "利", "小便", "利小便，"⟩,
      ⟨.effect, "", "益", "氣", "益氣。"⟩,
      ⟨.habitat, "", "", "川谷及丘陵", "生川谷及丘陵。"⟩]⟩,
    []⟩,
  ⟨131, 434, "一三一", "蠡實",
    "蠡實　一名劇草。一名三堅。一名豕首。味甘，平，無毒。治皮膚寒熱，胃中熱氣，風寒濕痹。堅筋骨，令人嗜食。久服輕身。花、葉，去白蟲。喉痹。生川谷。",
    ⟨.main, "蠡實", [
      ⟨.name, "", "", "蠡實", "蠡實　"⟩,
      ⟨.alias, "", "", "劇草", "一名劇草。"⟩,
      ⟨.alias, "", "", "三堅", "一名三堅。"⟩,
      ⟨.alias, "", "", "豕首", "一名豕首。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "皮膚寒熱", "治皮膚寒熱，"⟩,
      ⟨.indication, "", "", "胃中熱氣", "胃中熱氣，"⟩,
      ⟨.indication, "", "", "風寒濕痹", "風寒濕痹。"⟩,
      ⟨.effect, "", "堅", "筋骨", "堅筋骨，"⟩,
      ⟨.effect, "", "令人", "嗜食", "令人嗜食。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身。"⟩]⟩,
    [⟨.collective, "花、葉", [
      ⟨.name, "", "", "花、葉", "花、葉，"⟩,
      ⟨.effect, "", "去", "白蟲", "去白蟲。"⟩,
      ⟨.indication, "", "", "喉痹", "喉痹。"⟩]⟩,
    ⟨.context, "蠡實", [
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩]⟩,
  ⟨132, 437, "一三二", "瞿麥",
    "瞿麥　一名巨句麥。味苦，寒，無毒。治關格，諸癃結，小便不通。出刺，決癰腫，去瞖，破胎墮子，下閉血。生川谷。",
    ⟨.main, "瞿麥", [
      ⟨.name, "", "", "瞿麥", "瞿麥　"⟩,
      ⟨.alias, "", "", "巨句麥", "一名巨句麥。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "關格", "治關格，"⟩,
      ⟨.indication, "", "", "諸癃結", "諸癃結，"⟩,
      ⟨.indication, "", "", "小便不通", "小便不通。"⟩,
      ⟨.effect, "", "出", "刺", "出刺，"⟩,
      ⟨.effect, "", "決", "癰腫", "決癰腫，"⟩,
      ⟨.effect, "", "去", "瞖", "去瞖，"⟩,
      ⟨.effect, "", "破", "胎墮子", "破胎墮子，"⟩,
      ⟨.effect, "", "下", "閉血", "下閉血。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨133, 440, "一三三", "玄參",
    "玄參　一名重臺。味苦，微寒，無毒。治腹中寒熱積聚，女子產乳餘疾。補腎氣，令人目明。生川谷。",
    ⟨.main, "玄參", [
      ⟨.name, "", "", "玄參", "玄參　"⟩,
      ⟨.alias, "", "", "重臺", "一名重臺。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "微寒", "微寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "腹中寒熱積聚", "治腹中寒熱積聚，"⟩,
      ⟨.indication, "", "", "女子產乳餘疾", "女子產乳餘疾。"⟩,
      ⟨.effect, "", "補", "腎氣", "補腎氣，"⟩,
      ⟨.effect, "", "令人", "目明", "令人目明。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨134, 443, "一三四", "秦艽",
    "秦艽　一名秦瓜。味苦，平，無毒。治寒熱邪氣，寒濕風痹，肢節痛。下水，利小便。川谷。",
    ⟨.main, "秦艽", [
      ⟨.name, "", "", "秦艽", "秦艽　"⟩,
      ⟨.alias, "", "", "秦瓜", "一名秦瓜。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "寒熱邪氣", "治寒熱邪氣，"⟩,
      ⟨.indication, "", "", "寒濕風痹", "寒濕風痹，"⟩,
      ⟨.indication, "", "", "肢節痛", "肢節痛。"⟩,
      ⟨.effect, "", "下", "水", "下水，"⟩,
      ⟨.effect, "", "利", "小便", "利小便。"⟩,
      ⟨.habitat, "", "", "川谷", "川谷。"⟩]⟩,
    []⟩,
  ⟨135, 446, "一三五", "百合",
    "百合　味甘，平，無毒。治邪氣腹脹，心痛，利大小便，補中益氣。生山谷。",
    ⟨.main, "百合", [
      ⟨.name, "", "", "百合", "百合　"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "邪氣腹脹", "治邪氣腹脹，"⟩,
      ⟨.indication, "", "", "心痛", "心痛，"⟩,
      ⟨.effect, "", "利", "大小便", "利大小便，"⟩,
      ⟨.effect, "", "", "補中益氣", "補中益氣。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨136, 449, "一三六", "知母",
    "知母　一名蚔母。一名連母。一名野蓼。一名地參。一名水參。一名水浚。一名貨母。一名蝭母。味苦，寒，無毒。治消渴，熱中，除邪氣，肢體浮腫。下水，補不足，益氣。生川谷。",
    ⟨.main, "知母", [
      ⟨.name, "", "", "知母", "知母　"⟩,
      ⟨.alias, "", "", "蚔母", "一名蚔母。"⟩,
      ⟨.alias, "", "", "連母", "一名連母。"⟩,
      ⟨.alias, "", "", "野蓼", "一名野蓼。"⟩,
      ⟨.alias, "", "", "地參", "一名地參。"⟩,
      ⟨.alias, "", "", "水參", "一名水參。"⟩,
      ⟨.alias, "", "", "水浚", "一名水浚。"⟩,
      ⟨.alias, "", "", "貨母", "一名貨母。"⟩,
      ⟨.alias, "", "", "蝭母", "一名蝭母。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "消渴", "治消渴，"⟩,
      ⟨.indication, "", "", "熱中", "熱中，"⟩,
      ⟨.effect, "", "除", "邪氣", "除邪氣，"⟩,
      ⟨.indication, "", "", "肢體浮腫", "肢體浮腫。"⟩,
      ⟨.effect, "", "下", "水", "下水，"⟩,
      ⟨.effect, "", "補", "不足", "補不足，"⟩,
      ⟨.effect, "", "益", "氣", "益氣。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨137, 452, "一三七", "貝母",
    "貝母　一名空草。味辛，平，無毒。治傷寒煩熱，淋瀝邪氣，疝瘕，喉痹，乳難，金瘡，風痙。",
    ⟨.main, "貝母", [
      ⟨.name, "", "", "貝母", "貝母　"⟩,
      ⟨.alias, "", "", "空草", "一名空草。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "傷寒煩熱", "治傷寒煩熱，"⟩,
      ⟨.indication, "", "", "淋瀝邪氣", "淋瀝邪氣，"⟩,
      ⟨.indication, "", "", "疝瘕", "疝瘕，"⟩,
      ⟨.indication, "", "", "喉痹", "喉痹，"⟩,
      ⟨.indication, "", "", "乳難", "乳難，"⟩,
      ⟨.indication, "", "", "金瘡", "金瘡，"⟩,
      ⟨.indication, "", "", "風痙", "風痙。"⟩]⟩,
    []⟩,
  ⟨138, 455, "一三八", "白芷",
    "白芷　一名芳香。一名虈。味辛，溫，無毒。治女人漏下赤白、血閉、陰腫、寒熱、風頭侵目淚出，長肌膚，潤澤。可作面脂。生川谷下澤。",
    ⟨.main, "白芷", [
      ⟨.name, "", "", "白芷", "白芷　"⟩,
      ⟨.alias, "", "", "芳香", "一名芳香。"⟩,
      ⟨.alias, "", "", "虈", "一名虈。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "女人漏下赤白、血閉、陰腫、寒熱、風頭侵目淚出", "治女人漏下赤白、血閉、陰腫、寒熱、風頭侵目淚出，"⟩,
      ⟨.effect, "", "長", "肌膚", "長肌膚，"⟩,
      ⟨.effect, "", "", "潤澤", "潤澤。"⟩,
      ⟨.preparation, "", "", "可作面脂", "可作面脂。"⟩,
      ⟨.habitat, "", "", "川谷下澤", "生川谷下澤。"⟩]⟩,
    []⟩,
  ⟨139, 458, "一三九", "淫羊藿",
    "淫羊藿　一名剛前。味辛，寒，無毒。治陰痿，絕傷，莖中痛，利小便，益氣力，強志。生山谷。",
    ⟨.main, "淫羊藿", [
      ⟨.name, "", "", "淫羊藿", "淫羊藿　"⟩,
      ⟨.alias, "", "", "剛前", "一名剛前。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "陰痿", "治陰痿，"⟩,
      ⟨.indication, "", "", "絕傷", "絕傷，"⟩,
      ⟨.indication, "", "", "莖中痛", "莖中痛，"⟩,
      ⟨.effect, "", "利", "小便", "利小便，"⟩,
      ⟨.effect, "", "益", "氣力", "益氣力，"⟩,
      ⟨.effect, "", "強", "志", "強志。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨140, 461, "一四〇", "黃芩",
    "黃芩　一名腐腸。味苦，平，無毒。治諸熱，黃疸，腸澼，泄利，逐水，下血閉，惡瘡，疽蝕，火瘍。生川谷。",
    ⟨.main, "黃芩", [
      ⟨.name, "", "", "黃芩", "黃芩　"⟩,
      ⟨.alias, "", "", "腐腸", "一名腐腸。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "諸熱", "治諸熱，"⟩,
      ⟨.indication, "", "", "黃疸", "黃疸，"⟩,
      ⟨.indication, "", "", "腸澼", "腸澼，"⟩,
      ⟨.indication, "", "", "泄利", "泄利，"⟩,
      ⟨.effect, "", "逐", "水", "逐水，"⟩,
      ⟨.effect, "", "下", "血閉", "下血閉，"⟩,
      ⟨.indication, "", "", "惡瘡", "惡瘡，"⟩,
      ⟨.indication, "", "", "疽蝕", "疽蝕，"⟩,
      ⟨.indication, "", "", "火瘍", "火瘍。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩]

#guard rows.all Drug.wellFormed

theorem ordered : rows.map Drug.number = List.range' 121 20 ∧
    rows.map Drug.line = List.range' 404 20 3 := ⟨rfl, rfl⟩

theorem consistent : ∃ m, Fits rows m := ⟨_, compatible rows⟩

set_option maxRecDepth 3000 in
theorem rootSlot : BC000.slots[123]? = some "栝樓" ∧ (rows[3]?.map Drug.title) = some "栝樓根" :=
  ⟨rfl, rfl⟩

theorem gingerRecorded1 : has rows ⟨121, .main, "乾薑", .nature, "", "", "溫"⟩ = true := by decide

theorem gingerRecorded1InModel : ∀ m, Fits rows m → m ⟨121, .main, "乾薑", .nature, "", "", "溫"⟩ :=
  entails rows _ gingerRecorded1

theorem gingerRecorded2 : has rows ⟨121, .state, "生者", .nature, "", "", "微溫"⟩ = true := by decide

theorem gingerRecorded2InModel : ∀ m, Fits rows m → m ⟨121, .state, "生者", .nature, "", "", "微溫"⟩ :=
  entails rows _ gingerRecorded2

theorem gingerRecorded3 : has rows ⟨121, .main, "乾薑", .toxicity, "", "", "無毒"⟩ = true := by decide

theorem gingerRecorded3InModel : ∀ m, Fits rows m → m ⟨121, .main, "乾薑", .toxicity, "", "", "無毒"⟩ :=
  entails rows _ gingerRecorded3

theorem gingerMissing1 : has rows ⟨121, .main, "乾薑", .nature, "", "", "微溫"⟩ = false := by decide

theorem gingerOpen1 :
    (∃ m, Fits rows m ∧ m ⟨121, .main, "乾薑", .nature, "", "", "微溫"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨121, .main, "乾薑", .nature, "", "", "微溫"⟩) :=
  blocked rows _ gingerMissing1

theorem gingerMissing2 : has rows ⟨121, .state, "生者", .nature, "", "", "溫"⟩ = false := by decide

theorem gingerOpen2 :
    (∃ m, Fits rows m ∧ m ⟨121, .state, "生者", .nature, "", "", "溫"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨121, .state, "生者", .nature, "", "", "溫"⟩) :=
  blocked rows _ gingerMissing2

theorem gingerMissing3 : has rows ⟨121, .state, "生者", .toxicity, "", "", "無毒"⟩ = false := by decide

theorem gingerOpen3 :
    (∃ m, Fits rows m ∧ m ⟨121, .state, "生者", .toxicity, "", "", "無毒"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨121, .state, "生者", .toxicity, "", "", "無毒"⟩) :=
  blocked rows _ gingerMissing3

theorem rootTitleRecorded1 : has rows ⟨124, .main, "栝樓根", .name, "", "", "栝樓根"⟩ = true := by decide

theorem rootTitleRecorded1InModel : ∀ m, Fits rows m → m ⟨124, .main, "栝樓根", .name, "", "", "栝樓根"⟩ :=
  entails rows _ rootTitleRecorded1

theorem rootTitleRecorded2 : has rows ⟨124, .main, "栝樓根", .alias, "", "", "地樓"⟩ = true := by decide

theorem rootTitleRecorded2InModel : ∀ m, Fits rows m → m ⟨124, .main, "栝樓根", .alias, "", "", "地樓"⟩ :=
  entails rows _ rootTitleRecorded2

theorem rootTitleMissing1 : has rows ⟨124, .main, "栝樓根", .alias, "", "", "栝樓"⟩ = false := by decide

theorem rootTitleOpen1 :
    (∃ m, Fits rows m ∧ m ⟨124, .main, "栝樓根", .alias, "", "", "栝樓"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨124, .main, "栝樓根", .alias, "", "", "栝樓"⟩) :=
  blocked rows _ rootTitleMissing1

theorem lilyRecorded1 : has rows ⟨135, .main, "百合", .effect, "", "利", "大小便"⟩ = true := by decide

theorem lilyRecorded1InModel : ∀ m, Fits rows m → m ⟨135, .main, "百合", .effect, "", "利", "大小便"⟩ :=
  entails rows _ lilyRecorded1

theorem lilyRecorded2 : has rows ⟨135, .main, "百合", .indication, "", "", "心痛"⟩ = true := by decide

theorem lilyRecorded2InModel : ∀ m, Fits rows m → m ⟨135, .main, "百合", .indication, "", "", "心痛"⟩ :=
  entails rows _ lilyRecorded2

theorem lilyMissing1 : has rows ⟨135, .main, "百合", .effect, "", "利", "小便"⟩ = false := by decide

theorem lilyOpen1 :
    (∃ m, Fits rows m ∧ m ⟨135, .main, "百合", .effect, "", "利", "小便"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨135, .main, "百合", .effect, "", "利", "小便"⟩) :=
  blocked rows _ lilyMissing1

def findings : List Finding := [
  table "BC121" rows [``consistent, ``ordered, ``rootSlot]
    "生者另列状态，久服句暂就近接生者。第 124 条目录栝楼、题文栝楼根按同一位置对照，不把根限定删掉。第 134 条川谷按产地读，未补生字。",
  { id := "BC121.ginger"
    question := "温、微温在干姜条是否只能保留其一？"
    evidence := [⟨"BC121", 405, "味辛，溫，無毒"⟩, ⟨"BC121", 405, "生者，尤良。味辛，微溫。"⟩]
    premises := ["以生者为状态转换处，微温不降为温。"]
    result := "干姜温、生者微温可同时保留。原条没有把无毒也重述给生者。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``gingerRecorded1InModel, ``gingerRecorded1, ``gingerRecorded2InModel, ``gingerRecorded2, ``gingerRecorded3InModel, ``gingerRecorded3, ``gingerOpen1, ``gingerMissing1, ``gingerOpen2, ``gingerMissing2, ``gingerOpen3, ``gingerMissing3]
    data := Json.obj [("check1", checkClaim rows ⟨121, .main, "乾薑", .nature, "", "", "溫"⟩), ("check2", checkClaim rows ⟨121, .state, "生者", .nature, "", "", "微溫"⟩), ("check3", checkClaim rows ⟨121, .main, "乾薑", .toxicity, "", "", "無毒"⟩), ("check4", checkClaim rows ⟨121, .main, "乾薑", .nature, "", "", "微溫"⟩), ("check5", checkClaim rows ⟨121, .state, "生者", .nature, "", "", "溫"⟩), ("check6", checkClaim rows ⟨121, .state, "生者", .toxicity, "", "", "無毒"⟩)] },
  { id := "BC121.rootTitle"
    question := "目录名够不够把根字去掉并作为正文别名？"
    evidence := [⟨"BC121", 413, "一二四　栝樓根"⟩, ⟨"BC121", 414, "栝樓根　一名地樓"⟩]
    premises := ["按同一序位对照目录，正文别名依一名。"]
    result := "目录名与主名可按序位相接。正文另有地楼，不能据目录增列栝楼为一名。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``rootTitleRecorded1InModel, ``rootTitleRecorded1, ``rootTitleRecorded2InModel, ``rootTitleRecorded2, ``rootTitleOpen1, ``rootTitleMissing1, ``rootSlot]
    data := Json.obj [("check1", checkClaim rows ⟨124, .main, "栝樓根", .name, "", "", "栝樓根"⟩), ("check2", checkClaim rows ⟨124, .main, "栝樓根", .alias, "", "", "地樓"⟩), ("check3", checkClaim rows ⟨124, .main, "栝樓根", .alias, "", "", "栝樓"⟩)] },
  { id := "BC121.lily"
    question := "百合的利大小便能否不经分读就取利小便？"
    evidence := [⟨"BC121", 447, "治邪氣腹脹，心痛，利大小便，補中益氣"⟩]
    premises := ["大小便作复合对象，不从检索片段自动生成两项。"]
    result := "整句支持复合读法。单独列利小便仍需说明分配依据。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``lilyRecorded1InModel, ``lilyRecorded1, ``lilyRecorded2InModel, ``lilyRecorded2, ``lilyOpen1, ``lilyMissing1]
    data := Json.obj [("check1", checkClaim rows ⟨135, .main, "百合", .effect, "", "利", "大小便"⟩), ("check2", checkClaim rows ⟨135, .main, "百合", .indication, "", "", "心痛"⟩), ("check3", checkClaim rows ⟨135, .main, "百合", .effect, "", "利", "小便"⟩)] }]

end MedicalHarness.Studies.BC121
