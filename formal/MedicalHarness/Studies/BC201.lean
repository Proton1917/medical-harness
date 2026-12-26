import MedicalHarness.Studies.BCCore

namespace MedicalHarness.Studies.BC201
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.MateriaMedica
open MedicalHarness.Studies.BCCore

def rows : List Drug := [
  ⟨201, 644, "二〇一", "松蘿",
    "松蘿　一名女蘿。味苦，平，無毒。治瞋怒，邪氣，止虛汗，頭風，女子陰寒腫痛。生川谷松樹上。",
    ⟨.main, "松蘿", [
      ⟨.name, "", "", "松蘿", "松蘿　"⟩,
      ⟨.alias, "", "", "女蘿", "一名女蘿。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "瞋怒", "治瞋怒，"⟩,
      ⟨.indication, "", "", "邪氣", "邪氣，"⟩,
      ⟨.effect, "", "止", "虛汗", "止虛汗，"⟩,
      ⟨.indication, "", "", "頭風", "頭風，"⟩,
      ⟨.indication, "", "", "女子陰寒腫痛", "女子陰寒腫痛。"⟩,
      ⟨.habitat, "", "", "川谷松樹上", "生川谷松樹上。"⟩]⟩,
    []⟩,
  ⟨202, 647, "二〇二", "乾漆",
    "乾漆　味辛，溫，有毒。治絕傷，補中，續筋骨，填髓腦，安五臟，五緩，六急，風寒濕痹。生漆，去長蟲。久服輕身，耐老。生川谷。",
    ⟨.main, "乾漆", [
      ⟨.name, "", "", "乾漆", "乾漆　"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "絕傷", "治絕傷，"⟩,
      ⟨.effect, "", "補", "中", "補中，"⟩,
      ⟨.effect, "", "續", "筋骨", "續筋骨，"⟩,
      ⟨.effect, "", "填", "髓腦", "填髓腦，"⟩,
      ⟨.effect, "", "安", "五臟", "安五臟，"⟩,
      ⟨.indication, "", "", "五緩", "五緩，"⟩,
      ⟨.indication, "", "", "六急", "六急，"⟩,
      ⟨.indication, "", "", "風寒濕痹", "風寒濕痹。"⟩]⟩,
    [⟨.state, "生漆", [
      ⟨.name, "", "", "生漆", "生漆，"⟩,
      ⟨.effect, "", "去", "長蟲", "去長蟲。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "", "耐老", "耐老。"⟩]⟩,
    ⟨.context, "乾漆", [
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩]⟩,
  ⟨203, 650, "二〇三", "石南",
    "石南　一名鬼目。味辛，平，有毒。主養腎氣，內傷陰衰，利筋骨皮毛。實，殺蠱毒，破積聚，逐風痹。生山谷。",
    ⟨.main, "石南", [
      ⟨.name, "", "", "石南", "石南　"⟩,
      ⟨.alias, "", "", "鬼目", "一名鬼目。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.effect, "", "養", "腎氣", "主養腎氣，"⟩,
      ⟨.indication, "", "", "內傷陰衰", "內傷陰衰，"⟩,
      ⟨.effect, "", "利", "筋骨皮毛", "利筋骨皮毛。"⟩]⟩,
    [⟨.part, "實", [
      ⟨.name, "", "", "實", "實，"⟩,
      ⟨.effect, "", "殺", "蠱毒", "殺蠱毒，"⟩,
      ⟨.effect, "", "破", "積聚", "破積聚，"⟩,
      ⟨.effect, "", "逐", "風痹", "逐風痹。"⟩]⟩,
    ⟨.context, "石南", [
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩]⟩,
  ⟨204, 653, "二〇四", "蔓椒",
    "蔓椒　一名豕椒。味苦，溫，無毒。治風寒濕痹歷節疼，除四肢厥氣，膝痛。生川谷及丘冢間。",
    ⟨.main, "蔓椒", [
      ⟨.name, "", "", "蔓椒", "蔓椒　"⟩,
      ⟨.alias, "", "", "豕椒", "一名豕椒。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "風寒濕痹歷節疼", "治風寒濕痹歷節疼，"⟩,
      ⟨.effect, "", "除", "四肢厥氣", "除四肢厥氣，"⟩,
      ⟨.indication, "", "", "膝痛", "膝痛。"⟩,
      ⟨.habitat, "", "", "川谷及丘冢間", "生川谷及丘冢間。"⟩]⟩,
    []⟩,
  ⟨205, 656, "二〇五", "欒花",
    "欒花　味苦，寒，無毒。治目痛，淚出，傷眦，消目腫。生川谷。",
    ⟨.main, "欒花", [
      ⟨.name, "", "", "欒花", "欒花　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "目痛", "治目痛，"⟩,
      ⟨.indication, "", "", "淚出", "淚出，"⟩,
      ⟨.indication, "", "", "傷眦", "傷眦，"⟩,
      ⟨.effect, "", "消", "目腫", "消目腫。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨206, 659, "二〇六", "淮木",
    "淮木　一名百歲城中木。味苦，平，無毒。治久欬上氣，傷中，虛羸，女子陰蝕，漏下，赤白沃。生平澤。",
    ⟨.main, "淮木", [
      ⟨.name, "", "", "淮木", "淮木　"⟩,
      ⟨.alias, "", "", "百歲城中木", "一名百歲城中木。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "久欬上氣", "治久欬上氣，"⟩,
      ⟨.indication, "", "", "傷中", "傷中，"⟩,
      ⟨.indication, "", "", "虛羸", "虛羸，"⟩,
      ⟨.indication, "", "", "女子陰蝕", "女子陰蝕，"⟩,
      ⟨.indication, "", "", "漏下", "漏下，"⟩,
      ⟨.indication, "", "", "赤白沃", "赤白沃。"⟩,
      ⟨.habitat, "", "", "平澤", "生平澤。"⟩]⟩,
    []⟩,
  ⟨207, 662, "二〇七", "梅實",
    "梅實　味酸，平，無毒。主下氣，除熱，煩滿，安心，止肢體痛，偏枯不仁，死肌，去青黑痣，惡疾。能益氣，不饑。生川谷。",
    ⟨.main, "梅實", [
      ⟨.name, "", "", "梅實", "梅實　"⟩,
      ⟨.taste, "", "", "酸", "味酸，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "下", "氣", "主下氣，"⟩,
      ⟨.effect, "", "除", "熱", "除熱，"⟩,
      ⟨.indication, "", "", "煩滿", "煩滿，"⟩,
      ⟨.effect, "", "安", "心", "安心，"⟩,
      ⟨.effect, "", "止", "肢體痛", "止肢體痛，"⟩,
      ⟨.indication, "", "", "偏枯不仁", "偏枯不仁，"⟩,
      ⟨.indication, "", "", "死肌", "死肌，"⟩,
      ⟨.effect, "", "去", "青黑痣", "去青黑痣，"⟩,
      ⟨.indication, "", "", "惡疾", "惡疾。"⟩,
      ⟨.effect, "", "", "能益氣", "能益氣，"⟩,
      ⟨.effect, "", "", "不饑", "不饑。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨208, 665, "二〇八", "蓼實",
    "蓼實　味辛，溫，無毒。主明目，溫中，耐風寒，下水氣，面目浮腫，癰瘍。馬蓼，去腸中蛭蟲，輕身。生川澤。",
    ⟨.main, "蓼實", [
      ⟨.name, "", "", "蓼實", "蓼實　"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "明", "目", "主明目，"⟩,
      ⟨.effect, "", "溫", "中", "溫中，"⟩,
      ⟨.effect, "", "", "耐風寒", "耐風寒，"⟩,
      ⟨.effect, "", "下", "水氣", "下水氣，"⟩,
      ⟨.indication, "", "", "面目浮腫", "面目浮腫，"⟩,
      ⟨.indication, "", "", "癰瘍", "癰瘍。"⟩]⟩,
    [⟨.added, "馬蓼", [
      ⟨.name, "", "", "馬蓼", "馬蓼，"⟩,
      ⟨.effect, "", "去", "腸中蛭蟲", "去腸中蛭蟲，"⟩,
      ⟨.effect, "", "", "輕身", "輕身。"⟩]⟩,
    ⟨.context, "蓼實", [
      ⟨.habitat, "", "", "川澤", "生川澤。"⟩]⟩]⟩,
  ⟨209, 668, "二〇九", "蔥實",
    "蔥實　味辛，溫，無毒。主明目，補中不足。其莖，平。作湯，治傷寒寒熱，出汗，中風，面目腫。薤，味辛，溫，無毒。治金瘡瘡敗，輕身，不饑，耐老。生平澤。",
    ⟨.main, "蔥實", [
      ⟨.name, "", "", "蔥實", "蔥實　"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "明", "目", "主明目，"⟩,
      ⟨.effect, "", "補", "中不足", "補中不足。"⟩]⟩,
    [⟨.part, "其莖", [
      ⟨.name, "", "", "其莖", "其莖，"⟩,
      ⟨.nature, "", "", "平", "平。"⟩,
      ⟨.preparation, "", "", "作湯", "作湯，"⟩,
      ⟨.indication, "作湯", "", "傷寒寒熱", "治傷寒寒熱，"⟩,
      ⟨.effect, "作湯", "出", "汗", "出汗，"⟩,
      ⟨.indication, "作湯", "", "中風", "中風，"⟩,
      ⟨.indication, "作湯", "", "面目腫", "面目腫。"⟩]⟩,
    ⟨.added, "薤", [
      ⟨.name, "", "", "薤", "薤，"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "金瘡瘡敗", "治金瘡瘡敗，"⟩,
      ⟨.effect, "", "", "輕身", "輕身，"⟩,
      ⟨.effect, "", "", "不饑", "不饑，"⟩,
      ⟨.effect, "", "", "耐老", "耐老。"⟩]⟩,
    ⟨.context, "蔥實", [
      ⟨.habitat, "", "", "平澤", "生平澤。"⟩]⟩]⟩,
  ⟨210, 671, "二一〇", "水蘇",
    "水蘇　一名芥蒩。味辛，微溫，無毒。主下氣，殺穀，除飲食，辟口臭，去毒。辟惡氣。久服通神明，輕身，耐老。生池澤。",
    ⟨.main, "水蘇", [
      ⟨.name, "", "", "水蘇", "水蘇　"⟩,
      ⟨.alias, "", "", "芥蒩", "一名芥蒩。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "微溫", "微溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "下", "氣", "主下氣，"⟩,
      ⟨.effect, "", "殺", "穀", "殺穀，"⟩,
      ⟨.effect, "", "除", "飲食", "除飲食，"⟩,
      ⟨.effect, "", "辟", "口臭", "辟口臭，"⟩,
      ⟨.effect, "", "去", "毒", "去毒。"⟩,
      ⟨.effect, "", "辟", "惡氣", "辟惡氣。"⟩,
      ⟨.effect, "久服", "通", "神明", "久服通神明，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身，"⟩,
      ⟨.effect, "久服", "", "耐老", "耐老。"⟩,
      ⟨.habitat, "", "", "池澤", "生池澤。"⟩]⟩,
    []⟩,
  ⟨211, 674, "二一一", "瓜蒂",
    "瓜蒂　味苦，寒，有毒。治大水身面四肢浮腫，下水，殺蠱毒，欬逆上氣，及食諸果不消，病在胸腹中，皆吐下之。生平澤。",
    ⟨.main, "瓜蒂", [
      ⟨.name, "", "", "瓜蒂", "瓜蒂　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "大水身面四肢浮腫", "治大水身面四肢浮腫，"⟩,
      ⟨.effect, "", "下", "水", "下水，"⟩,
      ⟨.effect, "", "殺", "蠱毒", "殺蠱毒，"⟩,
      ⟨.indication, "", "", "欬逆上氣", "欬逆上氣，"⟩,
      ⟨.indication, "", "", "及食諸果不消", "及食諸果不消，"⟩,
      ⟨.condition, "", "", "病在胸腹中", "病在胸腹中，"⟩,
      ⟨.effect, "病在胸腹中", "", "皆吐下之", "皆吐下之。"⟩,
      ⟨.habitat, "", "", "平澤", "生平澤。"⟩]⟩,
    []⟩,
  ⟨212, 677, "二一二", "水斳",
    "水斳　一名水英。味甘，平，無毒。治女子赤沃，止血，養精，保血脈，益氣，令人肥健，嗜食。生南海，池澤。",
    ⟨.main, "水斳", [
      ⟨.name, "", "", "水斳", "水斳　"⟩,
      ⟨.alias, "", "", "水英", "一名水英。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "女子赤沃", "治女子赤沃，"⟩,
      ⟨.effect, "", "止", "血", "止血，"⟩,
      ⟨.effect, "", "養", "精", "養精，"⟩,
      ⟨.effect, "", "保", "血脈", "保血脈，"⟩,
      ⟨.effect, "", "益", "氣", "益氣，"⟩,
      ⟨.effect, "", "令人", "肥健", "令人肥健，"⟩,
      ⟨.effect, "", "", "嗜食", "嗜食。"⟩,
      ⟨.habitat, "", "", "南海", "生南海，"⟩,
      ⟨.habitat, "", "", "池澤", "池澤。"⟩]⟩,
    []⟩,
  ⟨213, 680, "二一三", "粟米",
    "粟米　味鹹，微寒，無毒。主養腎氣，去胃中脾中熱，益氣。陳粟，味苦，寒，無毒。主胃熱，消渴，利小便。",
    ⟨.main, "粟米", [
      ⟨.name, "", "", "粟米", "粟米　"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "微寒", "微寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "養", "腎氣", "主養腎氣，"⟩,
      ⟨.effect, "", "去", "胃中脾中熱", "去胃中脾中熱，"⟩,
      ⟨.effect, "", "益", "氣", "益氣。"⟩]⟩,
    [⟨.state, "陳粟", [
      ⟨.name, "", "", "陳粟", "陳粟，"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "胃熱", "主胃熱，"⟩,
      ⟨.indication, "", "", "消渴", "消渴，"⟩,
      ⟨.effect, "", "利", "小便", "利小便。"⟩]⟩]⟩,
  ⟨214, 683, "二一四", "黍米",
    "黍米　味甘，溫，無毒。主益氣補中。多熱，令人煩。丹黍米，味苦，微溫，無毒。主欬逆，霍亂，止泄，除熱，止煩渴。",
    ⟨.main, "黍米", [
      ⟨.name, "", "", "黍米", "黍米　"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "", "益氣補中", "主益氣補中。"⟩,
      ⟨.uncertain, "", "", "多熱", "多熱，"⟩,
      ⟨.effect, "", "令人", "煩", "令人煩。"⟩]⟩,
    [⟨.added, "丹黍米", [
      ⟨.name, "", "", "丹黍米", "丹黍米，"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "微溫", "微溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "欬逆", "主欬逆，"⟩,
      ⟨.indication, "", "", "霍亂", "霍亂，"⟩,
      ⟨.effect, "", "止", "泄", "止泄，"⟩,
      ⟨.effect, "", "除", "熱", "除熱，"⟩,
      ⟨.effect, "", "止", "煩渴", "止煩渴。"⟩]⟩]⟩,
  ⟨215, 686, "二一五", "麻蕡",
    "麻蕡　一名麻勃。味辛，平，有毒。治五勞七傷，利五臟，下血，寒氣。多食令人見鬼狂走。久服通神明，輕身。生川谷。麻子，味甘，平，無毒。主補中益氣。外服肥健，不老。生川谷。",
    ⟨.main, "麻蕡", [
      ⟨.name, "", "", "麻蕡", "麻蕡　"⟩,
      ⟨.alias, "", "", "麻勃", "一名麻勃。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "五勞七傷", "治五勞七傷，"⟩,
      ⟨.effect, "", "利", "五臟", "利五臟，"⟩,
      ⟨.uncertain, "", "", "下血", "下血，"⟩,
      ⟨.indication, "", "", "寒氣", "寒氣。"⟩,
      ⟨.effect, "多食", "令人", "見鬼狂走", "多食令人見鬼狂走。"⟩,
      ⟨.effect, "久服", "通", "神明", "久服通神明，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    [⟨.added, "麻子", [
      ⟨.name, "", "", "麻子", "麻子，"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "", "補中益氣", "主補中益氣。"⟩,
      ⟨.effect, "外服", "", "肥健", "外服肥健，"⟩,
      ⟨.effect, "外服", "", "不老", "不老。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩]⟩]

#guard rows.all Drug.wellFormed

theorem ordered : rows.map Drug.number = List.range' 201 15 ∧
    rows.map Drug.line = List.range' 644 15 3 := ⟨rfl, rfl⟩

theorem consistent : ∃ m, Fits rows m := ⟨_, compatible rows⟩

theorem scallionRecorded1 : has rows ⟨209, .main, "蔥實", .nature, "", "", "溫"⟩ = true := by decide

theorem scallionRecorded1InModel : ∀ m, Fits rows m → m ⟨209, .main, "蔥實", .nature, "", "", "溫"⟩ :=
  entails rows _ scallionRecorded1

theorem scallionRecorded2 : has rows ⟨209, .part, "其莖", .nature, "", "", "平"⟩ = true := by decide

theorem scallionRecorded2InModel : ∀ m, Fits rows m → m ⟨209, .part, "其莖", .nature, "", "", "平"⟩ :=
  entails rows _ scallionRecorded2

theorem scallionRecorded3 : has rows ⟨209, .part, "其莖", .indication, "作湯", "", "傷寒寒熱"⟩ = true := by decide

theorem scallionRecorded3InModel : ∀ m, Fits rows m → m ⟨209, .part, "其莖", .indication, "作湯", "", "傷寒寒熱"⟩ :=
  entails rows _ scallionRecorded3

theorem scallionRecorded4 : has rows ⟨209, .added, "薤", .nature, "", "", "溫"⟩ = true := by decide

theorem scallionRecorded4InModel : ∀ m, Fits rows m → m ⟨209, .added, "薤", .nature, "", "", "溫"⟩ :=
  entails rows _ scallionRecorded4

theorem scallionRecorded5 : has rows ⟨209, .added, "薤", .indication, "", "", "金瘡瘡敗"⟩ = true := by decide

theorem scallionRecorded5InModel : ∀ m, Fits rows m → m ⟨209, .added, "薤", .indication, "", "", "金瘡瘡敗"⟩ :=
  entails rows _ scallionRecorded5

theorem scallionMissing1 : has rows ⟨209, .part, "其莖", .indication, "", "", "傷寒寒熱"⟩ = false := by decide

theorem scallionOpen1 :
    (∃ m, Fits rows m ∧ m ⟨209, .part, "其莖", .indication, "", "", "傷寒寒熱"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨209, .part, "其莖", .indication, "", "", "傷寒寒熱"⟩) :=
  blocked rows _ scallionMissing1

theorem scallionMissing2 : has rows ⟨209, .main, "蔥實", .indication, "作湯", "", "傷寒寒熱"⟩ = false := by decide

theorem scallionOpen2 :
    (∃ m, Fits rows m ∧ m ⟨209, .main, "蔥實", .indication, "作湯", "", "傷寒寒熱"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨209, .main, "蔥實", .indication, "作湯", "", "傷寒寒熱"⟩) :=
  blocked rows _ scallionMissing2

theorem scallionMissing3 : has rows ⟨209, .main, "蔥實", .indication, "", "", "金瘡瘡敗"⟩ = false := by decide

theorem scallionOpen3 :
    (∃ m, Fits rows m ∧ m ⟨209, .main, "蔥實", .indication, "", "", "金瘡瘡敗"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨209, .main, "蔥實", .indication, "", "", "金瘡瘡敗"⟩) :=
  blocked rows _ scallionMissing3

theorem agedRecorded1 : has rows ⟨213, .main, "粟米", .nature, "", "", "微寒"⟩ = true := by decide

theorem agedRecorded1InModel : ∀ m, Fits rows m → m ⟨213, .main, "粟米", .nature, "", "", "微寒"⟩ :=
  entails rows _ agedRecorded1

theorem agedRecorded2 : has rows ⟨213, .state, "陳粟", .nature, "", "", "寒"⟩ = true := by decide

theorem agedRecorded2InModel : ∀ m, Fits rows m → m ⟨213, .state, "陳粟", .nature, "", "", "寒"⟩ :=
  entails rows _ agedRecorded2

theorem agedRecorded3 : has rows ⟨213, .state, "陳粟", .effect, "", "利", "小便"⟩ = true := by decide

theorem agedRecorded3InModel : ∀ m, Fits rows m → m ⟨213, .state, "陳粟", .effect, "", "利", "小便"⟩ :=
  entails rows _ agedRecorded3

theorem agedMissing1 : has rows ⟨213, .main, "粟米", .effect, "", "利", "小便"⟩ = false := by decide

theorem agedOpen1 :
    (∃ m, Fits rows m ∧ m ⟨213, .main, "粟米", .effect, "", "利", "小便"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨213, .main, "粟米", .effect, "", "利", "小便"⟩) :=
  blocked rows _ agedMissing1

theorem seedRecorded1 : has rows ⟨215, .main, "麻蕡", .toxicity, "", "", "有毒"⟩ = true := by decide

theorem seedRecorded1InModel : ∀ m, Fits rows m → m ⟨215, .main, "麻蕡", .toxicity, "", "", "有毒"⟩ :=
  entails rows _ seedRecorded1

theorem seedRecorded2 : has rows ⟨215, .added, "麻子", .toxicity, "", "", "無毒"⟩ = true := by decide

theorem seedRecorded2InModel : ∀ m, Fits rows m → m ⟨215, .added, "麻子", .toxicity, "", "", "無毒"⟩ :=
  entails rows _ seedRecorded2

theorem seedMissing1 : has rows ⟨215, .main, "麻蕡", .toxicity, "", "", "無毒"⟩ = false := by decide

theorem seedOpen1 :
    (∃ m, Fits rows m ∧ m ⟨215, .main, "麻蕡", .toxicity, "", "", "無毒"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨215, .main, "麻蕡", .toxicity, "", "", "無毒"⟩) :=
  blocked rows _ seedMissing1

def findings : List Finding := [
  table "BC201" rows [``consistent, ``ordered]
    "淮木按第 206 条单独题名。生漆、陈粟依状态分读。麻蕡与麻子各有性味和毒性，分开取值。",
  { id := "BC201.scallion"
    question := "葱实、其茎、薤可否共用同一性与主治？"
    evidence := [⟨"BC201", 669, "其莖，平。作湯，治傷寒寒熱"⟩, ⟨"BC201", 669, "薤，味辛，溫，無毒。治金瘡瘡敗"⟩]
    premises := ["茎的作汤句按制法限制，薤另起。"]
    result := "主药温，茎平，薤温。作汤治伤寒寒热不能省略制法或移给主名。薤的主治也不能转入葱实。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``scallionRecorded1InModel, ``scallionRecorded1, ``scallionRecorded2InModel, ``scallionRecorded2, ``scallionRecorded3InModel, ``scallionRecorded3, ``scallionRecorded4InModel, ``scallionRecorded4, ``scallionRecorded5InModel, ``scallionRecorded5, ``scallionOpen1, ``scallionMissing1, ``scallionOpen2, ``scallionMissing2, ``scallionOpen3, ``scallionMissing3]
    data := Json.obj [("check1", checkClaim rows ⟨209, .main, "蔥實", .nature, "", "", "溫"⟩), ("check2", checkClaim rows ⟨209, .part, "其莖", .nature, "", "", "平"⟩), ("check3", checkClaim rows ⟨209, .part, "其莖", .indication, "作湯", "", "傷寒寒熱"⟩), ("check4", checkClaim rows ⟨209, .added, "薤", .nature, "", "", "溫"⟩), ("check5", checkClaim rows ⟨209, .added, "薤", .indication, "", "", "金瘡瘡敗"⟩), ("check6", checkClaim rows ⟨209, .part, "其莖", .indication, "", "", "傷寒寒熱"⟩), ("check7", checkClaim rows ⟨209, .main, "蔥實", .indication, "作湯", "", "傷寒寒熱"⟩), ("check8", checkClaim rows ⟨209, .main, "蔥實", .indication, "", "", "金瘡瘡敗"⟩)] },
  { id := "BC201.aged"
    question := "陈粟的利小便能否直接归给粟米？"
    evidence := [⟨"BC201", 681, "粟米　味鹹，微寒"⟩, ⟨"BC201", 681, "陳粟，味苦，寒，無毒。主胃熱，消渴，利小便"⟩]
    premises := ["陈粟另作状态限定。"]
    result := "粟米微寒，陈粟寒。利小便只见于陈粟段，去掉陈的限定依据不足。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``agedRecorded1InModel, ``agedRecorded1, ``agedRecorded2InModel, ``agedRecorded2, ``agedRecorded3InModel, ``agedRecorded3, ``agedOpen1, ``agedMissing1]
    data := Json.obj [("check1", checkClaim rows ⟨213, .main, "粟米", .nature, "", "", "微寒"⟩), ("check2", checkClaim rows ⟨213, .state, "陳粟", .nature, "", "", "寒"⟩), ("check3", checkClaim rows ⟨213, .state, "陳粟", .effect, "", "利", "小便"⟩), ("check4", checkClaim rows ⟨213, .main, "粟米", .effect, "", "利", "小便"⟩)] },
  { id := "BC201.seed"
    question := "麻蕡和麻子是否同一毒性记录？"
    evidence := [⟨"BC201", 687, "味辛，平，有毒"⟩, ⟨"BC201", 687, "麻子，味甘，平，無毒"⟩]
    premises := ["以两段明写的肯否作比较。"]
    result := "前段有毒，后段无毒。两段均平却不共享毒性。"
    status := .refuted
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``seedRecorded1InModel, ``seedRecorded1, ``seedRecorded2InModel, ``seedRecorded2, ``seedOpen1, ``seedMissing1]
    data := Json.obj [("check1", checkClaim rows ⟨215, .main, "麻蕡", .toxicity, "", "", "有毒"⟩), ("check2", checkClaim rows ⟨215, .added, "麻子", .toxicity, "", "", "無毒"⟩), ("check3", checkClaim rows ⟨215, .main, "麻蕡", .toxicity, "", "", "無毒"⟩)] }]

end MedicalHarness.Studies.BC201
