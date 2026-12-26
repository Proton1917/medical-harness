import MedicalHarness.Studies.BCCore
import MedicalHarness.Studies.BC001
import MedicalHarness.Studies.BC011
import MedicalHarness.Studies.BC031
import MedicalHarness.Studies.BC046
import MedicalHarness.Studies.BC064
import MedicalHarness.Studies.BC079
import MedicalHarness.Studies.BC090
import MedicalHarness.Studies.BC111
import MedicalHarness.Studies.BC121
import MedicalHarness.Studies.BC141
import MedicalHarness.Studies.BC161
import MedicalHarness.Studies.BC181
import MedicalHarness.Studies.BC201
import MedicalHarness.Studies.BC216
import MedicalHarness.Studies.BC224
import MedicalHarness.Studies.BC241
import MedicalHarness.Studies.BC261
import MedicalHarness.Studies.BC281
import MedicalHarness.Studies.BC305
import MedicalHarness.Studies.BC311
import MedicalHarness.Studies.BC327

namespace MedicalHarness.Studies.BC346
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.MateriaMedica
open MedicalHarness.Studies.BCCore

def rows : List Drug := [
  ⟨346, 1081, "三四六", "白頸蚯蚓",
    "白頸蚯蚓　味鹹，寒，無毒。治蛇瘕，去三蟲，伏屍，鬼疰，蠱毒，殺長蟲。仍自化作水。生平土。",
    ⟨.main, "白頸蚯蚓", [
      ⟨.name, "", "", "白頸蚯蚓", "白頸蚯蚓　"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "蛇瘕", "治蛇瘕，"⟩,
      ⟨.effect, "", "去", "三蟲", "去三蟲，"⟩,
      ⟨.indication, "", "", "伏屍", "伏屍，"⟩,
      ⟨.indication, "", "", "鬼疰", "鬼疰，"⟩,
      ⟨.indication, "", "", "蠱毒", "蠱毒，"⟩,
      ⟨.effect, "", "殺", "長蟲", "殺長蟲。"⟩,
      ⟨.description, "", "", "仍自化作水", "仍自化作水。"⟩,
      ⟨.habitat, "", "", "平土", "生平土。"⟩]⟩,
    []⟩,
  ⟨347, 1084, "三四七", "蠐螬",
    "蠐螬　一名蟦蠐。味鹹，微溫，有毒。治惡血，血瘀，痹氣，破折，血在脅下堅滿痛，月閉，目中淫膚，青翳，白膜。生平澤及人家積糞草中。",
    ⟨.main, "蠐螬", [
      ⟨.name, "", "", "蠐螬", "蠐螬　"⟩,
      ⟨.alias, "", "", "蟦蠐", "一名蟦蠐。"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "微溫", "微溫，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "惡血", "治惡血，"⟩,
      ⟨.indication, "", "", "血瘀", "血瘀，"⟩,
      ⟨.indication, "", "", "痹氣", "痹氣，"⟩,
      ⟨.indication, "", "", "破折", "破折，"⟩,
      ⟨.indication, "", "", "血在脅下堅滿痛", "血在脅下堅滿痛，"⟩,
      ⟨.indication, "", "", "月閉", "月閉，"⟩,
      ⟨.indication, "", "", "目中淫膚", "目中淫膚，"⟩,
      ⟨.indication, "", "", "青翳", "青翳，"⟩,
      ⟨.indication, "", "", "白膜", "白膜。"⟩,
      ⟨.habitat, "", "", "平澤及人家積糞草中", "生平澤及人家積糞草中。"⟩]⟩,
    []⟩,
  ⟨348, 1087, "三四八", "石蠶",
    "石蠶　一名沙蝨。味鹹，寒，有毒。治五癃，破石淋，墮胎。肉，解結氣，利水道，除熱。生池澤。",
    ⟨.main, "石蠶", [
      ⟨.name, "", "", "石蠶", "石蠶　"⟩,
      ⟨.alias, "", "", "沙蝨", "一名沙蝨。"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "五癃", "治五癃，"⟩,
      ⟨.effect, "", "破", "石淋", "破石淋，"⟩,
      ⟨.effect, "", "墮", "胎", "墮胎。"⟩]⟩,
    [⟨.part, "肉", [
      ⟨.name, "", "", "肉", "肉，"⟩,
      ⟨.effect, "", "解", "結氣", "解結氣，"⟩,
      ⟨.effect, "", "利", "水道", "利水道，"⟩,
      ⟨.effect, "", "除", "熱", "除熱。"⟩]⟩,
    ⟨.context, "石蠶", [
      ⟨.habitat, "", "", "池澤", "生池澤。"⟩]⟩]⟩,
  ⟨349, 1090, "三四九", "雀甕",
    "雀甕　一名躁舍。味甘，平，無毒。治小兒驚癇，寒熱，結氣，蠱毒，鬼疰。生樹枝間。",
    ⟨.main, "雀甕", [
      ⟨.name, "", "", "雀甕", "雀甕　"⟩,
      ⟨.alias, "", "", "躁舍", "一名躁舍。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "小兒驚癇", "治小兒驚癇，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.indication, "", "", "結氣", "結氣，"⟩,
      ⟨.indication, "", "", "蠱毒", "蠱毒，"⟩,
      ⟨.indication, "", "", "鬼疰", "鬼疰。"⟩,
      ⟨.habitat, "", "", "樹枝間", "生樹枝間。"⟩]⟩,
    []⟩,
  ⟨350, 1093, "三五〇", "樗雞",
    "樗雞　味苦，平，有小毒。治心腹邪氣，陰痿，益精，強志，生子，好色，補中，輕身。生川谷樗樹上。",
    ⟨.main, "樗雞", [
      ⟨.name, "", "", "樗雞", "樗雞　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "有小毒", "有小毒。"⟩,
      ⟨.indication, "", "", "心腹邪氣", "治心腹邪氣，"⟩,
      ⟨.indication, "", "", "陰痿", "陰痿，"⟩,
      ⟨.effect, "", "益", "精", "益精，"⟩,
      ⟨.effect, "", "強", "志", "強志，"⟩,
      ⟨.effect, "", "", "生子", "生子，"⟩,
      ⟨.uncertain, "", "", "好色", "好色，"⟩,
      ⟨.effect, "", "補", "中", "補中，"⟩,
      ⟨.effect, "", "", "輕身", "輕身。"⟩,
      ⟨.habitat, "", "", "川谷樗樹上", "生川谷樗樹上。"⟩]⟩,
    []⟩,
  ⟨351, 1096, "三五一", "斑蝥（貓）",
    "斑蝥　一名龍尾。味辛，寒，有毒。治寒熱，鬼疰，蠱毒，鼠瘻，惡瘡，疽蝕，死肌，破石癃。生川谷。",
    ⟨.main, "斑蝥", [
      ⟨.name, "", "", "斑蝥", "斑蝥　"⟩,
      ⟨.alias, "", "", "龍尾", "一名龍尾。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "寒熱", "治寒熱，"⟩,
      ⟨.indication, "", "", "鬼疰", "鬼疰，"⟩,
      ⟨.indication, "", "", "蠱毒", "蠱毒，"⟩,
      ⟨.indication, "", "", "鼠瘻", "鼠瘻，"⟩,
      ⟨.indication, "", "", "惡瘡", "惡瘡，"⟩,
      ⟨.indication, "", "", "疽蝕", "疽蝕，"⟩,
      ⟨.indication, "", "", "死肌", "死肌，"⟩,
      ⟨.effect, "", "破", "石癃", "破石癃。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨352, 1099, "三五二", "螻蛄",
    "螻蛄　一名蟪蛄，一名天螻，一名𧏚。味鹹，寒，無毒。治產難，出肉中刺，潰癰腫，下哽噎，解毒，除惡瘡，生平澤。",
    ⟨.main, "螻蛄", [
      ⟨.name, "", "", "螻蛄", "螻蛄　"⟩,
      ⟨.alias, "", "", "蟪蛄", "一名蟪蛄，"⟩,
      ⟨.alias, "", "", "天螻", "一名天螻，"⟩,
      ⟨.alias, "", "", "𧏚", "一名𧏚。"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "產難", "治產難，"⟩,
      ⟨.effect, "", "出", "肉中刺", "出肉中刺，"⟩,
      ⟨.effect, "", "潰", "癰腫", "潰癰腫，"⟩,
      ⟨.effect, "", "下", "哽噎", "下哽噎，"⟩,
      ⟨.effect, "", "解", "毒", "解毒，"⟩,
      ⟨.effect, "", "除", "惡瘡", "除惡瘡，"⟩,
      ⟨.habitat, "", "", "平澤", "生平澤。"⟩]⟩,
    []⟩,
  ⟨353, 1102, "三五三", "蜈蚣",
    "蜈蚣　味辛，溫，有毒。治鬼疰，蠱毒，噉諸蛇、蟲、魚毒，殺鬼物老精，溫瘧，去三蟲。生川谷。",
    ⟨.main, "蜈蚣", [
      ⟨.name, "", "", "蜈蚣", "蜈蚣　"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "鬼疰", "治鬼疰，"⟩,
      ⟨.indication, "", "", "蠱毒", "蠱毒，"⟩,
      ⟨.effect, "", "噉", "諸蛇、蟲、魚毒", "噉諸蛇、蟲、魚毒，"⟩,
      ⟨.effect, "", "殺", "鬼物老精", "殺鬼物老精，"⟩,
      ⟨.indication, "", "", "溫瘧", "溫瘧，"⟩,
      ⟨.effect, "", "去", "三蟲", "去三蟲。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨354, 1105, "三五四", "馬陸",
    "馬陸　一名百足。味辛，溫，有毒。治腹中大堅癥，破積聚，息肉，惡瘡，白禿。生川谷。",
    ⟨.main, "馬陸", [
      ⟨.name, "", "", "馬陸", "馬陸　"⟩,
      ⟨.alias, "", "", "百足", "一名百足。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "腹中大堅癥", "治腹中大堅癥，"⟩,
      ⟨.effect, "", "破", "積聚", "破積聚，"⟩,
      ⟨.indication, "", "", "息肉", "息肉，"⟩,
      ⟨.indication, "", "", "惡瘡", "惡瘡，"⟩,
      ⟨.indication, "", "", "白禿", "白禿。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨355, 1108, "三五五", "地膽",
    "地膽　一名蚖青。味辛，寒，有毒。治鬼疰，寒熱，鼠瘻，惡瘡，死肌，破癥瘕，墮胎。生川谷。",
    ⟨.main, "地膽", [
      ⟨.name, "", "", "地膽", "地膽　"⟩,
      ⟨.alias, "", "", "蚖青", "一名蚖青。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "鬼疰", "治鬼疰，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.indication, "", "", "鼠瘻", "鼠瘻，"⟩,
      ⟨.indication, "", "", "惡瘡", "惡瘡，"⟩,
      ⟨.indication, "", "", "死肌", "死肌，"⟩,
      ⟨.effect, "", "破", "癥瘕", "破癥瘕，"⟩,
      ⟨.effect, "", "墮", "胎", "墮胎。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨356, 1111, "三五六", "螢火",
    "螢火　一名夜光。味辛，微溫，無毒。主明目，小兒火瘡，傷熱氣，蠱毒，鬼疰，通神精。生階地、池澤。",
    ⟨.main, "螢火", [
      ⟨.name, "", "", "螢火", "螢火　"⟩,
      ⟨.alias, "", "", "夜光", "一名夜光。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "微溫", "微溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "明", "目", "主明目，"⟩,
      ⟨.indication, "", "", "小兒火瘡", "小兒火瘡，"⟩,
      ⟨.indication, "", "", "傷熱氣", "傷熱氣，"⟩,
      ⟨.indication, "", "", "蠱毒", "蠱毒，"⟩,
      ⟨.indication, "", "", "鬼疰", "鬼疰，"⟩,
      ⟨.effect, "", "通", "神精", "通神精。"⟩,
      ⟨.habitat, "", "", "階地、池澤", "生階地、池澤。"⟩]⟩,
    []⟩,
  ⟨357, 1114, "三五七", "衣魚",
    "衣魚　一名白魚。味鹹，溫，無毒。治婦人疝瘕，小便不利，小兒中風，項強，皆宜摩之。生平澤。",
    ⟨.main, "衣魚", [
      ⟨.name, "", "", "衣魚", "衣魚　"⟩,
      ⟨.alias, "", "", "白魚", "一名白魚。"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "婦人疝瘕", "治婦人疝瘕，"⟩,
      ⟨.indication, "", "", "小便不利", "小便不利，"⟩,
      ⟨.indication, "", "", "小兒中風", "小兒中風，"⟩,
      ⟨.indication, "", "", "項強", "項強，"⟩,
      ⟨.preparation, "", "", "皆宜摩之", "皆宜摩之。"⟩,
      ⟨.habitat, "", "", "平澤", "生平澤。"⟩]⟩,
    []⟩,
  ⟨358, 1117, "三五八", "鼠婦",
    "鼠婦　一名負燔，一名𧉅蝛。味酸，溫，無毒。治氣癃不得小便，婦人月閉，血瘕，癇，痙，寒熱，利水道。生平谷及人家地上。",
    ⟨.main, "鼠婦", [
      ⟨.name, "", "", "鼠婦", "鼠婦　"⟩,
      ⟨.alias, "", "", "負燔", "一名負燔，"⟩,
      ⟨.alias, "", "", "𧉅蝛", "一名𧉅蝛。"⟩,
      ⟨.taste, "", "", "酸", "味酸，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "氣癃不得小便", "治氣癃不得小便，"⟩,
      ⟨.indication, "", "", "婦人月閉", "婦人月閉，"⟩,
      ⟨.indication, "", "", "血瘕", "血瘕，"⟩,
      ⟨.indication, "", "", "癇", "癇，"⟩,
      ⟨.indication, "", "", "痙", "痙，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.effect, "", "利", "水道", "利水道。"⟩,
      ⟨.habitat, "", "", "平谷及人家地上", "生平谷及人家地上。"⟩]⟩,
    []⟩,
  ⟨359, 1120, "三五九", "水蛭",
    "水蛭　一名至掌。味鹹，平，有毒。主逐惡血，瘀血，月閉，破血瘕，積聚，無子，利水道。生池澤。",
    ⟨.main, "水蛭", [
      ⟨.name, "", "", "水蛭", "水蛭　"⟩,
      ⟨.alias, "", "", "至掌", "一名至掌。"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.effect, "", "逐", "惡血", "主逐惡血，"⟩,
      ⟨.indication, "", "", "瘀血", "瘀血，"⟩,
      ⟨.indication, "", "", "月閉", "月閉，"⟩,
      ⟨.effect, "", "破", "血瘕", "破血瘕，"⟩,
      ⟨.indication, "", "", "積聚", "積聚，"⟩,
      ⟨.indication, "", "", "無子", "無子，"⟩,
      ⟨.effect, "", "利", "水道", "利水道。"⟩,
      ⟨.habitat, "", "", "池澤", "生池澤。"⟩]⟩,
    []⟩,
  ⟨360, 1123, "三六〇", "木䖟",
    "木䖟（蝱，䖟）　一名魂常。味苦，平，有毒。治目赤痛，眦傷，淚出，瘀血，血閉，寒熱，酸痟，無子。生川澤。",
    ⟨.main, "木䖟（蝱，䖟）", [
      ⟨.name, "", "", "木䖟（蝱，䖟）", "木䖟（蝱，䖟）　"⟩,
      ⟨.alias, "", "", "魂常", "一名魂常。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "目赤痛", "治目赤痛，"⟩,
      ⟨.indication, "", "", "眦傷", "眦傷，"⟩,
      ⟨.indication, "", "", "淚出", "淚出，"⟩,
      ⟨.indication, "", "", "瘀血", "瘀血，"⟩,
      ⟨.indication, "", "", "血閉", "血閉，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.indication, "", "", "酸痟", "酸痟，"⟩,
      ⟨.indication, "", "", "無子", "無子。"⟩,
      ⟨.habitat, "", "", "川澤", "生川澤。"⟩]⟩,
    []⟩,
  ⟨361, 1126, "三六一", "蜚䖟",
    "蜚䖟　味苦，微寒，有毒。主逐瘀血，破下血積，堅痞癥瘕，寒熱，通利血脈及九竅。生川谷。",
    ⟨.main, "蜚䖟", [
      ⟨.name, "", "", "蜚䖟", "蜚䖟　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "微寒", "微寒，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.effect, "", "逐", "瘀血", "主逐瘀血，"⟩,
      ⟨.effect, "", "破", "下血積", "破下血積，"⟩,
      ⟨.indication, "", "", "堅痞癥瘕", "堅痞癥瘕，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.effect, "", "通利", "血脈及九竅", "通利血脈及九竅。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨362, 1129, "三六二", "蜚蠊",
    "蜚蠊　味鹹，寒，有毒。治血瘀癥堅，寒熱，破積聚，喉咽痹，內寒無子。生川澤及人家屋間。",
    ⟨.main, "蜚蠊", [
      ⟨.name, "", "", "蜚蠊", "蜚蠊　"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "血瘀癥堅", "治血瘀癥堅，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.effect, "", "破", "積聚", "破積聚，"⟩,
      ⟨.indication, "", "", "喉咽痹", "喉咽痹，"⟩,
      ⟨.indication, "", "", "內寒無子", "內寒無子。"⟩,
      ⟨.habitat, "", "", "川澤及人家屋間", "生川澤及人家屋間。"⟩]⟩,
    []⟩,
  ⟨363, 1132, "三六三", "⿸庶䖵蟲",
    "⿸庶䖵蟲　一名地鱉。味鹹，寒，有毒。治心腹寒熱洒洒，血積，癥瘕，破堅，下血閉，生子大良。生川澤及沙中、人家牆壁下土中濕處。",
    ⟨.main, "⿸庶䖵蟲", [
      ⟨.name, "", "", "⿸庶䖵蟲", "⿸庶䖵蟲　"⟩,
      ⟨.alias, "", "", "地鱉", "一名地鱉。"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "心腹寒熱洒洒", "治心腹寒熱洒洒，"⟩,
      ⟨.indication, "", "", "血積", "血積，"⟩,
      ⟨.indication, "", "", "癥瘕", "癥瘕，"⟩,
      ⟨.effect, "", "破", "堅", "破堅，"⟩,
      ⟨.effect, "", "下", "血閉", "下血閉，"⟩,
      ⟨.effect, "", "", "生子大良", "生子大良。"⟩,
      ⟨.habitat, "", "", "川澤及沙中、人家牆壁下土中濕處", "生川澤及沙中、人家牆壁下土中濕處。"⟩]⟩,
    []⟩,
  ⟨364, 1135, "三六四", "貝子",
    "貝子　一名貝齒。味鹹，平，有毒。治目瞖，鬼疰，腹痛，下血，五癃，利水道。生東海池澤。",
    ⟨.main, "貝子", [
      ⟨.name, "", "", "貝子", "貝子　"⟩,
      ⟨.alias, "", "", "貝齒", "一名貝齒。"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "目瞖", "治目瞖，"⟩,
      ⟨.indication, "", "", "鬼疰", "鬼疰，"⟩,
      ⟨.indication, "", "", "腹痛", "腹痛，"⟩,
      ⟨.uncertain, "", "", "下血", "下血，"⟩,
      ⟨.indication, "", "", "五癃", "五癃，"⟩,
      ⟨.effect, "", "利", "水道", "利水道。"⟩,
      ⟨.habitat, "", "", "東海池澤", "生東海池澤。"⟩]⟩,
    []⟩,
  ⟨365, 1138, "三六五", "彼子",
    "彼子　味甘，溫，有毒。治腹中邪氣，去三蟲，蛇螫，蠱毒，鬼疰，伏屍。生山谷。",
    ⟨.main, "彼子", [
      ⟨.name, "", "", "彼子", "彼子　"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "腹中邪氣", "治腹中邪氣，"⟩,
      ⟨.effect, "", "去", "三蟲", "去三蟲，"⟩,
      ⟨.indication, "", "", "蛇螫", "蛇螫，"⟩,
      ⟨.indication, "", "", "蠱毒", "蠱毒，"⟩,
      ⟨.indication, "", "", "鬼疰", "鬼疰，"⟩,
      ⟨.indication, "", "", "伏屍", "伏屍。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩]

#guard rows.all Drug.wellFormed

theorem ordered : rows.map Drug.number = List.range' 346 20 ∧
    rows.map Drug.line = List.range' 1081 20 3 := ⟨rfl, rfl⟩

theorem consistent : ∃ m, Fits rows m := ⟨_, compatible rows⟩

set_option maxRecDepth 4000 in
theorem bridge : rows.map projection = ((entries.drop 105).take 20).map prior := rfl

def upperGrade := BC001.rows ++ BC011.rows ++ BC031.rows ++ BC046.rows ++
  BC064.rows ++ BC079.rows ++ BC090.rows ++ BC111.rows
def middleGrade := BC121.rows ++ BC141.rows ++ BC161.rows ++ BC181.rows ++
  BC201.rows ++ BC216.rows ++ BC224.rows
def lowerGrade := BC241.rows ++ BC261.rows ++ BC281.rows ++ BC305.rows ++
  BC311.rows ++ BC327.rows ++ rows
def allRows := upperGrade ++ middleGrade ++ lowerGrade

set_option maxRecDepth 6000 in
theorem coverage :
    [upperGrade.length, middleGrade.length, lowerGrade.length] = [120, 120, 125] ∧
    allRows.map Drug.number = List.range' 1 365 ∧ allRows.length = BC000.slots.length :=
  ⟨rfl, rfl, rfl⟩

theorem uniqueNumbers : (allRows.map Drug.number).Nodup := by
  rw [coverage.2.1]
  exact List.nodup_range' 1

set_option maxRecDepth 6000 in
theorem sameEntries : lowerGrade.map projection = entries.map prior := rfl

/-- 先对照下品的逐条投影，再把原表上的任意逐项判定搬回新表。 -/
theorem sameCounts (p : Nat × String × Nat × Mark → Bool) :
    lowerGrade.countP (p ∘ projection) = entries.countP (p ∘ prior) := by
  have h := congrArg (List.countP p) sameEntries
  simpa only [List.countP_map] using h

def counts (rs : List Drug) : Nat × Nat × Nat :=
  (rs.countP (·.main.tox.affirmative),
   rs.countP (·.main.tox == .nonToxic), rs.countP (·.main.tox == .unrecorded))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
theorem byGrade : counts upperGrade = (0, 119, 1) ∧
    counts middleGrade = (14, 106, 0) ∧ counts lowerGrade = (68, 52, 5) := by decide

/-- 检索召回可以由调用者扩展。在这些候选中再按完整原项严格筛选。 -/
def retrieve (near : Claim → Bool) (q : Claim) (cs : List Claim) :=
  cs.filter fun c => decide (c = q) || near c

theorem noExpansion (near : Claim → Bool) (q : Claim) (cs : List Claim) :
    q ∈ retrieve near q cs ↔ q ∈ cs := by
  simp [retrieve]

/-- 每条同一推理键仅出现一次。目录的附名不参加计数。 -/
def uniqueClaims : Bool := allRows.all fun d =>
  d.claims.eraseDups.length == d.claims.length

#guard uniqueClaims
#guard allRows.all Drug.wellFormed
#guard (allRows.map Drug.ordinal).eraseDups.length == 365

def gradeJson (rs : List Drug) : Json :=
  let (yes, no, missing) := counts rs
  Json.obj [("count", Json.num rs.length), ("affirmative", Json.num yes),
    ("negative", Json.num no), ("unrecorded", Json.num missing),
    ("unrecordedNumbers", Json.array ((rs.filter (·.main.tox == .unrecorded)).map
      fun d => Json.num d.number))]

def overview : Json :=
  let sections := allRows.flatMap Drug.all
  let cs := sections.flatMap Subject.cells
  let kinds : List Kind := [.name, .alias, .taste, .nature, .toxicity, .indication,
    .effect, .preparation, .pairing, .condition, .habitat, .description, .uncertain]
  let scopes : List Scope := [.main, .part, .added, .state, .collective, .context]
  Json.obj [("upper", gradeJson upperGrade), ("middle", gradeJson middleGrade),
    ("lower", gradeJson lowerGrade), ("all", gradeJson allRows),
    ("scopeCounts", Json.obj (scopes.map fun scope =>
      (scope.label, Json.num (sections.countP (·.scope == scope))))),
    ("roleCounts", Json.obj (kinds.map fun k =>
      (k.label, Json.num (cs.countP (·.kind == k))))),
    ("itemCount", Json.num cs.length), ("uniqueWithinEntry", Json.flag uniqueClaims),
    ("lowerBounds", Json.array [Json.num (lower .byEntry), Json.num (upper .byEntry)]),
    ("reviewBounds", Json.array [Json.num (lower .setAside), Json.num (upper .setAside)])]

theorem insectRecorded1 : has rows ⟨348, .part, "肉", .effect, "", "利", "水道"⟩ = true := by decide

theorem insectRecorded1InModel : ∀ m, Fits rows m → m ⟨348, .part, "肉", .effect, "", "利", "水道"⟩ :=
  entails rows _ insectRecorded1

theorem insectRecorded2 : has rows ⟨357, .main, "衣魚", .indication, "", "", "小便不利"⟩ = true := by decide

theorem insectRecorded2InModel : ∀ m, Fits rows m → m ⟨357, .main, "衣魚", .indication, "", "", "小便不利"⟩ :=
  entails rows _ insectRecorded2

theorem insectRecorded3 : has rows ⟨357, .main, "衣魚", .preparation, "", "", "皆宜摩之"⟩ = true := by decide

theorem insectRecorded3InModel : ∀ m, Fits rows m → m ⟨357, .main, "衣魚", .preparation, "", "", "皆宜摩之"⟩ :=
  entails rows _ insectRecorded3

theorem insectMissing1 : has rows ⟨348, .main, "石蠶", .effect, "", "利", "水道"⟩ = false := by decide

theorem insectOpen1 :
    (∃ m, Fits rows m ∧ m ⟨348, .main, "石蠶", .effect, "", "利", "水道"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨348, .main, "石蠶", .effect, "", "利", "水道"⟩) :=
  blocked rows _ insectMissing1

theorem insectMissing2 : has rows ⟨357, .main, "衣魚", .effect, "", "利", "小便"⟩ = false := by decide

theorem insectOpen2 :
    (∃ m, Fits rows m ∧ m ⟨357, .main, "衣魚", .effect, "", "利", "小便"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨357, .main, "衣魚", .effect, "", "利", "小便"⟩) :=
  blocked rows _ insectMissing2

theorem insectMissing3 : has rows ⟨357, .main, "衣魚", .effect, "", "利", "水道"⟩ = false := by decide

theorem insectOpen3 :
    (∃ m, Fits rows m ∧ m ⟨357, .main, "衣魚", .effect, "", "利", "水道"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨357, .main, "衣魚", .effect, "", "利", "水道"⟩) :=
  blocked rows _ insectMissing3

theorem insectMissing4 : has rows ⟨348, .part, "肉", .indication, "", "", "小便不利"⟩ = false := by decide

theorem insectOpen4 :
    (∃ m, Fits rows m ∧ m ⟨348, .part, "肉", .indication, "", "", "小便不利"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨348, .part, "肉", .indication, "", "", "小便不利"⟩) :=
  blocked rows _ insectMissing4

theorem lastRecorded1 : has rows ⟨363, .main, "⿸庶䖵蟲", .name, "", "", "⿸庶䖵蟲"⟩ = true := by decide

theorem lastRecorded1InModel : ∀ m, Fits rows m → m ⟨363, .main, "⿸庶䖵蟲", .name, "", "", "⿸庶䖵蟲"⟩ :=
  entails rows _ lastRecorded1

theorem lastRecorded2 : has rows ⟨363, .main, "⿸庶䖵蟲", .alias, "", "", "地鱉"⟩ = true := by decide

theorem lastRecorded2InModel : ∀ m, Fits rows m → m ⟨363, .main, "⿸庶䖵蟲", .alias, "", "", "地鱉"⟩ :=
  entails rows _ lastRecorded2

theorem lastRecorded3 : has rows ⟨365, .main, "彼子", .taste, "", "", "甘"⟩ = true := by decide

theorem lastRecorded3InModel : ∀ m, Fits rows m → m ⟨365, .main, "彼子", .taste, "", "", "甘"⟩ :=
  entails rows _ lastRecorded3

theorem lastRecorded4 : has rows ⟨365, .main, "彼子", .nature, "", "", "溫"⟩ = true := by decide

theorem lastRecorded4InModel : ∀ m, Fits rows m → m ⟨365, .main, "彼子", .nature, "", "", "溫"⟩ :=
  entails rows _ lastRecorded4

theorem lastRecorded5 : has rows ⟨365, .main, "彼子", .toxicity, "", "", "有毒"⟩ = true := by decide

theorem lastRecorded5InModel : ∀ m, Fits rows m → m ⟨365, .main, "彼子", .toxicity, "", "", "有毒"⟩ :=
  entails rows _ lastRecorded5

theorem lastRecorded6 : has rows ⟨365, .main, "彼子", .effect, "", "去", "三蟲"⟩ = true := by decide

theorem lastRecorded6InModel : ∀ m, Fits rows m → m ⟨365, .main, "彼子", .effect, "", "去", "三蟲"⟩ :=
  entails rows _ lastRecorded6

theorem lastRecorded7 : has rows ⟨365, .main, "彼子", .habitat, "", "", "山谷"⟩ = true := by decide

theorem lastRecorded7InModel : ∀ m, Fits rows m → m ⟨365, .main, "彼子", .habitat, "", "", "山谷"⟩ :=
  entails rows _ lastRecorded7

def findings : List Finding := [
  table "BC346" rows [``consistent, ``ordered, ``bridge, ``MedicalHarness.MateriaMedica.majority_stable, ``MedicalHarness.MateriaMedica.dahuang_refutes_every_completion, ``MedicalHarness.MateriaMedica.exact_endpoints]
    "石蚕肉保留部位。第 351、360 条括注按题文原样列出，组字不作猜补。第 357 条皆宜摩之列为用法，不改写成利小便。 按下品主条与原表逐一核对编号、题名、行号和毒性，原表疑点及两种计数读法保留。",
  { id := "BC346.insect"
    question := "石蚕肉的利水道能否转给石蚕主条或衣鱼？"
    evidence := [⟨"BC346", 1088, "肉，解結氣，利水道，除熱"⟩, ⟨"BC346", 1115, "治婦人疝瘕，小便不利，小兒中風，項強，皆宜摩之"⟩]
    premises := ["第 348 条肉为具体部位，第 357 条小便不利为主治。两条均保留各自身份和作用对象。"]
    result := "石蚕肉列利水道。衣鱼列小便不利，未由此推成利小便、利水道。反向也不能给石蚕肉补上衣鱼的主治。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``insectRecorded1InModel, ``insectRecorded1, ``insectRecorded2InModel, ``insectRecorded2, ``insectRecorded3InModel, ``insectRecorded3, ``insectOpen1, ``insectMissing1, ``insectOpen2, ``insectMissing2, ``insectOpen3, ``insectMissing3, ``insectOpen4, ``insectMissing4, ``noExpansion]
    data := Json.obj [("check1", checkClaim rows ⟨348, .part, "肉", .effect, "", "利", "水道"⟩), ("check2", checkClaim rows ⟨357, .main, "衣魚", .indication, "", "", "小便不利"⟩), ("check3", checkClaim rows ⟨357, .main, "衣魚", .preparation, "", "", "皆宜摩之"⟩), ("check4", checkClaim rows ⟨348, .main, "石蠶", .effect, "", "利", "水道"⟩), ("check5", checkClaim rows ⟨357, .main, "衣魚", .effect, "", "利", "小便"⟩), ("check6", checkClaim rows ⟨357, .main, "衣魚", .effect, "", "利", "水道"⟩), ("check7", checkClaim rows ⟨348, .part, "肉", .indication, "", "", "小便不利"⟩)] },
  { id := "BC346.last"
    question := "末段组字与末条的明载判断是否保留？"
    evidence := [⟨"BC346", 1133, "⿸庶䖵蟲　一名地鱉"⟩, ⟨"BC346", 1139, "彼子　味甘，溫，有毒。治腹中邪氣，去三蟲，蛇螫，蠱毒，鬼疰，伏屍。生山谷。"⟩]
    premises := ["按原题头、正文首称与条末产地逐项核对。"]
    result := "第 363 条组字可回读。第 365 条彼子为甘、温、有毒，列去三虫等，止于生山谷。"
    status := .proved
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``lastRecorded1InModel, ``lastRecorded1, ``lastRecorded2InModel, ``lastRecorded2, ``lastRecorded3InModel, ``lastRecorded3, ``lastRecorded4InModel, ``lastRecorded4, ``lastRecorded5InModel, ``lastRecorded5, ``lastRecorded6InModel, ``lastRecorded6, ``lastRecorded7InModel, ``lastRecorded7]
    data := Json.obj [("check1", checkClaim rows ⟨363, .main, "⿸庶䖵蟲", .name, "", "", "⿸庶䖵蟲"⟩), ("check2", checkClaim rows ⟨363, .main, "⿸庶䖵蟲", .alias, "", "", "地鱉"⟩), ("check3", checkClaim rows ⟨365, .main, "彼子", .taste, "", "", "甘"⟩), ("check4", checkClaim rows ⟨365, .main, "彼子", .nature, "", "", "溫"⟩), ("check5", checkClaim rows ⟨365, .main, "彼子", .toxicity, "", "", "有毒"⟩), ("check6", checkClaim rows ⟨365, .main, "彼子", .effect, "", "去", "三蟲"⟩), ("check7", checkClaim rows ⟨365, .main, "彼子", .habitat, "", "", "山谷"⟩)] },
  { id := "BC346.coverage"
    question := "全书主条是否连续且唯一？分列附药后，下品原有的量词结论是否仍成立？"
    evidence := [⟨"BC000", 8, "三品合三百六十五種"⟩,
      ⟨"BC001", 42, "一　菖蒲"⟩, ⟨"BC011", 124, "味辛，溫。主殺鬼精物"⟩,
      ⟨"BC121", 404, "一二一　乾薑"⟩, ⟨"BC241", 766, "二四一　附子"⟩,
      ⟨"BC241", 785, "大黃。味苦，寒，無毒。"⟩, ⟨"BC346", 1138, "三六五　彼子"⟩]
    premises := ["三品只统计编号主条。每条只按主药毒性措辞计数，目录、附名与局部另列。逐条计算以各批表内原句为依据。",
      "下品按原量词题区分两种口径。一种仅把未记作为未知，另一种另搁置需复核条目。严格多数为超过一半。"]
    status := .proved
    result := "主条连续覆盖 1 至 365，分品 120、120、125 条。肯定、否定、未记依次为上品 0、119、1，中品 14、106、0，下品 68、52、5。下品与原表逐条相符，两种补值范围仍为 68 至 73、65 至 77，均过半。大黄排除全称读法。计数只针对原文措辞。"
    proofs := [``coverage, ``uniqueNumbers, ``sameEntries, ``sameCounts, ``byGrade, ``noExpansion,
      ``MedicalHarness.MateriaMedica.exact_endpoints, ``MedicalHarness.MateriaMedica.bounds,
      ``MedicalHarness.MateriaMedica.majority_stable,
      ``MedicalHarness.MateriaMedica.dahuang_refutes_every_completion]
    data := overview }]

end MedicalHarness.Studies.BC346
