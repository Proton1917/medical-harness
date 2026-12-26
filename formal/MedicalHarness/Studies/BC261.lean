import MedicalHarness.Studies.BCCore

namespace MedicalHarness.Studies.BC261
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.MateriaMedica
open MedicalHarness.Studies.BCCore

def rows : List Drug := [
  ⟨261, 826, "二六一", "白及",
    "白及　一名甘根，一名連及草。味苦，平，無毒。治癰腫，惡瘡，敗疽，傷陰，死肌，胃中邪氣，賊風，鬼擊，痱緩不收。生川谷。",
    ⟨.main, "白及", [
      ⟨.name, "", "", "白及", "白及　"⟩,
      ⟨.alias, "", "", "甘根", "一名甘根，"⟩,
      ⟨.alias, "", "", "連及草", "一名連及草。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "癰腫", "治癰腫，"⟩,
      ⟨.indication, "", "", "惡瘡", "惡瘡，"⟩,
      ⟨.indication, "", "", "敗疽", "敗疽，"⟩,
      ⟨.indication, "", "", "傷陰", "傷陰，"⟩,
      ⟨.indication, "", "", "死肌", "死肌，"⟩,
      ⟨.indication, "", "", "胃中邪氣", "胃中邪氣，"⟩,
      ⟨.indication, "", "", "賊風", "賊風，"⟩,
      ⟨.indication, "", "", "鬼擊", "鬼擊，"⟩,
      ⟨.indication, "", "", "痱緩不收", "痱緩不收。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨262, 829, "二六二", "大戟",
    "大戟　一名邛鉅。味苦，寒，有小毒。治蠱毒，十二水，腹滿急痛，積聚，中風，皮膚疼痛，吐逆。",
    ⟨.main, "大戟", [
      ⟨.name, "", "", "大戟", "大戟　"⟩,
      ⟨.alias, "", "", "邛鉅", "一名邛鉅。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "有小毒", "有小毒。"⟩,
      ⟨.indication, "", "", "蠱毒", "治蠱毒，"⟩,
      ⟨.indication, "", "", "十二水", "十二水，"⟩,
      ⟨.indication, "", "", "腹滿急痛", "腹滿急痛，"⟩,
      ⟨.indication, "", "", "積聚", "積聚，"⟩,
      ⟨.indication, "", "", "中風", "中風，"⟩,
      ⟨.indication, "", "", "皮膚疼痛", "皮膚疼痛，"⟩,
      ⟨.indication, "", "", "吐逆", "吐逆。"⟩]⟩,
    []⟩,
  ⟨263, 832, "二六三", "澤漆",
    "澤漆　味苦，微寒，無毒。治皮膚熱，大腹水氣，四肢面目浮腫，丈夫陰氣不足。生川澤。",
    ⟨.main, "澤漆", [
      ⟨.name, "", "", "澤漆", "澤漆　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "微寒", "微寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "皮膚熱", "治皮膚熱，"⟩,
      ⟨.indication, "", "", "大腹水氣", "大腹水氣，"⟩,
      ⟨.indication, "", "", "四肢面目浮腫", "四肢面目浮腫，"⟩,
      ⟨.indication, "", "", "丈夫陰氣不足", "丈夫陰氣不足。"⟩,
      ⟨.habitat, "", "", "川澤", "生川澤。"⟩]⟩,
    []⟩,
  ⟨264, 835, "二六四", "茵芋",
    "茵芋　味苦，溫，有毒。治五臟邪氣，心腹寒熱，羸瘦，如瘧狀，發作有時，諸關節風濕痹痛，生川谷。",
    ⟨.main, "茵芋", [
      ⟨.name, "", "", "茵芋", "茵芋　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "五臟邪氣", "治五臟邪氣，"⟩,
      ⟨.indication, "", "", "心腹寒熱", "心腹寒熱，"⟩,
      ⟨.indication, "", "", "羸瘦", "羸瘦，"⟩,
      ⟨.indication, "", "", "如瘧狀", "如瘧狀，"⟩,
      ⟨.indication, "", "", "發作有時", "發作有時，"⟩,
      ⟨.indication, "", "", "諸關節風濕痹痛", "諸關節風濕痹痛，"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨265, 838, "二六五", "貫眾",
    "貫眾　一名貫節，一名貫渠，一名百頭，一名虎卷，一名扁苻。味苦，微寒，有毒。治腹中邪熱氣，諸毒，殺三蟲。生山谷。",
    ⟨.main, "貫眾", [
      ⟨.name, "", "", "貫眾", "貫眾　"⟩,
      ⟨.alias, "", "", "貫節", "一名貫節，"⟩,
      ⟨.alias, "", "", "貫渠", "一名貫渠，"⟩,
      ⟨.alias, "", "", "百頭", "一名百頭，"⟩,
      ⟨.alias, "", "", "虎卷", "一名虎卷，"⟩,
      ⟨.alias, "", "", "扁苻", "一名扁苻。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "微寒", "微寒，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "腹中邪熱氣", "治腹中邪熱氣，"⟩,
      ⟨.indication, "", "", "諸毒", "諸毒，"⟩,
      ⟨.effect, "", "殺", "三蟲", "殺三蟲。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨266, 841, "二六六", "蕘花",
    "蕘花　味苦，寒，有毒。治傷寒，溫瘧，下十二水，破積聚大堅，癥瘕，蕩滌腸胃中留癖飲食，寒熱邪氣，利水道。生川谷。",
    ⟨.main, "蕘花", [
      ⟨.name, "", "", "蕘花", "蕘花　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "傷寒", "治傷寒，"⟩,
      ⟨.indication, "", "", "溫瘧", "溫瘧，"⟩,
      ⟨.effect, "", "下", "十二水", "下十二水，"⟩,
      ⟨.effect, "", "破", "積聚大堅", "破積聚大堅，"⟩,
      ⟨.indication, "", "", "癥瘕", "癥瘕，"⟩,
      ⟨.effect, "", "蕩滌", "腸胃中留癖飲食", "蕩滌腸胃中留癖飲食，"⟩,
      ⟨.indication, "", "", "寒熱邪氣", "寒熱邪氣，"⟩,
      ⟨.effect, "", "利", "水道", "利水道。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨267, 844, "二六七", "牙子",
    "牙子　一名狼牙。味苦，寒，有毒。治邪氣，熱氣，疥瘙，惡瘍，瘡，痔，去白蟲。生川谷。",
    ⟨.main, "牙子", [
      ⟨.name, "", "", "牙子", "牙子　"⟩,
      ⟨.alias, "", "", "狼牙", "一名狼牙。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "邪氣", "治邪氣，"⟩,
      ⟨.indication, "", "", "熱氣", "熱氣，"⟩,
      ⟨.indication, "", "", "疥瘙", "疥瘙，"⟩,
      ⟨.indication, "", "", "惡瘍", "惡瘍，"⟩,
      ⟨.indication, "", "", "瘡", "瘡，"⟩,
      ⟨.indication, "", "", "痔", "痔，"⟩,
      ⟨.effect, "", "去", "白蟲", "去白蟲。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨268, 847, "二六八", "羊躑躅",
    "羊躑躅　味辛，溫，有大毒。治賊風在皮膚中淫淫痛，溫瘧，惡毒，諸痹。生川谷。",
    ⟨.main, "羊躑躅", [
      ⟨.name, "", "", "羊躑躅", "羊躑躅　"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "有大毒", "有大毒。"⟩,
      ⟨.indication, "", "", "賊風在皮膚中淫淫痛", "治賊風在皮膚中淫淫痛，"⟩,
      ⟨.indication, "", "", "溫瘧", "溫瘧，"⟩,
      ⟨.indication, "", "", "惡毒", "惡毒，"⟩,
      ⟨.indication, "", "", "諸痹", "諸痹。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨269, 850, "二六九", "芫花",
    "芫花　一名去水。味辛，溫，有小毒。治欬逆上氣，喉鳴，喘，咽腫，短氣，蠱毒，鬼瘧，疝瘕，癰腫，殺蟲、魚。生川谷。",
    ⟨.main, "芫花", [
      ⟨.name, "", "", "芫花", "芫花　"⟩,
      ⟨.alias, "", "", "去水", "一名去水。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "有小毒", "有小毒。"⟩,
      ⟨.indication, "", "", "欬逆上氣", "治欬逆上氣，"⟩,
      ⟨.indication, "", "", "喉鳴", "喉鳴，"⟩,
      ⟨.indication, "", "", "喘", "喘，"⟩,
      ⟨.indication, "", "", "咽腫", "咽腫，"⟩,
      ⟨.indication, "", "", "短氣", "短氣，"⟩,
      ⟨.indication, "", "", "蠱毒", "蠱毒，"⟩,
      ⟨.indication, "", "", "鬼瘧", "鬼瘧，"⟩,
      ⟨.indication, "", "", "疝瘕", "疝瘕，"⟩,
      ⟨.indication, "", "", "癰腫", "癰腫，"⟩,
      ⟨.effect, "", "殺", "蟲、魚", "殺蟲、魚。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨270, 853, "二七〇", "商陸",
    "商陸　一名䓪根。味辛，平，有毒。治水脹，疝瘕，痹，熨除癰腫，殺鬼精物。生川谷。",
    ⟨.main, "商陸", [
      ⟨.name, "", "", "商陸", "商陸　"⟩,
      ⟨.alias, "", "", "䓪根", "一名䓪根。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "水脹", "治水脹，"⟩,
      ⟨.indication, "", "", "疝瘕", "疝瘕，"⟩,
      ⟨.indication, "", "", "痹", "痹，"⟩,
      ⟨.preparation, "", "", "熨", "熨"⟩,
      ⟨.effect, "熨", "除", "癰腫", "除癰腫，"⟩,
      ⟨.uncertain, "", "殺", "鬼精物", "殺鬼精物。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨271, 856, "二七一", "羊蹄",
    "羊蹄　一名東方宿，一名連蟲陸，一名鬼目。味苦，寒，無毒。治頭禿，疥瘙，除熱，女子陰蝕。生川澤。",
    ⟨.main, "羊蹄", [
      ⟨.name, "", "", "羊蹄", "羊蹄　"⟩,
      ⟨.alias, "", "", "東方宿", "一名東方宿，"⟩,
      ⟨.alias, "", "", "連蟲陸", "一名連蟲陸，"⟩,
      ⟨.alias, "", "", "鬼目", "一名鬼目。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "頭禿", "治頭禿，"⟩,
      ⟨.indication, "", "", "疥瘙", "疥瘙，"⟩,
      ⟨.effect, "", "除", "熱", "除熱，"⟩,
      ⟨.indication, "", "", "女子陰蝕", "女子陰蝕。"⟩,
      ⟨.habitat, "", "", "川澤", "生川澤。"⟩]⟩,
    []⟩,
  ⟨272, 859, "二七二", "萹蓄",
    "萹蓄　一名萹竹。味苦，平，無毒。治浸淫，疥瘙，疽，痔，殺三蟲。生山谷。",
    ⟨.main, "萹蓄", [
      ⟨.name, "", "", "萹蓄", "萹蓄　"⟩,
      ⟨.alias, "", "", "萹竹", "一名萹竹。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "浸淫", "治浸淫，"⟩,
      ⟨.indication, "", "", "疥瘙", "疥瘙，"⟩,
      ⟨.indication, "", "", "疽", "疽，"⟩,
      ⟨.indication, "", "", "痔", "痔，"⟩,
      ⟨.effect, "", "殺", "三蟲", "殺三蟲。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨273, 862, "二七三", "狼毒",
    "狼毒　一名續毒。味辛，平，有大毒。治欬逆上氣，破積聚，飲食寒熱，水氣，惡瘡，鼠瘻，疽蝕，鬼精，蠱毒，殺飛鳥走獸。生山谷。",
    ⟨.main, "狼毒", [
      ⟨.name, "", "", "狼毒", "狼毒　"⟩,
      ⟨.alias, "", "", "續毒", "一名續毒。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "有大毒", "有大毒。"⟩,
      ⟨.indication, "", "", "欬逆上氣", "治欬逆上氣，"⟩,
      ⟨.effect, "", "破", "積聚", "破積聚，"⟩,
      ⟨.indication, "", "", "飲食寒熱", "飲食寒熱，"⟩,
      ⟨.indication, "", "", "水氣", "水氣，"⟩,
      ⟨.indication, "", "", "惡瘡", "惡瘡，"⟩,
      ⟨.indication, "", "", "鼠瘻", "鼠瘻，"⟩,
      ⟨.indication, "", "", "疽蝕", "疽蝕，"⟩,
      ⟨.indication, "", "", "鬼精", "鬼精，"⟩,
      ⟨.indication, "", "", "蠱毒", "蠱毒，"⟩,
      ⟨.effect, "", "殺", "飛鳥走獸", "殺飛鳥走獸。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨274, 865, "二七四", "鬼臼",
    "鬼臼　一名爵犀，一名馬目毒公，一名九臼。味辛，溫，有毒。主殺蠱毒，鬼疰，精物，辟惡氣不祥，逐邪，解百毒。生山谷。",
    ⟨.main, "鬼臼", [
      ⟨.name, "", "", "鬼臼", "鬼臼　"⟩,
      ⟨.alias, "", "", "爵犀", "一名爵犀，"⟩,
      ⟨.alias, "", "", "馬目毒公", "一名馬目毒公，"⟩,
      ⟨.alias, "", "", "九臼", "一名九臼。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.effect, "", "殺", "蠱毒", "主殺蠱毒，"⟩,
      ⟨.indication, "", "", "鬼疰", "鬼疰，"⟩,
      ⟨.indication, "", "", "精物", "精物，"⟩,
      ⟨.effect, "", "辟", "惡氣不祥", "辟惡氣不祥，"⟩,
      ⟨.effect, "", "逐", "邪", "逐邪，"⟩,
      ⟨.effect, "", "解", "百毒", "解百毒。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨275, 868, "二七五", "白頭翁",
    "白頭翁　一名野丈人，一名胡王使者。味苦，溫，有毒。治溫瘧，狂昜，寒熱，癥瘕積聚，癭氣，逐血，止痛，治金瘡。生山谷及田野。",
    ⟨.main, "白頭翁", [
      ⟨.name, "", "", "白頭翁", "白頭翁　"⟩,
      ⟨.alias, "", "", "野丈人", "一名野丈人，"⟩,
      ⟨.alias, "", "", "胡王使者", "一名胡王使者。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "溫瘧", "治溫瘧，"⟩,
      ⟨.indication, "", "", "狂昜", "狂昜，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.indication, "", "", "癥瘕積聚", "癥瘕積聚，"⟩,
      ⟨.indication, "", "", "癭氣", "癭氣，"⟩,
      ⟨.effect, "", "逐", "血", "逐血，"⟩,
      ⟨.effect, "", "止", "痛", "止痛，"⟩,
      ⟨.indication, "", "", "金瘡", "治金瘡。"⟩,
      ⟨.habitat, "", "", "山谷及田野", "生山谷及田野。"⟩]⟩,
    []⟩,
  ⟨276, 871, "二七六", "羊桃",
    "羊桃　一名鬼桃，一名羊腸。味苦，寒，有毒。治熛熱，身暴赤色，風水，積聚，惡瘍，除小兒熱，生山林川谷及田野。",
    ⟨.main, "羊桃", [
      ⟨.name, "", "", "羊桃", "羊桃　"⟩,
      ⟨.alias, "", "", "鬼桃", "一名鬼桃，"⟩,
      ⟨.alias, "", "", "羊腸", "一名羊腸。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "熛熱", "治熛熱，"⟩,
      ⟨.indication, "", "", "身暴赤色", "身暴赤色，"⟩,
      ⟨.indication, "", "", "風水", "風水，"⟩,
      ⟨.indication, "", "", "積聚", "積聚，"⟩,
      ⟨.indication, "", "", "惡瘍", "惡瘍，"⟩,
      ⟨.effect, "", "除", "小兒熱", "除小兒熱，"⟩,
      ⟨.habitat, "", "", "山林川谷及田野", "生山林川谷及田野。"⟩]⟩,
    []⟩,
  ⟨277, 874, "二七七", "女青",
    "女青　一名雀瓢。味辛，平，有毒。治蠱毒，逐邪惡氣，殺鬼，溫瘧，辟不祥，生山谷。",
    ⟨.main, "女青", [
      ⟨.name, "", "", "女青", "女青　"⟩,
      ⟨.alias, "", "", "雀瓢", "一名雀瓢。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "蠱毒", "治蠱毒，"⟩,
      ⟨.effect, "", "逐", "邪惡氣", "逐邪惡氣，"⟩,
      ⟨.effect, "", "殺", "鬼", "殺鬼，"⟩,
      ⟨.indication, "", "", "溫瘧", "溫瘧，"⟩,
      ⟨.effect, "", "辟", "不祥", "辟不祥，"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨278, 877, "二七八", "連翹",
    "連翹　一名異翹，一名蘭華，一名折根，一名軹，一名三廉。味苦，平，無毒。治寒熱，鼠瘻，瘰癧，癰腫，惡瘡，癭瘤，結熱，蠱毒。生山谷。",
    ⟨.main, "連翹", [
      ⟨.name, "", "", "連翹", "連翹　"⟩,
      ⟨.alias, "", "", "異翹", "一名異翹，"⟩,
      ⟨.alias, "", "", "蘭華", "一名蘭華，"⟩,
      ⟨.alias, "", "", "折根", "一名折根，"⟩,
      ⟨.alias, "", "", "軹", "一名軹，"⟩,
      ⟨.alias, "", "", "三廉", "一名三廉。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "寒熱", "治寒熱，"⟩,
      ⟨.indication, "", "", "鼠瘻", "鼠瘻，"⟩,
      ⟨.indication, "", "", "瘰癧", "瘰癧，"⟩,
      ⟨.indication, "", "", "癰腫", "癰腫，"⟩,
      ⟨.indication, "", "", "惡瘡", "惡瘡，"⟩,
      ⟨.indication, "", "", "癭瘤", "癭瘤，"⟩,
      ⟨.indication, "", "", "結熱", "結熱，"⟩,
      ⟨.indication, "", "", "蠱毒", "蠱毒。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨279, 880, "二七九", "石下長卿",
    "石下長卿　一名徐長卿。味鹹，平，有毒。治鬼疰精物，邪惡氣，殺百精，蠱毒，老魅，注易，亡走，啼哭，悲傷恍惚。生池澤、山谷。",
    ⟨.main, "石下長卿", [
      ⟨.name, "", "", "石下長卿", "石下長卿　"⟩,
      ⟨.alias, "", "", "徐長卿", "一名徐長卿。"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "鬼疰精物", "治鬼疰精物，"⟩,
      ⟨.indication, "", "", "邪惡氣", "邪惡氣，"⟩,
      ⟨.effect, "", "殺", "百精", "殺百精，"⟩,
      ⟨.indication, "", "", "蠱毒", "蠱毒，"⟩,
      ⟨.indication, "", "", "老魅", "老魅，"⟩,
      ⟨.indication, "", "", "注易", "注易，"⟩,
      ⟨.indication, "", "", "亡走", "亡走，"⟩,
      ⟨.indication, "", "", "啼哭", "啼哭，"⟩,
      ⟨.indication, "", "", "悲傷恍惚", "悲傷恍惚。"⟩,
      ⟨.habitat, "", "", "池澤、山谷", "生池澤、山谷。"⟩]⟩,
    []⟩,
  ⟨280, 883, "二八〇", "䕡茹",
    "䕡茹　味辛，寒，有小毒。主蝕惡肉，敗瘡，死肌，殺疥蟲，排膿、惡血，除大風，熱氣，善忘，不樂。生川谷。",
    ⟨.main, "䕡茹", [
      ⟨.name, "", "", "䕡茹", "䕡茹　"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "有小毒", "有小毒。"⟩,
      ⟨.effect, "", "蝕", "惡肉", "主蝕惡肉，"⟩,
      ⟨.indication, "", "", "敗瘡", "敗瘡，"⟩,
      ⟨.indication, "", "", "死肌", "死肌，"⟩,
      ⟨.effect, "", "殺", "疥蟲", "殺疥蟲，"⟩,
      ⟨.effect, "", "排", "膿、惡血", "排膿、惡血，"⟩,
      ⟨.effect, "", "除", "大風", "除大風，"⟩,
      ⟨.indication, "", "", "熱氣", "熱氣，"⟩,
      ⟨.indication, "", "", "善忘", "善忘，"⟩,
      ⟨.indication, "", "", "不樂", "不樂。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩]

#guard rows.all Drug.wellFormed

theorem ordered : rows.map Drug.number = List.range' 261 20 ∧
    rows.map Drug.line = List.range' 826 20 3 := ⟨rfl, rfl⟩

theorem consistent : ∃ m, Fits rows m := ⟨_, compatible rows⟩

set_option maxRecDepth 4000 in
theorem bridge : rows.map projection = ((entries.drop 20).take 20).map prior := rfl

theorem poisonRecorded1 : has rows ⟨278, .main, "連翹", .toxicity, "", "", "無毒"⟩ = true := by decide

theorem poisonRecorded1InModel : ∀ m, Fits rows m → m ⟨278, .main, "連翹", .toxicity, "", "", "無毒"⟩ :=
  entails rows _ poisonRecorded1

theorem poisonRecorded2 : has rows ⟨278, .main, "連翹", .indication, "", "", "蠱毒"⟩ = true := by decide

theorem poisonRecorded2InModel : ∀ m, Fits rows m → m ⟨278, .main, "連翹", .indication, "", "", "蠱毒"⟩ :=
  entails rows _ poisonRecorded2

theorem poisonMissing1 : has rows ⟨278, .main, "連翹", .toxicity, "", "", "有毒"⟩ = false := by decide

theorem poisonOpen1 :
    (∃ m, Fits rows m ∧ m ⟨278, .main, "連翹", .toxicity, "", "", "有毒"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨278, .main, "連翹", .toxicity, "", "", "有毒"⟩) :=
  blocked rows _ poisonMissing1

theorem waterNameRecorded1 : has rows ⟨269, .main, "芫花", .alias, "", "", "去水"⟩ = true := by decide

theorem waterNameRecorded1InModel : ∀ m, Fits rows m → m ⟨269, .main, "芫花", .alias, "", "", "去水"⟩ :=
  entails rows _ waterNameRecorded1

theorem waterNameRecorded2 : has rows ⟨269, .main, "芫花", .toxicity, "", "", "有小毒"⟩ = true := by decide

theorem waterNameRecorded2InModel : ∀ m, Fits rows m → m ⟨269, .main, "芫花", .toxicity, "", "", "有小毒"⟩ :=
  entails rows _ waterNameRecorded2

theorem waterNameMissing1 : has rows ⟨269, .main, "芫花", .effect, "", "去", "水"⟩ = false := by decide

theorem waterNameOpen1 :
    (∃ m, Fits rows m ∧ m ⟨269, .main, "芫花", .effect, "", "去", "水"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨269, .main, "芫花", .effect, "", "去", "水"⟩) :=
  blocked rows _ waterNameMissing1

def findings : List Finding := [
  table "BC261" rows [``consistent, ``ordered, ``bridge, ``MedicalHarness.MateriaMedica.majority_stable, ``MedicalHarness.MateriaMedica.dahuang_refutes_every_completion, ``MedicalHarness.MateriaMedica.exact_endpoints]
    "连翘一名五处按各自称谓列出。芫花的去水先作别名。商陆的熨明确修饰除痈肿，是否还管到杀鬼精物存疑。第 279 条徐长卿仅为此条所列别名。 按下品主条与原表逐一核对编号、题名、行号和毒性，原表疑点及两种计数读法保留。",
  { id := "BC261.poison"
    question := "连翘主治中有蛊毒，能否据毒字改记有毒？"
    evidence := [⟨"BC261", 878, "味苦，平，無毒"⟩, ⟨"BC261", 878, "癭瘤，結熱，蠱毒"⟩]
    premises := ["性质列中的无毒提供否定值。蛊毒是治字下列举的对象。"]
    result := "明文为无毒且所治包含蛊毒。把毒字出现当作药性肯定的规则在本条失败。"
    status := .refuted
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``poisonRecorded1InModel, ``poisonRecorded1, ``poisonRecorded2InModel, ``poisonRecorded2, ``poisonOpen1, ``poisonMissing1]
    data := Json.obj [("check1", checkClaim rows ⟨278, .main, "連翹", .toxicity, "", "", "無毒"⟩), ("check2", checkClaim rows ⟨278, .main, "連翹", .indication, "", "", "蠱毒"⟩), ("check3", checkClaim rows ⟨278, .main, "連翹", .toxicity, "", "", "有毒"⟩)] },
  { id := "BC261.waterName"
    question := "芫花条的一名去水能否直接作功效？"
    evidence := [⟨"BC261", 851, "一名去水。味辛，溫，有小毒"⟩]
    premises := ["一名统领名称，词形即使可分为动宾也先保留名称角色。"]
    result := "去水可按别名检索，不能仅据别名写入功效。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``waterNameRecorded1InModel, ``waterNameRecorded1, ``waterNameRecorded2InModel, ``waterNameRecorded2, ``waterNameOpen1, ``waterNameMissing1]
    data := Json.obj [("check1", checkClaim rows ⟨269, .main, "芫花", .alias, "", "", "去水"⟩), ("check2", checkClaim rows ⟨269, .main, "芫花", .toxicity, "", "", "有小毒"⟩), ("check3", checkClaim rows ⟨269, .main, "芫花", .effect, "", "去", "水"⟩)] }]

end MedicalHarness.Studies.BC261
