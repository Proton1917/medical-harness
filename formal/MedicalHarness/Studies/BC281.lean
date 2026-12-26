import MedicalHarness.Studies.BCCore

namespace MedicalHarness.Studies.BC281
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.MateriaMedica
open MedicalHarness.Studies.BCCore

def rows : List Drug := [
  ⟨281, 886, "二八一", "烏韮",
    "烏韮　味甘，寒，無毒。治皮膚往來寒熱，利小腸膀胱氣。生山谷石上。",
    ⟨.main, "烏韮", [
      ⟨.name, "", "", "烏韮", "烏韮　"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "皮膚往來寒熱", "治皮膚往來寒熱，"⟩,
      ⟨.effect, "", "利", "小腸膀胱氣", "利小腸膀胱氣。"⟩,
      ⟨.habitat, "", "", "山谷石上", "生山谷石上。"⟩]⟩,
    []⟩,
  ⟨282, 889, "二八二", "鹿藿",
    "鹿藿　味苦，平，無毒。治蠱毒，女子腰腹痛，不樂，腸癰，瘰癧，瘍氣。生山谷。",
    ⟨.main, "鹿藿", [
      ⟨.name, "", "", "鹿藿", "鹿藿　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "蠱毒", "治蠱毒，"⟩,
      ⟨.indication, "", "", "女子腰腹痛", "女子腰腹痛，"⟩,
      ⟨.indication, "", "", "不樂", "不樂，"⟩,
      ⟨.indication, "", "", "腸癰", "腸癰，"⟩,
      ⟨.indication, "", "", "瘰癧", "瘰癧，"⟩,
      ⟨.indication, "", "", "瘍氣", "瘍氣。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨283, 892, "二八三", "蚤休",
    "蚤休　一名蚩休。味苦，微寒，有毒。治驚癇，搖頭。弄舌，熱氣在腹中，癲疾，癰瘡，陰蝕，下三蟲，去蛇毒。生川谷。",
    ⟨.main, "蚤休", [
      ⟨.name, "", "", "蚤休", "蚤休　"⟩,
      ⟨.alias, "", "", "蚩休", "一名蚩休。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "微寒", "微寒，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "驚癇", "治驚癇，"⟩,
      ⟨.indication, "", "", "搖頭", "搖頭。"⟩,
      ⟨.indication, "", "", "弄舌", "弄舌，"⟩,
      ⟨.indication, "", "", "熱氣在腹中", "熱氣在腹中，"⟩,
      ⟨.indication, "", "", "癲疾", "癲疾，"⟩,
      ⟨.indication, "", "", "癰瘡", "癰瘡，"⟩,
      ⟨.indication, "", "", "陰蝕", "陰蝕，"⟩,
      ⟨.effect, "", "下", "三蟲", "下三蟲，"⟩,
      ⟨.effect, "", "去", "蛇毒", "去蛇毒。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨284, 895, "二八四", "石長生",
    "石長生　一名丹草。味鹹，微寒，有毒。治寒熱，惡瘡，大熱，辟鬼氣不祥。生山谷。",
    ⟨.main, "石長生", [
      ⟨.name, "", "", "石長生", "石長生　"⟩,
      ⟨.alias, "", "", "丹草", "一名丹草。"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "微寒", "微寒，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "寒熱", "治寒熱，"⟩,
      ⟨.indication, "", "", "惡瘡", "惡瘡，"⟩,
      ⟨.indication, "", "", "大熱", "大熱，"⟩,
      ⟨.effect, "", "辟", "鬼氣不祥", "辟鬼氣不祥。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨285, 898, "二八五", "藎草",
    "藍草　味苦，平，無毒。治久欬上氣，喘逆，久寒，驚悸，痂疥，白禿，瘍氣，殺皮膚小蟲。生川谷。",
    ⟨.main, "藍草", [
      ⟨.name, "", "", "藍草", "藍草　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "久欬上氣", "治久欬上氣，"⟩,
      ⟨.indication, "", "", "喘逆", "喘逆，"⟩,
      ⟨.indication, "", "", "久寒", "久寒，"⟩,
      ⟨.indication, "", "", "驚悸", "驚悸，"⟩,
      ⟨.indication, "", "", "痂疥", "痂疥，"⟩,
      ⟨.indication, "", "", "白禿", "白禿，"⟩,
      ⟨.indication, "", "", "瘍氣", "瘍氣，"⟩,
      ⟨.effect, "", "殺", "皮膚小蟲", "殺皮膚小蟲。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨286, 901, "二八六", "牛扁",
    "牛扁　味苦，微寒，無毒。治身皮瘡熱氣，可作浴湯，殺牛蝨、小蟲，又治牛病。生川谷。",
    ⟨.main, "牛扁", [
      ⟨.name, "", "", "牛扁", "牛扁　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "微寒", "微寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "身皮瘡熱氣", "治身皮瘡熱氣，"⟩,
      ⟨.preparation, "", "", "可作浴湯", "可作浴湯，"⟩,
      ⟨.effect, "", "殺", "牛蝨、小蟲", "殺牛蝨、小蟲，"⟩,
      ⟨.indication, "", "", "牛病", "又治牛病。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨287, 904, "二八七", "夏枯草",
    "夏枯草　一名夕句，一名乃東。味苦，辛，寒，無毒。治寒熱瘰癧，鼠瘻，頭瘡，破癥，散癭結氣，腳腫，濕痹，輕身。生川谷。",
    ⟨.main, "夏枯草", [
      ⟨.name, "", "", "夏枯草", "夏枯草　"⟩,
      ⟨.alias, "", "", "夕句", "一名夕句，"⟩,
      ⟨.alias, "", "", "乃東", "一名乃東。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.taste, "", "", "辛", "辛，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "寒熱瘰癧", "治寒熱瘰癧，"⟩,
      ⟨.indication, "", "", "鼠瘻", "鼠瘻，"⟩,
      ⟨.indication, "", "", "頭瘡", "頭瘡，"⟩,
      ⟨.effect, "", "破", "癥", "破癥，"⟩,
      ⟨.effect, "", "散", "癭結氣", "散癭結氣，"⟩,
      ⟨.indication, "", "", "腳腫", "腳腫，"⟩,
      ⟨.indication, "", "", "濕痹", "濕痹，"⟩,
      ⟨.effect, "", "", "輕身", "輕身。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨288, 907, "二八八", "敗醬",
    "敗醬　一名鹿腸。味苦，平，無毒。治暴熱，火瘡赤氣，疥瘙，疽，痔，馬鞍熱氣。生川谷。",
    ⟨.main, "敗醬", [
      ⟨.name, "", "", "敗醬", "敗醬　"⟩,
      ⟨.alias, "", "", "鹿腸", "一名鹿腸。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "暴熱", "治暴熱，"⟩,
      ⟨.indication, "", "", "火瘡赤氣", "火瘡赤氣，"⟩,
      ⟨.indication, "", "", "疥瘙", "疥瘙，"⟩,
      ⟨.indication, "", "", "疽", "疽，"⟩,
      ⟨.indication, "", "", "痔", "痔，"⟩,
      ⟨.indication, "", "", "馬鞍熱氣", "馬鞍熱氣。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨289, 910, "二八九", "白薇",
    "白薇　味苦，平，無毒。治暴中風，身熱，肢滿，忽忽不知人。狂惑，邪氣，寒熱，酸疼，溫瘧洒洒、發作有時。生平原、川谷。",
    ⟨.main, "白薇", [
      ⟨.name, "", "", "白薇", "白薇　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "暴中風", "治暴中風，"⟩,
      ⟨.indication, "", "", "身熱", "身熱，"⟩,
      ⟨.indication, "", "", "肢滿", "肢滿，"⟩,
      ⟨.indication, "", "", "忽忽不知人", "忽忽不知人。"⟩,
      ⟨.indication, "", "", "狂惑", "狂惑，"⟩,
      ⟨.indication, "", "", "邪氣", "邪氣，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.indication, "", "", "酸疼", "酸疼，"⟩,
      ⟨.indication, "", "", "溫瘧洒洒、發作有時", "溫瘧洒洒、發作有時。"⟩,
      ⟨.habitat, "", "", "平原、川谷", "生平原、川谷。"⟩]⟩,
    []⟩,
  ⟨290, 913, "二九〇", "積雪草",
    "積雪草　味苦，寒，無毒。治大熱，惡瘡，癰疽，浸淫，赤熛，皮膚赤，身熱。生川谷。",
    ⟨.main, "積雪草", [
      ⟨.name, "", "", "積雪草", "積雪草　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "大熱", "治大熱，"⟩,
      ⟨.indication, "", "", "惡瘡", "惡瘡，"⟩,
      ⟨.indication, "", "", "癰疽", "癰疽，"⟩,
      ⟨.indication, "", "", "浸淫", "浸淫，"⟩,
      ⟨.indication, "", "", "赤熛", "赤熛，"⟩,
      ⟨.indication, "", "", "皮膚赤", "皮膚赤，"⟩,
      ⟨.indication, "", "", "身熱", "身熱。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨291, 916, "二九一", "蜀羊泉",
    "蜀羊泉　味苦，微寒，無毒。治頭禿，惡瘡，熱氣，疥瘙，痂癬蟲，齲齒。生川谷。",
    ⟨.main, "蜀羊泉", [
      ⟨.name, "", "", "蜀羊泉", "蜀羊泉　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "微寒", "微寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "頭禿", "治頭禿，"⟩,
      ⟨.indication, "", "", "惡瘡", "惡瘡，"⟩,
      ⟨.indication, "", "", "熱氣", "熱氣，"⟩,
      ⟨.indication, "", "", "疥瘙", "疥瘙，"⟩,
      ⟨.indication, "", "", "痂癬蟲", "痂癬蟲，"⟩,
      ⟨.indication, "", "", "齲齒", "齲齒。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨292, 919, "二九二", "巴豆",
    "巴豆　一名巴菽。味辛，溫，有大毒。治傷寒，溫瘧，寒熱，破癥瘕，結聚堅積，留飲痰癖，大腹水脹，蕩蓧五臟六腑，開通閉塞，利水穀道，去惡肉，除鬼毒、蠱疰邪物，殺蟲、魚。生川谷。",
    ⟨.main, "巴豆", [
      ⟨.name, "", "", "巴豆", "巴豆　"⟩,
      ⟨.alias, "", "", "巴菽", "一名巴菽。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "有大毒", "有大毒。"⟩,
      ⟨.indication, "", "", "傷寒", "治傷寒，"⟩,
      ⟨.indication, "", "", "溫瘧", "溫瘧，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.effect, "", "破", "癥瘕", "破癥瘕，"⟩,
      ⟨.indication, "", "", "結聚堅積", "結聚堅積，"⟩,
      ⟨.indication, "", "", "留飲痰癖", "留飲痰癖，"⟩,
      ⟨.indication, "", "", "大腹水脹", "大腹水脹，"⟩,
      ⟨.uncertain, "", "", "蕩蓧五臟六腑", "蕩蓧五臟六腑，"⟩,
      ⟨.effect, "", "開通", "閉塞", "開通閉塞，"⟩,
      ⟨.effect, "", "利", "水穀道", "利水穀道，"⟩,
      ⟨.effect, "", "去", "惡肉", "去惡肉，"⟩,
      ⟨.effect, "", "除", "鬼毒、蠱疰邪物", "除鬼毒、蠱疰邪物，"⟩,
      ⟨.effect, "", "殺", "蟲、魚", "殺蟲、魚。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨293, 922, "二九三", "蜀椒",
    "蜀椒　味辛，溫，有毒。治邪氣，欬逆，溫中，逐骨節皮膚死肌，寒濕痹痛，下氣，久服之頭不白，輕身，增年。生川谷。",
    ⟨.main, "蜀椒", [
      ⟨.name, "", "", "蜀椒", "蜀椒　"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "邪氣", "治邪氣，"⟩,
      ⟨.indication, "", "", "欬逆", "欬逆，"⟩,
      ⟨.effect, "", "溫", "中", "溫中，"⟩,
      ⟨.effect, "", "逐", "骨節皮膚死肌", "逐骨節皮膚死肌，"⟩,
      ⟨.indication, "", "", "寒濕痹痛", "寒濕痹痛，"⟩,
      ⟨.effect, "", "下", "氣", "下氣，"⟩,
      ⟨.effect, "久服之", "", "頭不白", "久服之頭不白，"⟩,
      ⟨.effect, "久服之", "", "輕身", "輕身，"⟩,
      ⟨.effect, "久服之", "增", "年", "增年。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨294, 925, "二九四", "皂莢",
    "皂莢　味辛，鹹，溫，有小毒。治風痹，死肌，邪氣，風頭，淚出，利九竅，殺精物。生川谷。",
    ⟨.main, "皂莢", [
      ⟨.name, "", "", "皂莢", "皂莢　"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.taste, "", "", "鹹", "鹹，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "有小毒", "有小毒。"⟩,
      ⟨.indication, "", "", "風痹", "治風痹，"⟩,
      ⟨.indication, "", "", "死肌", "死肌，"⟩,
      ⟨.indication, "", "", "邪氣", "邪氣，"⟩,
      ⟨.indication, "", "", "風頭", "風頭，"⟩,
      ⟨.indication, "", "", "淚出", "淚出，"⟩,
      ⟨.effect, "", "利", "九竅", "利九竅，"⟩,
      ⟨.effect, "", "殺", "精物", "殺精物。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨295, 928, "二九五", "楝實",
    "楝實　味苦，寒，有小毒。治溫疾，傷寒，大熱，煩狂，殺三蟲，疥，瘍，利小便水道。生山谷。",
    ⟨.main, "楝實", [
      ⟨.name, "", "", "楝實", "楝實　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "有小毒", "有小毒。"⟩,
      ⟨.indication, "", "", "溫疾", "治溫疾，"⟩,
      ⟨.indication, "", "", "傷寒", "傷寒，"⟩,
      ⟨.indication, "", "", "大熱", "大熱，"⟩,
      ⟨.indication, "", "", "煩狂", "煩狂，"⟩,
      ⟨.effect, "", "殺", "三蟲", "殺三蟲，"⟩,
      ⟨.indication, "", "", "疥", "疥，"⟩,
      ⟨.indication, "", "", "瘍", "瘍，"⟩,
      ⟨.effect, "", "利", "小便水道", "利小便水道。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨296, 931, "二九六", "郁李仁",
    "郁李仁　一名爵李。味酸，平，無毒。治大腹水腫，面目四肢浮腫，利小便水道。根，治齒斷腫，齲齒，堅齒。生高山川谷及丘陵。",
    ⟨.main, "郁李仁", [
      ⟨.name, "", "", "郁李仁", "郁李仁　"⟩,
      ⟨.alias, "", "", "爵李", "一名爵李。"⟩,
      ⟨.taste, "", "", "酸", "味酸，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "大腹水腫", "治大腹水腫，"⟩,
      ⟨.indication, "", "", "面目四肢浮腫", "面目四肢浮腫，"⟩,
      ⟨.effect, "", "利", "小便水道", "利小便水道。"⟩]⟩,
    [⟨.part, "根", [
      ⟨.name, "", "", "根", "根，"⟩,
      ⟨.indication, "", "", "齒斷腫", "治齒斷腫，"⟩,
      ⟨.indication, "", "", "齲齒", "齲齒，"⟩,
      ⟨.effect, "", "堅", "齒", "堅齒。"⟩]⟩,
    ⟨.context, "郁李仁", [
      ⟨.habitat, "", "", "高山川谷及丘陵", "生高山川谷及丘陵。"⟩]⟩]⟩,
  ⟨297, 934, "二九七", "莽草",
    "莽草　味辛，溫，有毒。治風頭，癰腫，乳癰，疝瘕，除結氣，疥瘙，殺蟲、魚。生山谷。",
    ⟨.main, "莽草", [
      ⟨.name, "", "", "莽草", "莽草　"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "風頭", "治風頭，"⟩,
      ⟨.indication, "", "", "癰腫", "癰腫，"⟩,
      ⟨.indication, "", "", "乳癰", "乳癰，"⟩,
      ⟨.indication, "", "", "疝瘕", "疝瘕，"⟩,
      ⟨.effect, "", "除", "結氣", "除結氣，"⟩,
      ⟨.indication, "", "", "疥瘙", "疥瘙，"⟩,
      ⟨.effect, "", "殺", "蟲、魚", "殺蟲、魚。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨298, 937, "二九八", "雷丸",
    "雷丸　一名雷矢。味苦，寒，有小毒。主殺三蟲，逐毒氣，胃中熱，利丈夫，不利女子。作膏摩，除小兒百病。生山谷土中。",
    ⟨.main, "雷丸", [
      ⟨.name, "", "", "雷丸", "雷丸　"⟩,
      ⟨.alias, "", "", "雷矢", "一名雷矢。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "有小毒", "有小毒。"⟩,
      ⟨.effect, "", "殺", "三蟲", "主殺三蟲，"⟩,
      ⟨.effect, "", "逐", "毒氣", "逐毒氣，"⟩,
      ⟨.indication, "", "", "胃中熱", "胃中熱，"⟩,
      ⟨.effect, "", "利", "丈夫", "利丈夫，"⟩,
      ⟨.effect, "", "不利", "女子", "不利女子。"⟩,
      ⟨.preparation, "", "", "作膏摩", "作膏摩，"⟩,
      ⟨.effect, "作膏摩", "除", "小兒百病", "除小兒百病。"⟩,
      ⟨.habitat, "", "", "山谷土中", "生山谷土中。"⟩]⟩,
    []⟩,
  ⟨299, 940, "二九九", "梓白皮",
    "梓白皮　味苦，寒，無毒。治熱，去三蟲。花、葉，擣敷豬瘡。飼豬，肥大三倍。生山谷。",
    ⟨.main, "梓白皮", [
      ⟨.name, "", "", "梓白皮", "梓白皮　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "熱", "治熱，"⟩,
      ⟨.effect, "", "去", "三蟲", "去三蟲。"⟩]⟩,
    [⟨.collective, "花、葉", [
      ⟨.name, "", "", "花、葉", "花、葉，"⟩,
      ⟨.preparation, "", "", "擣敷豬瘡", "擣敷豬瘡。"⟩,
      ⟨.preparation, "", "", "飼豬", "飼豬，"⟩,
      ⟨.effect, "飼豬", "", "肥大三倍", "肥大三倍。"⟩]⟩,
    ⟨.context, "梓白皮", [
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩]⟩,
  ⟨300, 943, "三〇〇", "桐葉",
    "桐葉　味苦，寒，無毒。治惡蝕瘡著陰。皮，治五痔，殺三蟲。花，主敷豬瘡，飼豬，肥大三倍。生山谷。",
    ⟨.main, "桐葉", [
      ⟨.name, "", "", "桐葉", "桐葉　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "惡蝕瘡著陰", "治惡蝕瘡著陰。"⟩]⟩,
    [⟨.part, "皮", [
      ⟨.name, "", "", "皮", "皮，"⟩,
      ⟨.indication, "", "", "五痔", "治五痔，"⟩,
      ⟨.effect, "", "殺", "三蟲", "殺三蟲。"⟩]⟩,
    ⟨.part, "花", [
      ⟨.name, "", "", "花", "花，"⟩,
      ⟨.preparation, "", "", "主敷豬瘡", "主敷豬瘡，"⟩,
      ⟨.preparation, "", "", "飼豬", "飼豬，"⟩,
      ⟨.effect, "飼豬", "", "肥大三倍", "肥大三倍。"⟩]⟩,
    ⟨.context, "桐葉", [
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩]⟩,
  ⟨301, 946, "三〇一", "藥實根",
    "藥實根　一名連木。味辛，溫，無毒。治邪氣，諸痹疼酸，續絕傷，補骨髓。生山谷。",
    ⟨.main, "藥實根", [
      ⟨.name, "", "", "藥實根", "藥實根　"⟩,
      ⟨.alias, "", "", "連木", "一名連木。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "邪氣", "治邪氣，"⟩,
      ⟨.indication, "", "", "諸痹疼酸", "諸痹疼酸，"⟩,
      ⟨.effect, "", "續", "絕傷", "續絕傷，"⟩,
      ⟨.effect, "", "補", "骨髓", "補骨髓。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨302, 949, "三〇二", "黃環",
    "黃環　一名凌泉，一名大就。味苦，平，有毒。治蠱毒，鬼疰，鬼魅，邪氣在臟中，除欬逆，寒熱。生山谷。",
    ⟨.main, "黃環", [
      ⟨.name, "", "", "黃環", "黃環　"⟩,
      ⟨.alias, "", "", "凌泉", "一名凌泉，"⟩,
      ⟨.alias, "", "", "大就", "一名大就。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "蠱毒", "治蠱毒，"⟩,
      ⟨.indication, "", "", "鬼疰", "鬼疰，"⟩,
      ⟨.indication, "", "", "鬼魅", "鬼魅，"⟩,
      ⟨.indication, "", "", "邪氣在臟中", "邪氣在臟中，"⟩,
      ⟨.effect, "", "除", "欬逆", "除欬逆，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨303, 952, "三〇三", "溲疏",
    "溲疏　味辛，寒，無毒。治身皮膚中熱，除邪氣，止遺溺。生川谷及田野故丘墟地。可作浴湯。",
    ⟨.main, "溲疏", [
      ⟨.name, "", "", "溲疏", "溲疏　"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "身皮膚中熱", "治身皮膚中熱，"⟩,
      ⟨.effect, "", "除", "邪氣", "除邪氣，"⟩,
      ⟨.effect, "", "止", "遺溺", "止遺溺。"⟩,
      ⟨.habitat, "", "", "川谷及田野故丘墟地", "生川谷及田野故丘墟地。"⟩,
      ⟨.preparation, "", "", "可作浴湯", "可作浴湯。"⟩]⟩,
    []⟩,
  ⟨304, 955, "三〇四", "鼠李",
    "鼠李　治寒熱，瘰癧瘡。生田野。",
    ⟨.main, "鼠李", [
      ⟨.name, "", "", "鼠李", "鼠李　"⟩,
      ⟨.indication, "", "", "寒熱", "治寒熱，"⟩,
      ⟨.indication, "", "", "瘰癧瘡", "瘰癧瘡。"⟩,
      ⟨.habitat, "", "", "田野", "生田野。"⟩]⟩,
    []⟩]

#guard rows.all Drug.wellFormed

theorem ordered : rows.map Drug.number = List.range' 281 24 ∧
    rows.map Drug.line = List.range' 886 24 3 := ⟨rfl, rfl⟩

theorem consistent : ∃ m, Fits rows m := ⟨_, compatible rows⟩

set_option maxRecDepth 4000 in
theorem bridge : rows.map projection = ((entries.drop 40).take 24).map prior := rfl

/-- 两个并列对象在同一动作下，不截去虱字。 -/
def jointObjects (left right : String) (c : Cell) : Bool :=
  c.kind == .effect && c.verb == "殺" && c.term == left ++ "、" ++ right

theorem twoTargets : (rows[5]?.map fun d =>
    d.main.cells.any (jointObjects "牛蝨" "小蟲")) = some true := by decide

theorem distinctMarks :
    (rows[11]?.map fun d => d.main.tox.affirmative) = some true ∧
    (rows[13]?.map fun d => d.main.tox.affirmative) = some true ∧
    (rows[11]?.map fun d => d.main.tox.degree) ≠
      (rows[13]?.map fun d => d.main.tox.degree) := by decide

theorem targetRecorded1 : has rows ⟨286, .main, "牛扁", .indication, "", "", "身皮瘡熱氣"⟩ = true := by decide

theorem targetRecorded1InModel : ∀ m, Fits rows m → m ⟨286, .main, "牛扁", .indication, "", "", "身皮瘡熱氣"⟩ :=
  entails rows _ targetRecorded1

theorem targetRecorded2 : has rows ⟨286, .main, "牛扁", .preparation, "", "", "可作浴湯"⟩ = true := by decide

theorem targetRecorded2InModel : ∀ m, Fits rows m → m ⟨286, .main, "牛扁", .preparation, "", "", "可作浴湯"⟩ :=
  entails rows _ targetRecorded2

theorem targetRecorded3 : has rows ⟨286, .main, "牛扁", .effect, "", "殺", "牛蝨、小蟲"⟩ = true := by decide

theorem targetRecorded3InModel : ∀ m, Fits rows m → m ⟨286, .main, "牛扁", .effect, "", "殺", "牛蝨、小蟲"⟩ :=
  entails rows _ targetRecorded3

theorem targetRecorded4 : has rows ⟨286, .main, "牛扁", .indication, "", "", "牛病"⟩ = true := by decide

theorem targetRecorded4InModel : ∀ m, Fits rows m → m ⟨286, .main, "牛扁", .indication, "", "", "牛病"⟩ :=
  entails rows _ targetRecorded4

theorem targetMissing1 : has rows ⟨286, .main, "牛扁", .effect, "", "殺", "牛"⟩ = false := by decide

theorem targetOpen1 :
    (∃ m, Fits rows m ∧ m ⟨286, .main, "牛扁", .effect, "", "殺", "牛"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨286, .main, "牛扁", .effect, "", "殺", "牛"⟩) :=
  blocked rows _ targetMissing1

theorem targetMissing2 : has rows ⟨286, .main, "牛扁", .effect, "", "殺", "牛病"⟩ = false := by decide

theorem targetOpen2 :
    (∃ m, Fits rows m ∧ m ⟨286, .main, "牛扁", .effect, "", "殺", "牛病"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨286, .main, "牛扁", .effect, "", "殺", "牛病"⟩) :=
  blocked rows _ targetMissing2

theorem degreeRecorded1 : has rows ⟨292, .main, "巴豆", .toxicity, "", "", "有大毒"⟩ = true := by decide

theorem degreeRecorded1InModel : ∀ m, Fits rows m → m ⟨292, .main, "巴豆", .toxicity, "", "", "有大毒"⟩ :=
  entails rows _ degreeRecorded1

theorem degreeRecorded2 : has rows ⟨294, .main, "皂莢", .toxicity, "", "", "有小毒"⟩ = true := by decide

theorem degreeRecorded2InModel : ∀ m, Fits rows m → m ⟨294, .main, "皂莢", .toxicity, "", "", "有小毒"⟩ :=
  entails rows _ degreeRecorded2

theorem ointmentRecorded1 : has rows ⟨298, .main, "雷丸", .effect, "", "利", "丈夫"⟩ = true := by decide

theorem ointmentRecorded1InModel : ∀ m, Fits rows m → m ⟨298, .main, "雷丸", .effect, "", "利", "丈夫"⟩ :=
  entails rows _ ointmentRecorded1

theorem ointmentRecorded2 : has rows ⟨298, .main, "雷丸", .effect, "", "不利", "女子"⟩ = true := by decide

theorem ointmentRecorded2InModel : ∀ m, Fits rows m → m ⟨298, .main, "雷丸", .effect, "", "不利", "女子"⟩ :=
  entails rows _ ointmentRecorded2

theorem ointmentRecorded3 : has rows ⟨298, .main, "雷丸", .effect, "作膏摩", "除", "小兒百病"⟩ = true := by decide

theorem ointmentRecorded3InModel : ∀ m, Fits rows m → m ⟨298, .main, "雷丸", .effect, "作膏摩", "除", "小兒百病"⟩ :=
  entails rows _ ointmentRecorded3

theorem ointmentMissing1 : has rows ⟨298, .main, "雷丸", .effect, "", "利", "女子"⟩ = false := by decide

theorem ointmentOpen1 :
    (∃ m, Fits rows m ∧ m ⟨298, .main, "雷丸", .effect, "", "利", "女子"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨298, .main, "雷丸", .effect, "", "利", "女子"⟩) :=
  blocked rows _ ointmentMissing1

theorem ointmentMissing2 : has rows ⟨298, .main, "雷丸", .effect, "", "除", "小兒百病"⟩ = false := by decide

theorem ointmentOpen2 :
    (∃ m, Fits rows m ∧ m ⟨298, .main, "雷丸", .effect, "", "除", "小兒百病"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨298, .main, "雷丸", .effect, "", "除", "小兒百病"⟩) :=
  blocked rows _ ointmentMissing2

def findings : List Finding := [
  table "BC281" rows [``consistent, ``ordered, ``bridge, ``MedicalHarness.MateriaMedica.majority_stable, ``MedicalHarness.MateriaMedica.dahuang_refutes_every_completion, ``MedicalHarness.MateriaMedica.exact_endpoints, ``twoTargets, ``distinctMarks]
    "第 285 条题名荩草、正文蓝草不替换。第 292 条荡蓧五脏六腑保留原词待辨。第 304 条从治寒热起，性味与毒性不补。 按下品主条与原表逐一核对编号、题名、行号和毒性，原表疑点及两种计数读法保留。",
  { id := "BC281.target"
    question := "牛扁条所杀与所治能否互换？"
    evidence := [⟨"BC281", 902, "治身皮瘡熱氣，可作浴湯，殺牛蝨、小蟲，又治牛病"⟩]
    premises := ["牛虱、小虫按并列对象读。又治牛病另起主治，作浴汤列用法。"]
    result := "身皮疮热气与牛病均属所治，牛虱、小虫受杀字统领。不能截取牛字把牛当作所杀对象。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``targetRecorded1InModel, ``targetRecorded1, ``targetRecorded2InModel, ``targetRecorded2, ``targetRecorded3InModel, ``targetRecorded3, ``targetRecorded4InModel, ``targetRecorded4, ``targetOpen1, ``targetMissing1, ``targetOpen2, ``targetMissing2, ``twoTargets]
    data := Json.obj [("check1", checkClaim rows ⟨286, .main, "牛扁", .indication, "", "", "身皮瘡熱氣"⟩), ("check2", checkClaim rows ⟨286, .main, "牛扁", .preparation, "", "", "可作浴湯"⟩), ("check3", checkClaim rows ⟨286, .main, "牛扁", .effect, "", "殺", "牛蝨、小蟲"⟩), ("check4", checkClaim rows ⟨286, .main, "牛扁", .indication, "", "", "牛病"⟩), ("check5", checkClaim rows ⟨286, .main, "牛扁", .effect, "", "殺", "牛"⟩), ("check6", checkClaim rows ⟨286, .main, "牛扁", .effect, "", "殺", "牛病"⟩)] },
  { id := "BC281.degree"
    question := "巴豆和皂荚都计入有毒数，能否忽略程度？"
    evidence := [⟨"BC281", 920, "味辛，溫，有大毒"⟩, ⟨"BC281", 926, "味辛，鹹，溫，有小毒"⟩]
    premises := ["使用既有毒性措辞的肯否与程度两个字段。"]
    result := "两者均计入肯定数，但大毒与小毒程度不同。只留肯否会丢失可区分的明文。"
    status := .refuted
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``degreeRecorded1InModel, ``degreeRecorded1, ``degreeRecorded2InModel, ``degreeRecorded2, ``distinctMarks, ``MedicalHarness.MateriaMedica.exported_fields_iff]
    data := Json.obj [("check1", checkClaim rows ⟨292, .main, "巴豆", .toxicity, "", "", "有大毒"⟩), ("check2", checkClaim rows ⟨294, .main, "皂莢", .toxicity, "", "", "有小毒"⟩)] },
  { id := "BC281.ointment"
    question := "雷丸的对象和用法限制能否删去？"
    evidence := [⟨"BC281", 938, "利丈夫，不利女子。作膏摩，除小兒百病"⟩]
    premises := ["不利保留为带否定的整体动作。作膏摩限定下一项。"]
    result := "丈夫与女子所述不同，作膏摩下的除小儿百病不能改为无条件。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``ointmentRecorded1InModel, ``ointmentRecorded1, ``ointmentRecorded2InModel, ``ointmentRecorded2, ``ointmentRecorded3InModel, ``ointmentRecorded3, ``ointmentOpen1, ``ointmentMissing1, ``ointmentOpen2, ``ointmentMissing2]
    data := Json.obj [("check1", checkClaim rows ⟨298, .main, "雷丸", .effect, "", "利", "丈夫"⟩), ("check2", checkClaim rows ⟨298, .main, "雷丸", .effect, "", "不利", "女子"⟩), ("check3", checkClaim rows ⟨298, .main, "雷丸", .effect, "作膏摩", "除", "小兒百病"⟩), ("check4", checkClaim rows ⟨298, .main, "雷丸", .effect, "", "利", "女子"⟩), ("check5", checkClaim rows ⟨298, .main, "雷丸", .effect, "", "除", "小兒百病"⟩)] }]

end MedicalHarness.Studies.BC281
