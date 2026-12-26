import MedicalHarness.Studies.BCCore

namespace MedicalHarness.Studies.BC090
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.MateriaMedica
open MedicalHarness.Studies.BCCore

def rows : List Drug := [
  ⟨90, 309, "九十", "丹砂",
    "丹砂　味甘，微寒，無毒。治身體五臟百病，養精神，安魂魄，益氣，明目，殺精魅、邪惡鬼。久服通神明，不老，能化為汞。生山谷。",
    ⟨.main, "丹砂", [
      ⟨.name, "", "", "丹砂", "丹砂　"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "微寒", "微寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "身體五臟百病", "治身體五臟百病，"⟩,
      ⟨.effect, "", "養", "精神", "養精神，"⟩,
      ⟨.effect, "", "安", "魂魄", "安魂魄，"⟩,
      ⟨.effect, "", "益", "氣", "益氣，"⟩,
      ⟨.effect, "", "明", "目", "明目，"⟩,
      ⟨.effect, "", "殺", "精魅、邪惡鬼", "殺精魅、邪惡鬼。"⟩,
      ⟨.effect, "久服", "通", "神明", "久服通神明，"⟩,
      ⟨.effect, "久服", "", "不老", "不老，"⟩,
      ⟨.description, "", "", "能化為汞", "能化為汞。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨91, 312, "九十一", "雲母",
    "雲母　一名雲珠，一名雲華，一名雲英，一名雲液，一名雲砂，一名磷石。味甘，平，無毒。治身皮死肌，中風，寒熱，如在車船上，除邪氣，安五臟，益子精，明目。久服輕身，延年。生山谷山石間。",
    ⟨.main, "雲母", [
      ⟨.name, "", "", "雲母", "雲母　"⟩,
      ⟨.alias, "", "", "雲珠", "一名雲珠，"⟩,
      ⟨.alias, "", "", "雲華", "一名雲華，"⟩,
      ⟨.alias, "", "", "雲英", "一名雲英，"⟩,
      ⟨.alias, "", "", "雲液", "一名雲液，"⟩,
      ⟨.alias, "", "", "雲砂", "一名雲砂，"⟩,
      ⟨.alias, "", "", "磷石", "一名磷石。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "身皮死肌", "治身皮死肌，"⟩,
      ⟨.indication, "", "", "中風", "中風，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.indication, "", "", "如在車船上", "如在車船上，"⟩,
      ⟨.effect, "", "除", "邪氣", "除邪氣，"⟩,
      ⟨.effect, "", "安", "五臟", "安五臟，"⟩,
      ⟨.effect, "", "益", "子精", "益子精，"⟩,
      ⟨.effect, "", "明", "目", "明目。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "延", "年", "延年。"⟩,
      ⟨.habitat, "", "", "山谷山石間", "生山谷山石間。"⟩]⟩,
    []⟩,
  ⟨92, 315, "九十二", "玉泉",
    "玉泉　一名玉札。味甘，平，無毒。治五臟百病，柔筋，強骨，安魂魄，長肌肉，益氣。久服耐寒暑，不饑渴，不老，神仙。人臨死服五斤，死三年色不變。生山谷。",
    ⟨.main, "玉泉", [
      ⟨.name, "", "", "玉泉", "玉泉　"⟩,
      ⟨.alias, "", "", "玉札", "一名玉札。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "五臟百病", "治五臟百病，"⟩,
      ⟨.effect, "", "柔", "筋", "柔筋，"⟩,
      ⟨.effect, "", "強", "骨", "強骨，"⟩,
      ⟨.effect, "", "安", "魂魄", "安魂魄，"⟩,
      ⟨.effect, "", "長", "肌肉", "長肌肉，"⟩,
      ⟨.effect, "", "益", "氣", "益氣。"⟩,
      ⟨.effect, "久服", "", "耐寒暑", "久服耐寒暑，"⟩,
      ⟨.effect, "久服", "", "不饑渴", "不饑渴，"⟩,
      ⟨.effect, "久服", "", "不老", "不老，"⟩,
      ⟨.effect, "久服", "", "神仙", "神仙。"⟩,
      ⟨.preparation, "", "", "人臨死服五斤", "人臨死服五斤，"⟩,
      ⟨.effect, "人臨死服五斤", "", "死三年色不變", "死三年色不變。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨93, 318, "九十三", "石鍾乳",
    "石鐘乳　一名留公乳。味甘，溫，無毒。治欬逆上氣，明目，益精，安五臟，通百節，利九竅，下乳汁。生山谷。",
    ⟨.main, "石鐘乳", [
      ⟨.name, "", "", "石鐘乳", "石鐘乳　"⟩,
      ⟨.alias, "", "", "留公乳", "一名留公乳。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "欬逆上氣", "治欬逆上氣，"⟩,
      ⟨.effect, "", "明", "目", "明目，"⟩,
      ⟨.effect, "", "益", "精", "益精，"⟩,
      ⟨.effect, "", "安", "五臟", "安五臟，"⟩,
      ⟨.effect, "", "通", "百節", "通百節，"⟩,
      ⟨.effect, "", "利", "九竅", "利九竅，"⟩,
      ⟨.effect, "", "下", "乳汁", "下乳汁。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨94, 321, "九十四", "礬石",
    "礬石　一名羽涅。味酸，寒，無毒。治寒熱，泄利，白沃，陰蝕，惡瘡，目痛，堅骨齒。鍊餌服之，輕身，不老，增年。生山谷。",
    ⟨.main, "礬石", [
      ⟨.name, "", "", "礬石", "礬石　"⟩,
      ⟨.alias, "", "", "羽涅", "一名羽涅。"⟩,
      ⟨.taste, "", "", "酸", "味酸，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "寒熱", "治寒熱，"⟩,
      ⟨.indication, "", "", "泄利", "泄利，"⟩,
      ⟨.indication, "", "", "白沃", "白沃，"⟩,
      ⟨.indication, "", "", "陰蝕", "陰蝕，"⟩,
      ⟨.indication, "", "", "惡瘡", "惡瘡，"⟩,
      ⟨.indication, "", "", "目痛", "目痛，"⟩,
      ⟨.effect, "", "堅", "骨齒", "堅骨齒。"⟩,
      ⟨.preparation, "", "", "鍊餌服之", "鍊餌服之，"⟩,
      ⟨.effect, "鍊餌服之", "", "輕身", "輕身，"⟩,
      ⟨.effect, "鍊餌服之", "", "不老", "不老，"⟩,
      ⟨.effect, "鍊餌服之", "增", "年", "增年。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨95, 324, "九十五", "消石",
    "消石　一名芒消。味苦，寒，無毒。治五臟積熱，胃脹閉，滌去蓄結飲食，推陳致新，除邪氣。鍊之如膏，久服輕身。生山谷。",
    ⟨.main, "消石", [
      ⟨.name, "", "", "消石", "消石　"⟩,
      ⟨.alias, "", "", "芒消", "一名芒消。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "五臟積熱", "治五臟積熱，"⟩,
      ⟨.indication, "", "", "胃脹閉", "胃脹閉，"⟩,
      ⟨.effect, "", "滌", "去蓄結飲食", "滌去蓄結飲食，"⟩,
      ⟨.effect, "", "", "推陳致新", "推陳致新，"⟩,
      ⟨.effect, "", "除", "邪氣", "除邪氣。"⟩,
      ⟨.preparation, "", "", "鍊之如膏", "鍊之如膏，"⟩,
      ⟨.effect, "鍊之如膏，久服", "", "輕身", "久服輕身。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨96, 327, "九十六", "朴消",
    "朴消　味苦，寒，無毒。治百病，除寒熱邪氣，逐六腑積聚，結固，留癖，能化七十二種石。鍊餌服之，輕身，神仙。生山谷，有鹹水之陽。",
    ⟨.main, "朴消", [
      ⟨.name, "", "", "朴消", "朴消　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "百病", "治百病，"⟩,
      ⟨.effect, "", "除", "寒熱邪氣", "除寒熱邪氣，"⟩,
      ⟨.effect, "", "逐", "六腑積聚", "逐六腑積聚，"⟩,
      ⟨.indication, "", "", "結固", "結固，"⟩,
      ⟨.indication, "", "", "留癖", "留癖，"⟩,
      ⟨.description, "", "", "能化七十二種石", "能化七十二種石。"⟩,
      ⟨.preparation, "", "", "鍊餌服之", "鍊餌服之，"⟩,
      ⟨.effect, "鍊餌服之", "", "輕身", "輕身，"⟩,
      ⟨.effect, "鍊餌服之", "", "神仙", "神仙。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷，"⟩,
      ⟨.habitat, "", "", "有鹹水之陽", "有鹹水之陽。"⟩]⟩,
    []⟩,
  ⟨97, 330, "九十七", "滑石",
    "滑石　味甘，寒，無毒。治身熱，泄辟，女子乳難。癃閉，利小便，蕩胃中積聚，寒熱，益精氣。久服輕身，耐饑，長年。生山谷。",
    ⟨.main, "滑石", [
      ⟨.name, "", "", "滑石", "滑石　"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "身熱", "治身熱，"⟩,
      ⟨.indication, "", "", "泄辟", "泄辟，"⟩,
      ⟨.indication, "", "", "女子乳難", "女子乳難。"⟩,
      ⟨.indication, "", "", "癃閉", "癃閉，"⟩,
      ⟨.effect, "", "利", "小便", "利小便，"⟩,
      ⟨.effect, "", "蕩", "胃中積聚", "蕩胃中積聚，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.effect, "", "益", "精氣", "益精氣。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "", "耐饑", "耐饑，"⟩,
      ⟨.effect, "久服", "長", "年", "長年。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨98, 333, "九十八", "空青",
    "空青　味甘，寒，無毒。治青盲，耳聾，明目，利九竅，通血脈，養精神，久服輕身，延年，不老，能化銅、鐵、鉛、錫作金。生山谷有銅處。",
    ⟨.main, "空青", [
      ⟨.name, "", "", "空青", "空青　"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "青盲", "治青盲，"⟩,
      ⟨.indication, "", "", "耳聾", "耳聾，"⟩,
      ⟨.effect, "", "明", "目", "明目，"⟩,
      ⟨.effect, "", "利", "九竅", "利九竅，"⟩,
      ⟨.effect, "", "通", "血脈", "通血脈，"⟩,
      ⟨.effect, "", "養", "精神", "養精神，"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "延", "年", "延年，"⟩,
      ⟨.effect, "久服", "", "不老", "不老，"⟩,
      ⟨.description, "", "", "能化銅、鐵、鉛、錫作金", "能化銅、鐵、鉛、錫作金。"⟩,
      ⟨.habitat, "", "", "山谷有銅處", "生山谷有銅處。"⟩]⟩,
    []⟩,
  ⟨99, 336, "九十九", "曾青",
    "曾青　味酸，小寒，無毒。治目痛，止淚出，風痹，利關節，通九竅，破癥堅積聚。久服輕身，不老，能化金銅。生山谷。",
    ⟨.main, "曾青", [
      ⟨.name, "", "", "曾青", "曾青　"⟩,
      ⟨.taste, "", "", "酸", "味酸，"⟩,
      ⟨.nature, "", "", "小寒", "小寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "目痛", "治目痛，"⟩,
      ⟨.effect, "", "止", "淚出", "止淚出，"⟩,
      ⟨.indication, "", "", "風痹", "風痹，"⟩,
      ⟨.effect, "", "利", "關節", "利關節，"⟩,
      ⟨.effect, "", "通", "九竅", "通九竅，"⟩,
      ⟨.effect, "", "破", "癥堅積聚", "破癥堅積聚。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "", "不老", "不老，"⟩,
      ⟨.description, "", "", "能化金銅", "能化金銅。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨100, 339, "一〇〇", "禹餘糧",
    "禹餘糧　一名白餘糧。味甘，寒，無毒。治欬逆，寒熱，煩滿。下利赤白，血閉，癥瘕，大熱。鍊餌服之，不饑，輕身，延年。生東海、池澤及山島中。",
    ⟨.main, "禹餘糧", [
      ⟨.name, "", "", "禹餘糧", "禹餘糧　"⟩,
      ⟨.alias, "", "", "白餘糧", "一名白餘糧。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "欬逆", "治欬逆，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.indication, "", "", "煩滿", "煩滿。"⟩,
      ⟨.indication, "", "", "下利赤白", "下利赤白，"⟩,
      ⟨.indication, "", "", "血閉", "血閉，"⟩,
      ⟨.indication, "", "", "癥瘕", "癥瘕，"⟩,
      ⟨.indication, "", "", "大熱", "大熱。"⟩,
      ⟨.preparation, "", "", "鍊餌服之", "鍊餌服之，"⟩,
      ⟨.effect, "鍊餌服之", "", "不饑", "不饑，"⟩,
      ⟨.effect, "鍊餌服之", "", "輕身", "輕身，"⟩,
      ⟨.effect, "鍊餌服之", "延", "年", "延年。"⟩,
      ⟨.habitat, "", "", "東海、池澤及山島中", "生東海、池澤及山島中。"⟩]⟩,
    []⟩,
  ⟨101, 342, "一〇一", "太一餘糧",
    "太一餘糧　一名石腦。味甘，平，無毒。治欬逆上氣，癥瘕，血閉，漏下，除邪氣。久服耐寒暑，不饑，輕身，飛行千里，神仙。生山谷。",
    ⟨.main, "太一餘糧", [
      ⟨.name, "", "", "太一餘糧", "太一餘糧　"⟩,
      ⟨.alias, "", "", "石腦", "一名石腦。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "欬逆上氣", "治欬逆上氣，"⟩,
      ⟨.indication, "", "", "癥瘕", "癥瘕，"⟩,
      ⟨.indication, "", "", "血閉", "血閉，"⟩,
      ⟨.indication, "", "", "漏下", "漏下，"⟩,
      ⟨.effect, "", "除", "邪氣", "除邪氣。"⟩,
      ⟨.effect, "久服", "", "耐寒暑", "久服耐寒暑，"⟩,
      ⟨.effect, "久服", "", "不饑", "不饑，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身，"⟩,
      ⟨.effect, "久服", "", "飛行千里", "飛行千里，"⟩,
      ⟨.effect, "久服", "", "神仙", "神仙。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨102, 345, "一〇二", "白石英",
    "白石英　味甘，微溫，無毒。治消渴，陰痿不足，欬逆，胸膈間久寒，益氣，除風濕痹。久服輕身，長年。生山谷。黃石英，形如白石英，黃色如金，在端者是。赤石英，形如白石英，赤端、白後者是。赤澤有光，味苦，補心氣。青石英，形如白石英，青端、赤後者是。黑石英，形如白石英，黑澤有光。",
    ⟨.main, "白石英", [
      ⟨.name, "", "", "白石英", "白石英　"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "微溫", "微溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "消渴", "治消渴，"⟩,
      ⟨.indication, "", "", "陰痿不足", "陰痿不足，"⟩,
      ⟨.indication, "", "", "欬逆", "欬逆，"⟩,
      ⟨.indication, "", "", "胸膈間久寒", "胸膈間久寒，"⟩,
      ⟨.effect, "", "益", "氣", "益氣，"⟩,
      ⟨.effect, "", "除", "風濕痹", "除風濕痹。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "長", "年", "長年。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    [⟨.added, "黃石英", [
      ⟨.name, "", "", "黃石英", "黃石英，"⟩,
      ⟨.description, "", "", "形如白石英", "形如白石英，"⟩,
      ⟨.description, "", "", "黃色如金", "黃色如金，"⟩,
      ⟨.description, "", "", "在端者是", "在端者是。"⟩]⟩,
    ⟨.added, "赤石英", [
      ⟨.name, "", "", "赤石英", "赤石英，"⟩,
      ⟨.description, "", "", "形如白石英", "形如白石英，"⟩,
      ⟨.description, "", "", "赤端、白後者是", "赤端、白後者是。"⟩,
      ⟨.description, "", "", "赤澤有光", "赤澤有光，"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.effect, "", "補", "心氣", "補心氣。"⟩]⟩,
    ⟨.added, "青石英", [
      ⟨.name, "", "", "青石英", "青石英，"⟩,
      ⟨.description, "", "", "形如白石英", "形如白石英，"⟩,
      ⟨.description, "", "", "青端、赤後者是", "青端、赤後者是。"⟩]⟩,
    ⟨.added, "黑石英", [
      ⟨.name, "", "", "黑石英", "黑石英，"⟩,
      ⟨.description, "", "", "形如白石英", "形如白石英，"⟩,
      ⟨.description, "", "", "黑澤有光", "黑澤有光。"⟩]⟩]⟩,
  ⟨103, 348, "一〇三", "紫石英",
    "紫石英　味甘，溫，無毒。治心腹欬逆、邪氣，補不足，女子風寒在子宮，絕孕，十年無子。久服溫中，輕身，延年。生山谷。",
    ⟨.main, "紫石英", [
      ⟨.name, "", "", "紫石英", "紫石英　"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "心腹欬逆、邪氣", "治心腹欬逆、邪氣，"⟩,
      ⟨.effect, "", "補", "不足", "補不足，"⟩,
      ⟨.indication, "", "", "女子風寒在子宮", "女子風寒在子宮，"⟩,
      ⟨.indication, "", "", "絕孕", "絕孕，"⟩,
      ⟨.indication, "", "", "十年無子", "十年無子。"⟩,
      ⟨.effect, "久服", "溫", "中", "久服溫中，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身，"⟩,
      ⟨.effect, "久服", "延", "年", "延年。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨104, 351, "一〇四", "青石脂",
    "青石脂　味甘，平，無毒。主養肝膽氣，治黃疸，泄利，腸澼及疽、痔、惡瘡。久服補髓，益氣，不饑，延年。生山谷中。",
    ⟨.main, "青石脂", [
      ⟨.name, "", "", "青石脂", "青石脂　"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "養", "肝膽氣", "主養肝膽氣，"⟩,
      ⟨.indication, "", "", "黃疸", "治黃疸，"⟩,
      ⟨.indication, "", "", "泄利", "泄利，"⟩,
      ⟨.indication, "", "", "腸澼及疽、痔、惡瘡", "腸澼及疽、痔、惡瘡。"⟩,
      ⟨.effect, "久服", "補", "髓", "久服補髓，"⟩,
      ⟨.effect, "久服", "益", "氣", "益氣，"⟩,
      ⟨.effect, "久服", "", "不饑", "不饑，"⟩,
      ⟨.effect, "久服", "延", "年", "延年。"⟩,
      ⟨.habitat, "", "", "山谷中", "生山谷中。"⟩]⟩,
    []⟩,
  ⟨105, 354, "一〇五", "赤石脂",
    "赤石脂　味甘，平，無毒。主養心氣，下利赤白，小便利及癰、疽、瘡、痔。久服補髓，益智，不饑，輕身，延年。生山谷中。",
    ⟨.main, "赤石脂", [
      ⟨.name, "", "", "赤石脂", "赤石脂　"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "養", "心氣", "主養心氣，"⟩,
      ⟨.indication, "", "", "下利赤白", "下利赤白，"⟩,
      ⟨.indication, "", "", "小便利及癰、疽、瘡、痔", "小便利及癰、疽、瘡、痔。"⟩,
      ⟨.effect, "久服", "補", "髓", "久服補髓，"⟩,
      ⟨.effect, "久服", "益", "智", "益智，"⟩,
      ⟨.effect, "久服", "", "不饑", "不饑，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身，"⟩,
      ⟨.effect, "久服", "延", "年", "延年。"⟩,
      ⟨.habitat, "", "", "山谷中", "生山谷中。"⟩]⟩,
    []⟩,
  ⟨106, 357, "一〇六", "黃石脂",
    "黃石脂　味甘，平，無毒。主養脾氣，大人、小兒泄利，腸澼，下膿血，除黃疸。久服輕身，延年。生山谷中。",
    ⟨.main, "黃石脂", [
      ⟨.name, "", "", "黃石脂", "黃石脂　"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "養", "脾氣", "主養脾氣，"⟩,
      ⟨.indication, "", "", "大人、小兒泄利", "大人、小兒泄利，"⟩,
      ⟨.indication, "", "", "腸澼", "腸澼，"⟩,
      ⟨.uncertain, "", "", "下膿血", "下膿血，"⟩,
      ⟨.effect, "", "除", "黃疸", "除黃疸。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "延", "年", "延年。"⟩,
      ⟨.habitat, "", "", "山谷中", "生山谷中。"⟩]⟩,
    []⟩,
  ⟨107, 360, "一〇七", "白石脂",
    "白石脂　味甘，平，無毒。主養肺氣，補骨髓，排癰、疽、瘡、痔。久服不饑，輕身，長年。生山谷中。",
    ⟨.main, "白石脂", [
      ⟨.name, "", "", "白石脂", "白石脂　"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "養", "肺氣", "主養肺氣，"⟩,
      ⟨.effect, "", "補", "骨髓", "補骨髓，"⟩,
      ⟨.effect, "", "排", "癰、疽、瘡、痔", "排癰、疽、瘡、痔。"⟩,
      ⟨.effect, "久服", "", "不饑", "久服不饑，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身，"⟩,
      ⟨.effect, "久服", "長", "年", "長年。"⟩,
      ⟨.habitat, "", "", "山谷中", "生山谷中。"⟩]⟩,
    []⟩,
  ⟨108, 363, "一〇八", "黑石脂",
    "黑石脂　一名石涅，一名石墨。味甘，平，無毒。主養腎氣，強陰，治陰蝕瘡，止腸澼，泄利。久服益氣，不饑，延年。生山谷中。",
    ⟨.main, "黑石脂", [
      ⟨.name, "", "", "黑石脂", "黑石脂　"⟩,
      ⟨.alias, "", "", "石涅", "一名石涅，"⟩,
      ⟨.alias, "", "", "石墨", "一名石墨。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "養", "腎氣", "主養腎氣，"⟩,
      ⟨.effect, "", "強", "陰", "強陰，"⟩,
      ⟨.indication, "", "", "陰蝕瘡", "治陰蝕瘡，"⟩,
      ⟨.effect, "", "止", "腸澼", "止腸澼，"⟩,
      ⟨.indication, "", "", "泄利", "泄利。"⟩,
      ⟨.effect, "久服", "益", "氣", "久服益氣，"⟩,
      ⟨.effect, "久服", "", "不饑", "不饑，"⟩,
      ⟨.effect, "久服", "延", "年", "延年。"⟩,
      ⟨.habitat, "", "", "山谷中", "生山谷中。"⟩]⟩,
    []⟩,
  ⟨109, 366, "一〇九", "白青",
    "白青　味甘，平，無毒。主明目，利九竅，耳聾，心下邪氣，令人吐，殺諸毒，三蟲。久服通神明，輕身，延年，不老。生山谷。",
    ⟨.main, "白青", [
      ⟨.name, "", "", "白青", "白青　"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "明", "目", "主明目，"⟩,
      ⟨.effect, "", "利", "九竅", "利九竅，"⟩,
      ⟨.indication, "", "", "耳聾", "耳聾，"⟩,
      ⟨.indication, "", "", "心下邪氣", "心下邪氣，"⟩,
      ⟨.effect, "", "令人", "吐", "令人吐，"⟩,
      ⟨.effect, "", "殺", "諸毒", "殺諸毒，"⟩,
      ⟨.indication, "", "", "三蟲", "三蟲。"⟩,
      ⟨.effect, "久服", "通", "神明", "久服通神明，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身，"⟩,
      ⟨.effect, "久服", "延", "年", "延年，"⟩,
      ⟨.effect, "久服", "", "不老", "不老。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨110, 369, "一一〇", "扁青",
    "扁青　味甘，平，無毒。治目痛，明目，折跌，癰腫，金瘡不瘳，破積聚，解毒氣，利精神。久服輕身，不老。生山谷。",
    ⟨.main, "扁青", [
      ⟨.name, "", "", "扁青", "扁青　"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "目痛", "治目痛，"⟩,
      ⟨.effect, "", "明", "目", "明目，"⟩,
      ⟨.indication, "", "", "折跌", "折跌，"⟩,
      ⟨.indication, "", "", "癰腫", "癰腫，"⟩,
      ⟨.indication, "", "", "金瘡不瘳", "金瘡不瘳，"⟩,
      ⟨.effect, "", "破", "積聚", "破積聚，"⟩,
      ⟨.effect, "", "解", "毒氣", "解毒氣，"⟩,
      ⟨.effect, "", "利", "精神", "利精神。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "", "不老", "不老。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩]

#guard rows.all Drug.wellFormed

theorem ordered : rows.map Drug.number = List.range' 90 21 ∧
    rows.map Drug.line = List.range' 309 21 3 := ⟨rfl, rfl⟩

theorem consistent : ∃ m, Fits rows m := ⟨_, compatible rows⟩

theorem grainRecorded1 : has rows ⟨100, .main, "禹餘糧", .alias, "", "", "白餘糧"⟩ = true := by decide

theorem grainRecorded1InModel : ∀ m, Fits rows m → m ⟨100, .main, "禹餘糧", .alias, "", "", "白餘糧"⟩ :=
  entails rows _ grainRecorded1

theorem grainRecorded2 : has rows ⟨100, .main, "禹餘糧", .nature, "", "", "寒"⟩ = true := by decide

theorem grainRecorded2InModel : ∀ m, Fits rows m → m ⟨100, .main, "禹餘糧", .nature, "", "", "寒"⟩ :=
  entails rows _ grainRecorded2

theorem grainRecorded3 : has rows ⟨101, .main, "太一餘糧", .alias, "", "", "石腦"⟩ = true := by decide

theorem grainRecorded3InModel : ∀ m, Fits rows m → m ⟨101, .main, "太一餘糧", .alias, "", "", "石腦"⟩ :=
  entails rows _ grainRecorded3

theorem grainRecorded4 : has rows ⟨101, .main, "太一餘糧", .nature, "", "", "平"⟩ = true := by decide

theorem grainRecorded4InModel : ∀ m, Fits rows m → m ⟨101, .main, "太一餘糧", .nature, "", "", "平"⟩ :=
  entails rows _ grainRecorded4

theorem grainMissing1 : has rows ⟨101, .main, "太一餘糧", .alias, "", "", "白餘糧"⟩ = false := by decide

theorem grainOpen1 :
    (∃ m, Fits rows m ∧ m ⟨101, .main, "太一餘糧", .alias, "", "", "白餘糧"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨101, .main, "太一餘糧", .alias, "", "", "白餘糧"⟩) :=
  blocked rows _ grainMissing1

theorem grainMissing2 : has rows ⟨100, .main, "禹餘糧", .nature, "", "", "平"⟩ = false := by decide

theorem grainOpen2 :
    (∃ m, Fits rows m ∧ m ⟨100, .main, "禹餘糧", .nature, "", "", "平"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨100, .main, "禹餘糧", .nature, "", "", "平"⟩) :=
  blocked rows _ grainMissing2

theorem colourRecorded1 : has rows ⟨104, .main, "青石脂", .effect, "", "養", "肝膽氣"⟩ = true := by decide

theorem colourRecorded1InModel : ∀ m, Fits rows m → m ⟨104, .main, "青石脂", .effect, "", "養", "肝膽氣"⟩ :=
  entails rows _ colourRecorded1

theorem colourRecorded2 : has rows ⟨105, .main, "赤石脂", .effect, "", "養", "心氣"⟩ = true := by decide

theorem colourRecorded2InModel : ∀ m, Fits rows m → m ⟨105, .main, "赤石脂", .effect, "", "養", "心氣"⟩ :=
  entails rows _ colourRecorded2

theorem colourRecorded3 : has rows ⟨106, .main, "黃石脂", .effect, "", "養", "脾氣"⟩ = true := by decide

theorem colourRecorded3InModel : ∀ m, Fits rows m → m ⟨106, .main, "黃石脂", .effect, "", "養", "脾氣"⟩ :=
  entails rows _ colourRecorded3

theorem colourRecorded4 : has rows ⟨107, .main, "白石脂", .effect, "", "養", "肺氣"⟩ = true := by decide

theorem colourRecorded4InModel : ∀ m, Fits rows m → m ⟨107, .main, "白石脂", .effect, "", "養", "肺氣"⟩ :=
  entails rows _ colourRecorded4

theorem colourRecorded5 : has rows ⟨108, .main, "黑石脂", .effect, "", "養", "腎氣"⟩ = true := by decide

theorem colourRecorded5InModel : ∀ m, Fits rows m → m ⟨108, .main, "黑石脂", .effect, "", "養", "腎氣"⟩ :=
  entails rows _ colourRecorded5

theorem colourMissing1 : has rows ⟨105, .main, "赤石脂", .effect, "", "養", "肝膽氣"⟩ = false := by decide

theorem colourOpen1 :
    (∃ m, Fits rows m ∧ m ⟨105, .main, "赤石脂", .effect, "", "養", "肝膽氣"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨105, .main, "赤石脂", .effect, "", "養", "肝膽氣"⟩) :=
  blocked rows _ colourMissing1

theorem crystalRecorded1 : has rows ⟨102, .added, "赤石英", .taste, "", "", "苦"⟩ = true := by decide

theorem crystalRecorded1InModel : ∀ m, Fits rows m → m ⟨102, .added, "赤石英", .taste, "", "", "苦"⟩ :=
  entails rows _ crystalRecorded1

theorem crystalRecorded2 : has rows ⟨105, .main, "赤石脂", .taste, "", "", "甘"⟩ = true := by decide

theorem crystalRecorded2InModel : ∀ m, Fits rows m → m ⟨105, .main, "赤石脂", .taste, "", "", "甘"⟩ :=
  entails rows _ crystalRecorded2

theorem crystalMissing1 : has rows ⟨102, .main, "白石英", .taste, "", "", "苦"⟩ = false := by decide

theorem crystalOpen1 :
    (∃ m, Fits rows m ∧ m ⟨102, .main, "白石英", .taste, "", "", "苦"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨102, .main, "白石英", .taste, "", "", "苦"⟩) :=
  blocked rows _ crystalMissing1

theorem crystalMissing2 : has rows ⟨105, .main, "赤石脂", .taste, "", "", "苦"⟩ = false := by decide

theorem crystalOpen2 :
    (∃ m, Fits rows m ∧ m ⟨105, .main, "赤石脂", .taste, "", "", "苦"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨105, .main, "赤石脂", .taste, "", "", "苦"⟩) :=
  blocked rows _ crystalMissing2

def findings : List Finding := [
  table "BC090" rows [``consistent, ``ordered]
    "保留石钟乳题文异形。青、赤、黄、白、黑石脂各按原号。第 102 条赤泽有光至补心气就近接赤石英。矿物变化语句按原述列项。",
  { id := "BC090.grain"
    question := "禹余粮、太一余粮相邻且同有余粮二字，能否合读？"
    evidence := [⟨"BC090", 340, "一名白餘糧。味甘，寒"⟩, ⟨"BC090", 343, "一名石腦。味甘，平"⟩]
    premises := ["逐条核对别名和性。"]
    result := "前者寒，又名白余粮。后者平，又名石脑。跨条套用别名与性均欠依据。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``grainRecorded1InModel, ``grainRecorded1, ``grainRecorded2InModel, ``grainRecorded2, ``grainRecorded3InModel, ``grainRecorded3, ``grainRecorded4InModel, ``grainRecorded4, ``grainOpen1, ``grainMissing1, ``grainOpen2, ``grainMissing2]
    data := Json.obj [("check1", checkClaim rows ⟨100, .main, "禹餘糧", .alias, "", "", "白餘糧"⟩), ("check2", checkClaim rows ⟨100, .main, "禹餘糧", .nature, "", "", "寒"⟩), ("check3", checkClaim rows ⟨101, .main, "太一餘糧", .alias, "", "", "石腦"⟩), ("check4", checkClaim rows ⟨101, .main, "太一餘糧", .nature, "", "", "平"⟩), ("check5", checkClaim rows ⟨101, .main, "太一餘糧", .alias, "", "", "白餘糧"⟩), ("check6", checkClaim rows ⟨100, .main, "禹餘糧", .nature, "", "", "平"⟩)] },
  { id := "BC090.colour"
    question := "同为甘平，五色石脂是否都列养肝胆气？"
    evidence := [⟨"BC090", 352, "青石脂　味甘，平，無毒。主養肝膽氣，治黃疸，泄利，腸澼及疽、痔、惡瘡。久服補髓，益氣，不饑，延年。生山谷中。"⟩, ⟨"BC090", 355, "赤石脂　味甘，平，無毒。主養心氣，下利赤白，小便利及癰、疽、瘡、痔。久服補髓，益智，不饑，輕身，延年。生山谷中。"⟩, ⟨"BC090", 358, "黃石脂　味甘，平，無毒。主養脾氣，大人、小兒泄利，腸澼，下膿血，除黃疸。久服輕身，延年。生山谷中。"⟩, ⟨"BC090", 361, "白石脂　味甘，平，無毒。主養肺氣，補骨髓，排癰、疽、瘡、痔。久服不饑，輕身，長年。生山谷中。"⟩, ⟨"BC090", 364, "黑石脂　一名石涅，一名石墨。味甘，平，無毒。主養腎氣，強陰，治陰蝕瘡，止腸澼，泄利。久服益氣，不饑，延年。生山谷中。"⟩]
    premises := ["养字后的对象按各条原文，不从色名推定。"]
    result := "第 104 至 108 条依次列肝胆气、心气、脾气、肺气、肾气。赤石脂不能据此加上养肝胆气。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``colourRecorded1InModel, ``colourRecorded1, ``colourRecorded2InModel, ``colourRecorded2, ``colourRecorded3InModel, ``colourRecorded3, ``colourRecorded4InModel, ``colourRecorded4, ``colourRecorded5InModel, ``colourRecorded5, ``colourOpen1, ``colourMissing1]
    data := Json.obj [("check1", checkClaim rows ⟨104, .main, "青石脂", .effect, "", "養", "肝膽氣"⟩), ("check2", checkClaim rows ⟨105, .main, "赤石脂", .effect, "", "養", "心氣"⟩), ("check3", checkClaim rows ⟨106, .main, "黃石脂", .effect, "", "養", "脾氣"⟩), ("check4", checkClaim rows ⟨107, .main, "白石脂", .effect, "", "養", "肺氣"⟩), ("check5", checkClaim rows ⟨108, .main, "黑石脂", .effect, "", "養", "腎氣"⟩), ("check6", checkClaim rows ⟨105, .main, "赤石脂", .effect, "", "養", "肝膽氣"⟩)] },
  { id := "BC090.crystal"
    question := "白石英条内的赤石英和赤石脂可以共享味的记录吗？"
    evidence := [⟨"BC090", 346, "赤澤有光，味苦，補心氣"⟩, ⟨"BC090", 355, "赤石脂　味甘"⟩]
    premises := ["按附名就近读，不以赤字合并不同矿物。"]
    result := "赤石英暂记苦，赤石脂记甘。白石英主条不承接赤石英的苦。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``crystalRecorded1InModel, ``crystalRecorded1, ``crystalRecorded2InModel, ``crystalRecorded2, ``crystalOpen1, ``crystalMissing1, ``crystalOpen2, ``crystalMissing2]
    data := Json.obj [("check1", checkClaim rows ⟨102, .added, "赤石英", .taste, "", "", "苦"⟩), ("check2", checkClaim rows ⟨105, .main, "赤石脂", .taste, "", "", "甘"⟩), ("check3", checkClaim rows ⟨102, .main, "白石英", .taste, "", "", "苦"⟩), ("check4", checkClaim rows ⟨105, .main, "赤石脂", .taste, "", "", "苦"⟩)] }]

end MedicalHarness.Studies.BC090
