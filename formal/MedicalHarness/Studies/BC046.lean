import MedicalHarness.Studies.BCCore

namespace MedicalHarness.Studies.BC046
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.MateriaMedica
open MedicalHarness.Studies.BCCore

def rows : List Drug := [
  ⟨46, 177, "四十六", "蒲黃",
    "蒲黃　味甘，平，無毒。治心腹膀胱寒熱，利小便，止血，消瘀血。久服輕身，益氣力，延年，神仙。生池澤。",
    ⟨.main, "蒲黃", [
      ⟨.name, "", "", "蒲黃", "蒲黃　"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "心腹膀胱寒熱", "治心腹膀胱寒熱，"⟩,
      ⟨.effect, "", "利", "小便", "利小便，"⟩,
      ⟨.effect, "", "止", "血", "止血，"⟩,
      ⟨.effect, "", "消", "瘀血", "消瘀血。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "益", "氣力", "益氣力，"⟩,
      ⟨.effect, "久服", "延", "年", "延年，"⟩,
      ⟨.effect, "久服", "", "神仙", "神仙。"⟩,
      ⟨.habitat, "", "", "池澤", "生池澤。"⟩]⟩,
    []⟩,
  ⟨47, 180, "四十七", "香蒲",
    "香蒲　一名睢。味甘，平，無毒。治五臟心下邪氣，口中爛臭，堅齒，明目，聰耳，久服輕身，耐老。生南海池澤。",
    ⟨.main, "香蒲", [
      ⟨.name, "", "", "香蒲", "香蒲　"⟩,
      ⟨.alias, "", "", "睢", "一名睢。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "五臟心下邪氣", "治五臟心下邪氣，"⟩,
      ⟨.indication, "", "", "口中爛臭", "口中爛臭，"⟩,
      ⟨.effect, "", "堅", "齒", "堅齒，"⟩,
      ⟨.effect, "", "明", "目", "明目，"⟩,
      ⟨.effect, "", "聰", "耳", "聰耳，"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "", "耐老", "耐老。"⟩,
      ⟨.habitat, "", "", "南海池澤", "生南海池澤。"⟩]⟩,
    []⟩,
  ⟨48, 183, "四十八", "續斷",
    "續斷　一名龍豆，一名屬折。味苦，微溫，無毒。治傷寒，補不足，金瘡，癰傷，折跌，續筋骨，婦人乳難，崩中，漏血，久服益氣力。生山谷。",
    ⟨.main, "續斷", [
      ⟨.name, "", "", "續斷", "續斷　"⟩,
      ⟨.alias, "", "", "龍豆", "一名龍豆，"⟩,
      ⟨.alias, "", "", "屬折", "一名屬折。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "微溫", "微溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "傷寒", "治傷寒，"⟩,
      ⟨.effect, "", "補", "不足", "補不足，"⟩,
      ⟨.indication, "", "", "金瘡", "金瘡，"⟩,
      ⟨.indication, "", "", "癰傷", "癰傷，"⟩,
      ⟨.indication, "", "", "折跌", "折跌，"⟩,
      ⟨.effect, "", "續", "筋骨", "續筋骨，"⟩,
      ⟨.indication, "", "", "婦人乳難", "婦人乳難，"⟩,
      ⟨.indication, "", "", "崩中", "崩中，"⟩,
      ⟨.indication, "", "", "漏血", "漏血，"⟩,
      ⟨.effect, "久服", "益", "氣力", "久服益氣力。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨49, 186, "四十九", "漏蘆",
    "漏蘆　一名野蘭。味苦，寒，無毒。治皮膚熱，惡瘡，疽，痔，濕痹，下乳汁。久服輕身，益氣，耳目聰明，不老，延年。生山谷。",
    ⟨.main, "漏蘆", [
      ⟨.name, "", "", "漏蘆", "漏蘆　"⟩,
      ⟨.alias, "", "", "野蘭", "一名野蘭。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "皮膚熱", "治皮膚熱，"⟩,
      ⟨.indication, "", "", "惡瘡", "惡瘡，"⟩,
      ⟨.indication, "", "", "疽", "疽，"⟩,
      ⟨.indication, "", "", "痔", "痔，"⟩,
      ⟨.indication, "", "", "濕痹", "濕痹，"⟩,
      ⟨.effect, "", "下", "乳汁", "下乳汁。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "益", "氣", "益氣，"⟩,
      ⟨.effect, "久服", "", "耳目聰明", "耳目聰明，"⟩,
      ⟨.effect, "久服", "", "不老", "不老，"⟩,
      ⟨.effect, "久服", "延", "年", "延年。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨50, 189, "五十", "天名精",
    "天名精　一名麥句薑，一名蝦蟆藍，一名豕首。味甘，寒，無毒。治瘀血，血瘕欲死，下血，止血，利小便，除小蟲，去痹，除胸中結熱，止煩渴。久服輕身，耐老。生平原，川澤。",
    ⟨.main, "天名精", [
      ⟨.name, "", "", "天名精", "天名精　"⟩,
      ⟨.alias, "", "", "麥句薑", "一名麥句薑，"⟩,
      ⟨.alias, "", "", "蝦蟆藍", "一名蝦蟆藍，"⟩,
      ⟨.alias, "", "", "豕首", "一名豕首。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "瘀血", "治瘀血，"⟩,
      ⟨.indication, "", "", "血瘕欲死", "血瘕欲死，"⟩,
      ⟨.uncertain, "", "", "下血", "下血，"⟩,
      ⟨.effect, "", "止", "血", "止血，"⟩,
      ⟨.effect, "", "利", "小便", "利小便，"⟩,
      ⟨.effect, "", "除", "小蟲", "除小蟲，"⟩,
      ⟨.effect, "", "去", "痹", "去痹，"⟩,
      ⟨.effect, "", "除", "胸中結熱", "除胸中結熱，"⟩,
      ⟨.effect, "", "止", "煩渴", "止煩渴。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "", "耐老", "耐老。"⟩,
      ⟨.habitat, "", "", "平原", "生平原，"⟩,
      ⟨.habitat, "", "", "川澤", "川澤。"⟩]⟩,
    []⟩,
  ⟨51, 192, "五十一", "決明子",
    "決明子　味鹹，平，無毒。治青盲，目淫膚，赤白膜，眼赤痛，淚出。久服益精光，輕身。生川澤。",
    ⟨.main, "決明子", [
      ⟨.name, "", "", "決明子", "決明子　"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "青盲", "治青盲，"⟩,
      ⟨.indication, "", "", "目淫膚", "目淫膚，"⟩,
      ⟨.indication, "", "", "赤白膜", "赤白膜，"⟩,
      ⟨.indication, "", "", "眼赤痛", "眼赤痛，"⟩,
      ⟨.indication, "", "", "淚出", "淚出。"⟩,
      ⟨.effect, "久服", "益", "精光", "久服益精光，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身。"⟩,
      ⟨.habitat, "", "", "川澤", "生川澤。"⟩]⟩,
    []⟩,
  ⟨52, 195, "五十二", "飛廉",
    "飛廉　一名飛輕。味苦，平，無毒。治骨節熱，脛重酸疼。久服令人身輕。生川澤。",
    ⟨.main, "飛廉", [
      ⟨.name, "", "", "飛廉", "飛廉　"⟩,
      ⟨.alias, "", "", "飛輕", "一名飛輕。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "骨節熱", "治骨節熱，"⟩,
      ⟨.indication, "", "", "脛重酸疼", "脛重酸疼。"⟩,
      ⟨.effect, "久服", "令人", "身輕", "久服令人身輕。"⟩,
      ⟨.habitat, "", "", "川澤", "生川澤。"⟩]⟩,
    []⟩,
  ⟨53, 198, "五十三", "旋花",
    "旋花　一名筋根花，一名金沸。味甘，溫，無毒。主益氣，去面䵟黑，色媚好。其根，味辛，治腹中寒熱邪氣，利小便。久服不饑，輕身。生平澤。",
    ⟨.main, "旋花", [
      ⟨.name, "", "", "旋花", "旋花　"⟩,
      ⟨.alias, "", "", "筋根花", "一名筋根花，"⟩,
      ⟨.alias, "", "", "金沸", "一名金沸。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "益", "氣", "主益氣，"⟩,
      ⟨.effect, "", "去", "面䵟黑", "去面䵟黑，"⟩,
      ⟨.effect, "", "", "色媚好", "色媚好。"⟩]⟩,
    [⟨.part, "其根", [
      ⟨.name, "", "", "其根", "其根，"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.indication, "", "", "腹中寒熱邪氣", "治腹中寒熱邪氣，"⟩,
      ⟨.effect, "", "利", "小便", "利小便。"⟩,
      ⟨.effect, "久服", "", "不饑", "久服不饑，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身。"⟩]⟩,
    ⟨.context, "旋花", [
      ⟨.habitat, "", "", "平澤", "生平澤。"⟩]⟩]⟩,
  ⟨54, 201, "五十四", "蘭草",
    "蘭草　一名水香。味辛，平，無毒。主利水道，殺蠱毒，辟不祥。久服益氣，輕身，不老，通神明。生池澤。",
    ⟨.main, "蘭草", [
      ⟨.name, "", "", "蘭草", "蘭草　"⟩,
      ⟨.alias, "", "", "水香", "一名水香。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "利", "水道", "主利水道，"⟩,
      ⟨.effect, "", "殺", "蠱毒", "殺蠱毒，"⟩,
      ⟨.effect, "", "辟", "不祥", "辟不祥。"⟩,
      ⟨.effect, "久服", "益", "氣", "久服益氣，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身，"⟩,
      ⟨.effect, "久服", "", "不老", "不老，"⟩,
      ⟨.effect, "久服", "通", "神明", "通神明。"⟩,
      ⟨.habitat, "", "", "池澤", "生池澤。"⟩]⟩,
    []⟩,
  ⟨55, 204, "五十五", "蛇床子",
    "蛇床子　一名蛇粟，一名蛇米。味苦，平，無毒。治婦人陰中腫痛，男子陰痿，濕癢，除痹氣，利關節，癲癇，惡瘡。久服輕身。生川谷及田野。",
    ⟨.main, "蛇床子", [
      ⟨.name, "", "", "蛇床子", "蛇床子　"⟩,
      ⟨.alias, "", "", "蛇粟", "一名蛇粟，"⟩,
      ⟨.alias, "", "", "蛇米", "一名蛇米。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "婦人陰中腫痛", "治婦人陰中腫痛，"⟩,
      ⟨.indication, "", "", "男子陰痿", "男子陰痿，"⟩,
      ⟨.indication, "", "", "濕癢", "濕癢，"⟩,
      ⟨.effect, "", "除", "痹氣", "除痹氣，"⟩,
      ⟨.effect, "", "利", "關節", "利關節，"⟩,
      ⟨.indication, "", "", "癲癇", "癲癇，"⟩,
      ⟨.indication, "", "", "惡瘡", "惡瘡。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身。"⟩,
      ⟨.habitat, "", "", "川谷及田野", "生川谷及田野。"⟩]⟩,
    []⟩,
  ⟨56, 207, "五十六", "地膚子",
    "地膚子　一名地葵。味苦，寒，無毒。治膀胱熱，利小便，補中，益精氣。久服耳目聰明，輕身，耐老。生平澤及田野。",
    ⟨.main, "地膚子", [
      ⟨.name, "", "", "地膚子", "地膚子　"⟩,
      ⟨.alias, "", "", "地葵", "一名地葵。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "膀胱熱", "治膀胱熱，"⟩,
      ⟨.effect, "", "利", "小便", "利小便，"⟩,
      ⟨.effect, "", "補", "中", "補中，"⟩,
      ⟨.effect, "", "益", "精氣", "益精氣。"⟩,
      ⟨.effect, "久服", "", "耳目聰明", "久服耳目聰明，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身，"⟩,
      ⟨.effect, "久服", "", "耐老", "耐老。"⟩,
      ⟨.habitat, "", "", "平澤及田野", "生平澤及田野。"⟩]⟩,
    []⟩,
  ⟨57, 210, "五十七", "景天",
    "景天　一名戒火，一名水母花，一名慎火。味苦，平，無毒。治大熱，火瘡，身熱，煩，邪惡氣。花，主女人漏下赤白，輕身，明目。生川谷。",
    ⟨.main, "景天", [
      ⟨.name, "", "", "景天", "景天　"⟩,
      ⟨.alias, "", "", "戒火", "一名戒火，"⟩,
      ⟨.alias, "", "", "水母花", "一名水母花，"⟩,
      ⟨.alias, "", "", "慎火", "一名慎火。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "大熱", "治大熱，"⟩,
      ⟨.indication, "", "", "火瘡", "火瘡，"⟩,
      ⟨.indication, "", "", "身熱", "身熱，"⟩,
      ⟨.indication, "", "", "煩", "煩，"⟩,
      ⟨.indication, "", "", "邪惡氣", "邪惡氣。"⟩]⟩,
    [⟨.part, "花", [
      ⟨.name, "", "", "花", "花，"⟩,
      ⟨.indication, "", "", "女人漏下赤白", "主女人漏下赤白，"⟩,
      ⟨.effect, "", "", "輕身", "輕身，"⟩,
      ⟨.effect, "", "明", "目", "明目。"⟩]⟩,
    ⟨.context, "景天", [
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩]⟩,
  ⟨58, 213, "五十八", "茵陳蒿",
    "茵陳蒿　味苦，平，無毒。治風濕寒熱邪氣，熱結、黃疸。久服輕身，益氣，耐老。生丘陵、坡岸上。",
    ⟨.main, "茵陳蒿", [
      ⟨.name, "", "", "茵陳蒿", "茵陳蒿　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "風濕寒熱邪氣", "治風濕寒熱邪氣，"⟩,
      ⟨.indication, "", "", "熱結、黃疸", "熱結、黃疸。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "益", "氣", "益氣，"⟩,
      ⟨.effect, "久服", "", "耐老", "耐老。"⟩,
      ⟨.habitat, "", "", "丘陵、坡岸上", "生丘陵、坡岸上。"⟩]⟩,
    []⟩,
  ⟨59, 216, "五十九", "杜若",
    "杜若　一名杜蘅。味辛，微溫，無毒。治胸脅下逆氣，溫中，風入腦戶，頭腫痛，多涕，淚出。久服益精，明目，輕身。生川澤。",
    ⟨.main, "杜若", [
      ⟨.name, "", "", "杜若", "杜若　"⟩,
      ⟨.alias, "", "", "杜蘅", "一名杜蘅。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "微溫", "微溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "胸脅下逆氣", "治胸脅下逆氣，"⟩,
      ⟨.effect, "", "溫", "中", "溫中，"⟩,
      ⟨.indication, "", "", "風入腦戶", "風入腦戶，"⟩,
      ⟨.indication, "", "", "頭腫痛", "頭腫痛，"⟩,
      ⟨.indication, "", "", "多涕", "多涕，"⟩,
      ⟨.indication, "", "", "淚出", "淚出。"⟩,
      ⟨.effect, "久服", "益", "精", "久服益精，"⟩,
      ⟨.effect, "久服", "明", "目", "明目，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身。"⟩,
      ⟨.habitat, "", "", "川澤", "生川澤。"⟩]⟩,
    []⟩,
  ⟨60, 219, "六十", "徐長卿",
    "徐長卿　一名鬼督郵。味辛，溫，無毒。治鬼物百精，蠱毒，疫疾，邪惡氣，溫瘧，久服強悍，輕身。生山谷。",
    ⟨.main, "徐長卿", [
      ⟨.name, "", "", "徐長卿", "徐長卿　"⟩,
      ⟨.alias, "", "", "鬼督郵", "一名鬼督郵。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "鬼物百精", "治鬼物百精，"⟩,
      ⟨.indication, "", "", "蠱毒", "蠱毒，"⟩,
      ⟨.indication, "", "", "疫疾", "疫疾，"⟩,
      ⟨.indication, "", "", "邪惡氣", "邪惡氣，"⟩,
      ⟨.indication, "", "", "溫瘧", "溫瘧，"⟩,
      ⟨.effect, "久服", "", "強悍", "久服強悍，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨61, 222, "六十一", "石龍蒭",
    "石龍蒭　一名龍鬚，一名草續斷，一名龍珠。味苦，微寒，無毒。治心腹邪氣，小便不利，淋閉，風濕，鬼疰，惡毒。久服補虛羸，輕身，耳目聰明，延年。生山谷濕地。",
    ⟨.main, "石龍蒭", [
      ⟨.name, "", "", "石龍蒭", "石龍蒭　"⟩,
      ⟨.alias, "", "", "龍鬚", "一名龍鬚，"⟩,
      ⟨.alias, "", "", "草續斷", "一名草續斷，"⟩,
      ⟨.alias, "", "", "龍珠", "一名龍珠。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "微寒", "微寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "心腹邪氣", "治心腹邪氣，"⟩,
      ⟨.indication, "", "", "小便不利", "小便不利，"⟩,
      ⟨.indication, "", "", "淋閉", "淋閉，"⟩,
      ⟨.indication, "", "", "風濕", "風濕，"⟩,
      ⟨.indication, "", "", "鬼疰", "鬼疰，"⟩,
      ⟨.indication, "", "", "惡毒", "惡毒。"⟩,
      ⟨.effect, "久服", "補", "虛羸", "久服補虛羸，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身，"⟩,
      ⟨.effect, "久服", "", "耳目聰明", "耳目聰明，"⟩,
      ⟨.effect, "久服", "延", "年", "延年。"⟩,
      ⟨.habitat, "", "", "山谷濕地", "生山谷濕地。"⟩]⟩,
    []⟩,
  ⟨62, 225, "六十二", "王不留行",
    "王不留行　味苦，平，無毒。治金瘡，止血，逐痛，出刺，除風痹，內寒。久服輕身，耐老，增壽。生山谷。",
    ⟨.main, "王不留行", [
      ⟨.name, "", "", "王不留行", "王不留行　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "金瘡", "治金瘡，"⟩,
      ⟨.effect, "", "止", "血", "止血，"⟩,
      ⟨.effect, "", "逐", "痛", "逐痛，"⟩,
      ⟨.effect, "", "出", "刺", "出刺，"⟩,
      ⟨.effect, "", "除", "風痹", "除風痹，"⟩,
      ⟨.indication, "", "", "內寒", "內寒。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "", "耐老", "耐老，"⟩,
      ⟨.effect, "久服", "增", "壽", "增壽。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨63, 228, "六十三", "升麻",
    "升麻　一名周麻。味甘、苦，平，無毒。主解百毒，殺百精、老物殃鬼，辟溫疫，瘴氣、邪氣，蠱毒。外服不夭。生山谷。",
    ⟨.main, "升麻", [
      ⟨.name, "", "", "升麻", "升麻　"⟩,
      ⟨.alias, "", "", "周麻", "一名周麻。"⟩,
      ⟨.taste, "", "", "甘", "味甘、"⟩,
      ⟨.taste, "", "", "苦", "苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "解", "百毒", "主解百毒，"⟩,
      ⟨.effect, "", "殺", "百精、老物殃鬼", "殺百精、老物殃鬼，"⟩,
      ⟨.effect, "", "辟", "溫疫", "辟溫疫，"⟩,
      ⟨.indication, "", "", "瘴氣、邪氣", "瘴氣、邪氣，"⟩,
      ⟨.indication, "", "", "蠱毒", "蠱毒。"⟩,
      ⟨.effect, "外服", "", "不夭", "外服不夭。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩]

#guard rows.all Drug.wellFormed

theorem ordered : rows.map Drug.number = List.range' 46 18 ∧
    rows.map Drug.line = List.range' 177 18 3 := ⟨rfl, rfl⟩

theorem consistent : ∃ m, Fits rows m := ⟨_, compatible rows⟩

theorem rootRecorded1 : has rows ⟨53, .main, "旋花", .taste, "", "", "甘"⟩ = true := by decide

theorem rootRecorded1InModel : ∀ m, Fits rows m → m ⟨53, .main, "旋花", .taste, "", "", "甘"⟩ :=
  entails rows _ rootRecorded1

theorem rootRecorded2 : has rows ⟨53, .part, "其根", .taste, "", "", "辛"⟩ = true := by decide

theorem rootRecorded2InModel : ∀ m, Fits rows m → m ⟨53, .part, "其根", .taste, "", "", "辛"⟩ :=
  entails rows _ rootRecorded2

theorem rootRecorded3 : has rows ⟨53, .part, "其根", .indication, "", "", "腹中寒熱邪氣"⟩ = true := by decide

theorem rootRecorded3InModel : ∀ m, Fits rows m → m ⟨53, .part, "其根", .indication, "", "", "腹中寒熱邪氣"⟩ :=
  entails rows _ rootRecorded3

theorem rootRecorded4 : has rows ⟨53, .part, "其根", .effect, "", "利", "小便"⟩ = true := by decide

theorem rootRecorded4InModel : ∀ m, Fits rows m → m ⟨53, .part, "其根", .effect, "", "利", "小便"⟩ :=
  entails rows _ rootRecorded4

theorem rootMissing1 : has rows ⟨53, .main, "旋花", .effect, "", "利", "小便"⟩ = false := by decide

theorem rootOpen1 :
    (∃ m, Fits rows m ∧ m ⟨53, .main, "旋花", .effect, "", "利", "小便"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨53, .main, "旋花", .effect, "", "利", "小便"⟩) :=
  blocked rows _ rootMissing1

theorem rootMissing2 : has rows ⟨53, .main, "旋花", .taste, "", "", "辛"⟩ = false := by decide

theorem rootOpen2 :
    (∃ m, Fits rows m ∧ m ⟨53, .main, "旋花", .taste, "", "", "辛"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨53, .main, "旋花", .taste, "", "", "辛"⟩) :=
  blocked rows _ rootMissing2

theorem roleRecorded1 : has rows ⟨61, .main, "石龍蒭", .indication, "", "", "小便不利"⟩ = true := by decide

theorem roleRecorded1InModel : ∀ m, Fits rows m → m ⟨61, .main, "石龍蒭", .indication, "", "", "小便不利"⟩ :=
  entails rows _ roleRecorded1

theorem roleRecorded2 : has rows ⟨56, .main, "地膚子", .effect, "", "利", "小便"⟩ = true := by decide

theorem roleRecorded2InModel : ∀ m, Fits rows m → m ⟨56, .main, "地膚子", .effect, "", "利", "小便"⟩ :=
  entails rows _ roleRecorded2

theorem roleMissing1 : has rows ⟨61, .main, "石龍蒭", .effect, "", "利", "小便"⟩ = false := by decide

theorem roleOpen1 :
    (∃ m, Fits rows m ∧ m ⟨61, .main, "石龍蒭", .effect, "", "利", "小便"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨61, .main, "石龍蒭", .effect, "", "利", "小便"⟩) :=
  blocked rows _ roleMissing1

theorem roleMissing2 : has rows ⟨61, .main, "石龍蒭", .effect, "", "", "小便不利"⟩ = false := by decide

theorem roleOpen2 :
    (∃ m, Fits rows m ∧ m ⟨61, .main, "石龍蒭", .effect, "", "", "小便不利"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨61, .main, "石龍蒭", .effect, "", "", "小便不利"⟩) :=
  blocked rows _ roleMissing2

def findings : List Finding := [
  table "BC046" rows [``consistent, ``ordered]
    "旋花的久服句暂就近接其根，产地不分配给特定部位。景天另列花。升麻的甘、苦按并列读。",
  { id := "BC046.root"
    question := "旋花根的利小便能否直接写到旋花主药？"
    evidence := [⟨"BC046", 199, "其根，味辛，治腹中寒熱邪氣，利小便"⟩]
    premises := ["其根统领味辛至利小便。主名项和部位项分别检查。"]
    result := "主药味甘，根味辛。利小便和腹中寒热邪气均在根下，向主药转写缺少前提。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``rootRecorded1InModel, ``rootRecorded1, ``rootRecorded2InModel, ``rootRecorded2, ``rootRecorded3InModel, ``rootRecorded3, ``rootRecorded4InModel, ``rootRecorded4, ``rootOpen1, ``rootMissing1, ``rootOpen2, ``rootMissing2]
    data := Json.obj [("check1", checkClaim rows ⟨53, .main, "旋花", .taste, "", "", "甘"⟩), ("check2", checkClaim rows ⟨53, .part, "其根", .taste, "", "", "辛"⟩), ("check3", checkClaim rows ⟨53, .part, "其根", .indication, "", "", "腹中寒熱邪氣"⟩), ("check4", checkClaim rows ⟨53, .part, "其根", .effect, "", "利", "小便"⟩), ("check5", checkClaim rows ⟨53, .main, "旋花", .effect, "", "利", "小便"⟩), ("check6", checkClaim rows ⟨53, .main, "旋花", .taste, "", "", "辛"⟩)] },
  { id := "BC046.role"
    question := "治小便不利能推出本条明列利小便功效吗？"
    evidence := [⟨"BC046", 223, "治心腹邪氣，小便不利，淋閉"⟩, ⟨"BC046", 208, "治膀胱熱，利小便"⟩]
    premises := ["以治字领起的病证作主治。地肤子另有利小便的动作句。"]
    result := "石龙蒭的主治可查，改写为功效或把地肤子的动作转入本条均无直接依据。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``roleRecorded1InModel, ``roleRecorded1, ``roleRecorded2InModel, ``roleRecorded2, ``roleOpen1, ``roleMissing1, ``roleOpen2, ``roleMissing2]
    data := Json.obj [("check1", checkClaim rows ⟨61, .main, "石龍蒭", .indication, "", "", "小便不利"⟩), ("check2", checkClaim rows ⟨56, .main, "地膚子", .effect, "", "利", "小便"⟩), ("check3", checkClaim rows ⟨61, .main, "石龍蒭", .effect, "", "利", "小便"⟩), ("check4", checkClaim rows ⟨61, .main, "石龍蒭", .effect, "", "", "小便不利"⟩)] }]

end MedicalHarness.Studies.BC046
