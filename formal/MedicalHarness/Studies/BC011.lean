import MedicalHarness.Studies.BCCore

namespace MedicalHarness.Studies.BC011
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.MateriaMedica
open MedicalHarness.Studies.BCCore

def rows : List Drug := [
  ⟨11, 72, "十一", "女萎",
    "女萎　一名左⿰耳丐。一名玉竹。味甘，平，無毒。治中風暴熱，不能動搖，胅筋結肉，諸不足。久服去面黑䵟，好顏色，潤澤，輕身，不老。生川谷及丘陵。",
    ⟨.main, "女萎", [
      ⟨.name, "", "", "女萎", "女萎　"⟩,
      ⟨.alias, "", "", "左⿰耳丐", "一名左⿰耳丐。"⟩,
      ⟨.alias, "", "", "玉竹", "一名玉竹。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "中風暴熱", "治中風暴熱，"⟩,
      ⟨.indication, "", "", "不能動搖", "不能動搖，"⟩,
      ⟨.indication, "", "", "胅筋結肉", "胅筋結肉，"⟩,
      ⟨.indication, "", "", "諸不足", "諸不足。"⟩,
      ⟨.effect, "久服", "去", "面黑䵟", "久服去面黑䵟，"⟩,
      ⟨.effect, "久服", "", "好顏色", "好顏色，"⟩,
      ⟨.effect, "久服", "", "潤澤", "潤澤，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身，"⟩,
      ⟨.effect, "久服", "", "不老", "不老。"⟩,
      ⟨.habitat, "", "", "川谷及丘陵", "生川谷及丘陵。"⟩]⟩,
    []⟩,
  ⟨12, 75, "十二", "防葵",
    "防葵　一名梨蓋。味辛，寒，無毒。治疝瘕，腸泄，膀胱熱結，溺不下，欬逆，溫瘧，癲癇，驚邪，狂走。久服堅骨髓，益氣，輕身。生川谷。",
    ⟨.main, "防葵", [
      ⟨.name, "", "", "防葵", "防葵　"⟩,
      ⟨.alias, "", "", "梨蓋", "一名梨蓋。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "疝瘕", "治疝瘕，"⟩,
      ⟨.indication, "", "", "腸泄", "腸泄，"⟩,
      ⟨.indication, "", "", "膀胱熱結", "膀胱熱結，"⟩,
      ⟨.indication, "", "", "溺不下", "溺不下，"⟩,
      ⟨.indication, "", "", "欬逆", "欬逆，"⟩,
      ⟨.indication, "", "", "溫瘧", "溫瘧，"⟩,
      ⟨.indication, "", "", "癲癇", "癲癇，"⟩,
      ⟨.indication, "", "", "驚邪", "驚邪，"⟩,
      ⟨.indication, "", "", "狂走", "狂走。"⟩,
      ⟨.effect, "久服", "堅", "骨髓", "久服堅骨髓，"⟩,
      ⟨.effect, "久服", "益", "氣", "益氣，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨13, 78, "十三", "柴胡",
    "柴胡　一名地薰。味苦，平，無毒。治心腹，去腸胃中結氣，飲食積聚，寒熱邪氣，推陳致新。久服輕身，明目，益精。生川谷。",
    ⟨.main, "柴胡", [
      ⟨.name, "", "", "柴胡", "柴胡　"⟩,
      ⟨.alias, "", "", "地薰", "一名地薰。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "心腹", "治心腹，"⟩,
      ⟨.effect, "", "去", "腸胃中結氣", "去腸胃中結氣，"⟩,
      ⟨.indication, "", "", "飲食積聚", "飲食積聚，"⟩,
      ⟨.indication, "", "", "寒熱邪氣", "寒熱邪氣，"⟩,
      ⟨.effect, "", "", "推陳致新", "推陳致新。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "明", "目", "明目，"⟩,
      ⟨.effect, "久服", "益", "精", "益精。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨14, 81, "十四", "麥門冬",
    "麥門冬　秦名羊韭。齊名愛韭。楚名馬韭。越名羊韭。味甘，平，無毒。治心腹結氣。傷中，傷飽，胃絡脈絕，羸瘦，短氣，久服輕身，不老，不饑。生川谷及堤坂肥土石間久廢處。",
    ⟨.main, "麥門冬", [
      ⟨.name, "", "", "麥門冬", "麥門冬　"⟩,
      ⟨.alias, "秦", "", "羊韭", "秦名羊韭。"⟩,
      ⟨.alias, "齊", "", "愛韭", "齊名愛韭。"⟩,
      ⟨.alias, "楚", "", "馬韭", "楚名馬韭。"⟩,
      ⟨.alias, "越", "", "羊韭", "越名羊韭。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "心腹結氣", "治心腹結氣。"⟩,
      ⟨.indication, "", "", "傷中", "傷中，"⟩,
      ⟨.indication, "", "", "傷飽", "傷飽，"⟩,
      ⟨.indication, "", "", "胃絡脈絕", "胃絡脈絕，"⟩,
      ⟨.indication, "", "", "羸瘦", "羸瘦，"⟩,
      ⟨.indication, "", "", "短氣", "短氣，"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "", "不老", "不老，"⟩,
      ⟨.effect, "久服", "", "不饑", "不饑。"⟩,
      ⟨.habitat, "", "", "川谷及堤坂肥土石間久廢處", "生川谷及堤坂肥土石間久廢處。"⟩]⟩,
    []⟩,
  ⟨15, 84, "十五", "獨活",
    "獨活　一名羗活，一名羗青，一名護羗使者。味苦，平，無毒。治風寒所擊，金瘡，止痛，奔豚，癎，痙，女子疝瘕，久服輕身，耐老。生川谷。",
    ⟨.main, "獨活", [
      ⟨.name, "", "", "獨活", "獨活　"⟩,
      ⟨.alias, "", "", "羗活", "一名羗活，"⟩,
      ⟨.alias, "", "", "羗青", "一名羗青，"⟩,
      ⟨.alias, "", "", "護羗使者", "一名護羗使者。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "風寒所擊", "治風寒所擊，"⟩,
      ⟨.indication, "", "", "金瘡", "金瘡，"⟩,
      ⟨.effect, "", "止", "痛", "止痛，"⟩,
      ⟨.indication, "", "", "奔豚", "奔豚，"⟩,
      ⟨.indication, "", "", "癎", "癎，"⟩,
      ⟨.indication, "", "", "痙", "痙，"⟩,
      ⟨.indication, "", "", "女子疝瘕", "女子疝瘕，"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "", "耐老", "耐老。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨16, 87, "十六", "車前子",
    "車前子　一名當道。味甘，寒，無毒。治氣癃，止痛，利水道小便，除濕痹。久服輕身，耐老。生平澤、丘陵、阪道中。",
    ⟨.main, "車前子", [
      ⟨.name, "", "", "車前子", "車前子　"⟩,
      ⟨.alias, "", "", "當道", "一名當道。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "氣癃", "治氣癃，"⟩,
      ⟨.effect, "", "止", "痛", "止痛，"⟩,
      ⟨.effect, "", "利", "水道小便", "利水道小便，"⟩,
      ⟨.effect, "", "除", "濕痹", "除濕痹。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "", "耐老", "耐老。"⟩,
      ⟨.habitat, "", "", "平澤、丘陵、阪道中", "生平澤、丘陵、阪道中。"⟩]⟩,
    []⟩,
  ⟨17, 90, "十七", "木香",
    "木香　一名木蜜。味辛，溫，無毒，治邪氣，辟毒疫、溫鬼，強志，治淋露。久服不夢寤魘寐。生山谷。",
    ⟨.main, "木香", [
      ⟨.name, "", "", "木香", "木香　"⟩,
      ⟨.alias, "", "", "木蜜", "一名木蜜。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒，"⟩,
      ⟨.indication, "", "", "邪氣", "治邪氣，"⟩,
      ⟨.effect, "", "辟", "毒疫、溫鬼", "辟毒疫、溫鬼，"⟩,
      ⟨.effect, "", "強", "志", "強志，"⟩,
      ⟨.indication, "", "", "淋露", "治淋露。"⟩,
      ⟨.effect, "久服", "", "不夢寤魘寐", "久服不夢寤魘寐。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨18, 93, "十八", "薯蕷",
    "薯蕷　一名山芋，秦、楚名玉延，鄭、越名土藷，齊、趙名山羊。味甘，溫，無毒。治傷中，補虛羸，除寒熱邪氣，補中，益氣力，長肌肉。久服耳目聰明，輕身、不饑，延年。生山谷。",
    ⟨.main, "薯蕷", [
      ⟨.name, "", "", "薯蕷", "薯蕷　"⟩,
      ⟨.alias, "", "", "山芋", "一名山芋，"⟩,
      ⟨.alias, "秦、楚", "", "玉延", "秦、楚名玉延，"⟩,
      ⟨.alias, "鄭、越", "", "土藷", "鄭、越名土藷，"⟩,
      ⟨.alias, "齊、趙", "", "山羊", "齊、趙名山羊。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "傷中", "治傷中，"⟩,
      ⟨.effect, "", "補", "虛羸", "補虛羸，"⟩,
      ⟨.effect, "", "除", "寒熱邪氣", "除寒熱邪氣，"⟩,
      ⟨.effect, "", "補", "中", "補中，"⟩,
      ⟨.effect, "", "益", "氣力", "益氣力，"⟩,
      ⟨.effect, "", "長", "肌肉", "長肌肉。"⟩,
      ⟨.effect, "久服", "", "耳目聰明", "久服耳目聰明，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身、"⟩,
      ⟨.effect, "久服", "", "不饑", "不饑，"⟩,
      ⟨.effect, "久服", "延", "年", "延年。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨19, 96, "十九", "薏苡仁",
    "薏苡仁　一名解蠡。味甘，微寒，無毒。治筋急拘攣，不可屈伸，風濕痹，下氣。久服輕身，益氣。其根。下三蟲。生平澤及田野。",
    ⟨.main, "薏苡仁", [
      ⟨.name, "", "", "薏苡仁", "薏苡仁　"⟩,
      ⟨.alias, "", "", "解蠡", "一名解蠡。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "微寒", "微寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "筋急拘攣", "治筋急拘攣，"⟩,
      ⟨.indication, "", "", "不可屈伸", "不可屈伸，"⟩,
      ⟨.indication, "", "", "風濕痹", "風濕痹，"⟩,
      ⟨.effect, "", "下", "氣", "下氣。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "益", "氣", "益氣。"⟩]⟩,
    [⟨.part, "其根", [
      ⟨.name, "", "", "其根", "其根。"⟩,
      ⟨.effect, "", "下", "三蟲", "下三蟲。"⟩]⟩,
    ⟨.context, "薏苡仁", [
      ⟨.habitat, "", "", "平澤及田野", "生平澤及田野。"⟩]⟩]⟩,
  ⟨20, 99, "二十", "澤瀉",
    "澤瀉　一名水瀉，一名芒芋，一名鵠瀉。味甘，寒，無毒。治風寒濕痹，乳難，消水養五臟，益氣力，肥健。久服耳目聰明，不饑，延年，輕身，面生光，能行水上。生池澤。",
    ⟨.main, "澤瀉", [
      ⟨.name, "", "", "澤瀉", "澤瀉　"⟩,
      ⟨.alias, "", "", "水瀉", "一名水瀉，"⟩,
      ⟨.alias, "", "", "芒芋", "一名芒芋，"⟩,
      ⟨.alias, "", "", "鵠瀉", "一名鵠瀉。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "風寒濕痹", "治風寒濕痹，"⟩,
      ⟨.indication, "", "", "乳難", "乳難，"⟩,
      ⟨.effect, "", "", "消水養五臟", "消水養五臟，"⟩,
      ⟨.effect, "", "益", "氣力", "益氣力，"⟩,
      ⟨.effect, "", "", "肥健", "肥健。"⟩,
      ⟨.effect, "久服", "", "耳目聰明", "久服耳目聰明，"⟩,
      ⟨.effect, "久服", "", "不饑", "不饑，"⟩,
      ⟨.effect, "久服", "延", "年", "延年，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身，"⟩,
      ⟨.effect, "久服", "", "面生光", "面生光，"⟩,
      ⟨.effect, "久服", "", "能行水上", "能行水上。"⟩,
      ⟨.habitat, "", "", "池澤", "生池澤。"⟩]⟩,
    []⟩,
  ⟨21, 102, "二十一", "遠志",
    "遠志　一名棘菀，一名葽繞，一名細草。味苦，溫，無毒。治欬逆，傷中，補不足，除邪氣，利九竅，益智慧，耳目聰明，不忘，強志，倍力。久服輕身，不老。葉名小草。生川谷。",
    ⟨.main, "遠志", [
      ⟨.name, "", "", "遠志", "遠志　"⟩,
      ⟨.alias, "", "", "棘菀", "一名棘菀，"⟩,
      ⟨.alias, "", "", "葽繞", "一名葽繞，"⟩,
      ⟨.alias, "", "", "細草", "一名細草。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "欬逆", "治欬逆，"⟩,
      ⟨.indication, "", "", "傷中", "傷中，"⟩,
      ⟨.effect, "", "補", "不足", "補不足，"⟩,
      ⟨.effect, "", "除", "邪氣", "除邪氣，"⟩,
      ⟨.effect, "", "利", "九竅", "利九竅，"⟩,
      ⟨.effect, "", "益", "智慧", "益智慧，"⟩,
      ⟨.effect, "", "", "耳目聰明", "耳目聰明，"⟩,
      ⟨.effect, "", "", "不忘", "不忘，"⟩,
      ⟨.effect, "", "強", "志", "強志，"⟩,
      ⟨.effect, "", "倍", "力", "倍力。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "", "不老", "不老。"⟩]⟩,
    [⟨.part, "葉", [
      ⟨.name, "", "", "葉", "葉"⟩,
      ⟨.alias, "", "", "小草", "名小草。"⟩]⟩,
    ⟨.context, "遠志", [
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩]⟩,
  ⟨22, 105, "二十二", "龍膽",
    "龍膽　一名陵游。味苦，寒，無毒。治骨間寒熱，驚癇，邪氣，續絕傷，定五臟，殺蠱毒。久服益智，不忘，輕身，耐老。生山谷。",
    ⟨.main, "龍膽", [
      ⟨.name, "", "", "龍膽", "龍膽　"⟩,
      ⟨.alias, "", "", "陵游", "一名陵游。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "骨間寒熱", "治骨間寒熱，"⟩,
      ⟨.indication, "", "", "驚癇", "驚癇，"⟩,
      ⟨.indication, "", "", "邪氣", "邪氣，"⟩,
      ⟨.effect, "", "續", "絕傷", "續絕傷，"⟩,
      ⟨.effect, "", "定", "五臟", "定五臟，"⟩,
      ⟨.effect, "", "殺", "蠱毒", "殺蠱毒。"⟩,
      ⟨.effect, "久服", "益", "智", "久服益智，"⟩,
      ⟨.effect, "久服", "", "不忘", "不忘，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身，"⟩,
      ⟨.effect, "久服", "", "耐老", "耐老。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨23, 108, "二十三", "細辛",
    "細辛　一名小辛，味辛，溫，無毒。治欬逆，頭痛，百節拘攣，風濕痹痛，死肌。久服明目，利九竅，輕身，長年。生山谷。",
    ⟨.main, "細辛", [
      ⟨.name, "", "", "細辛", "細辛　"⟩,
      ⟨.alias, "", "", "小辛", "一名小辛，"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "欬逆", "治欬逆，"⟩,
      ⟨.indication, "", "", "頭痛", "頭痛，"⟩,
      ⟨.indication, "", "", "百節拘攣", "百節拘攣，"⟩,
      ⟨.indication, "", "", "風濕痹痛", "風濕痹痛，"⟩,
      ⟨.indication, "", "", "死肌", "死肌。"⟩,
      ⟨.effect, "久服", "明", "目", "久服明目，"⟩,
      ⟨.effect, "久服", "利", "九竅", "利九竅，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身，"⟩,
      ⟨.effect, "久服", "長", "年", "長年。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨24, 111, "二十四", "石斛",
    "石斛　一名林蘭。味甘，平，無毒。治傷中，除痹，下氣，補五臟虛勞，羸瘦，強陰。久服厚腸胃，輕身，延年。生山谷、水傍石上。",
    ⟨.main, "石斛", [
      ⟨.name, "", "", "石斛", "石斛　"⟩,
      ⟨.alias, "", "", "林蘭", "一名林蘭。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "傷中", "治傷中，"⟩,
      ⟨.effect, "", "除", "痹", "除痹，"⟩,
      ⟨.effect, "", "下", "氣", "下氣，"⟩,
      ⟨.effect, "", "補", "五臟虛勞", "補五臟虛勞，"⟩,
      ⟨.indication, "", "", "羸瘦", "羸瘦，"⟩,
      ⟨.effect, "", "強", "陰", "強陰。"⟩,
      ⟨.effect, "久服", "厚", "腸胃", "久服厚腸胃，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身，"⟩,
      ⟨.effect, "久服", "延", "年", "延年。"⟩,
      ⟨.habitat, "", "", "山谷、水傍石上", "生山谷、水傍石上。"⟩]⟩,
    []⟩,
  ⟨25, 114, "二十五", "巴戟天",
    "巴戟天　味辛，微溫，無毒。治大風邪氣，陰痿不起，強筋骨，安五臟，補中，增志，益氣。生山谷。",
    ⟨.main, "巴戟天", [
      ⟨.name, "", "", "巴戟天", "巴戟天　"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "微溫", "微溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "大風邪氣", "治大風邪氣，"⟩,
      ⟨.indication, "", "", "陰痿不起", "陰痿不起，"⟩,
      ⟨.effect, "", "強", "筋骨", "強筋骨，"⟩,
      ⟨.effect, "", "安", "五臟", "安五臟，"⟩,
      ⟨.effect, "", "補", "中", "補中，"⟩,
      ⟨.effect, "", "增", "志", "增志，"⟩,
      ⟨.effect, "", "益", "氣", "益氣。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨26, 117, "二十六", "白英",
    "白英　一名穀菜。味甘，寒，無毒。治寒熱，八疽，消渴，補中益氣。久服輕身，延年。生山谷。",
    ⟨.main, "白英", [
      ⟨.name, "", "", "白英", "白英　"⟩,
      ⟨.alias, "", "", "穀菜", "一名穀菜。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "寒熱", "治寒熱，"⟩,
      ⟨.indication, "", "", "八疽", "八疽，"⟩,
      ⟨.indication, "", "", "消渴", "消渴，"⟩,
      ⟨.effect, "", "", "補中益氣", "補中益氣。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "延", "年", "延年。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨27, 120, "二十七", "白蒿",
    "白蒿　味甘，平，無毒。治五臟邪氣，風寒濕痹，補中益氣，長毛髮，令黑，治心懸，少食常饑，久服輕身，耳目聰明，不老。生川澤。",
    ⟨.main, "白蒿", [
      ⟨.name, "", "", "白蒿", "白蒿　"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "五臟邪氣", "治五臟邪氣，"⟩,
      ⟨.indication, "", "", "風寒濕痹", "風寒濕痹，"⟩,
      ⟨.effect, "", "", "補中益氣", "補中益氣，"⟩,
      ⟨.effect, "", "長", "毛髮", "長毛髮，"⟩,
      ⟨.effect, "", "令", "黑", "令黑，"⟩,
      ⟨.indication, "", "", "心懸", "治心懸，"⟩,
      ⟨.indication, "", "", "少食常饑", "少食常饑，"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "", "耳目聰明", "耳目聰明，"⟩,
      ⟨.effect, "久服", "", "不老", "不老。"⟩,
      ⟨.habitat, "", "", "川澤", "生川澤。"⟩]⟩,
    []⟩,
  ⟨28, 123, "二十八", "赤箭",
    "赤箭　一名離母，一名鬼督郵。味辛，溫。主殺鬼精物，蠱毒，惡氣。久服益氣力，長陰，肥健，輕身，增年。生川谷。",
    ⟨.main, "赤箭", [
      ⟨.name, "", "", "赤箭", "赤箭　"⟩,
      ⟨.alias, "", "", "離母", "一名離母，"⟩,
      ⟨.alias, "", "", "鬼督郵", "一名鬼督郵。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫。"⟩,
      ⟨.effect, "", "殺", "鬼精物", "主殺鬼精物，"⟩,
      ⟨.indication, "", "", "蠱毒", "蠱毒，"⟩,
      ⟨.indication, "", "", "惡氣", "惡氣。"⟩,
      ⟨.effect, "久服", "益", "氣力", "久服益氣力，"⟩,
      ⟨.effect, "久服", "長", "陰", "長陰，"⟩,
      ⟨.effect, "久服", "", "肥健", "肥健，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身，"⟩,
      ⟨.effect, "久服", "增", "年", "增年。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨29, 126, "二十九", "菴䕡子",
    "菴䕡子　味苦，微寒，無毒。治五臟瘀血，腹中水氣，臚脹，留熱，風寒濕痹，身體諸痛。久服輕身、延年、不老。生川谷及道邊。",
    ⟨.main, "菴䕡子", [
      ⟨.name, "", "", "菴䕡子", "菴䕡子　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "微寒", "微寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "五臟瘀血", "治五臟瘀血，"⟩,
      ⟨.indication, "", "", "腹中水氣", "腹中水氣，"⟩,
      ⟨.indication, "", "", "臚脹", "臚脹，"⟩,
      ⟨.indication, "", "", "留熱", "留熱，"⟩,
      ⟨.indication, "", "", "風寒濕痹", "風寒濕痹，"⟩,
      ⟨.indication, "", "", "身體諸痛", "身體諸痛。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身、"⟩,
      ⟨.effect, "久服", "延", "年", "延年、"⟩,
      ⟨.effect, "久服", "", "不老", "不老。"⟩,
      ⟨.habitat, "", "", "川谷及道邊", "生川谷及道邊。"⟩]⟩,
    []⟩,
  ⟨30, 129, "三十", "菥蓂子",
    "菥蓂子　一名薎菥，一名大蕺，一名馬辛。味辛，微溫，無毒。主明目，目痛，淚出，除痹，補五臟，益精光。久服輕身，不老。生川澤及道傍。",
    ⟨.main, "菥蓂子", [
      ⟨.name, "", "", "菥蓂子", "菥蓂子　"⟩,
      ⟨.alias, "", "", "薎菥", "一名薎菥，"⟩,
      ⟨.alias, "", "", "大蕺", "一名大蕺，"⟩,
      ⟨.alias, "", "", "馬辛", "一名馬辛。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "微溫", "微溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "明", "目", "主明目，"⟩,
      ⟨.indication, "", "", "目痛", "目痛，"⟩,
      ⟨.indication, "", "", "淚出", "淚出，"⟩,
      ⟨.effect, "", "除", "痹", "除痹，"⟩,
      ⟨.effect, "", "補", "五臟", "補五臟，"⟩,
      ⟨.effect, "", "益", "精光", "益精光。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "", "不老", "不老。"⟩,
      ⟨.habitat, "", "", "川澤及道傍", "生川澤及道傍。"⟩]⟩,
    []⟩]

#guard rows.all Drug.wellFormed

theorem ordered : rows.map Drug.number = List.range' 11 20 ∧
    rows.map Drug.line = List.range' 72 20 3 := ⟨rfl, rfl⟩

theorem consistent : ∃ m, Fits rows m := ⟨_, compatible rows⟩

theorem plantainRecorded1 : has rows ⟨16, .main, "車前子", .indication, "", "", "氣癃"⟩ = true := by decide

theorem plantainRecorded1InModel : ∀ m, Fits rows m → m ⟨16, .main, "車前子", .indication, "", "", "氣癃"⟩ :=
  entails rows _ plantainRecorded1

theorem plantainRecorded2 : has rows ⟨16, .main, "車前子", .effect, "", "止", "痛"⟩ = true := by decide

theorem plantainRecorded2InModel : ∀ m, Fits rows m → m ⟨16, .main, "車前子", .effect, "", "止", "痛"⟩ :=
  entails rows _ plantainRecorded2

theorem plantainRecorded3 : has rows ⟨16, .main, "車前子", .effect, "", "利", "水道小便"⟩ = true := by decide

theorem plantainRecorded3InModel : ∀ m, Fits rows m → m ⟨16, .main, "車前子", .effect, "", "利", "水道小便"⟩ :=
  entails rows _ plantainRecorded3

theorem plantainRecorded4 : has rows ⟨16, .main, "車前子", .effect, "", "除", "濕痹"⟩ = true := by decide

theorem plantainRecorded4InModel : ∀ m, Fits rows m → m ⟨16, .main, "車前子", .effect, "", "除", "濕痹"⟩ :=
  entails rows _ plantainRecorded4

theorem plantainMissing1 : has rows ⟨16, .main, "車前子", .effect, "", "利", "水道"⟩ = false := by decide

theorem plantainOpen1 :
    (∃ m, Fits rows m ∧ m ⟨16, .main, "車前子", .effect, "", "利", "水道"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨16, .main, "車前子", .effect, "", "利", "水道"⟩) :=
  blocked rows _ plantainMissing1

theorem plantainMissing2 : has rows ⟨16, .main, "車前子", .effect, "", "利", "小便"⟩ = false := by decide

theorem plantainOpen2 :
    (∃ m, Fits rows m ∧ m ⟨16, .main, "車前子", .effect, "", "利", "小便"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨16, .main, "車前子", .effect, "", "利", "小便"⟩) :=
  blocked rows _ plantainMissing2

theorem dialectRecorded1 : has rows ⟨14, .main, "麥門冬", .alias, "秦", "", "羊韭"⟩ = true := by decide

theorem dialectRecorded1InModel : ∀ m, Fits rows m → m ⟨14, .main, "麥門冬", .alias, "秦", "", "羊韭"⟩ :=
  entails rows _ dialectRecorded1

theorem dialectRecorded2 : has rows ⟨14, .main, "麥門冬", .alias, "越", "", "羊韭"⟩ = true := by decide

theorem dialectRecorded2InModel : ∀ m, Fits rows m → m ⟨14, .main, "麥門冬", .alias, "越", "", "羊韭"⟩ :=
  entails rows _ dialectRecorded2

theorem dialectRecorded3 : has rows ⟨14, .main, "麥門冬", .alias, "齊", "", "愛韭"⟩ = true := by decide

theorem dialectRecorded3InModel : ∀ m, Fits rows m → m ⟨14, .main, "麥門冬", .alias, "齊", "", "愛韭"⟩ :=
  entails rows _ dialectRecorded3

theorem dialectMissing1 : has rows ⟨14, .main, "麥門冬", .alias, "齊", "", "羊韭"⟩ = false := by decide

theorem dialectOpen1 :
    (∃ m, Fits rows m ∧ m ⟨14, .main, "麥門冬", .alias, "齊", "", "羊韭"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨14, .main, "麥門冬", .alias, "齊", "", "羊韭"⟩) :=
  blocked rows _ dialectMissing1

theorem dialectMissing2 : has rows ⟨14, .main, "麥門冬", .alias, "", "", "羊韭"⟩ = false := by decide

theorem dialectOpen2 :
    (∃ m, Fits rows m ∧ m ⟨14, .main, "麥門冬", .alias, "", "", "羊韭"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨14, .main, "麥門冬", .alias, "", "", "羊韭"⟩) :=
  blocked rows _ dialectMissing2

theorem silenceRecorded1 : has rows ⟨28, .main, "赤箭", .nature, "", "", "溫"⟩ = true := by decide

theorem silenceRecorded1InModel : ∀ m, Fits rows m → m ⟨28, .main, "赤箭", .nature, "", "", "溫"⟩ :=
  entails rows _ silenceRecorded1

theorem silenceMissing1 : has rows ⟨28, .main, "赤箭", .toxicity, "", "", "無毒"⟩ = false := by decide

theorem silenceOpen1 :
    (∃ m, Fits rows m ∧ m ⟨28, .main, "赤箭", .toxicity, "", "", "無毒"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨28, .main, "赤箭", .toxicity, "", "", "無毒"⟩) :=
  blocked rows _ silenceMissing1

theorem silenceMissing2 : has rows ⟨28, .main, "赤箭", .toxicity, "", "", "有毒"⟩ = false := by decide

theorem silenceOpen2 :
    (∃ m, Fits rows m ∧ m ⟨28, .main, "赤箭", .toxicity, "", "", "有毒"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨28, .main, "赤箭", .toxicity, "", "", "有毒"⟩) :=
  blocked rows _ silenceMissing2

def findings : List Finding := [
  table "BC011" rows [``consistent, ``ordered]
    "地区名与一名分开。薏苡仁的根、远志的叶另列。赤箭本条未明记毒性，未从上品总论补入。",
  { id := "BC011.plantain"
    question := "车前子的利水道小便能否分成两项独立功效？"
    evidence := [⟨"BC011", 88, "治氣癃，止痛，利水道小便，除濕痹"⟩]
    premises := ["在止痛与除湿痹之间仅出现一次利。把水道小便当作一个连续对象，暂不主张两个单独的对象。"]
    result := "气癃归主治。利水道小便与止痛、除湿痹各有记录。单列利水道或利小便均需另作分读。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``plantainRecorded1InModel, ``plantainRecorded1, ``plantainRecorded2InModel, ``plantainRecorded2, ``plantainRecorded3InModel, ``plantainRecorded3, ``plantainRecorded4InModel, ``plantainRecorded4, ``plantainOpen1, ``plantainMissing1, ``plantainOpen2, ``plantainMissing2]
    data := Json.obj [("check1", checkClaim rows ⟨16, .main, "車前子", .indication, "", "", "氣癃"⟩), ("check2", checkClaim rows ⟨16, .main, "車前子", .effect, "", "止", "痛"⟩), ("check3", checkClaim rows ⟨16, .main, "車前子", .effect, "", "利", "水道小便"⟩), ("check4", checkClaim rows ⟨16, .main, "車前子", .effect, "", "除", "濕痹"⟩), ("check5", checkClaim rows ⟨16, .main, "車前子", .effect, "", "利", "水道"⟩), ("check6", checkClaim rows ⟨16, .main, "車前子", .effect, "", "利", "小便"⟩)] },
  { id := "BC011.dialect"
    question := "麦门冬同一别名出现两次，能否删掉地域条件？"
    evidence := [⟨"BC011", 82, "秦名羊韭。齊名愛韭。楚名馬韭。越名羊韭。"⟩]
    premises := ["名以前的国名标出称谓语境。"]
    result := "羊韭在秦、越各一条，不能据此写成齐名羊韭或无条件称羊韭。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``dialectRecorded1InModel, ``dialectRecorded1, ``dialectRecorded2InModel, ``dialectRecorded2, ``dialectRecorded3InModel, ``dialectRecorded3, ``dialectOpen1, ``dialectMissing1, ``dialectOpen2, ``dialectMissing2]
    data := Json.obj [("check1", checkClaim rows ⟨14, .main, "麥門冬", .alias, "秦", "", "羊韭"⟩), ("check2", checkClaim rows ⟨14, .main, "麥門冬", .alias, "越", "", "羊韭"⟩), ("check3", checkClaim rows ⟨14, .main, "麥門冬", .alias, "齊", "", "愛韭"⟩), ("check4", checkClaim rows ⟨14, .main, "麥門冬", .alias, "齊", "", "羊韭"⟩), ("check5", checkClaim rows ⟨14, .main, "麥門冬", .alias, "", "", "羊韭"⟩)] },
  { id := "BC011.silence"
    question := "赤箭本条是否明记无毒？"
    evidence := [⟨"BC011", 124, "味辛，溫。主殺鬼精物，蠱毒，惡氣。"⟩]
    premises := ["药性仅按本条记录。蛊毒在主治段，不能用它补出毒性。"]
    result := "本条辛、温可查，有毒和无毒两项均未记。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``silenceRecorded1InModel, ``silenceRecorded1, ``silenceOpen1, ``silenceMissing1, ``silenceOpen2, ``silenceMissing2]
    data := Json.obj [("check1", checkClaim rows ⟨28, .main, "赤箭", .nature, "", "", "溫"⟩), ("check2", checkClaim rows ⟨28, .main, "赤箭", .toxicity, "", "", "無毒"⟩), ("check3", checkClaim rows ⟨28, .main, "赤箭", .toxicity, "", "", "有毒"⟩)] }]

end MedicalHarness.Studies.BC011
