import MedicalHarness.Studies.BCCore

namespace MedicalHarness.Studies.BC181
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.MateriaMedica
open MedicalHarness.Studies.BCCore

def rows : List Drug := [
  ⟨181, 584, "一八一", "梔子",
    "梔子　一名木丹。味苦，寒，無毒。治五內邪氣，胃中熱氣，面赤，酒皰皶鼻，白癩，赤癩，瘡瘍。生川谷。",
    ⟨.main, "梔子", [
      ⟨.name, "", "", "梔子", "梔子　"⟩,
      ⟨.alias, "", "", "木丹", "一名木丹。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "五內邪氣", "治五內邪氣，"⟩,
      ⟨.indication, "", "", "胃中熱氣", "胃中熱氣，"⟩,
      ⟨.indication, "", "", "面赤", "面赤，"⟩,
      ⟨.indication, "", "", "酒皰皶鼻", "酒皰皶鼻，"⟩,
      ⟨.indication, "", "", "白癩", "白癩，"⟩,
      ⟨.indication, "", "", "赤癩", "赤癩，"⟩,
      ⟨.indication, "", "", "瘡瘍", "瘡瘍。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨182, 587, "一八二", "竹葉",
    "竹葉　味苦，平，無毒。治欬逆上氣，溢筋急，惡瘍，殺小蟲。根，作湯，益氣，止渴，補虛，下氣。汁，治風痙。實，通神明，輕身，益氣。",
    ⟨.main, "竹葉", [
      ⟨.name, "", "", "竹葉", "竹葉　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "欬逆上氣", "治欬逆上氣，"⟩,
      ⟨.indication, "", "", "溢筋急", "溢筋急，"⟩,
      ⟨.indication, "", "", "惡瘍", "惡瘍，"⟩,
      ⟨.effect, "", "殺", "小蟲", "殺小蟲。"⟩]⟩,
    [⟨.part, "根", [
      ⟨.name, "", "", "根", "根，"⟩,
      ⟨.preparation, "", "", "作湯", "作湯，"⟩,
      ⟨.effect, "作湯", "益", "氣", "益氣，"⟩,
      ⟨.effect, "作湯", "止", "渴", "止渴，"⟩,
      ⟨.effect, "作湯", "補", "虛", "補虛，"⟩,
      ⟨.effect, "作湯", "下", "氣", "下氣。"⟩]⟩,
    ⟨.part, "汁", [
      ⟨.name, "", "", "汁", "汁，"⟩,
      ⟨.indication, "", "", "風痙", "治風痙。"⟩]⟩,
    ⟨.part, "實", [
      ⟨.name, "", "", "實", "實，"⟩,
      ⟨.effect, "", "通", "神明", "通神明，"⟩,
      ⟨.effect, "", "", "輕身", "輕身，"⟩,
      ⟨.effect, "", "益", "氣", "益氣。"⟩]⟩]⟩,
  ⟨183, 590, "一八三", "蘗（柏）木",
    "蘗木　一名檀桓。味苦，寒，無毒。治五臟腸胃中結熱，黃疸，腸痔，止泄利，女子漏下赤白，陰傷，蝕瘡。生山谷。",
    ⟨.main, "蘗木", [
      ⟨.name, "", "", "蘗木", "蘗木　"⟩,
      ⟨.alias, "", "", "檀桓", "一名檀桓。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "五臟腸胃中結熱", "治五臟腸胃中結熱，"⟩,
      ⟨.indication, "", "", "黃疸", "黃疸，"⟩,
      ⟨.indication, "", "", "腸痔", "腸痔，"⟩,
      ⟨.effect, "", "止", "泄利", "止泄利，"⟩,
      ⟨.indication, "", "", "女子漏下赤白", "女子漏下赤白，"⟩,
      ⟨.indication, "", "", "陰傷", "陰傷，"⟩,
      ⟨.indication, "", "", "蝕瘡", "蝕瘡。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨184, 593, "一八四", "吳茱萸",
    "吳茱萸　一名藙。味辛，溫，有小毒。主溫中，下氣，止痛，欬逆，寒熱，除濕，血痹，逐風邪，開腠理。根，溫，殺三蟲。久服輕身。生川谷。",
    ⟨.main, "吳茱萸", [
      ⟨.name, "", "", "吳茱萸", "吳茱萸　"⟩,
      ⟨.alias, "", "", "藙", "一名藙。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "有小毒", "有小毒。"⟩,
      ⟨.effect, "", "溫", "中", "主溫中，"⟩,
      ⟨.effect, "", "下", "氣", "下氣，"⟩,
      ⟨.effect, "", "止", "痛", "止痛，"⟩,
      ⟨.indication, "", "", "欬逆", "欬逆，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.effect, "", "除", "濕", "除濕，"⟩,
      ⟨.indication, "", "", "血痹", "血痹，"⟩,
      ⟨.effect, "", "逐", "風邪", "逐風邪，"⟩,
      ⟨.effect, "", "開", "腠理", "開腠理。"⟩]⟩,
    [⟨.part, "根", [
      ⟨.name, "", "", "根", "根，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.effect, "", "殺", "三蟲", "殺三蟲。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身。"⟩]⟩,
    ⟨.context, "吳茱萸", [
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩]⟩,
  ⟨185, 596, "一八五", "桑根白皮",
    "桑根白皮　味甘，寒，無毒。治傷中，五勞，六極，羸瘦，崩中，脈絕，補虛益氣。葉，主除寒熱，出汗。桑耳，平。黑者。治女子漏下赤白汁，血病，癥瘕積聚，陰痛，陰陽寒熱，無子。五木耳，一名檽。益氣，不饑，輕身，強志。生山谷。",
    ⟨.main, "桑根白皮", [
      ⟨.name, "", "", "桑根白皮", "桑根白皮　"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "傷中", "治傷中，"⟩,
      ⟨.indication, "", "", "五勞", "五勞，"⟩,
      ⟨.indication, "", "", "六極", "六極，"⟩,
      ⟨.indication, "", "", "羸瘦", "羸瘦，"⟩,
      ⟨.indication, "", "", "崩中", "崩中，"⟩,
      ⟨.indication, "", "", "脈絕", "脈絕，"⟩,
      ⟨.effect, "", "", "補虛益氣", "補虛益氣。"⟩]⟩,
    [⟨.part, "葉", [
      ⟨.name, "", "", "葉", "葉，"⟩,
      ⟨.effect, "", "除", "寒熱", "主除寒熱，"⟩,
      ⟨.effect, "", "出", "汗", "出汗。"⟩]⟩,
    ⟨.added, "桑耳", [
      ⟨.name, "", "", "桑耳", "桑耳，"⟩,
      ⟨.nature, "", "", "平", "平。"⟩,
      ⟨.condition, "", "", "黑者", "黑者。"⟩,
      ⟨.indication, "黑者", "", "女子漏下赤白汁", "治女子漏下赤白汁，"⟩,
      ⟨.indication, "黑者", "", "血病", "血病，"⟩,
      ⟨.indication, "黑者", "", "癥瘕積聚", "癥瘕積聚，"⟩,
      ⟨.indication, "黑者", "", "陰痛", "陰痛，"⟩,
      ⟨.indication, "黑者", "", "陰陽寒熱", "陰陽寒熱，"⟩,
      ⟨.indication, "黑者", "", "無子", "無子。"⟩]⟩,
    ⟨.added, "五木耳", [
      ⟨.name, "", "", "五木耳", "五木耳，"⟩,
      ⟨.alias, "", "", "檽", "一名檽。"⟩,
      ⟨.effect, "", "益", "氣", "益氣，"⟩,
      ⟨.effect, "", "", "不饑", "不饑，"⟩,
      ⟨.effect, "", "", "輕身", "輕身，"⟩,
      ⟨.effect, "", "強", "志", "強志。"⟩]⟩,
    ⟨.context, "桑根白皮", [
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩]⟩,
  ⟨186, 599, "一八六", "蕪荑",
    "蕪荑　一名無姑。一名𦽄䕋。味辛，平，無毒。治五內邪氣，散皮膚骨節中淫淫行毒，去三蟲，化食，逐寸白，散腹中嗢嗢喘息。生川谷。",
    ⟨.main, "蕪荑", [
      ⟨.name, "", "", "蕪荑", "蕪荑　"⟩,
      ⟨.alias, "", "", "無姑", "一名無姑。"⟩,
      ⟨.alias, "", "", "𦽄䕋", "一名𦽄䕋。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "五內邪氣", "治五內邪氣，"⟩,
      ⟨.effect, "", "散", "皮膚骨節中淫淫行毒", "散皮膚骨節中淫淫行毒，"⟩,
      ⟨.effect, "", "去", "三蟲", "去三蟲，"⟩,
      ⟨.effect, "", "化", "食", "化食，"⟩,
      ⟨.effect, "", "逐", "寸白", "逐寸白，"⟩,
      ⟨.effect, "", "散", "腹中嗢嗢喘息", "散腹中嗢嗢喘息。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨187, 602, "一八七", "枳實",
    "枳實　味苦，寒，無毒。治大風在皮膚中，如麻豆苦癢，除寒熱結，止利，長肌肉，利五臟，益氣，輕身。生川澤。",
    ⟨.main, "枳實", [
      ⟨.name, "", "", "枳實", "枳實　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "大風在皮膚中", "治大風在皮膚中，"⟩,
      ⟨.indication, "", "", "如麻豆苦癢", "如麻豆苦癢，"⟩,
      ⟨.effect, "", "除", "寒熱結", "除寒熱結，"⟩,
      ⟨.effect, "", "止", "利", "止利，"⟩,
      ⟨.effect, "", "長", "肌肉", "長肌肉，"⟩,
      ⟨.effect, "", "利", "五臟", "利五臟，"⟩,
      ⟨.effect, "", "益", "氣", "益氣，"⟩,
      ⟨.effect, "", "", "輕身", "輕身。"⟩,
      ⟨.habitat, "", "", "川澤", "生川澤。"⟩]⟩,
    []⟩,
  ⟨188, 605, "一八八", "厚朴",
    "厚朴　味苦，溫，無毒。治中風，傷寒，頭痛，寒熱，驚悸氣，血痹，死肌，去三蟲。生山谷。",
    ⟨.main, "厚朴", [
      ⟨.name, "", "", "厚朴", "厚朴　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "中風", "治中風，"⟩,
      ⟨.indication, "", "", "傷寒", "傷寒，"⟩,
      ⟨.indication, "", "", "頭痛", "頭痛，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.indication, "", "", "驚悸氣", "驚悸氣，"⟩,
      ⟨.indication, "", "", "血痹", "血痹，"⟩,
      ⟨.indication, "", "", "死肌", "死肌，"⟩,
      ⟨.effect, "", "去", "三蟲", "去三蟲。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨189, 608, "一八九", "秦皮",
    "秦皮　味苦，微寒，無毒。治風寒濕痹，洒洒寒氣，除熱，目中青翳，白膜。久服頭不白，輕身。生川谷。",
    ⟨.main, "秦皮", [
      ⟨.name, "", "", "秦皮", "秦皮　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "微寒", "微寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "風寒濕痹", "治風寒濕痹，"⟩,
      ⟨.indication, "", "", "洒洒寒氣", "洒洒寒氣，"⟩,
      ⟨.effect, "", "除", "熱", "除熱，"⟩,
      ⟨.indication, "", "", "目中青翳", "目中青翳，"⟩,
      ⟨.indication, "", "", "白膜", "白膜。"⟩,
      ⟨.effect, "久服", "", "頭不白", "久服頭不白，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨190, 611, "一九〇", "秦椒",
    "秦椒　味辛，溫，有毒。治風邪氣，溫中，除寒痹，堅齒，長髮，明目。久服輕身，好顏色，耐老，增年，通神。生川谷。",
    ⟨.main, "秦椒", [
      ⟨.name, "", "", "秦椒", "秦椒　"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "風邪氣", "治風邪氣，"⟩,
      ⟨.effect, "", "溫", "中", "溫中，"⟩,
      ⟨.effect, "", "除", "寒痹", "除寒痹，"⟩,
      ⟨.effect, "", "堅", "齒", "堅齒，"⟩,
      ⟨.effect, "", "長", "髮", "長髮，"⟩,
      ⟨.effect, "", "明", "目", "明目。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "", "好顏色", "好顏色，"⟩,
      ⟨.effect, "久服", "", "耐老", "耐老，"⟩,
      ⟨.effect, "久服", "增", "年", "增年，"⟩,
      ⟨.effect, "久服", "通", "神", "通神。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨191, 614, "一九一", "山茱萸",
    "山茱萸　一名蜀棗。味酸，平，無毒。治心下邪氣，寒熱，溫中，逐寒濕痹，去三蟲。久服輕身。生山谷。",
    ⟨.main, "山茱萸", [
      ⟨.name, "", "", "山茱萸", "山茱萸　"⟩,
      ⟨.alias, "", "", "蜀棗", "一名蜀棗。"⟩,
      ⟨.taste, "", "", "酸", "味酸，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "心下邪氣", "治心下邪氣，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.effect, "", "溫", "中", "溫中，"⟩,
      ⟨.effect, "", "逐", "寒濕痹", "逐寒濕痹，"⟩,
      ⟨.effect, "", "去", "三蟲", "去三蟲。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨192, 617, "一九二", "紫葳",
    "紫葳　一名芺華。一名陵苕。味酸，微寒，無毒。治婦人產乳餘疾，崩中，癥瘕，血閉，寒熱，羸瘦，養胎。生西海川谷及山陽。",
    ⟨.main, "紫葳", [
      ⟨.name, "", "", "紫葳", "紫葳　"⟩,
      ⟨.alias, "", "", "芺華", "一名芺華。"⟩,
      ⟨.alias, "", "", "陵苕", "一名陵苕。"⟩,
      ⟨.taste, "", "", "酸", "味酸，"⟩,
      ⟨.nature, "", "", "微寒", "微寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "婦人產乳餘疾", "治婦人產乳餘疾，"⟩,
      ⟨.indication, "", "", "崩中", "崩中，"⟩,
      ⟨.indication, "", "", "癥瘕", "癥瘕，"⟩,
      ⟨.indication, "", "", "血閉", "血閉，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.indication, "", "", "羸瘦", "羸瘦，"⟩,
      ⟨.effect, "", "養", "胎", "養胎。"⟩,
      ⟨.habitat, "", "", "西海川谷及山陽", "生西海川谷及山陽。"⟩]⟩,
    []⟩,
  ⟨193, 620, "一九三", "豬苓",
    "豬苓　一名猳豬屎。味甘，平，無毒。治痎瘧，解毒，蠱疰不祥，利水道。久服輕身，耐老。生山谷。",
    ⟨.main, "豬苓", [
      ⟨.name, "", "", "豬苓", "豬苓　"⟩,
      ⟨.alias, "", "", "猳豬屎", "一名猳豬屎。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "痎瘧", "治痎瘧，"⟩,
      ⟨.effect, "", "解", "毒", "解毒，"⟩,
      ⟨.indication, "", "", "蠱疰不祥", "蠱疰不祥，"⟩,
      ⟨.effect, "", "利", "水道", "利水道。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "", "耐老", "耐老。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨194, 623, "一九四", "白棘",
    "白棘　一名棘鍼。味辛，寒，無毒。治心腹痛，癰腫潰膿，止痛。生川谷。",
    ⟨.main, "白棘", [
      ⟨.name, "", "", "白棘", "白棘　"⟩,
      ⟨.alias, "", "", "棘鍼", "一名棘鍼。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "心腹痛", "治心腹痛，"⟩,
      ⟨.indication, "", "", "癰腫潰膿", "癰腫潰膿，"⟩,
      ⟨.effect, "", "止", "痛", "止痛。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨195, 626, "一九五", "龍眼",
    "龍眼　一名益智。味甘，平，無毒。治五臟邪氣，安志、厭食。久服強魂魄，聰明，輕身，不老，通神明。生南海山谷。",
    ⟨.main, "龍眼", [
      ⟨.name, "", "", "龍眼", "龍眼　"⟩,
      ⟨.alias, "", "", "益智", "一名益智。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "五臟邪氣", "治五臟邪氣，"⟩,
      ⟨.uncertain, "", "", "安志、厭食", "安志、厭食。"⟩,
      ⟨.effect, "久服", "強", "魂魄", "久服強魂魄，"⟩,
      ⟨.effect, "久服", "", "聰明", "聰明，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身，"⟩,
      ⟨.effect, "久服", "", "不老", "不老，"⟩,
      ⟨.effect, "久服", "通", "神明", "通神明。"⟩,
      ⟨.habitat, "", "", "南海山谷", "生南海山谷。"⟩]⟩,
    []⟩,
  ⟨196, 629, "一九六", "木蘭",
    "木蘭　一名林蘭。味苦，寒，無毒。治身大熱在皮膚中。去面熱，赤皰，酒皶，惡風，癲疾，陰下癢濕。明耳目。生山谷。",
    ⟨.main, "木蘭", [
      ⟨.name, "", "", "木蘭", "木蘭　"⟩,
      ⟨.alias, "", "", "林蘭", "一名林蘭。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "身大熱在皮膚中", "治身大熱在皮膚中。"⟩,
      ⟨.effect, "", "去", "面熱", "去面熱，"⟩,
      ⟨.indication, "", "", "赤皰", "赤皰，"⟩,
      ⟨.indication, "", "", "酒皶", "酒皶，"⟩,
      ⟨.indication, "", "", "惡風", "惡風，"⟩,
      ⟨.indication, "", "", "癲疾", "癲疾，"⟩,
      ⟨.indication, "", "", "陰下癢濕", "陰下癢濕。"⟩,
      ⟨.effect, "", "明", "耳目", "明耳目。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨197, 632, "一九七", "桑上寄生",
    "桑上寄生　一名寄屑。一名寓木。一名宛童。味苦，平，無毒。。治腰痛，小兒背強，癰腫，安胎，充肌膚，堅髮齒，長鬚眉。其實，明目，輕身，通神。生川谷桑樹上。",
    ⟨.main, "桑上寄生", [
      ⟨.name, "", "", "桑上寄生", "桑上寄生　"⟩,
      ⟨.alias, "", "", "寄屑", "一名寄屑。"⟩,
      ⟨.alias, "", "", "寓木", "一名寓木。"⟩,
      ⟨.alias, "", "", "宛童", "一名宛童。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。。"⟩,
      ⟨.indication, "", "", "腰痛", "治腰痛，"⟩,
      ⟨.indication, "", "", "小兒背強", "小兒背強，"⟩,
      ⟨.indication, "", "", "癰腫", "癰腫，"⟩,
      ⟨.effect, "", "安", "胎", "安胎，"⟩,
      ⟨.effect, "", "充", "肌膚", "充肌膚，"⟩,
      ⟨.effect, "", "堅", "髮齒", "堅髮齒，"⟩,
      ⟨.effect, "", "長", "鬚眉", "長鬚眉。"⟩]⟩,
    [⟨.part, "其實", [
      ⟨.name, "", "", "其實", "其實，"⟩,
      ⟨.effect, "", "明", "目", "明目，"⟩,
      ⟨.effect, "", "", "輕身", "輕身，"⟩,
      ⟨.effect, "", "通", "神", "通神。"⟩]⟩,
    ⟨.context, "桑上寄生", [
      ⟨.habitat, "", "", "川谷桑樹上", "生川谷桑樹上。"⟩]⟩]⟩,
  ⟨198, 635, "一九八", "柳花",
    "柳花　一名柳絮。味苦，寒，無毒。治風水，黃疸，面熱黑。葉，治馬疥，痂瘡。實，主潰癰，逐膿血。生川澤。",
    ⟨.main, "柳花", [
      ⟨.name, "", "", "柳花", "柳花　"⟩,
      ⟨.alias, "", "", "柳絮", "一名柳絮。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "風水", "治風水，"⟩,
      ⟨.indication, "", "", "黃疸", "黃疸，"⟩,
      ⟨.indication, "", "", "面熱黑", "面熱黑。"⟩]⟩,
    [⟨.part, "葉", [
      ⟨.name, "", "", "葉", "葉，"⟩,
      ⟨.indication, "", "", "馬疥", "治馬疥，"⟩,
      ⟨.indication, "", "", "痂瘡", "痂瘡。"⟩]⟩,
    ⟨.part, "實", [
      ⟨.name, "", "", "實", "實，"⟩,
      ⟨.effect, "", "潰", "癰", "主潰癰，"⟩,
      ⟨.effect, "", "逐", "膿血", "逐膿血。"⟩]⟩,
    ⟨.context, "柳花", [
      ⟨.habitat, "", "", "川澤", "生川澤。"⟩]⟩]⟩,
  ⟨199, 638, "一九九", "衛矛",
    "衛矛　一名鬼箭。味苦，寒，無毒。治女子崩中下血，腹滿，汗出，除邪，殺鬼毒，蠱疰。生山谷。",
    ⟨.main, "衛矛", [
      ⟨.name, "", "", "衛矛", "衛矛　"⟩,
      ⟨.alias, "", "", "鬼箭", "一名鬼箭。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "女子崩中下血", "治女子崩中下血，"⟩,
      ⟨.indication, "", "", "腹滿", "腹滿，"⟩,
      ⟨.indication, "", "", "汗出", "汗出，"⟩,
      ⟨.effect, "", "除", "邪", "除邪，"⟩,
      ⟨.effect, "", "殺", "鬼毒", "殺鬼毒，"⟩,
      ⟨.indication, "", "", "蠱疰", "蠱疰。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨200, 641, "二〇〇", "合歡",
    "合歡　一名蠲忿。味甘，平，無毒。主安五臟，和心志，令人歡樂無憂。久服輕身，明目，得所欲。生山谷。",
    ⟨.main, "合歡", [
      ⟨.name, "", "", "合歡", "合歡　"⟩,
      ⟨.alias, "", "", "蠲忿", "一名蠲忿。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "安", "五臟", "主安五臟，"⟩,
      ⟨.effect, "", "和", "心志", "和心志，"⟩,
      ⟨.effect, "", "令人", "歡樂無憂", "令人歡樂無憂。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "明", "目", "明目，"⟩,
      ⟨.effect, "久服", "", "得所欲", "得所欲。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩]

#guard rows.all Drug.wellFormed

theorem ordered : rows.map Drug.number = List.range' 181 20 ∧
    rows.map Drug.line = List.range' 584 20 3 := ⟨rfl, rfl⟩

theorem consistent : ∃ m, Fits rows m := ⟨_, compatible rows⟩

theorem headers : rows[2]?.map Drug.title = some "蘗（柏）木" ∧
    rows[19]?.map Drug.ordinal = some "二〇〇" ∧ rows[19]?.map Drug.number = some 200 :=
  ⟨rfl, rfl, rfl⟩

theorem polyporeRecorded1 : has rows ⟨193, .main, "豬苓", .effect, "", "利", "水道"⟩ = true := by decide

theorem polyporeRecorded1InModel : ∀ m, Fits rows m → m ⟨193, .main, "豬苓", .effect, "", "利", "水道"⟩ :=
  entails rows _ polyporeRecorded1

theorem polyporeRecorded2 : has rows ⟨193, .main, "豬苓", .effect, "久服", "", "輕身"⟩ = true := by decide

theorem polyporeRecorded2InModel : ∀ m, Fits rows m → m ⟨193, .main, "豬苓", .effect, "久服", "", "輕身"⟩ :=
  entails rows _ polyporeRecorded2

theorem polyporeMissing1 : has rows ⟨193, .main, "豬苓", .effect, "", "利", "小便"⟩ = false := by decide

theorem polyporeOpen1 :
    (∃ m, Fits rows m ∧ m ⟨193, .main, "豬苓", .effect, "", "利", "小便"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨193, .main, "豬苓", .effect, "", "利", "小便"⟩) :=
  blocked rows _ polyporeMissing1

theorem polyporeMissing2 : has rows ⟨193, .main, "豬苓", .effect, "久服", "利", "水道"⟩ = false := by decide

theorem polyporeOpen2 :
    (∃ m, Fits rows m ∧ m ⟨193, .main, "豬苓", .effect, "久服", "利", "水道"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨193, .main, "豬苓", .effect, "久服", "利", "水道"⟩) :=
  blocked rows _ polyporeMissing2

theorem bitterRecorded1 : has rows ⟨187, .main, "枳實", .taste, "", "", "苦"⟩ = true := by decide

theorem bitterRecorded1InModel : ∀ m, Fits rows m → m ⟨187, .main, "枳實", .taste, "", "", "苦"⟩ :=
  entails rows _ bitterRecorded1

theorem bitterRecorded2 : has rows ⟨188, .main, "厚朴", .taste, "", "", "苦"⟩ = true := by decide

theorem bitterRecorded2InModel : ∀ m, Fits rows m → m ⟨188, .main, "厚朴", .taste, "", "", "苦"⟩ :=
  entails rows _ bitterRecorded2

theorem bitterRecorded3 : has rows ⟨187, .main, "枳實", .nature, "", "", "寒"⟩ = true := by decide

theorem bitterRecorded3InModel : ∀ m, Fits rows m → m ⟨187, .main, "枳實", .nature, "", "", "寒"⟩ :=
  entails rows _ bitterRecorded3

theorem bitterRecorded4 : has rows ⟨188, .main, "厚朴", .nature, "", "", "溫"⟩ = true := by decide

theorem bitterRecorded4InModel : ∀ m, Fits rows m → m ⟨188, .main, "厚朴", .nature, "", "", "溫"⟩ :=
  entails rows _ bitterRecorded4

theorem bitterMissing1 : has rows ⟨188, .main, "厚朴", .nature, "", "", "寒"⟩ = false := by decide

theorem bitterOpen1 :
    (∃ m, Fits rows m ∧ m ⟨188, .main, "厚朴", .nature, "", "", "寒"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨188, .main, "厚朴", .nature, "", "", "寒"⟩) :=
  blocked rows _ bitterMissing1

theorem identifiersRecorded1 : has rows ⟨183, .main, "蘗木", .name, "", "", "蘗木"⟩ = true := by decide

theorem identifiersRecorded1InModel : ∀ m, Fits rows m → m ⟨183, .main, "蘗木", .name, "", "", "蘗木"⟩ :=
  entails rows _ identifiersRecorded1

theorem identifiersRecorded2 : has rows ⟨200, .main, "合歡", .alias, "", "", "蠲忿"⟩ = true := by decide

theorem identifiersRecorded2InModel : ∀ m, Fits rows m → m ⟨200, .main, "合歡", .alias, "", "", "蠲忿"⟩ :=
  entails rows _ identifiersRecorded2

def findings : List Finding := [
  table "BC181" rows [``consistent, ``ordered, ``headers]
    "第 183 条题头括注保留，正文按蘗木读。桑耳黑者单列条件。合欢依底本整理记录作二〇〇，与禹余粮分开。",
  { id := "BC181.polypore"
    question := "猪苓利水道能否替换成茯苓的利小便？"
    evidence := [⟨"BC181", 621, "豬苓　一名猳豬屎"⟩, ⟨"BC181", 621, "利水道。久服輕身，耐老"⟩]
    premises := ["简体仅用于找到猪苓。参照第 70 条，药名末字相同不建立药物或作用对象的等价。"]
    result := "猪苓记利水道，久服句另起。利小便和久服利水道两项均缺前提。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``polyporeRecorded1InModel, ``polyporeRecorded1, ``polyporeRecorded2InModel, ``polyporeRecorded2, ``polyporeOpen1, ``polyporeMissing1, ``polyporeOpen2, ``polyporeMissing2]
    data := Json.obj [("check1", checkClaim rows ⟨193, .main, "豬苓", .effect, "", "利", "水道"⟩), ("check2", checkClaim rows ⟨193, .main, "豬苓", .effect, "久服", "", "輕身"⟩), ("check3", checkClaim rows ⟨193, .main, "豬苓", .effect, "", "利", "小便"⟩), ("check4", checkClaim rows ⟨193, .main, "豬苓", .effect, "久服", "利", "水道"⟩)] },
  { id := "BC181.bitter"
    question := "枳实与厚朴同味苦，是否也同属寒性？"
    evidence := [⟨"BC181", 603, "味苦，寒，無毒"⟩, ⟨"BC181", 606, "味苦，溫，無毒"⟩]
    premises := ["以本条明载之性为比较项。"]
    result := "枳实寒、厚朴温，同味苦不足以保证性也相同。"
    status := .refuted
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``bitterRecorded1InModel, ``bitterRecorded1, ``bitterRecorded2InModel, ``bitterRecorded2, ``bitterRecorded3InModel, ``bitterRecorded3, ``bitterRecorded4InModel, ``bitterRecorded4, ``bitterOpen1, ``bitterMissing1]
    data := Json.obj [("check1", checkClaim rows ⟨187, .main, "枳實", .taste, "", "", "苦"⟩), ("check2", checkClaim rows ⟨188, .main, "厚朴", .taste, "", "", "苦"⟩), ("check3", checkClaim rows ⟨187, .main, "枳實", .nature, "", "", "寒"⟩), ("check4", checkClaim rows ⟨188, .main, "厚朴", .nature, "", "", "溫"⟩), ("check5", checkClaim rows ⟨188, .main, "厚朴", .nature, "", "", "寒"⟩)] },
  { id := "BC181.identifiers"
    question := "括注与整理后的合欢题号能否各按原题查回？"
    evidence := [⟨"BC181", 590, "蘗（柏）木"⟩, ⟨"BC181", 591, "蘗木　一名檀桓"⟩, ⟨"BC181", 641, "二〇〇　合歡"⟩, ⟨"BC181", 642, "合歡　一名蠲忿"⟩]
    premises := ["按底本题头保留括注与序号，不把正文简称扩成两个主体。"]
    result := "第 183 条正文名称省去题头括注。合欢题号是二〇〇，别名蠲忿。"
    status := .proved
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``identifiersRecorded1InModel, ``identifiersRecorded1, ``identifiersRecorded2InModel, ``identifiersRecorded2, ``headers]
    data := Json.obj [("check1", checkClaim rows ⟨183, .main, "蘗木", .name, "", "", "蘗木"⟩), ("check2", checkClaim rows ⟨200, .main, "合歡", .alias, "", "", "蠲忿"⟩)] }]

end MedicalHarness.Studies.BC181
