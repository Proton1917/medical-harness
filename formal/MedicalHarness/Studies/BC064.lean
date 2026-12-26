import MedicalHarness.Studies.BCCore

namespace MedicalHarness.Studies.BC064
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.MateriaMedica
open MedicalHarness.Studies.BCCore

def rows : List Drug := [
  ⟨64, 231, "六十四", "牡桂",
    "牡桂　味辛，溫，無毒。治上氣欬逆，結氣，喉痹，吐嘔。利關節，補中益氣。久服通神，輕身，不老。生南海，山谷。",
    ⟨.main, "牡桂", [
      ⟨.name, "", "", "牡桂", "牡桂　"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "上氣欬逆", "治上氣欬逆，"⟩,
      ⟨.indication, "", "", "結氣", "結氣，"⟩,
      ⟨.indication, "", "", "喉痹", "喉痹，"⟩,
      ⟨.indication, "", "", "吐嘔", "吐嘔。"⟩,
      ⟨.effect, "", "利", "關節", "利關節，"⟩,
      ⟨.effect, "", "", "補中益氣", "補中益氣。"⟩,
      ⟨.effect, "久服", "通", "神", "久服通神，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身，"⟩,
      ⟨.effect, "久服", "", "不老", "不老。"⟩,
      ⟨.habitat, "", "", "南海", "生南海，"⟩,
      ⟨.habitat, "", "", "山谷", "山谷。"⟩]⟩,
    []⟩,
  ⟨65, 234, "六十五", "菌桂",
    "菌桂　味辛，溫，無毒。治百病，養精神，和顏色，為諸藥先聘通使。久服輕身，不老，面生光華，媚好常如童子。生山谷巖崖間。",
    ⟨.main, "菌桂", [
      ⟨.name, "", "", "菌桂", "菌桂　"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "百病", "治百病，"⟩,
      ⟨.effect, "", "養", "精神", "養精神，"⟩,
      ⟨.effect, "", "和", "顏色", "和顏色，"⟩,
      ⟨.pairing, "", "", "為諸藥先聘通使", "為諸藥先聘通使。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "", "不老", "不老，"⟩,
      ⟨.effect, "久服", "", "面生光華", "面生光華，"⟩,
      ⟨.effect, "久服", "", "媚好常如童子", "媚好常如童子。"⟩,
      ⟨.habitat, "", "", "山谷巖崖間", "生山谷巖崖間。"⟩]⟩,
    []⟩,
  ⟨66, 237, "六十六", "松脂",
    "松脂　一名松膏。一名松肪。味苦，溫，無毒。治癰疽，惡瘡，頭瘍，白禿，疥瘙，風氣，安五臟，除熱。久服輕身，不老，延年。生山谷。",
    ⟨.main, "松脂", [
      ⟨.name, "", "", "松脂", "松脂　"⟩,
      ⟨.alias, "", "", "松膏", "一名松膏。"⟩,
      ⟨.alias, "", "", "松肪", "一名松肪。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "癰疽", "治癰疽，"⟩,
      ⟨.indication, "", "", "惡瘡", "惡瘡，"⟩,
      ⟨.indication, "", "", "頭瘍", "頭瘍，"⟩,
      ⟨.indication, "", "", "白禿", "白禿，"⟩,
      ⟨.indication, "", "", "疥瘙", "疥瘙，"⟩,
      ⟨.indication, "", "", "風氣", "風氣，"⟩,
      ⟨.effect, "", "安", "五臟", "安五臟，"⟩,
      ⟨.effect, "", "除", "熱", "除熱。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "", "不老", "不老，"⟩,
      ⟨.effect, "久服", "延", "年", "延年。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨67, 240, "六十七", "槐實",
    "槐實　味苦，寒，無毒。治五內邪氣熱，止涎唾，補絕傷，五痔，火瘡，婦人乳瘕，子臟急痛。生平澤。",
    ⟨.main, "槐實", [
      ⟨.name, "", "", "槐實", "槐實　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "五內邪氣熱", "治五內邪氣熱，"⟩,
      ⟨.effect, "", "止", "涎唾", "止涎唾，"⟩,
      ⟨.effect, "", "補", "絕傷", "補絕傷，"⟩,
      ⟨.indication, "", "", "五痔", "五痔，"⟩,
      ⟨.indication, "", "", "火瘡", "火瘡，"⟩,
      ⟨.indication, "", "", "婦人乳瘕", "婦人乳瘕，"⟩,
      ⟨.indication, "", "", "子臟急痛", "子臟急痛。"⟩,
      ⟨.habitat, "", "", "平澤", "生平澤。"⟩]⟩,
    []⟩,
  ⟨68, 243, "六十八", "枸杞",
    "枸杞　一名杞根，一名地骨，一名枸忌，一名地輔。味苦，寒，無毒。治五內邪氣，熱中，消渴，周痹。久服堅筋骨，輕身，不老。生平澤及諸丘陵阪岸。",
    ⟨.main, "枸杞", [
      ⟨.name, "", "", "枸杞", "枸杞　"⟩,
      ⟨.alias, "", "", "杞根", "一名杞根，"⟩,
      ⟨.alias, "", "", "地骨", "一名地骨，"⟩,
      ⟨.alias, "", "", "枸忌", "一名枸忌，"⟩,
      ⟨.alias, "", "", "地輔", "一名地輔。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "五內邪氣", "治五內邪氣，"⟩,
      ⟨.indication, "", "", "熱中", "熱中，"⟩,
      ⟨.indication, "", "", "消渴", "消渴，"⟩,
      ⟨.indication, "", "", "周痹", "周痹。"⟩,
      ⟨.effect, "久服", "堅", "筋骨", "久服堅筋骨，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身，"⟩,
      ⟨.effect, "久服", "", "不老", "不老。"⟩,
      ⟨.habitat, "", "", "平澤及諸丘陵阪岸", "生平澤及諸丘陵阪岸。"⟩]⟩,
    []⟩,
  ⟨69, 246, "六十九", "柏實",
    "柏實　味甘，平，無毒。治驚悸，安五臟，益氣，除風濕痹。久服令人潤澤，美色，耳目聰明，不饑，不老，輕身，延年。生山谷。",
    ⟨.main, "柏實", [
      ⟨.name, "", "", "柏實", "柏實　"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "驚悸", "治驚悸，"⟩,
      ⟨.effect, "", "安", "五臟", "安五臟，"⟩,
      ⟨.effect, "", "益", "氣", "益氣，"⟩,
      ⟨.effect, "", "除", "風濕痹", "除風濕痹。"⟩,
      ⟨.effect, "久服", "令人", "潤澤", "久服令人潤澤，"⟩,
      ⟨.effect, "久服", "", "美色", "美色，"⟩,
      ⟨.effect, "久服", "", "耳目聰明", "耳目聰明，"⟩,
      ⟨.effect, "久服", "", "不饑", "不饑，"⟩,
      ⟨.effect, "久服", "", "不老", "不老，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身，"⟩,
      ⟨.effect, "久服", "延", "年", "延年。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨70, 249, "七十", "茯苓",
    "茯苓　一名茯菟。味甘，平，無毒。治胸脅逆氣，憂恚，驚邪，恐悸，心下結痛，寒熱，煩滿，欬逆。止口焦，舌乾，利小便。久服安魂魄，養神，不饑，延年。生山谷大松下。",
    ⟨.main, "茯苓", [
      ⟨.name, "", "", "茯苓", "茯苓　"⟩,
      ⟨.alias, "", "", "茯菟", "一名茯菟。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "胸脅逆氣", "治胸脅逆氣，"⟩,
      ⟨.indication, "", "", "憂恚", "憂恚，"⟩,
      ⟨.indication, "", "", "驚邪", "驚邪，"⟩,
      ⟨.indication, "", "", "恐悸", "恐悸，"⟩,
      ⟨.indication, "", "", "心下結痛", "心下結痛，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.indication, "", "", "煩滿", "煩滿，"⟩,
      ⟨.indication, "", "", "欬逆", "欬逆。"⟩,
      ⟨.effect, "", "止", "口焦", "止口焦，"⟩,
      ⟨.uncertain, "", "", "舌乾", "舌乾，"⟩,
      ⟨.effect, "", "利", "小便", "利小便。"⟩,
      ⟨.effect, "久服", "安", "魂魄", "久服安魂魄，"⟩,
      ⟨.effect, "久服", "養", "神", "養神，"⟩,
      ⟨.effect, "久服", "", "不饑", "不饑，"⟩,
      ⟨.effect, "久服", "延", "年", "延年。"⟩,
      ⟨.habitat, "", "", "山谷大松下", "生山谷大松下。"⟩]⟩,
    []⟩,
  ⟨71, 252, "七十一", "榆皮",
    "榆皮　一名零榆。味甘，平，無毒。治大小便不通，利水道，除邪氣，外服輕身，不饑。其實尤良。生山谷。",
    ⟨.main, "榆皮", [
      ⟨.name, "", "", "榆皮", "榆皮　"⟩,
      ⟨.alias, "", "", "零榆", "一名零榆。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "大小便不通", "治大小便不通，"⟩,
      ⟨.effect, "", "利", "水道", "利水道，"⟩,
      ⟨.effect, "", "除", "邪氣", "除邪氣，"⟩,
      ⟨.effect, "外服", "", "輕身", "外服輕身，"⟩,
      ⟨.effect, "外服", "", "不饑", "不饑。"⟩]⟩,
    [⟨.part, "其實", [
      ⟨.name, "", "", "其實", "其實"⟩,
      ⟨.description, "", "", "尤良", "尤良。"⟩]⟩,
    ⟨.context, "榆皮", [
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩]⟩,
  ⟨72, 255, "七十二", "酸棗",
    "酸棗　味酸，平，無毒。治心腹寒熱，邪結氣聚，四肢酸疼，濕痹。久服安五臟，輕身，延年。生川澤。",
    ⟨.main, "酸棗", [
      ⟨.name, "", "", "酸棗", "酸棗　"⟩,
      ⟨.taste, "", "", "酸", "味酸，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "心腹寒熱", "治心腹寒熱，"⟩,
      ⟨.indication, "", "", "邪結氣聚", "邪結氣聚，"⟩,
      ⟨.indication, "", "", "四肢酸疼", "四肢酸疼，"⟩,
      ⟨.indication, "", "", "濕痹", "濕痹。"⟩,
      ⟨.effect, "久服", "安", "五臟", "久服安五臟，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身，"⟩,
      ⟨.effect, "久服", "延", "年", "延年。"⟩,
      ⟨.habitat, "", "", "川澤", "生川澤。"⟩]⟩,
    []⟩,
  ⟨73, 258, "七十三", "蔓荊實",
    "蔓荊實　味苦，微寒，無毒。治筋骨間寒熱，濕痹，拘攣，明目，堅齒，利九竅，去白蟲、長蟲。久服輕身，耐老。小荊實亦等。",
    ⟨.main, "蔓荊實", [
      ⟨.name, "", "", "蔓荊實", "蔓荊實　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "微寒", "微寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "筋骨間寒熱", "治筋骨間寒熱，"⟩,
      ⟨.indication, "", "", "濕痹", "濕痹，"⟩,
      ⟨.indication, "", "", "拘攣", "拘攣，"⟩,
      ⟨.effect, "", "明", "目", "明目，"⟩,
      ⟨.effect, "", "堅", "齒", "堅齒，"⟩,
      ⟨.effect, "", "利", "九竅", "利九竅，"⟩,
      ⟨.effect, "", "去", "白蟲、長蟲", "去白蟲、長蟲。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "", "耐老", "耐老。"⟩]⟩,
    [⟨.added, "小荊實", [
      ⟨.name, "", "", "小荊實", "小荊實"⟩,
      ⟨.uncertain, "", "", "亦等", "亦等。"⟩]⟩]⟩,
  ⟨74, 261, "七十四", "辛夷",
    "辛夷　一名辛矧，一名侯桃，一名房木。味辛，溫，無毒。治五臟，身體寒熱，風頭，腦痛，面䵟。久服下氣，輕身，明目，增年，耐老。生川谷。",
    ⟨.main, "辛夷", [
      ⟨.name, "", "", "辛夷", "辛夷　"⟩,
      ⟨.alias, "", "", "辛矧", "一名辛矧，"⟩,
      ⟨.alias, "", "", "侯桃", "一名侯桃，"⟩,
      ⟨.alias, "", "", "房木", "一名房木。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "五臟", "治五臟，"⟩,
      ⟨.indication, "", "", "身體寒熱", "身體寒熱，"⟩,
      ⟨.indication, "", "", "風頭", "風頭，"⟩,
      ⟨.indication, "", "", "腦痛", "腦痛，"⟩,
      ⟨.indication, "", "", "面䵟", "面䵟。"⟩,
      ⟨.effect, "久服", "下", "氣", "久服下氣，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身，"⟩,
      ⟨.effect, "久服", "明", "目", "明目，"⟩,
      ⟨.effect, "久服", "增", "年", "增年，"⟩,
      ⟨.effect, "久服", "", "耐老", "耐老。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨75, 264, "七十五", "五加皮",
    "五加皮　一名犲漆。味辛，溫，無毒。治心腹疝氣，腹痛，益氣，治躄，小兒不能行，疽瘡，陰蝕。",
    ⟨.main, "五加皮", [
      ⟨.name, "", "", "五加皮", "五加皮　"⟩,
      ⟨.alias, "", "", "犲漆", "一名犲漆。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "心腹疝氣", "治心腹疝氣，"⟩,
      ⟨.indication, "", "", "腹痛", "腹痛，"⟩,
      ⟨.effect, "", "益", "氣", "益氣，"⟩,
      ⟨.indication, "", "", "躄", "治躄，"⟩,
      ⟨.indication, "", "", "小兒不能行", "小兒不能行，"⟩,
      ⟨.indication, "", "", "疽瘡", "疽瘡，"⟩,
      ⟨.indication, "", "", "陰蝕", "陰蝕。"⟩]⟩,
    []⟩,
  ⟨76, 267, "七十六", "杜仲",
    "杜仲　一名思仙。味辛，平，無毒。治腰脊痛，補中，益精氣，堅筋骨，強志，除陰下癢濕，小便餘瀝。久服輕身，耐老。生山谷。",
    ⟨.main, "杜仲", [
      ⟨.name, "", "", "杜仲", "杜仲　"⟩,
      ⟨.alias, "", "", "思仙", "一名思仙。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "腰脊痛", "治腰脊痛，"⟩,
      ⟨.effect, "", "補", "中", "補中，"⟩,
      ⟨.effect, "", "益", "精氣", "益精氣，"⟩,
      ⟨.effect, "", "堅", "筋骨", "堅筋骨，"⟩,
      ⟨.effect, "", "強", "志", "強志，"⟩,
      ⟨.effect, "", "除", "陰下癢濕", "除陰下癢濕，"⟩,
      ⟨.indication, "", "", "小便餘瀝", "小便餘瀝。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "", "耐老", "耐老。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨77, 270, "七十七", "女貞實",
    "女貞實　味苦，平，無毒。主補中，安五臟，養精神，除百疾，久服肥健，輕身，不老，生川谷。",
    ⟨.main, "女貞實", [
      ⟨.name, "", "", "女貞實", "女貞實　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "補", "中", "主補中，"⟩,
      ⟨.effect, "", "安", "五臟", "安五臟，"⟩,
      ⟨.effect, "", "養", "精神", "養精神，"⟩,
      ⟨.effect, "", "除", "百疾", "除百疾，"⟩,
      ⟨.effect, "久服", "", "肥健", "久服肥健，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身，"⟩,
      ⟨.effect, "久服", "", "不老", "不老，"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨78, 273, "七十八", "蕤核",
    "蕤核　味甘，溫，無毒。治心腹邪結氣。明目，目赤痛傷，淚出。久服輕身，益氣，不饑。齆鼻。生川谷。",
    ⟨.main, "蕤核", [
      ⟨.name, "", "", "蕤核", "蕤核　"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "心腹邪結氣", "治心腹邪結氣。"⟩,
      ⟨.effect, "", "明", "目", "明目，"⟩,
      ⟨.indication, "", "", "目赤痛傷", "目赤痛傷，"⟩,
      ⟨.indication, "", "", "淚出", "淚出。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "益", "氣", "益氣，"⟩,
      ⟨.effect, "久服", "", "不饑", "不饑。"⟩,
      ⟨.uncertain, "", "", "齆鼻", "齆鼻。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩]

#guard rows.all Drug.wellFormed

theorem ordered : rows.map Drug.number = List.range' 64 15 ∧
    rows.map Drug.line = List.range' 231 15 3 := ⟨rfl, rfl⟩

theorem consistent : ∃ m, Fits rows m := ⟨_, compatible rows⟩

theorem fulingRecorded1 : has rows ⟨70, .main, "茯苓", .effect, "", "利", "小便"⟩ = true := by decide

theorem fulingRecorded1InModel : ∀ m, Fits rows m → m ⟨70, .main, "茯苓", .effect, "", "利", "小便"⟩ :=
  entails rows _ fulingRecorded1

theorem fulingRecorded2 : has rows ⟨70, .main, "茯苓", .effect, "久服", "安", "魂魄"⟩ = true := by decide

theorem fulingRecorded2InModel : ∀ m, Fits rows m → m ⟨70, .main, "茯苓", .effect, "久服", "安", "魂魄"⟩ :=
  entails rows _ fulingRecorded2

theorem fulingRecorded3 : has rows ⟨70, .main, "茯苓", .effect, "久服", "養", "神"⟩ = true := by decide

theorem fulingRecorded3InModel : ∀ m, Fits rows m → m ⟨70, .main, "茯苓", .effect, "久服", "養", "神"⟩ :=
  entails rows _ fulingRecorded3

theorem fulingMissing1 : has rows ⟨70, .main, "茯苓", .effect, "久服", "利", "小便"⟩ = false := by decide

theorem fulingOpen1 :
    (∃ m, Fits rows m ∧ m ⟨70, .main, "茯苓", .effect, "久服", "利", "小便"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨70, .main, "茯苓", .effect, "久服", "利", "小便"⟩) :=
  blocked rows _ fulingMissing1

theorem fulingMissing2 : has rows ⟨70, .main, "茯苓", .effect, "", "安", "魂魄"⟩ = false := by decide

theorem fulingOpen2 :
    (∃ m, Fits rows m ∧ m ⟨70, .main, "茯苓", .effect, "", "安", "魂魄"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨70, .main, "茯苓", .effect, "", "安", "魂魄"⟩) :=
  blocked rows _ fulingMissing2

theorem guiRecorded1 : has rows ⟨64, .main, "牡桂", .nature, "", "", "溫"⟩ = true := by decide

theorem guiRecorded1InModel : ∀ m, Fits rows m → m ⟨64, .main, "牡桂", .nature, "", "", "溫"⟩ :=
  entails rows _ guiRecorded1

theorem guiRecorded2 : has rows ⟨65, .main, "菌桂", .nature, "", "", "溫"⟩ = true := by decide

theorem guiRecorded2InModel : ∀ m, Fits rows m → m ⟨65, .main, "菌桂", .nature, "", "", "溫"⟩ :=
  entails rows _ guiRecorded2

theorem guiRecorded3 : has rows ⟨64, .main, "牡桂", .effect, "", "利", "關節"⟩ = true := by decide

theorem guiRecorded3InModel : ∀ m, Fits rows m → m ⟨64, .main, "牡桂", .effect, "", "利", "關節"⟩ :=
  entails rows _ guiRecorded3

theorem guiRecorded4 : has rows ⟨65, .main, "菌桂", .pairing, "", "", "為諸藥先聘通使"⟩ = true := by decide

theorem guiRecorded4InModel : ∀ m, Fits rows m → m ⟨65, .main, "菌桂", .pairing, "", "", "為諸藥先聘通使"⟩ :=
  entails rows _ guiRecorded4

theorem guiMissing1 : has rows ⟨65, .main, "菌桂", .effect, "", "利", "關節"⟩ = false := by decide

theorem guiOpen1 :
    (∃ m, Fits rows m ∧ m ⟨65, .main, "菌桂", .effect, "", "利", "關節"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨65, .main, "菌桂", .effect, "", "利", "關節"⟩) :=
  blocked rows _ guiMissing1

theorem guiMissing2 : has rows ⟨64, .main, "牡桂", .pairing, "", "", "為諸藥先聘通使"⟩ = false := by decide

theorem guiOpen2 :
    (∃ m, Fits rows m ∧ m ⟨64, .main, "牡桂", .pairing, "", "", "為諸藥先聘通使"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨64, .main, "牡桂", .pairing, "", "", "為諸藥先聘通使"⟩) :=
  blocked rows _ guiMissing2

def findings : List Finding := [
  table "BC064" rows [``consistent, ``ordered]
    "牡桂、菌桂名中同有桂，仍按条号分别列项。榆皮之实另列。小荆实亦等的等同范围、蕤核齆鼻的承接待辨。",
  { id := "BC064.fuling"
    question := "茯苓的利小便和安魂魄是否共享久服条件？"
    evidence := [⟨"BC064", 250, "止口焦，舌乾，利小便。久服安魂魄，養神，不饑，延年。"⟩]
    premises := ["久服从下一句起算。舌干是否承接止字暂不定。"]
    result := "利小便见于久服之前，安魂魄、养神在久服之下。交换条件均无据。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``fulingRecorded1InModel, ``fulingRecorded1, ``fulingRecorded2InModel, ``fulingRecorded2, ``fulingRecorded3InModel, ``fulingRecorded3, ``fulingOpen1, ``fulingMissing1, ``fulingOpen2, ``fulingMissing2]
    data := Json.obj [("check1", checkClaim rows ⟨70, .main, "茯苓", .effect, "", "利", "小便"⟩), ("check2", checkClaim rows ⟨70, .main, "茯苓", .effect, "久服", "安", "魂魄"⟩), ("check3", checkClaim rows ⟨70, .main, "茯苓", .effect, "久服", "養", "神"⟩), ("check4", checkClaim rows ⟨70, .main, "茯苓", .effect, "久服", "利", "小便"⟩), ("check5", checkClaim rows ⟨70, .main, "茯苓", .effect, "", "安", "魂魄"⟩)] },
  { id := "BC064.gui"
    question := "同有桂字、辛温能否使两条的叙述相互通用？"
    evidence := [⟨"BC064", 232, "利關節，補中益氣"⟩, ⟨"BC064", 235, "為諸藥先聘通使"⟩]
    premises := ["以第 64、65 条为两个主条。配伍称谓不解释成疗效。"]
    result := "牡桂列利关节，菌桂列为诸药先聘通使。辛温相同仍不能交换这两项。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``guiRecorded1InModel, ``guiRecorded1, ``guiRecorded2InModel, ``guiRecorded2, ``guiRecorded3InModel, ``guiRecorded3, ``guiRecorded4InModel, ``guiRecorded4, ``guiOpen1, ``guiMissing1, ``guiOpen2, ``guiMissing2]
    data := Json.obj [("check1", checkClaim rows ⟨64, .main, "牡桂", .nature, "", "", "溫"⟩), ("check2", checkClaim rows ⟨65, .main, "菌桂", .nature, "", "", "溫"⟩), ("check3", checkClaim rows ⟨64, .main, "牡桂", .effect, "", "利", "關節"⟩), ("check4", checkClaim rows ⟨65, .main, "菌桂", .pairing, "", "", "為諸藥先聘通使"⟩), ("check5", checkClaim rows ⟨65, .main, "菌桂", .effect, "", "利", "關節"⟩), ("check6", checkClaim rows ⟨64, .main, "牡桂", .pairing, "", "", "為諸藥先聘通使"⟩)] }]

end MedicalHarness.Studies.BC064
