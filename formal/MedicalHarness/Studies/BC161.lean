import MedicalHarness.Studies.BCCore

namespace MedicalHarness.Studies.BC161
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.MateriaMedica
open MedicalHarness.Studies.BCCore

def rows : List Drug := [
  ⟨161, 524, "一六一", "牡丹",
    "牡丹　一名鹿韭。一名鼠姑。味辛，寒，無毒。治寒熱，中風，瘛瘲，痙，驚癇，邪氣，除癥堅，瘀血留舍腸胃，安五臟，療癰瘡。生山谷。",
    ⟨.main, "牡丹", [
      ⟨.name, "", "", "牡丹", "牡丹　"⟩,
      ⟨.alias, "", "", "鹿韭", "一名鹿韭。"⟩,
      ⟨.alias, "", "", "鼠姑", "一名鼠姑。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "寒熱", "治寒熱，"⟩,
      ⟨.indication, "", "", "中風", "中風，"⟩,
      ⟨.indication, "", "", "瘛瘲", "瘛瘲，"⟩,
      ⟨.indication, "", "", "痙", "痙，"⟩,
      ⟨.indication, "", "", "驚癇", "驚癇，"⟩,
      ⟨.indication, "", "", "邪氣", "邪氣，"⟩,
      ⟨.effect, "", "除", "癥堅", "除癥堅，"⟩,
      ⟨.indication, "", "", "瘀血留舍腸胃", "瘀血留舍腸胃，"⟩,
      ⟨.effect, "", "安", "五臟", "安五臟，"⟩,
      ⟨.indication, "", "", "癰瘡", "療癰瘡。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨162, 527, "一六二", "款冬花",
    "款冬花　一名橐吾。一名顆東。一名虎鬚。一名菟奚。味辛，溫，無毒。治咳逆上氣，善喘，喉痹，諸驚癇，寒熱，邪氣。生山谷及水傍。",
    ⟨.main, "款冬花", [
      ⟨.name, "", "", "款冬花", "款冬花　"⟩,
      ⟨.alias, "", "", "橐吾", "一名橐吾。"⟩,
      ⟨.alias, "", "", "顆東", "一名顆東。"⟩,
      ⟨.alias, "", "", "虎鬚", "一名虎鬚。"⟩,
      ⟨.alias, "", "", "菟奚", "一名菟奚。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "咳逆上氣", "治咳逆上氣，"⟩,
      ⟨.indication, "", "", "善喘", "善喘，"⟩,
      ⟨.indication, "", "", "喉痹", "喉痹，"⟩,
      ⟨.indication, "", "", "諸驚癇", "諸驚癇，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.indication, "", "", "邪氣", "邪氣。"⟩,
      ⟨.habitat, "", "", "山谷及水傍", "生山谷及水傍。"⟩]⟩,
    []⟩,
  ⟨163, 530, "一六三", "石韋",
    "石韋　一名石䩾。味苦，平，無毒。治勞熱邪氣，五癃，閉不通，利小便水道。生山谷石上。",
    ⟨.main, "石韋", [
      ⟨.name, "", "", "石韋", "石韋　"⟩,
      ⟨.alias, "", "", "石䩾", "一名石䩾。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "勞熱邪氣", "治勞熱邪氣，"⟩,
      ⟨.indication, "", "", "五癃", "五癃，"⟩,
      ⟨.indication, "", "", "閉不通", "閉不通，"⟩,
      ⟨.effect, "", "利", "小便水道", "利小便水道。"⟩,
      ⟨.habitat, "", "", "山谷石上", "生山谷石上。"⟩]⟩,
    []⟩,
  ⟨164, 533, "一六四", "馬先蒿",
    "馬先蒿　一名馬屎蒿。味苦，平，無毒。治寒熱，鬼疰，中風，濕痹，女子帶下病，無子。生川澤。",
    ⟨.main, "馬先蒿", [
      ⟨.name, "", "", "馬先蒿", "馬先蒿　"⟩,
      ⟨.alias, "", "", "馬屎蒿", "一名馬屎蒿。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "寒熱", "治寒熱，"⟩,
      ⟨.indication, "", "", "鬼疰", "鬼疰，"⟩,
      ⟨.indication, "", "", "中風", "中風，"⟩,
      ⟨.indication, "", "", "濕痹", "濕痹，"⟩,
      ⟨.indication, "", "", "女子帶下病", "女子帶下病，"⟩,
      ⟨.indication, "", "", "無子", "無子。"⟩,
      ⟨.habitat, "", "", "川澤", "生川澤。"⟩]⟩,
    []⟩,
  ⟨165, 536, "一六五", "女菀",
    "女菀　味辛，溫，無毒。治風寒洒洒，霍亂，泄利，腸鳴上下無常處，驚癇，寒熱，百疾。生川谷或山陽。",
    ⟨.main, "女菀", [
      ⟨.name, "", "", "女菀", "女菀　"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "風寒洒洒", "治風寒洒洒，"⟩,
      ⟨.indication, "", "", "霍亂", "霍亂，"⟩,
      ⟨.indication, "", "", "泄利", "泄利，"⟩,
      ⟨.indication, "", "", "腸鳴上下無常處", "腸鳴上下無常處，"⟩,
      ⟨.indication, "", "", "驚癇", "驚癇，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.indication, "", "", "百疾", "百疾。"⟩,
      ⟨.habitat, "", "", "川谷或山陽", "生川谷或山陽。"⟩]⟩,
    []⟩,
  ⟨166, 539, "一六六", "王孫",
    "王孫　吳名白功草。楚名王孫。齊名長孫。味苦，平，無毒。治五臟邪氣，寒濕痹，四肢疼酸，膝冷痛。生川谷及城郭垣下。",
    ⟨.main, "王孫", [
      ⟨.name, "", "", "王孫", "王孫　"⟩,
      ⟨.alias, "吳", "", "白功草", "吳名白功草。"⟩,
      ⟨.alias, "楚", "", "王孫", "楚名王孫。"⟩,
      ⟨.alias, "齊", "", "長孫", "齊名長孫。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "五臟邪氣", "治五臟邪氣，"⟩,
      ⟨.indication, "", "", "寒濕痹", "寒濕痹，"⟩,
      ⟨.indication, "", "", "四肢疼酸", "四肢疼酸，"⟩,
      ⟨.indication, "", "", "膝冷痛", "膝冷痛。"⟩,
      ⟨.habitat, "", "", "川谷及城郭垣下", "生川谷及城郭垣下。"⟩]⟩,
    []⟩,
  ⟨167, 542, "一六七", "雲實",
    "雲實　味辛，溫，無毒。治泄利，腸澼，殺蟲，蠱毒，去邪惡，結氣，止痛，除寒熱。花，主見鬼精物，多食令人狂走。久服輕身，通神明。生川谷。",
    ⟨.main, "雲實", [
      ⟨.name, "", "", "雲實", "雲實　"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "泄利", "治泄利，"⟩,
      ⟨.indication, "", "", "腸澼", "腸澼，"⟩,
      ⟨.effect, "", "殺", "蟲", "殺蟲，"⟩,
      ⟨.indication, "", "", "蠱毒", "蠱毒，"⟩,
      ⟨.effect, "", "去", "邪惡", "去邪惡，"⟩,
      ⟨.indication, "", "", "結氣", "結氣，"⟩,
      ⟨.effect, "", "止", "痛", "止痛，"⟩,
      ⟨.effect, "", "除", "寒熱", "除寒熱。"⟩]⟩,
    [⟨.part, "花", [
      ⟨.name, "", "", "花", "花，"⟩,
      ⟨.uncertain, "", "", "見鬼精物", "主見鬼精物，"⟩,
      ⟨.effect, "多食", "令人", "狂走", "多食令人狂走。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "通", "神明", "通神明。"⟩]⟩,
    ⟨.context, "雲實", [
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩]⟩,
  ⟨168, 545, "一六八", "爵床",
    "爵床　味鹹，寒，無毒。治腰脊痛不得著床，俛仰艱難。除熱，可作浴湯。生川谷及田野。",
    ⟨.main, "爵床", [
      ⟨.name, "", "", "爵床", "爵床　"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "腰脊痛不得著床", "治腰脊痛不得著床，"⟩,
      ⟨.indication, "", "", "俛仰艱難", "俛仰艱難。"⟩,
      ⟨.effect, "", "除", "熱", "除熱，"⟩,
      ⟨.preparation, "", "", "可作浴湯", "可作浴湯。"⟩,
      ⟨.habitat, "", "", "川谷及田野", "生川谷及田野。"⟩]⟩,
    []⟩,
  ⟨169, 548, "一六九", "黃耆",
    "黃耆　一名戴糝。味甘，微溫，無毒。治癰疽，久敗瘡，排膿止痛，大風癩疾，五痔，鼠瘻，補虛，小兒百病。生山谷。",
    ⟨.main, "黃耆", [
      ⟨.name, "", "", "黃耆", "黃耆　"⟩,
      ⟨.alias, "", "", "戴糝", "一名戴糝。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "微溫", "微溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "癰疽", "治癰疽，"⟩,
      ⟨.indication, "", "", "久敗瘡", "久敗瘡，"⟩,
      ⟨.effect, "", "排", "膿止痛", "排膿止痛，"⟩,
      ⟨.indication, "", "", "大風癩疾", "大風癩疾，"⟩,
      ⟨.indication, "", "", "五痔", "五痔，"⟩,
      ⟨.indication, "", "", "鼠瘻", "鼠瘻，"⟩,
      ⟨.effect, "", "補", "虛", "補虛，"⟩,
      ⟨.indication, "", "", "小兒百病", "小兒百病。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨170, 551, "一七〇", "黃連",
    "黃連　一名王連。味苦，寒，無毒。治熱氣，目痛，眥傷泣出，明目，腸澼，腹痛，下利，婦人陰中腫痛。久服令人不忘。生川谷。",
    ⟨.main, "黃連", [
      ⟨.name, "", "", "黃連", "黃連　"⟩,
      ⟨.alias, "", "", "王連", "一名王連。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "熱氣", "治熱氣，"⟩,
      ⟨.indication, "", "", "目痛", "目痛，"⟩,
      ⟨.indication, "", "", "眥傷泣出", "眥傷泣出，"⟩,
      ⟨.effect, "", "明", "目", "明目，"⟩,
      ⟨.indication, "", "", "腸澼", "腸澼，"⟩,
      ⟨.indication, "", "", "腹痛", "腹痛，"⟩,
      ⟨.indication, "", "", "下利", "下利，"⟩,
      ⟨.indication, "", "", "婦人陰中腫痛", "婦人陰中腫痛。"⟩,
      ⟨.effect, "久服", "令人", "不忘", "久服令人不忘。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨171, 554, "一七一", "五味子",
    "五味子　一名會及。味酸，溫，無毒。主益氣，欬逆上氣，勞傷羸瘦，補不足，強陰，益男子精。生山谷。",
    ⟨.main, "五味子", [
      ⟨.name, "", "", "五味子", "五味子　"⟩,
      ⟨.alias, "", "", "會及", "一名會及。"⟩,
      ⟨.taste, "", "", "酸", "味酸，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "益", "氣", "主益氣，"⟩,
      ⟨.indication, "", "", "欬逆上氣", "欬逆上氣，"⟩,
      ⟨.indication, "", "", "勞傷羸瘦", "勞傷羸瘦，"⟩,
      ⟨.effect, "", "補", "不足", "補不足，"⟩,
      ⟨.effect, "", "強", "陰", "強陰，"⟩,
      ⟨.effect, "", "益", "男子精", "益男子精。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨172, 557, "一七二", "沙參",
    "沙參　一名知母。味苦，微寒，無毒。治血積，驚氣，除寒熱，補中，益肺氣。久服利人。生川谷。",
    ⟨.main, "沙參", [
      ⟨.name, "", "", "沙參", "沙參　"⟩,
      ⟨.alias, "", "", "知母", "一名知母。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "微寒", "微寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "血積", "治血積，"⟩,
      ⟨.indication, "", "", "驚氣", "驚氣，"⟩,
      ⟨.effect, "", "除", "寒熱", "除寒熱，"⟩,
      ⟨.effect, "", "補", "中", "補中，"⟩,
      ⟨.effect, "", "益", "肺氣", "益肺氣。"⟩,
      ⟨.effect, "久服", "利", "人", "久服利人。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨173, 560, "一七三", "桔梗",
    "桔梗　味辛，微溫有小毒。治胸脅痛如刀刺，腹滿，腸鳴幽幽，驚恐悸氣。生山谷。",
    ⟨.main, "桔梗", [
      ⟨.name, "", "", "桔梗", "桔梗　"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "微溫", "微溫"⟩,
      ⟨.toxicity, "", "", "有小毒", "有小毒。"⟩,
      ⟨.indication, "", "", "胸脅痛如刀刺", "治胸脅痛如刀刺，"⟩,
      ⟨.indication, "", "", "腹滿", "腹滿，"⟩,
      ⟨.indication, "", "", "腸鳴幽幽", "腸鳴幽幽，"⟩,
      ⟨.indication, "", "", "驚恐悸氣", "驚恐悸氣。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨174, 563, "一七四", "莨菪子",
    "莨菪子　一名橫唐。味苦，寒，有毒。治齒痛、出蟲，肉痹拘急。使人健行、見鬼。多食令人狂走。久服輕身、走及奔馬。強志，益力，通神。生海濱、川谷。",
    ⟨.main, "莨菪子", [
      ⟨.name, "", "", "莨菪子", "莨菪子　"⟩,
      ⟨.alias, "", "", "橫唐", "一名橫唐。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "齒痛、出蟲", "治齒痛、出蟲，"⟩,
      ⟨.indication, "", "", "肉痹拘急", "肉痹拘急。"⟩,
      ⟨.effect, "", "使人", "健行、見鬼", "使人健行、見鬼。"⟩,
      ⟨.effect, "多食", "令人", "狂走", "多食令人狂走。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身、"⟩,
      ⟨.effect, "久服", "", "走及奔馬", "走及奔馬。"⟩,
      ⟨.uncertain, "", "", "強志", "強志，"⟩,
      ⟨.uncertain, "", "", "益力", "益力，"⟩,
      ⟨.uncertain, "", "", "通神", "通神。"⟩,
      ⟨.habitat, "", "", "海濱、川谷", "生海濱、川谷。"⟩]⟩,
    []⟩,
  ⟨175, 566, "一七五", "陸英",
    "陸英　味苦，寒，無毒。治骨間諸痹，四肢拘攣、疼酸，膝寒痛，陰痿，短氣不足，腳腫。生川谷。",
    ⟨.main, "陸英", [
      ⟨.name, "", "", "陸英", "陸英　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "骨間諸痹", "治骨間諸痹，"⟩,
      ⟨.indication, "", "", "四肢拘攣、疼酸", "四肢拘攣、疼酸，"⟩,
      ⟨.indication, "", "", "膝寒痛", "膝寒痛，"⟩,
      ⟨.indication, "", "", "陰痿", "陰痿，"⟩,
      ⟨.indication, "", "", "短氣不足", "短氣不足，"⟩,
      ⟨.indication, "", "", "腳腫", "腳腫。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨176, 569, "一七六", "姑活",
    "姑活　一名冬葵子。味甘，溫，無毒。治大風邪氣，濕痹寒痛。久服輕身，益壽，耐老。",
    ⟨.main, "姑活", [
      ⟨.name, "", "", "姑活", "姑活　"⟩,
      ⟨.alias, "", "", "冬葵子", "一名冬葵子。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "大風邪氣", "治大風邪氣，"⟩,
      ⟨.indication, "", "", "濕痹寒痛", "濕痹寒痛。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "益", "壽", "益壽，"⟩,
      ⟨.effect, "久服", "", "耐老", "耐老。"⟩]⟩,
    []⟩,
  ⟨177, 572, "一七七", "屈草",
    "屈草　味苦，微寒，無毒。治胸脅下痛，邪氣，腸間寒熱，陰痹。久服輕身，益氣，耐老。生川澤。",
    ⟨.main, "屈草", [
      ⟨.name, "", "", "屈草", "屈草　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "微寒", "微寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "胸脅下痛", "治胸脅下痛，"⟩,
      ⟨.indication, "", "", "邪氣", "邪氣，"⟩,
      ⟨.indication, "", "", "腸間寒熱", "腸間寒熱，"⟩,
      ⟨.indication, "", "", "陰痹", "陰痹。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "益", "氣", "益氣，"⟩,
      ⟨.effect, "久服", "", "耐老", "耐老。"⟩,
      ⟨.habitat, "", "", "川澤", "生川澤。"⟩]⟩,
    []⟩,
  ⟨178, 575, "一七八", "別羇",
    "別羇　味苦，微溫，無毒。治風寒濕痹，身重，四肢疼酸，寒邪，歷節痛。生川谷。",
    ⟨.main, "別羇", [
      ⟨.name, "", "", "別羇", "別羇　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "微溫", "微溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "風寒濕痹", "治風寒濕痹，"⟩,
      ⟨.indication, "", "", "身重", "身重，"⟩,
      ⟨.indication, "", "", "四肢疼酸", "四肢疼酸，"⟩,
      ⟨.indication, "", "", "寒邪", "寒邪，"⟩,
      ⟨.indication, "", "", "歷節痛", "歷節痛。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨179, 578, "一七九", "翹根",
    "翹根　味甘，寒，有小毒。治下熱氣，益陰精，令人面悅好，明目。久服輕身，耐老。生平澤。",
    ⟨.main, "翹根", [
      ⟨.name, "", "", "翹根", "翹根　"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "有小毒", "有小毒。"⟩,
      ⟨.uncertain, "", "", "治下熱氣", "治下熱氣，"⟩,
      ⟨.effect, "", "益", "陰精", "益陰精，"⟩,
      ⟨.effect, "", "令人", "面悅好", "令人面悅好，"⟩,
      ⟨.effect, "", "明", "目", "明目。"⟩,
      ⟨.effect, "久服", "", "輕身", "久服輕身，"⟩,
      ⟨.effect, "久服", "", "耐老", "耐老。"⟩,
      ⟨.habitat, "", "", "平澤", "生平澤。"⟩]⟩,
    []⟩,
  ⟨180, 581, "一八〇", "萱草",
    "萱草　一名忘憂。一名宜男。一名歧女。味甘，平，無毒。主安五臟，利心志，令心好歡樂無憂，輕身，明目。",
    ⟨.main, "萱草", [
      ⟨.name, "", "", "萱草", "萱草　"⟩,
      ⟨.alias, "", "", "忘憂", "一名忘憂。"⟩,
      ⟨.alias, "", "", "宜男", "一名宜男。"⟩,
      ⟨.alias, "", "", "歧女", "一名歧女。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "安", "五臟", "主安五臟，"⟩,
      ⟨.effect, "", "利", "心志", "利心志，"⟩,
      ⟨.effect, "", "令", "心好歡樂無憂", "令心好歡樂無憂，"⟩,
      ⟨.effect, "", "", "輕身", "輕身，"⟩,
      ⟨.effect, "", "明", "目", "明目。"⟩]⟩,
    []⟩]

#guard rows.all Drug.wellFormed

theorem ordered : rows.map Drug.number = List.range' 161 20 ∧
    rows.map Drug.line = List.range' 524 20 3 := ⟨rfl, rfl⟩

theorem consistent : ∃ m, Fits rows m := ⟨_, compatible rows⟩

theorem wordOrderRecorded1 : has rows ⟨163, .main, "石韋", .effect, "", "利", "小便水道"⟩ = true := by decide

theorem wordOrderRecorded1InModel : ∀ m, Fits rows m → m ⟨163, .main, "石韋", .effect, "", "利", "小便水道"⟩ :=
  entails rows _ wordOrderRecorded1

theorem wordOrderMissing1 : has rows ⟨163, .main, "石韋", .effect, "", "利", "水道小便"⟩ = false := by decide

theorem wordOrderOpen1 :
    (∃ m, Fits rows m ∧ m ⟨163, .main, "石韋", .effect, "", "利", "水道小便"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨163, .main, "石韋", .effect, "", "利", "水道小便"⟩) :=
  blocked rows _ wordOrderMissing1

theorem wordOrderMissing2 : has rows ⟨163, .main, "石韋", .effect, "", "利", "小便"⟩ = false := by decide

theorem wordOrderOpen2 :
    (∃ m, Fits rows m ∧ m ⟨163, .main, "石韋", .effect, "", "利", "小便"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨163, .main, "石韋", .effect, "", "利", "小便"⟩) :=
  blocked rows _ wordOrderMissing2

theorem durationRecorded1 : has rows ⟨174, .main, "莨菪子", .effect, "多食", "令人", "狂走"⟩ = true := by decide

theorem durationRecorded1InModel : ∀ m, Fits rows m → m ⟨174, .main, "莨菪子", .effect, "多食", "令人", "狂走"⟩ :=
  entails rows _ durationRecorded1

theorem durationRecorded2 : has rows ⟨174, .main, "莨菪子", .effect, "久服", "", "輕身"⟩ = true := by decide

theorem durationRecorded2InModel : ∀ m, Fits rows m → m ⟨174, .main, "莨菪子", .effect, "久服", "", "輕身"⟩ :=
  entails rows _ durationRecorded2

theorem durationRecorded3 : has rows ⟨174, .main, "莨菪子", .effect, "久服", "", "走及奔馬"⟩ = true := by decide

theorem durationRecorded3InModel : ∀ m, Fits rows m → m ⟨174, .main, "莨菪子", .effect, "久服", "", "走及奔馬"⟩ :=
  entails rows _ durationRecorded3

theorem durationMissing1 : has rows ⟨174, .main, "莨菪子", .effect, "久服", "令人", "狂走"⟩ = false := by decide

theorem durationOpen1 :
    (∃ m, Fits rows m ∧ m ⟨174, .main, "莨菪子", .effect, "久服", "令人", "狂走"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨174, .main, "莨菪子", .effect, "久服", "令人", "狂走"⟩) :=
  blocked rows _ durationMissing1

theorem durationMissing2 : has rows ⟨174, .main, "莨菪子", .effect, "多食", "", "輕身"⟩ = false := by decide

theorem durationOpen2 :
    (∃ m, Fits rows m ∧ m ⟨174, .main, "莨菪子", .effect, "多食", "", "輕身"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨174, .main, "莨菪子", .effect, "多食", "", "輕身"⟩) :=
  blocked rows _ durationMissing2

theorem bellflowerRecorded1 : has rows ⟨173, .main, "桔梗", .nature, "", "", "微溫"⟩ = true := by decide

theorem bellflowerRecorded1InModel : ∀ m, Fits rows m → m ⟨173, .main, "桔梗", .nature, "", "", "微溫"⟩ :=
  entails rows _ bellflowerRecorded1

theorem bellflowerRecorded2 : has rows ⟨173, .main, "桔梗", .toxicity, "", "", "有小毒"⟩ = true := by decide

theorem bellflowerRecorded2InModel : ∀ m, Fits rows m → m ⟨173, .main, "桔梗", .toxicity, "", "", "有小毒"⟩ :=
  entails rows _ bellflowerRecorded2

def findings : List Finding := [
  table "BC161" rows [``consistent, ``ordered]
    "第 167 条主见鬼精物可能指病证，也可能是所述作用，暂不判定。多食、久服暂就近接花。第 173 条微温有小毒依性与毒性分开。第 174 条强志至通神是否继续承接久服未定。",
  { id := "BC161.wordOrder"
    question := "石韦能否按车前子的词序改写？"
    evidence := [⟨"BC161", 531, "五癃，閉不通，利小便水道"⟩]
    premises := ["参照第 16 条利水道小便。两处都仅切出利，后面的对象保留原次序。"]
    result := "石韦为利小便水道。倒序或截成利小便都不能在本条获得明文依据。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``wordOrderRecorded1InModel, ``wordOrderRecorded1, ``wordOrderOpen1, ``wordOrderMissing1, ``wordOrderOpen2, ``wordOrderMissing2]
    data := Json.obj [("check1", checkClaim rows ⟨163, .main, "石韋", .effect, "", "利", "小便水道"⟩), ("check2", checkClaim rows ⟨163, .main, "石韋", .effect, "", "利", "水道小便"⟩), ("check3", checkClaim rows ⟨163, .main, "石韋", .effect, "", "利", "小便"⟩)] },
  { id := "BC161.duration"
    question := "莨菪子的多食、久服可否互作条件？"
    evidence := [⟨"BC161", 564, "多食令人狂走。久服輕身、走及奔馬。"⟩]
    premises := ["两个条件分别起句。令人狂走保留原述，不当作治疗目的。"]
    result := "多食与令人狂走相连，久服与轻身、走及奔马相连。调换条件不成立于所有扩充模型。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``durationRecorded1InModel, ``durationRecorded1, ``durationRecorded2InModel, ``durationRecorded2, ``durationRecorded3InModel, ``durationRecorded3, ``durationOpen1, ``durationMissing1, ``durationOpen2, ``durationMissing2]
    data := Json.obj [("check1", checkClaim rows ⟨174, .main, "莨菪子", .effect, "多食", "令人", "狂走"⟩), ("check2", checkClaim rows ⟨174, .main, "莨菪子", .effect, "久服", "", "輕身"⟩), ("check3", checkClaim rows ⟨174, .main, "莨菪子", .effect, "久服", "", "走及奔馬"⟩), ("check4", checkClaim rows ⟨174, .main, "莨菪子", .effect, "久服", "令人", "狂走"⟩), ("check5", checkClaim rows ⟨174, .main, "莨菪子", .effect, "多食", "", "輕身"⟩)] },
  { id := "BC161.bellflower"
    question := "连写的微温有小毒是否只记录了药性？"
    evidence := [⟨"BC161", 561, "味辛，微溫有小毒"⟩]
    premises := ["微温归性，有小毒使用既有程度标记。"]
    result := "两项可以分别查回，程度为小毒。"
    status := .proved
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``bellflowerRecorded1InModel, ``bellflowerRecorded1, ``bellflowerRecorded2InModel, ``bellflowerRecorded2]
    data := Json.obj [("check1", checkClaim rows ⟨173, .main, "桔梗", .nature, "", "", "微溫"⟩), ("check2", checkClaim rows ⟨173, .main, "桔梗", .toxicity, "", "", "有小毒"⟩)] }]

end MedicalHarness.Studies.BC161
