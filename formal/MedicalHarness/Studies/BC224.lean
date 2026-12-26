import MedicalHarness.Studies.BCCore

namespace MedicalHarness.Studies.BC224
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.MateriaMedica
open MedicalHarness.Studies.BCCore

def rows : List Drug := [
  ⟨224, 713, "二二四", "髮髲",
    "髮髲　味苦，溫，無毒。治五癃，關格不通。利小便水道。治小兒癇，大人痙，仍自還神化。",
    ⟨.main, "髮髲", [
      ⟨.name, "", "", "髮髲", "髮髲　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "五癃", "治五癃，"⟩,
      ⟨.indication, "", "", "關格不通", "關格不通。"⟩,
      ⟨.effect, "", "利", "小便水道", "利小便水道。"⟩,
      ⟨.indication, "", "", "小兒癇", "治小兒癇，"⟩,
      ⟨.indication, "", "", "大人痙", "大人痙，"⟩,
      ⟨.description, "", "", "仍自還神化", "仍自還神化。"⟩]⟩,
    []⟩,
  ⟨225, 716, "二二五", "白馬莖",
    "白馬莖，味鹹，平，無毒。治傷中，脈絕，陰不起，強志，益氣，長肌肉，肥健，生子。眼，平。治驚癇，腹滿，瘧疾。懸蹄，平。治驚邪，瘛瘲，乳難，辟惡氣，鬼毒，蠱疰，不祥。生平澤。",
    ⟨.main, "白馬莖", [
      ⟨.name, "", "", "白馬莖", "白馬莖，"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "傷中", "治傷中，"⟩,
      ⟨.indication, "", "", "脈絕", "脈絕，"⟩,
      ⟨.indication, "", "", "陰不起", "陰不起，"⟩,
      ⟨.effect, "", "強", "志", "強志，"⟩,
      ⟨.effect, "", "益", "氣", "益氣，"⟩,
      ⟨.effect, "", "長", "肌肉", "長肌肉，"⟩,
      ⟨.effect, "", "", "肥健", "肥健，"⟩,
      ⟨.effect, "", "", "生子", "生子。"⟩]⟩,
    [⟨.part, "眼", [
      ⟨.name, "", "", "眼", "眼，"⟩,
      ⟨.nature, "", "", "平", "平。"⟩,
      ⟨.indication, "", "", "驚癇", "治驚癇，"⟩,
      ⟨.indication, "", "", "腹滿", "腹滿，"⟩,
      ⟨.indication, "", "", "瘧疾", "瘧疾。"⟩]⟩,
    ⟨.part, "懸蹄", [
      ⟨.name, "", "", "懸蹄", "懸蹄，"⟩,
      ⟨.nature, "", "", "平", "平。"⟩,
      ⟨.indication, "", "", "驚邪", "治驚邪，"⟩,
      ⟨.indication, "", "", "瘛瘲", "瘛瘲，"⟩,
      ⟨.indication, "", "", "乳難", "乳難，"⟩,
      ⟨.effect, "", "辟", "惡氣", "辟惡氣，"⟩,
      ⟨.indication, "", "", "鬼毒", "鬼毒，"⟩,
      ⟨.indication, "", "", "蠱疰", "蠱疰，"⟩,
      ⟨.indication, "", "", "不祥", "不祥。"⟩]⟩,
    ⟨.context, "白馬莖", [
      ⟨.habitat, "", "", "平澤", "生平澤。"⟩]⟩]⟩,
  ⟨226, 719, "二二六", "鹿茸",
    "鹿茸　味甘，溫，無毒。治漏下，惡血，寒熱，驚癇，益氣，強志，生齒，不老。角，溫，無毒。治惡瘡，癰腫，逐邪惡氣，留血在陰中。",
    ⟨.main, "鹿茸", [
      ⟨.name, "", "", "鹿茸", "鹿茸　"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "漏下", "治漏下，"⟩,
      ⟨.indication, "", "", "惡血", "惡血，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.indication, "", "", "驚癇", "驚癇，"⟩,
      ⟨.effect, "", "益", "氣", "益氣，"⟩,
      ⟨.effect, "", "強", "志", "強志，"⟩,
      ⟨.effect, "", "", "生齒", "生齒，"⟩,
      ⟨.effect, "", "", "不老", "不老。"⟩]⟩,
    [⟨.part, "角", [
      ⟨.name, "", "", "角", "角，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "惡瘡", "治惡瘡，"⟩,
      ⟨.indication, "", "", "癰腫", "癰腫，"⟩,
      ⟨.effect, "", "逐", "邪惡氣", "逐邪惡氣，"⟩,
      ⟨.indication, "", "", "留血在陰中", "留血在陰中。"⟩]⟩]⟩,
  ⟨227, 722, "二二七", "羖羊角",
    "羖羊角　味鹹，溫，無毒。治青盲，明目，殺疥蟲，止寒泄，辟惡鬼、虎、狼，止驚悸。久服安心，益氣，輕身。生川谷。",
    ⟨.main, "羖羊角", [
      ⟨.name, "", "", "羖羊角", "羖羊角　"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "青盲", "治青盲，"⟩,
      ⟨.effect, "", "明", "目", "明目，"⟩,
      ⟨.effect, "", "殺", "疥蟲", "殺疥蟲，"⟩,
      ⟨.effect, "", "止", "寒泄", "止寒泄，"⟩,
      ⟨.effect, "", "辟", "惡鬼、虎、狼", "辟惡鬼、虎、狼，"⟩,
      ⟨.effect, "", "止", "驚悸", "止驚悸。"⟩,
      ⟨.effect, "久服", "安", "心", "久服安心，"⟩,
      ⟨.effect, "久服", "益", "氣", "益氣，"⟩,
      ⟨.effect, "久服", "", "輕身", "輕身。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨228, 725, "二二八", "牡狗陰莖",
    "牡狗陰莖　一名狗精。味鹹，平，無毒。治傷中，陰痿不起，令強熱大，生子，除女子帶下十二疾。膽，平。主明目。",
    ⟨.main, "牡狗陰莖", [
      ⟨.name, "", "", "牡狗陰莖", "牡狗陰莖　"⟩,
      ⟨.alias, "", "", "狗精", "一名狗精。"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "傷中", "治傷中，"⟩,
      ⟨.indication, "", "", "陰痿不起", "陰痿不起，"⟩,
      ⟨.effect, "", "令", "強熱大", "令強熱大，"⟩,
      ⟨.effect, "", "", "生子", "生子，"⟩,
      ⟨.effect, "", "除", "女子帶下十二疾", "除女子帶下十二疾。"⟩]⟩,
    [⟨.part, "膽", [
      ⟨.name, "", "", "膽", "膽，"⟩,
      ⟨.nature, "", "", "平", "平。"⟩,
      ⟨.effect, "", "明", "目", "主明目。"⟩]⟩]⟩,
  ⟨229, 728, "二二九", "羚羊角",
    "羚羊角　味鹹，寒，無毒。主明目，益氣，起陰，去惡血，注下，辟蠱毒、惡鬼、不祥，安心氣，常不魘寐。外服強筋骨，輕身。生川谷。",
    ⟨.main, "羚羊角", [
      ⟨.name, "", "", "羚羊角", "羚羊角　"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "明", "目", "主明目，"⟩,
      ⟨.effect, "", "益", "氣", "益氣，"⟩,
      ⟨.effect, "", "起", "陰", "起陰，"⟩,
      ⟨.effect, "", "去", "惡血", "去惡血，"⟩,
      ⟨.indication, "", "", "注下", "注下，"⟩,
      ⟨.effect, "", "辟", "蠱毒、惡鬼、不祥", "辟蠱毒、惡鬼、不祥，"⟩,
      ⟨.effect, "", "安", "心氣", "安心氣，"⟩,
      ⟨.effect, "", "", "常不魘寐", "常不魘寐。"⟩,
      ⟨.effect, "外服", "強", "筋骨", "外服強筋骨，"⟩,
      ⟨.effect, "外服", "", "輕身", "輕身。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨230, 731, "二三〇", "牛黃",
    "牛黃　味苦，平，有小毒。治驚癇，寒熱，熱盛，狂，痙，除邪，逐鬼。生平澤。牛角䚡，溫，無毒。下閉血，瘀血疼痛，女人帶下血。髓，補中，填骨髓。久服增年。膽，治驚，寒熱。可丸藥。",
    ⟨.main, "牛黃", [
      ⟨.name, "", "", "牛黃", "牛黃　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "有小毒", "有小毒。"⟩,
      ⟨.indication, "", "", "驚癇", "治驚癇，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.indication, "", "", "熱盛", "熱盛，"⟩,
      ⟨.indication, "", "", "狂", "狂，"⟩,
      ⟨.indication, "", "", "痙", "痙，"⟩,
      ⟨.effect, "", "除", "邪", "除邪，"⟩,
      ⟨.effect, "", "逐", "鬼", "逐鬼。"⟩,
      ⟨.habitat, "", "", "平澤", "生平澤。"⟩]⟩,
    [⟨.added, "牛角䚡", [
      ⟨.name, "", "", "牛角䚡", "牛角䚡，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "下", "閉血", "下閉血，"⟩,
      ⟨.indication, "", "", "瘀血疼痛", "瘀血疼痛，"⟩,
      ⟨.indication, "", "", "女人帶下血", "女人帶下血。"⟩]⟩,
    ⟨.part, "髓", [
      ⟨.name, "", "", "髓", "髓，"⟩,
      ⟨.effect, "", "補", "中", "補中，"⟩,
      ⟨.effect, "", "填", "骨髓", "填骨髓。"⟩,
      ⟨.effect, "久服", "增", "年", "久服增年。"⟩]⟩,
    ⟨.part, "膽", [
      ⟨.name, "", "", "膽", "膽，"⟩,
      ⟨.indication, "", "", "驚", "治驚，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱。"⟩,
      ⟨.preparation, "", "", "可丸藥", "可丸藥。"⟩]⟩]⟩,
  ⟨231, 734, "二三一", "麝香",
    "麝香　味辛，溫，無毒。主辟惡氣，殺鬼精物，溫瘧，蠱毒，癇，痙，去三蟲。久服除邪，不夢寤魘寐。生川谷及山中。",
    ⟨.main, "麝香", [
      ⟨.name, "", "", "麝香", "麝香　"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.effect, "", "辟", "惡氣", "主辟惡氣，"⟩,
      ⟨.effect, "", "殺", "鬼精物", "殺鬼精物，"⟩,
      ⟨.indication, "", "", "溫瘧", "溫瘧，"⟩,
      ⟨.indication, "", "", "蠱毒", "蠱毒，"⟩,
      ⟨.indication, "", "", "癇", "癇，"⟩,
      ⟨.indication, "", "", "痙", "痙，"⟩,
      ⟨.effect, "", "去", "三蟲", "去三蟲。"⟩,
      ⟨.effect, "久服", "除", "邪", "久服除邪，"⟩,
      ⟨.effect, "久服", "", "不夢寤魘寐", "不夢寤魘寐。"⟩,
      ⟨.habitat, "", "", "川谷及山中", "生川谷及山中。"⟩]⟩,
    []⟩,
  ⟨232, 737, "二三二", "天鼠屎",
    "天鼠屎　一名鼠法，一名石肝。味辛，寒，無毒。治面癰腫，皮膚洒洒時痛，腹中血氣，破寒熱積聚，除驚悸。生山谷。",
    ⟨.main, "天鼠屎", [
      ⟨.name, "", "", "天鼠屎", "天鼠屎　"⟩,
      ⟨.alias, "", "", "鼠法", "一名鼠法，"⟩,
      ⟨.alias, "", "", "石肝", "一名石肝。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "面癰腫", "治面癰腫，"⟩,
      ⟨.indication, "", "", "皮膚洒洒時痛", "皮膚洒洒時痛，"⟩,
      ⟨.indication, "", "", "腹中血氣", "腹中血氣，"⟩,
      ⟨.effect, "", "破", "寒熱積聚", "破寒熱積聚，"⟩,
      ⟨.effect, "", "除", "驚悸", "除驚悸。"⟩,
      ⟨.habitat, "", "", "山谷", "生山谷。"⟩]⟩,
    []⟩,
  ⟨233, 740, "二三三", "伏翼",
    "伏翼　一名蝙蝠。味鹹，平，無毒。治目瞑，明目，夜視有精光。久服令人喜樂、媚好、無憂。生川谷及人家屋間。",
    ⟨.main, "伏翼", [
      ⟨.name, "", "", "伏翼", "伏翼　"⟩,
      ⟨.alias, "", "", "蝙蝠", "一名蝙蝠。"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "目瞑", "治目瞑，"⟩,
      ⟨.effect, "", "明", "目", "明目，"⟩,
      ⟨.effect, "", "", "夜視有精光", "夜視有精光。"⟩,
      ⟨.effect, "久服", "令人", "喜樂、媚好、無憂", "久服令人喜樂、媚好、無憂。"⟩,
      ⟨.habitat, "", "", "川谷及人家屋間", "生川谷及人家屋間。"⟩]⟩,
    []⟩,
  ⟨234, 743, "二三四", "蠡魚",
    "蠡魚　一名鮦魚。味甘，寒，無毒。治濕痹，面目浮腫，下大水。生池澤。",
    ⟨.main, "蠡魚", [
      ⟨.name, "", "", "蠡魚", "蠡魚　"⟩,
      ⟨.alias, "", "", "鮦魚", "一名鮦魚。"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "濕痹", "治濕痹，"⟩,
      ⟨.indication, "", "", "面目浮腫", "面目浮腫，"⟩,
      ⟨.effect, "", "下", "大水", "下大水。"⟩,
      ⟨.habitat, "", "", "池澤", "生池澤。"⟩]⟩,
    []⟩,
  ⟨235, 746, "二三五", "鯉魚膽",
    "鯉魚膽　味苦，寒，無毒。治目熱赤痛，青盲，明目。久服強悍，益志氣。生池澤。",
    ⟨.main, "鯉魚膽", [
      ⟨.name, "", "", "鯉魚膽", "鯉魚膽　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "目熱赤痛", "治目熱赤痛，"⟩,
      ⟨.indication, "", "", "青盲", "青盲，"⟩,
      ⟨.effect, "", "明", "目", "明目。"⟩,
      ⟨.effect, "久服", "", "強悍", "久服強悍，"⟩,
      ⟨.effect, "久服", "益", "志氣", "益志氣。"⟩,
      ⟨.habitat, "", "", "池澤", "生池澤。"⟩]⟩,
    []⟩,
  ⟨236, 749, "二三六", "烏賊魚骨",
    "烏賊魚骨　味鹹，微溫，無毒。治女子漏下赤白經汁，血閉，陰蝕腫痛，寒熱，驚氣，癥瘕，無子。生東海，池澤。",
    ⟨.main, "烏賊魚骨", [
      ⟨.name, "", "", "烏賊魚骨", "烏賊魚骨　"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "微溫", "微溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "女子漏下赤白經汁", "治女子漏下赤白經汁，"⟩,
      ⟨.indication, "", "", "血閉", "血閉，"⟩,
      ⟨.indication, "", "", "陰蝕腫痛", "陰蝕腫痛，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.indication, "", "", "驚氣", "驚氣，"⟩,
      ⟨.indication, "", "", "癥瘕", "癥瘕，"⟩,
      ⟨.indication, "", "", "無子", "無子。"⟩,
      ⟨.habitat, "", "", "東海", "生東海，"⟩,
      ⟨.habitat, "", "", "池澤", "池澤。"⟩]⟩,
    []⟩,
  ⟨237, 752, "二三七", "海蛤",
    "海蛤　一名魁蛤。味苦，平，無毒。治欬逆上氣，喘息，煩滿，胸痛，寒熱。生東海。文蛤，味鹹，平，無毒。治惡瘡蝕，五痔，大孔出血。生東海。表有文。",
    ⟨.main, "海蛤", [
      ⟨.name, "", "", "海蛤", "海蛤　"⟩,
      ⟨.alias, "", "", "魁蛤", "一名魁蛤。"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "欬逆上氣", "治欬逆上氣，"⟩,
      ⟨.indication, "", "", "喘息", "喘息，"⟩,
      ⟨.indication, "", "", "煩滿", "煩滿，"⟩,
      ⟨.indication, "", "", "胸痛", "胸痛，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱。"⟩,
      ⟨.habitat, "", "", "東海", "生東海。"⟩]⟩,
    [⟨.added, "文蛤", [
      ⟨.name, "", "", "文蛤", "文蛤，"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "惡瘡蝕", "治惡瘡蝕，"⟩,
      ⟨.indication, "", "", "五痔", "五痔，"⟩,
      ⟨.indication, "", "", "大孔出血", "大孔出血。"⟩,
      ⟨.habitat, "", "", "東海", "生東海。"⟩,
      ⟨.description, "", "", "表有文", "表有文。"⟩]⟩]⟩,
  ⟨238, 755, "二三八", "石龍子",
    "石龍子　一名蜥蜴。味鹹，寒，有小毒。治五癃，邪結氣，破石淋，下血，利小便水道。生川谷及山石間。",
    ⟨.main, "石龍子", [
      ⟨.name, "", "", "石龍子", "石龍子　"⟩,
      ⟨.alias, "", "", "蜥蜴", "一名蜥蜴。"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "有小毒", "有小毒。"⟩,
      ⟨.indication, "", "", "五癃", "治五癃，"⟩,
      ⟨.indication, "", "", "邪結氣", "邪結氣，"⟩,
      ⟨.effect, "", "破", "石淋", "破石淋，"⟩,
      ⟨.uncertain, "", "", "下血", "下血，"⟩,
      ⟨.effect, "", "利", "小便水道", "利小便水道。"⟩,
      ⟨.habitat, "", "", "川谷及山石間", "生川谷及山石間。"⟩]⟩,
    []⟩,
  ⟨239, 758, "二三九", "白殭蠶",
    "白殭蠶　味鹹，平，無毒。治小兒驚癎，夜啼，去三蟲，滅黑䵟，令人面色好，男子陰易病。生平澤。",
    ⟨.main, "白殭蠶", [
      ⟨.name, "", "", "白殭蠶", "白殭蠶　"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "小兒驚癎", "治小兒驚癎，"⟩,
      ⟨.indication, "", "", "夜啼", "夜啼，"⟩,
      ⟨.effect, "", "去", "三蟲", "去三蟲，"⟩,
      ⟨.effect, "", "滅", "黑䵟", "滅黑䵟，"⟩,
      ⟨.effect, "", "令人", "面色好", "令人面色好，"⟩,
      ⟨.indication, "", "", "男子陰易病", "男子陰易病。"⟩,
      ⟨.habitat, "", "", "平澤", "生平澤。"⟩]⟩,
    []⟩,
  ⟨240, 761, "二四〇", "桑螵蛸",
    "桑螵蛸　一名蝕肬。味鹹，平，無毒。治傷中，疝瘕，陰痿。益精生子，女子血閉，腰痛，通五淋，利小便水道。生桑枝上。",
    ⟨.main, "桑螵蛸", [
      ⟨.name, "", "", "桑螵蛸", "桑螵蛸　"⟩,
      ⟨.alias, "", "", "蝕肬", "一名蝕肬。"⟩,
      ⟨.taste, "", "", "鹹", "味鹹，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "傷中", "治傷中，"⟩,
      ⟨.indication, "", "", "疝瘕", "疝瘕，"⟩,
      ⟨.indication, "", "", "陰痿", "陰痿。"⟩,
      ⟨.effect, "", "", "益精生子", "益精生子，"⟩,
      ⟨.indication, "", "", "女子血閉", "女子血閉，"⟩,
      ⟨.indication, "", "", "腰痛", "腰痛，"⟩,
      ⟨.effect, "", "通", "五淋", "通五淋，"⟩,
      ⟨.effect, "", "利", "小便水道", "利小便水道。"⟩,
      ⟨.habitat, "", "", "桑枝上", "生桑枝上。"⟩]⟩,
    []⟩]

#guard rows.all Drug.wellFormed

theorem ordered : rows.map Drug.number = List.range' 224 17 ∧
    rows.map Drug.line = List.range' 713 17 3 := ⟨rfl, rfl⟩

theorem consistent : ∃ m, Fits rows m := ⟨_, compatible rows⟩

theorem oxRecorded1 : has rows ⟨230, .main, "牛黃", .toxicity, "", "", "有小毒"⟩ = true := by decide

theorem oxRecorded1InModel : ∀ m, Fits rows m → m ⟨230, .main, "牛黃", .toxicity, "", "", "有小毒"⟩ :=
  entails rows _ oxRecorded1

theorem oxRecorded2 : has rows ⟨230, .added, "牛角䚡", .toxicity, "", "", "無毒"⟩ = true := by decide

theorem oxRecorded2InModel : ∀ m, Fits rows m → m ⟨230, .added, "牛角䚡", .toxicity, "", "", "無毒"⟩ :=
  entails rows _ oxRecorded2

theorem oxRecorded3 : has rows ⟨230, .part, "髓", .effect, "久服", "增", "年"⟩ = true := by decide

theorem oxRecorded3InModel : ∀ m, Fits rows m → m ⟨230, .part, "髓", .effect, "久服", "增", "年"⟩ :=
  entails rows _ oxRecorded3

theorem oxRecorded4 : has rows ⟨230, .part, "膽", .preparation, "", "", "可丸藥"⟩ = true := by decide

theorem oxRecorded4InModel : ∀ m, Fits rows m → m ⟨230, .part, "膽", .preparation, "", "", "可丸藥"⟩ :=
  entails rows _ oxRecorded4

theorem oxMissing1 : has rows ⟨230, .main, "牛黃", .toxicity, "", "", "無毒"⟩ = false := by decide

theorem oxOpen1 :
    (∃ m, Fits rows m ∧ m ⟨230, .main, "牛黃", .toxicity, "", "", "無毒"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨230, .main, "牛黃", .toxicity, "", "", "無毒"⟩) :=
  blocked rows _ oxMissing1

theorem oxMissing2 : has rows ⟨230, .part, "髓", .toxicity, "", "", "無毒"⟩ = false := by decide

theorem oxOpen2 :
    (∃ m, Fits rows m ∧ m ⟨230, .part, "髓", .toxicity, "", "", "無毒"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨230, .part, "髓", .toxicity, "", "", "無毒"⟩) :=
  blocked rows _ oxMissing2

theorem oxMissing3 : has rows ⟨230, .part, "膽", .toxicity, "", "", "有小毒"⟩ = false := by decide

theorem oxOpen3 :
    (∃ m, Fits rows m ∧ m ⟨230, .part, "膽", .toxicity, "", "", "有小毒"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨230, .part, "膽", .toxicity, "", "", "有小毒"⟩) :=
  blocked rows _ oxMissing3

theorem clamRecorded1 : has rows ⟨237, .main, "海蛤", .habitat, "", "", "東海"⟩ = true := by decide

theorem clamRecorded1InModel : ∀ m, Fits rows m → m ⟨237, .main, "海蛤", .habitat, "", "", "東海"⟩ :=
  entails rows _ clamRecorded1

theorem clamRecorded2 : has rows ⟨237, .added, "文蛤", .habitat, "", "", "東海"⟩ = true := by decide

theorem clamRecorded2InModel : ∀ m, Fits rows m → m ⟨237, .added, "文蛤", .habitat, "", "", "東海"⟩ :=
  entails rows _ clamRecorded2

theorem clamRecorded3 : has rows ⟨237, .main, "海蛤", .taste, "", "", "苦"⟩ = true := by decide

theorem clamRecorded3InModel : ∀ m, Fits rows m → m ⟨237, .main, "海蛤", .taste, "", "", "苦"⟩ :=
  entails rows _ clamRecorded3

theorem clamRecorded4 : has rows ⟨237, .added, "文蛤", .taste, "", "", "鹹"⟩ = true := by decide

theorem clamRecorded4InModel : ∀ m, Fits rows m → m ⟨237, .added, "文蛤", .taste, "", "", "鹹"⟩ :=
  entails rows _ clamRecorded4

theorem clamRecorded5 : has rows ⟨237, .added, "文蛤", .indication, "", "", "惡瘡蝕"⟩ = true := by decide

theorem clamRecorded5InModel : ∀ m, Fits rows m → m ⟨237, .added, "文蛤", .indication, "", "", "惡瘡蝕"⟩ :=
  entails rows _ clamRecorded5

theorem clamMissing1 : has rows ⟨237, .main, "海蛤", .indication, "", "", "惡瘡蝕"⟩ = false := by decide

theorem clamOpen1 :
    (∃ m, Fits rows m ∧ m ⟨237, .main, "海蛤", .indication, "", "", "惡瘡蝕"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨237, .main, "海蛤", .indication, "", "", "惡瘡蝕"⟩) :=
  blocked rows _ clamMissing1

def findings : List Finding := [
  table "BC224" rows [``consistent, ``ordered]
    "白马茎、鹿茸、牡狗阴茎及牛黄条的另载部位独立。海蛤、文蛤各自取生东海。毒性用既有措辞，未记保持未知。",
  { id := "BC224.ox"
    question := "牛黄与牛角䚡可以用同一个毒性值吗？"
    evidence := [⟨"BC224", 732, "牛黃　味苦，平，有小毒"⟩, ⟨"BC224", 732, "牛角䚡，溫，無毒"⟩, ⟨"BC224", 732, "髓，補中，填骨髓。久服增年。膽，治驚，寒熱。可丸藥。"⟩]
    premises := ["牛角䚡另列。髓、胆各起部位，均不补写毒性。"]
    result := "牛黄有小毒而牛角䚡无毒，不能合并。髓的久服陈述与胆的制法分立。"
    status := .refuted
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``oxRecorded1InModel, ``oxRecorded1, ``oxRecorded2InModel, ``oxRecorded2, ``oxRecorded3InModel, ``oxRecorded3, ``oxRecorded4InModel, ``oxRecorded4, ``oxOpen1, ``oxMissing1, ``oxOpen2, ``oxMissing2, ``oxOpen3, ``oxMissing3]
    data := Json.obj [("check1", checkClaim rows ⟨230, .main, "牛黃", .toxicity, "", "", "有小毒"⟩), ("check2", checkClaim rows ⟨230, .added, "牛角䚡", .toxicity, "", "", "無毒"⟩), ("check3", checkClaim rows ⟨230, .part, "髓", .effect, "久服", "增", "年"⟩), ("check4", checkClaim rows ⟨230, .part, "膽", .preparation, "", "", "可丸藥"⟩), ("check5", checkClaim rows ⟨230, .main, "牛黃", .toxicity, "", "", "無毒"⟩), ("check6", checkClaim rows ⟨230, .part, "髓", .toxicity, "", "", "無毒"⟩), ("check7", checkClaim rows ⟨230, .part, "膽", .toxicity, "", "", "有小毒"⟩)] },
  { id := "BC224.clam"
    question := "两处生东海是否能把所主和味也合并？"
    evidence := [⟨"BC224", 753, "海蛤　一名魁蛤。味苦"⟩, ⟨"BC224", 753, "文蛤，味鹹，平，無毒。治惡瘡蝕"⟩]
    premises := ["同一产地的重复出现分别落到海蛤、文蛤。"]
    result := "两者产地同写东海，味分别为苦、咸。海蛤不能据此承接文蛤的主治。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``clamRecorded1InModel, ``clamRecorded1, ``clamRecorded2InModel, ``clamRecorded2, ``clamRecorded3InModel, ``clamRecorded3, ``clamRecorded4InModel, ``clamRecorded4, ``clamRecorded5InModel, ``clamRecorded5, ``clamOpen1, ``clamMissing1]
    data := Json.obj [("check1", checkClaim rows ⟨237, .main, "海蛤", .habitat, "", "", "東海"⟩), ("check2", checkClaim rows ⟨237, .added, "文蛤", .habitat, "", "", "東海"⟩), ("check3", checkClaim rows ⟨237, .main, "海蛤", .taste, "", "", "苦"⟩), ("check4", checkClaim rows ⟨237, .added, "文蛤", .taste, "", "", "鹹"⟩), ("check5", checkClaim rows ⟨237, .added, "文蛤", .indication, "", "", "惡瘡蝕"⟩), ("check6", checkClaim rows ⟨237, .main, "海蛤", .indication, "", "", "惡瘡蝕"⟩)] }]

end MedicalHarness.Studies.BC224
