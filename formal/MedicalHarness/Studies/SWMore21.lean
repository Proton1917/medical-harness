import MedicalHarness.Studies.SWMoreCore

namespace MedicalHarness.Studies.SWMore21
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.SWCore
open MedicalHarness.Studies.SWMoreCore

def routesRules : List Rule := [
  ⟨465, [⟨.context, "夜行"⟩], ⟨.relation, "喘出肾"⟩⟩,
  ⟨465, [⟨.context, "夜行"⟩], ⟨.relation, "淫气病肺"⟩⟩,
  ⟨465, [⟨.context, "堕恐"⟩], ⟨.relation, "喘出肝"⟩⟩,
  ⟨465, [⟨.context, "堕恐"⟩], ⟨.relation, "淫气害脾"⟩⟩,
  ⟨465, [⟨.context, "惊恐"⟩], ⟨.relation, "喘出肺"⟩⟩,
  ⟨465, [⟨.context, "惊恐"⟩], ⟨.relation, "淫气伤心"⟩⟩,
  ⟨465, [⟨.context, "度水跌仆"⟩], ⟨.relation, "喘出肾与骨"⟩⟩,
  ⟨467, [⟨.context, "食气入胃"⟩], ⟨.relation, "散精肝"⟩⟩,
  ⟨467, [⟨.context, "食气入胃"⟩], ⟨.relation, "浊气归心"⟩⟩,
  ⟨467, [⟨.context, "肺朝百脉"⟩], ⟨.relation, "输精皮毛"⟩⟩,
  ⟨468, [⟨.context, "饮入胃"⟩], ⟨.relation, "上输脾"⟩⟩,
  ⟨468, [⟨.context, "脾气散精"⟩], ⟨.relation, "上归肺"⟩⟩,
  ⟨468, [⟨.context, "通调水道"⟩], ⟨.relation, "下输膀胱"⟩⟩,
  ⟨469, [⟨.context, "阳明藏独至"⟩], ⟨.kind, "阳气重并"⟩⟩,
  ⟨469, [⟨.context, "少阳藏独至"⟩], ⟨.kind, "厥气"⟩⟩,
  ⟨470, [⟨.context, "少阳独至"⟩], ⟨.kind, "一阳之过"⟩⟩,
  ⟨472, [⟨.subject, "太阳藏"⟩], ⟨.analogy, "三阳而浮"⟩⟩,
  ⟨474, [⟨.subject, "少阳藏"⟩], ⟨.analogy, "一阳"⟩⟩,
  ⟨476, [⟨.subject, "阳明藏"⟩], ⟨.analogy, "大浮"⟩⟩,
  ⟨476, [⟨.context, "太阴藏搏"⟩], ⟨.effect, "伏鼓"⟩⟩]

theorem routesRows : Supports routesRules := everyRow _

theorem routesTest1 : Test routesRules
    [⟨.context, "夜行"⟩]
    [⟨.context, "堕恐"⟩] ⟨.relation, "喘出肾"⟩ :=
  test (by decide) (by decide)

theorem routesTest2 : Test routesRules
    [⟨.context, "饮入胃"⟩]
    [⟨.context, "食气入胃"⟩] ⟨.relation, "上输脾"⟩ :=
  test (by decide) (by decide)

def tasteRules : List Rule := [
  ⟨481, [⟨.subject, "五行"⟩], ⟨.relation, "更贵更贱"⟩⟩,
  ⟨483, [⟨.subject, "肝"⟩], ⟨.relation, "主春"⟩⟩,
  ⟨483, [⟨.subject, "肝"⟩], ⟨.time, "甲乙"⟩⟩,
  ⟨483, [⟨.subject, "肝"⟩, ⟨.context, "苦急"⟩], ⟨.advice, "甘缓"⟩⟩,
  ⟨484, [⟨.subject, "心"⟩], ⟨.relation, "主夏"⟩⟩,
  ⟨484, [⟨.subject, "心"⟩], ⟨.time, "丙丁"⟩⟩,
  ⟨484, [⟨.subject, "心"⟩, ⟨.context, "苦缓"⟩], ⟨.advice, "酸收"⟩⟩,
  ⟨484, [⟨.subject, "脾"⟩], ⟨.relation, "主长夏"⟩⟩,
  ⟨484, [⟨.subject, "脾"⟩], ⟨.time, "戊己"⟩⟩,
  ⟨484, [⟨.subject, "脾"⟩, ⟨.context, "苦湿"⟩], ⟨.advice, "苦燥"⟩⟩,
  ⟨485, [⟨.subject, "肺"⟩], ⟨.relation, "主秋"⟩⟩,
  ⟨485, [⟨.subject, "肺"⟩], ⟨.time, "庚辛"⟩⟩,
  ⟨485, [⟨.subject, "肺"⟩, ⟨.context, "苦气上逆"⟩], ⟨.advice, "苦泄"⟩⟩,
  ⟨485, [⟨.subject, "肾"⟩], ⟨.relation, "主冬"⟩⟩,
  ⟨485, [⟨.subject, "肾"⟩], ⟨.time, "壬癸"⟩⟩,
  ⟨485, [⟨.subject, "肾"⟩, ⟨.context, "苦燥"⟩], ⟨.advice, "辛润"⟩⟩,
  ⟨491, [⟨.action, "言间甚之时"⟩], ⟨.advice, "先定五脏脉"⟩⟩,
  ⟨492, [⟨.subject, "肝病"⟩], ⟨.effect, "两胁痛"⟩⟩,
  ⟨492, [⟨.subject, "肝病"⟩], ⟨.effect, "善怒"⟩⟩,
  ⟨492, [⟨.subject, "肝病"⟩, ⟨.degree, "虚"⟩], ⟨.effect, "善恐"⟩⟩,
  ⟨493, [⟨.subject, "心病"⟩], ⟨.effect, "胸中痛"⟩⟩,
  ⟨493, [⟨.subject, "心病"⟩, ⟨.degree, "虚"⟩], ⟨.effect, "胸腹大"⟩⟩,
  ⟨494, [⟨.subject, "脾病"⟩], ⟨.effect, "身重"⟩⟩,
  ⟨494, [⟨.subject, "脾病"⟩, ⟨.degree, "虚"⟩], ⟨.effect, "腹满"⟩⟩,
  ⟨494, [⟨.subject, "脾病"⟩, ⟨.degree, "虚"⟩], ⟨.effect, "肠鸣"⟩⟩,
  ⟨494, [⟨.subject, "脾病"⟩, ⟨.degree, "虚"⟩], ⟨.effect, "飧泄"⟩⟩,
  ⟨494, [⟨.subject, "脾病"⟩, ⟨.degree, "虚"⟩], ⟨.effect, "食不化"⟩⟩,
  ⟨495, [⟨.subject, "肺病"⟩], ⟨.effect, "喘咳"⟩⟩,
  ⟨495, [⟨.subject, "肺病"⟩, ⟨.degree, "虚"⟩], ⟨.effect, "少气不能报息"⟩⟩,
  ⟨495, [⟨.subject, "肺病"⟩, ⟨.degree, "虚"⟩], ⟨.effect, "耳聋"⟩⟩,
  ⟨495, [⟨.subject, "肺病"⟩, ⟨.degree, "虚"⟩], ⟨.effect, "嗌干"⟩⟩,
  ⟨496, [⟨.subject, "肾病"⟩], ⟨.effect, "腹大胫肿"⟩⟩,
  ⟨496, [⟨.subject, "肾病"⟩, ⟨.degree, "虚"⟩], ⟨.effect, "胸中痛"⟩⟩,
  ⟨496, [⟨.subject, "肾病"⟩, ⟨.degree, "虚"⟩], ⟨.effect, "清厥"⟩⟩,
  ⟨496, [⟨.subject, "肾病"⟩, ⟨.degree, "虚"⟩], ⟨.effect, "意不乐"⟩⟩,
  ⟨497, [⟨.subject, "心"⟩, ⟨.sign, "色赤"⟩], ⟨.advice, "食酸"⟩⟩,
  ⟨497, [⟨.subject, "肺"⟩, ⟨.sign, "色白"⟩], ⟨.advice, "食苦"⟩⟩,
  ⟨497, [⟨.subject, "肝"⟩, ⟨.sign, "色青"⟩], ⟨.advice, "食甘"⟩⟩,
  ⟨497, [⟨.subject, "脾"⟩, ⟨.sign, "色黄"⟩], ⟨.advice, "食咸"⟩⟩,
  ⟨497, [⟨.subject, "肾"⟩, ⟨.sign, "色黑"⟩], ⟨.advice, "食辛"⟩⟩,
  ⟨498, [⟨.subject, "五谷"⟩], ⟨.role, "养"⟩⟩,
  ⟨498, [⟨.subject, "五果"⟩], ⟨.role, "助"⟩⟩,
  ⟨498, [⟨.subject, "五畜"⟩], ⟨.role, "益"⟩⟩,
  ⟨498, [⟨.subject, "五菜"⟩], ⟨.role, "充"⟩⟩]

theorem tasteRows : Supports tasteRules := everyRow _

theorem tasteTest1 : Test tasteRules
    [⟨.subject, "肝病"⟩, ⟨.degree, "虚"⟩]
    [⟨.subject, "肝病"⟩] ⟨.effect, "善恐"⟩ :=
  test (by decide) (by decide)

theorem tasteTest2 : Test tasteRules
    [⟨.subject, "肺病"⟩, ⟨.degree, "虚"⟩]
    [⟨.subject, "脾病"⟩, ⟨.degree, "虚"⟩] ⟨.effect, "耳聋"⟩ :=
  test (by decide) (by decide)

theorem tasteTest3 : Test tasteRules
    [⟨.subject, "肝"⟩, ⟨.context, "苦急"⟩]
    [⟨.subject, "肝"⟩] ⟨.advice, "甘缓"⟩ :=
  test (by decide) (by decide)

def columnsRules : List Rule := [
  ⟨503, [⟨.subject, "心"⟩, ⟨.context, "五气所病"⟩], ⟨.sign, "噫"⟩⟩,
  ⟨503, [⟨.subject, "肺"⟩, ⟨.context, "五气所病"⟩], ⟨.sign, "咳"⟩⟩,
  ⟨503, [⟨.subject, "肝"⟩, ⟨.context, "五气所病"⟩], ⟨.sign, "语"⟩⟩,
  ⟨503, [⟨.subject, "脾"⟩, ⟨.context, "五气所病"⟩], ⟨.sign, "吞"⟩⟩,
  ⟨503, [⟨.subject, "肾"⟩, ⟨.context, "五气所病"⟩], ⟨.sign, "欠嚏"⟩⟩,
  ⟨504, [⟨.site, "心"⟩, ⟨.context, "虚而精并"⟩], ⟨.effect, "喜"⟩⟩,
  ⟨504, [⟨.site, "肺"⟩, ⟨.context, "虚而精并"⟩], ⟨.effect, "悲"⟩⟩,
  ⟨504, [⟨.site, "肝"⟩, ⟨.context, "虚而精并"⟩], ⟨.effect, "忧"⟩⟩,
  ⟨504, [⟨.site, "脾"⟩, ⟨.context, "虚而精并"⟩], ⟨.effect, "畏"⟩⟩,
  ⟨504, [⟨.site, "肾"⟩, ⟨.context, "虚而精并"⟩], ⟨.effect, "恐"⟩⟩,
  ⟨506, [⟨.subject, "心"⟩, ⟨.context, "化液"⟩], ⟨.relation, "汗"⟩⟩,
  ⟨506, [⟨.subject, "肺"⟩, ⟨.context, "化液"⟩], ⟨.relation, "涕"⟩⟩,
  ⟨506, [⟨.subject, "肝"⟩, ⟨.context, "化液"⟩], ⟨.relation, "泪"⟩⟩,
  ⟨506, [⟨.subject, "脾"⟩, ⟨.context, "化液"⟩], ⟨.relation, "涎"⟩⟩,
  ⟨506, [⟨.subject, "肾"⟩, ⟨.context, "化液"⟩], ⟨.relation, "唾"⟩⟩,
  ⟨507, [⟨.context, "气病"⟩], ⟨.ban, "多食辛"⟩⟩,
  ⟨507, [⟨.context, "血病"⟩], ⟨.ban, "多食咸"⟩⟩,
  ⟨507, [⟨.context, "骨病"⟩], ⟨.ban, "多食苦"⟩⟩,
  ⟨507, [⟨.context, "肉病"⟩], ⟨.ban, "多食甘"⟩⟩,
  ⟨507, [⟨.context, "筋病"⟩], ⟨.ban, "多食酸"⟩⟩,
  ⟨508, [⟨.context, "阴病"⟩], ⟨.relation, "发骨"⟩⟩,
  ⟨508, [⟨.context, "阴病"⟩], ⟨.relation, "发肉"⟩⟩,
  ⟨508, [⟨.context, "阴病"⟩], ⟨.relation, "发夏"⟩⟩,
  ⟨508, [⟨.context, "阳病"⟩], ⟨.relation, "发血"⟩⟩,
  ⟨508, [⟨.context, "阳病"⟩], ⟨.relation, "发冬"⟩⟩,
  ⟨509, [⟨.context, "邪入阳"⟩], ⟨.effect, "狂"⟩⟩,
  ⟨509, [⟨.context, "邪入阴"⟩], ⟨.effect, "痹"⟩⟩,
  ⟨509, [⟨.context, "搏阳"⟩], ⟨.effect, "巅疾"⟩⟩,
  ⟨509, [⟨.context, "搏阴"⟩], ⟨.effect, "瘖"⟩⟩,
  ⟨510, [⟨.time, "春"⟩, ⟨.context, "秋脉"⟩], ⟨.title, "阴出之阳"⟩⟩,
  ⟨510, [⟨.time, "夏"⟩, ⟨.context, "冬脉"⟩], ⟨.title, "阴出之阳"⟩⟩,
  ⟨510, [⟨.time, "长夏"⟩, ⟨.context, "春脉"⟩], ⟨.title, "阴出之阳"⟩⟩,
  ⟨510, [⟨.time, "秋"⟩, ⟨.context, "夏脉"⟩], ⟨.title, "阴出之阳"⟩⟩,
  ⟨510, [⟨.time, "冬"⟩, ⟨.context, "长夏脉"⟩], ⟨.title, "阴出之阳"⟩⟩,
  ⟨511, [⟨.subject, "心"⟩, ⟨.context, "所藏"⟩], ⟨.relation, "神"⟩⟩,
  ⟨511, [⟨.subject, "肺"⟩, ⟨.context, "所藏"⟩], ⟨.relation, "魄"⟩⟩,
  ⟨511, [⟨.subject, "肝"⟩, ⟨.context, "所藏"⟩], ⟨.relation, "魂"⟩⟩,
  ⟨511, [⟨.subject, "脾"⟩, ⟨.context, "所藏"⟩], ⟨.relation, "意"⟩⟩,
  ⟨511, [⟨.subject, "肾"⟩, ⟨.context, "所藏"⟩], ⟨.relation, "志"⟩⟩,
  ⟨512, [⟨.subject, "心"⟩, ⟨.context, "所主"⟩], ⟨.relation, "脉"⟩⟩,
  ⟨512, [⟨.subject, "肺"⟩, ⟨.context, "所主"⟩], ⟨.relation, "皮"⟩⟩,
  ⟨512, [⟨.subject, "肝"⟩, ⟨.context, "所主"⟩], ⟨.relation, "筋"⟩⟩,
  ⟨512, [⟨.subject, "脾"⟩, ⟨.context, "所主"⟩], ⟨.relation, "肉"⟩⟩,
  ⟨512, [⟨.subject, "肾"⟩, ⟨.context, "所主"⟩], ⟨.relation, "骨"⟩⟩,
  ⟨513, [⟨.context, "久视"⟩], ⟨.effect, "伤血"⟩⟩,
  ⟨513, [⟨.context, "久卧"⟩], ⟨.effect, "伤气"⟩⟩,
  ⟨513, [⟨.context, "久坐"⟩], ⟨.effect, "伤肉"⟩⟩,
  ⟨513, [⟨.context, "久立"⟩], ⟨.effect, "伤骨"⟩⟩,
  ⟨513, [⟨.context, "久行"⟩], ⟨.effect, "伤筋"⟩⟩,
  ⟨514, [⟨.subject, "心"⟩, ⟨.context, "脉应象"⟩], ⟨.sign, "钩"⟩⟩,
  ⟨514, [⟨.subject, "肺"⟩, ⟨.context, "脉应象"⟩], ⟨.sign, "毛"⟩⟩,
  ⟨514, [⟨.subject, "肝"⟩, ⟨.context, "脉应象"⟩], ⟨.sign, "弦"⟩⟩,
  ⟨514, [⟨.subject, "脾"⟩, ⟨.context, "脉应象"⟩], ⟨.sign, "代"⟩⟩,
  ⟨514, [⟨.subject, "肾"⟩, ⟨.context, "脉应象"⟩], ⟨.sign, "石"⟩⟩,
  ⟨518, [⟨.subject, "太阳"⟩], ⟨.relation, "多血少气"⟩⟩,
  ⟨518, [⟨.subject, "少阳"⟩], ⟨.relation, "少血多气"⟩⟩,
  ⟨518, [⟨.subject, "阳明"⟩], ⟨.relation, "多气多血"⟩⟩,
  ⟨518, [⟨.subject, "少阴"⟩], ⟨.relation, "少血多气"⟩⟩,
  ⟨518, [⟨.subject, "厥阴"⟩], ⟨.relation, "多血少气"⟩⟩,
  ⟨518, [⟨.subject, "太阴"⟩], ⟨.relation, "多气少血"⟩⟩,
  ⟨519, [⟨.stage, "下隅"⟩], ⟨.site, "肺俞"⟩⟩,
  ⟨519, [⟨.stage, "下一度"⟩], ⟨.site, "心俞"⟩⟩,
  ⟨519, [⟨.stage, "下二度"⟩, ⟨.side, "左角"⟩], ⟨.site, "肝俞"⟩⟩,
  ⟨519, [⟨.stage, "下二度"⟩, ⟨.side, "右角"⟩], ⟨.site, "脾俞"⟩⟩,
  ⟨519, [⟨.stage, "下三度"⟩], ⟨.site, "肾俞"⟩⟩,
  ⟨521, [⟨.action, "刺阳明"⟩], ⟨.relation, "出血气"⟩⟩,
  ⟨521, [⟨.action, "刺太阳"⟩], ⟨.relation, "出血恶气"⟩⟩,
  ⟨521, [⟨.action, "刺少阳"⟩], ⟨.relation, "出气恶血"⟩⟩,
  ⟨521, [⟨.action, "刺太阴"⟩], ⟨.relation, "出气恶血"⟩⟩,
  ⟨521, [⟨.action, "刺少阴"⟩], ⟨.relation, "出气恶血"⟩⟩,
  ⟨521, [⟨.action, "刺厥阴"⟩], ⟨.relation, "出血恶气"⟩⟩]

theorem columnsRows : Supports columnsRules := everyRow _

theorem columnsTest1 : Test columnsRules
    [⟨.stage, "下二度"⟩, ⟨.side, "左角"⟩]
    [⟨.stage, "下二度"⟩, ⟨.side, "右角"⟩] ⟨.site, "肝俞"⟩ :=
  test (by decide) (by decide)

theorem columnsTest2 : Test columnsRules
    [⟨.context, "气病"⟩]
    [⟨.context, "血病"⟩] ⟨.ban, "多食辛"⟩ :=
  test (by decide) (by decide)

theorem columnsTest3 : Test columnsRules
    [⟨.subject, "肝"⟩, ⟨.context, "所藏"⟩]
    [⟨.site, "肝"⟩, ⟨.context, "虚而精并"⟩] ⟨.relation, "魂"⟩ :=
  test (by decide) (by decide)

def findings : List Finding := [
  { id := "SW21.routes"
    question := "喘出、饮食入胃和脉象各自的起止如何限定？"
    premises := ["喘的起处不等同淫气所伤。饮与食分列，脉象比拟不移作病变。",
      "各条按列出的对象与条件单向读取。未载的判断不作否定，不跨表递推。"]
    evidence := [⟨"SW21", 464, "黃帝問曰：「人之居處、動靜、勇怯，脈亦為之變乎？」"⟩,
      ⟨"SW21", 465, "歧伯對曰：「凡人之驚恐、恚勞、動靜皆為變也。是以夜行，則喘出於腎，淫氣病肺。有所墮恐，喘出於肝，淫氣害脾。有所驚恐，喘出於肺，淫氣傷心。度水跌仆，喘出於腎與骨。當是之時，勇者氣行則已。怯者則着而為病也。故曰：「診病之道，觀人勇怯，骨肉皮膚，能知其情，以為診法也。」"⟩,
      ⟨"SW21", 467, "食氣入胃，散精於肝，淫氣於筋。食氣入胃，濁氣歸心，淫精於脈。脈氣流經，經氣歸於肺，肺朝百脈，輸精於皮毛。毛脈合精，行氣於府。府精神明，留於四臟，氣歸於權衡。權衡以平，氣口成寸，以決死生。"⟩,
      ⟨"SW21", 468, "飲入於胃，遊溢精氣，上輸於脾。脾氣散精，上歸於肺，通調水道，下輸膀胱。水精四布，五經並行，合於四時五臟陰陽，揆度以為常也。"⟩,
      ⟨"SW21", 469, "太陽藏獨至，厥、喘、虛、氣逆，是陰不足，陽有餘也。表裏當俱寫，取之下俞。陽明藏獨至，是陽氣重并也。當寫陽補陰，取之下俞。少陽藏獨至，是厥氣也。蹻前卒大，取之下俞。"⟩,
      ⟨"SW21", 470, "少陽獨至者，一陽之過也。太陰藏搏者，用心省真，五脈氣少，胃氣不平，三陰也，宜治其下俞，補陽寫陰。一陽獨嘯，少陽厥也，陽并於上，四脈爭張，氣歸於腎，宜治其經絡，寫陽補陰。一陰至，厥陰之治也，真虛㾓心，厥氣留薄，發為白汗，調食和藥，治在下俞。」"⟩,
      ⟨"SW21", 471, "帝曰：「太陽藏何象？」"⟩,
      ⟨"SW21", 472, "歧伯曰：「象三陽而浮也。」"⟩,
      ⟨"SW21", 473, "帝曰：「少陽藏何象？」"⟩,
      ⟨"SW21", 474, "歧伯曰：「象一陽也。一陽藏者，滑而不實也。」"⟩,
      ⟨"SW21", 475, "帝曰：「陽明藏何象？」"⟩,
      ⟨"SW21", 476, "歧伯曰：「象大浮也。太陰藏搏，言伏鼓也。二陰搏至，腎沉不浮也。」"⟩]
    status := .proved
    result := "夜行与堕恐分别喘出于肾和肝。饮入胃上输脾，食气入胃之句不能取代该条件。"
    proofs := [``SWCore.coherent, ``routesRows, ``routesTest1, ``routesTest2]
    data := describe routesRules [
      [⟨.context, "夜行"⟩],
      [⟨.context, "堕恐"⟩],
      [⟨.context, "饮入胃"⟩],
      [⟨.context, "食气入胃"⟩]] [
      (464,"问勇怯动静是否变脉。"),
      (471,"太阳藏何象。"),
      (473,"少阳藏何象。"),
      (475,"阳明藏何象。")] },
  { id := "SW21.taste"
    question := "主时、所苦、虚候和食宜如何分清？"
    premises := ["虚候另加虚，所苦的食法与食宜表分别列明。",
      "各条按列出的对象与条件单向读取。未载的判断不作否定，不跨表递推。"]
    evidence := [⟨"SW21", 480, "黃帝問曰：「合人形以法四時五行而治，何如而從？何如而逆？得失之意，願聞其事。」"⟩,
      ⟨"SW21", 481, "歧伯對曰：「五行者，金木水火土也，更貴更賤，以知死生，以決成敗而定五藏之氣，間甚之時，死生之期也。」"⟩,
      ⟨"SW21", 482, "帝曰：「願卒聞之。」"⟩,
      ⟨"SW21", 483, "歧伯曰：「肝主春。足厥陰少陽主治。其日甲乙。肝苦急，急食甘以緩之。"⟩,
      ⟨"SW21", 484, "心主夏，手少陰太陽主治，其日丙丁。心苦緩，急食酸以收之。脾主長夏，足太陰陽明主治，其日戊己。脾苦濕，急食苦以燥之。"⟩,
      ⟨"SW21", 485, "肺主秋，手太陰陽明主治，其日庚辛。肺苦氣上逆，急食苦以泄之。腎主冬，足少陰太陽主治，其日壬癸。腎苦燥，急食辛以潤之，開腠理，致津液，通氣也。"⟩,
      ⟨"SW21", 491, "夫邪氣之客於身也，以勝相加。至其所生而愈。至其所不勝而甚。至於所生而持。自得其位而起。必先定五藏之脈，乃可言間甚之時，死生之期也。"⟩,
      ⟨"SW21", 492, "肝病者，兩脇下痛，引少腹，令人善怒。虛則目䀮䀮無所見，耳無所聞，善恐，如人將捕之。取其經，厥陰與少陽。氣逆則頭痛，耳聾不聦，頰腫。取血者。"⟩,
      ⟨"SW21", 493, "心病者，胸中痛，脇支滿，脇下痛，膺背肩甲間痛，兩臂內痛。虛則胸腹大，脇下與腰相引而痛。取其經，少陰太陽舌下血者。其變病，刺郄中血者。"⟩,
      ⟨"SW21", 494, "脾病者，身重，善肌肉痿，足不收，行善瘈，腳下痛。虛則腹滿、腸鳴、飧泄、食不化。取其經，太陰陽明少陰血者。"⟩,
      ⟨"SW21", 495, "肺病者，喘欬，逆氣，肩背痛，汗出，尻陰股膝髀腨胻足皆痛。虛則少氣不能報息，耳聾，嗌乾。取其經，太陰足太陽之外厥陰內血者。"⟩,
      ⟨"SW21", 496, "腎病者，腹大脛腫。喘欬身重，寢汗出，憎風。虛則胸中痛，大腹小腹痛，清厥，意不樂。取其經，少陰太陽血者。"⟩,
      ⟨"SW21", 497, "肝色青，宜食甘，粳米、牛肉、棗、葵皆甘。心色赤，宜食酸，小豆、犬肉、李、韭皆酸。肺色白，宜食苦，麥、羊肉、杏、薤皆苦。脾色黃，宜食鹹，大豆、豕肉、栗、藿皆鹹。腎色黑，宜食辛，黃黍、雞肉、桃、葱皆辛。辛散，酸收、甘緩、苦堅、鹹耎。"⟩,
      ⟨"SW21", 498, "毒藥攻邪。五穀為養。五果為助。五畜為益。五菜為充。氣味合而服之，以補精益氣。此五者，有辛、酸、甘、苦、鹹，各有所利，或散，或收，或緩，或急，或堅，或耎，四時五藏病，隨五味所宜也。」"⟩]
    status := .proved
    result := "肝苦急宜甘缓，肝病未见虚不足以引出善恐。肺病与脾病只有合相应虚候才可得本表对应判断。"
    proofs := [``SWCore.coherent, ``tasteRows, ``tasteTest1, ``tasteTest2, ``tasteTest3]
    data := describe tasteRules [
      [⟨.subject, "肝病"⟩, ⟨.degree, "虚"⟩],
      [⟨.subject, "肝病"⟩],
      [⟨.subject, "肺病"⟩, ⟨.degree, "虚"⟩],
      [⟨.subject, "脾病"⟩, ⟨.degree, "虚"⟩],
      [⟨.subject, "肝"⟩, ⟨.context, "苦急"⟩],
      [⟨.subject, "肝"⟩]] [
      (480,"四时五行治法问。"),
      (482,"请续说。"),
      (491,"所生并见愈、持两处，指称暂不合并。")] },
  { id := "SW21.columns"
    question := "藏、主、液、所并及多食之禁可否跨列互推？"
    premises := ["各列按所问分组。常数和刺后出气血分开。下两度俞位仍分左右角。",
      "各条按列出的对象与条件单向读取。未载的判断不作否定，不跨表递推。"]
    evidence := [⟨"SW21", 503, "五氣所病，心為噫。肺為欬。肝為語。脾為吞。腎為欠，為嚏。胃為氣逆，為噦，為恐。大腸小腸為泄，下焦溢為水。膀胱不利為癃，不約為遺溺。膽為怒。是謂五病。"⟩,
      ⟨"SW21", 504, "五精所并，精氣并於心則喜。并於肺則悲。并於肝則憂。并於脾則畏。并於腎則恐。是謂五并，虛而相并者也。"⟩,
      ⟨"SW21", 506, "五藏化液，心為汗。肺為涕。肝為淚。脾為涎。腎為唾。是謂五液。"⟩,
      ⟨"SW21", 507, "五味所禁，辛走氣，氣病無多食辛。鹹走血，血病無多食鹹。苦走骨，骨病無多食苦。甘走肉，肉病無多食甘。酸走筋，筋病無多食酸。是謂五禁，無令多食。"⟩,
      ⟨"SW21", 508, "五病所發，陰病發於骨，陽病發於血，陰病發於肉。陽病發於冬，陰病發於夏。是謂五發。"⟩,
      ⟨"SW21", 509, "五邪所亂，邪入於陽則狂，邪入於陰則痹。搏陽則為巔疾。搏陰則為瘖。陽入之陰則靜，陰出之陽則怒。是謂五亂。"⟩,
      ⟨"SW21", 510, "五邪所見，春得秋脈，夏得冬脈，長夏得春脈，秋得夏脈，冬得長夏脈，名曰「陰出之陽」，病善怒不治，是謂五邪皆同命，死不治。"⟩,
      ⟨"SW21", 511, "五藏所藏，心藏神。肺藏魄。肝藏魂。脾藏意。腎藏志。是謂五藏所藏。"⟩,
      ⟨"SW21", 512, "五藏所主，心主脈。肺主皮。肝主筋。脾主肉。腎主骨。是謂五主。"⟩,
      ⟨"SW21", 513, "五勞所傷，久視傷血。久臥傷氣。久坐傷肉。久立傷骨。久行傷筋。是謂五勞所傷。"⟩,
      ⟨"SW21", 514, "五脈應象，肝脈弦。心脈鉤。脾脈代。肺脈毛。腎脈石。是謂五藏之脈。"⟩,
      ⟨"SW21", 518, "夫人之常數，太陽常多血少氣，少陽常少血多氣，陽明常多氣多血，少陰常少血多氣，厥陰常多血少氣，太陰常多氣少血，此天之常數。足太陽與少陰為表裏，少陽與厥陰為表裏，陽明與太陰為表裏，是為足陰陽也。手太陽與少陰為表裏，少陽與心主為表裏，陽明與太陰為表裏，是為手之陰陽也。今知手足陰陽所苦，凡治病必先去其血，乃去其所苦，伺之所欲，然後寫有餘補不足。"⟩,
      ⟨"SW21", 519, "欲知背俞，先度其兩乳間中折之，更以他草度去半已，即以兩隅相拄也。乃舉以度其背，令其一隅居上，齊脊大椎，兩隅在下，當其下隅者，肺之俞也。復下一度，心之俞也。復下一度，左角肝之俞也，右角脾之俞也。復下一度，腎之俞也。是謂五藏之俞，灸刺之度也。"⟩,
      ⟨"SW21", 521, "刺陽明出血氣，刺太陽出血惡氣，刺少陽出氣惡血，刺太陰出氣惡血，刺少陰出氣惡血，刺厥陰出血惡氣也。"⟩]
    status := .proved
    result := "气病禁多辛不等于禁辛。精并与所藏不可换列，背俞同度互换左右则肝脾所指改变。"
    proofs := [``SWCore.coherent, ``columnsRows, ``columnsTest1, ``columnsTest2, ``columnsTest3]
    data := describe columnsRules [
      [⟨.stage, "下二度"⟩, ⟨.side, "左角"⟩],
      [⟨.stage, "下二度"⟩, ⟨.side, "右角"⟩],
      [⟨.context, "气病"⟩],
      [⟨.context, "血病"⟩],
      [⟨.subject, "肝"⟩, ⟨.context, "所藏"⟩],
      [⟨.site, "肝"⟩, ⟨.context, "虚而精并"⟩]] [
      ] }]

end MedicalHarness.Studies.SWMore21

