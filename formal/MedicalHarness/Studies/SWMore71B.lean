import MedicalHarness.Studies.SWMoreCore

namespace MedicalHarness.Studies.SWMore71B
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.SWCore
open MedicalHarness.Studies.SWMoreCore

def regularityRules : List Rule := [
  ⟨1682, [⟨.subject, "六气"⟩], ⟨.advice, "正月朔平旦视之"⟩⟩,
  ⟨1682, [⟨.absence, "运有余"⟩, ⟨.absence, "运不足"⟩], ⟨.title, "正岁"⟩⟩,
  ⟨1682, [⟨.absence, "运有余"⟩, ⟨.absence, "运不足"⟩], ⟨.relation, "当时至"⟩⟩,
  ⟨1684, [⟨.context, "非气化"⟩], ⟨.title, "灾"⟩⟩,
  ⟨1686, [⟨.time, "岁半前"⟩], ⟨.relation, "天气主"⟩⟩,
  ⟨1686, [⟨.time, "岁半后"⟩], ⟨.relation, "地气主"⟩⟩,
  ⟨1688, [⟨.subject, "气用"⟩], ⟨.relation, "有多少"⟩⟩,
  ⟨1688, [⟨.subject, "化治"⟩], ⟨.relation, "有盛衰"⟩⟩,
  ⟨1690, [⟨.context, "风温"⟩], ⟨.relation, "春化同"⟩⟩,
  ⟨1690, [⟨.context, "热曛昏火"⟩], ⟨.relation, "夏化同"⟩⟩,
  ⟨1690, [⟨.context, "燥清烟露"⟩], ⟨.relation, "秋化同"⟩⟩,
  ⟨1690, [⟨.context, "云雨昏暝埃"⟩], ⟨.relation, "长夏化同"⟩⟩,
  ⟨1690, [⟨.context, "寒气霜雪冰"⟩], ⟨.relation, "冬化同"⟩⟩,
  ⟨1700, [⟨.context, "从"⟩], ⟨.effect, "和"⟩⟩,
  ⟨1700, [⟨.context, "逆"⟩], ⟨.effect, "病"⟩⟩,
  ⟨1702, [⟨.context, "间气"⟩, ⟨.context, "同主"⟩], ⟨.ban, "犯"⟩⟩,
  ⟨1702, [⟨.context, "间气"⟩, ⟨.context, "异主"⟩], ⟨.advice, "小犯"⟩⟩,
  ⟨1704, [⟨.context, "天气反时"⟩, ⟨.context, "胜主"⟩], ⟨.advice, "可犯"⟩⟩,
  ⟨1704, [⟨.context, "天气反时"⟩, ⟨.context, "胜主"⟩], ⟨.advice, "以平为期"⟩⟩,
  ⟨1704, [⟨.context, "天气反时"⟩, ⟨.context, "胜主"⟩], ⟨.ban, "过"⟩⟩]

theorem regularityRows : Supports regularityRules := everyRow _

theorem regularityTest1 : Test regularityRules
    [⟨.absence, "运有余"⟩, ⟨.absence, "运不足"⟩]
    [⟨.absence, "运有余"⟩] ⟨.title, "正岁"⟩ :=
  test (by decide) (by decide)

theorem regularityTest2 : Test regularityRules
    [⟨.context, "间气"⟩, ⟨.context, "同主"⟩]
    [⟨.context, "间气"⟩, ⟨.context, "异主"⟩] ⟨.ban, "犯"⟩ :=
  test (by decide) (by decide)

theorem regularityTest3 : Test regularityRules
    [⟨.context, "天气反时"⟩, ⟨.context, "胜主"⟩]
    [⟨.context, "天气反时"⟩] ⟨.advice, "可犯"⟩ :=
  test (by decide) (by decide)

def calendarRules : List Rule := [
  ⟨1706, [⟨.subject, "甲子甲午"⟩], ⟨.relation, "热化二"⟩⟩,
  ⟨1706, [⟨.subject, "甲子甲午"⟩], ⟨.relation, "雨化五"⟩⟩,
  ⟨1706, [⟨.subject, "甲子甲午"⟩], ⟨.relation, "燥化四"⟩⟩,
  ⟨1706, [⟨.subject, "甲子甲午"⟩], ⟨.relation, "正化日"⟩⟩,
  ⟨1706, [⟨.subject, "甲子甲午"⟩, ⟨.site, "上"⟩], ⟨.advice, "咸寒"⟩⟩,
  ⟨1706, [⟨.subject, "甲子甲午"⟩, ⟨.site, "中"⟩], ⟨.advice, "苦热"⟩⟩,
  ⟨1706, [⟨.subject, "甲子甲午"⟩, ⟨.site, "下"⟩], ⟨.advice, "酸热"⟩⟩,
  ⟨1707, [⟨.subject, "乙丑乙未"⟩], ⟨.relation, "灾七宫"⟩⟩,
  ⟨1707, [⟨.subject, "乙丑乙未"⟩], ⟨.relation, "湿化五"⟩⟩,
  ⟨1707, [⟨.subject, "乙丑乙未"⟩], ⟨.relation, "清化四"⟩⟩,
  ⟨1707, [⟨.subject, "乙丑乙未"⟩], ⟨.relation, "寒化六"⟩⟩,
  ⟨1707, [⟨.subject, "乙丑乙未"⟩], ⟨.relation, "正化日"⟩⟩,
  ⟨1707, [⟨.subject, "乙丑乙未"⟩, ⟨.site, "上"⟩], ⟨.advice, "苦热"⟩⟩,
  ⟨1707, [⟨.subject, "乙丑乙未"⟩, ⟨.site, "中"⟩], ⟨.advice, "酸和"⟩⟩,
  ⟨1707, [⟨.subject, "乙丑乙未"⟩, ⟨.site, "下"⟩], ⟨.advice, "甘热"⟩⟩,
  ⟨1708, [⟨.subject, "丙寅丙申"⟩], ⟨.relation, "火化二"⟩⟩,
  ⟨1708, [⟨.subject, "丙寅丙申"⟩], ⟨.relation, "寒化六"⟩⟩,
  ⟨1708, [⟨.subject, "丙寅丙申"⟩], ⟨.relation, "风化三"⟩⟩,
  ⟨1708, [⟨.subject, "丙寅丙申"⟩], ⟨.relation, "正化日"⟩⟩,
  ⟨1708, [⟨.subject, "丙寅丙申"⟩, ⟨.site, "上"⟩], ⟨.advice, "咸寒"⟩⟩,
  ⟨1708, [⟨.subject, "丙寅丙申"⟩, ⟨.site, "中"⟩], ⟨.advice, "咸温"⟩⟩,
  ⟨1708, [⟨.subject, "丙寅丙申"⟩, ⟨.site, "下"⟩], ⟨.advice, "辛温"⟩⟩,
  ⟨1709, [⟨.subject, "丁卯丁酉"⟩], ⟨.relation, "灾三宫"⟩⟩,
  ⟨1709, [⟨.subject, "丁卯丁酉"⟩], ⟨.relation, "燥化九"⟩⟩,
  ⟨1709, [⟨.subject, "丁卯丁酉"⟩], ⟨.relation, "风化三"⟩⟩,
  ⟨1709, [⟨.subject, "丁卯丁酉"⟩], ⟨.relation, "热化七"⟩⟩,
  ⟨1709, [⟨.subject, "丁卯丁酉"⟩], ⟨.relation, "正化日"⟩⟩,
  ⟨1709, [⟨.subject, "丁卯丁酉"⟩, ⟨.site, "上"⟩], ⟨.advice, "苦小温"⟩⟩,
  ⟨1709, [⟨.subject, "丁卯丁酉"⟩, ⟨.site, "中"⟩], ⟨.advice, "辛和"⟩⟩,
  ⟨1709, [⟨.subject, "丁卯丁酉"⟩, ⟨.site, "下"⟩], ⟨.advice, "咸寒"⟩⟩,
  ⟨1710, [⟨.subject, "戊辰戊戌"⟩], ⟨.relation, "寒化六"⟩⟩,
  ⟨1710, [⟨.subject, "戊辰戊戌"⟩], ⟨.relation, "热化七"⟩⟩,
  ⟨1710, [⟨.subject, "戊辰戊戌"⟩], ⟨.relation, "湿化五"⟩⟩,
  ⟨1710, [⟨.subject, "戊辰戊戌"⟩], ⟨.relation, "正化日"⟩⟩,
  ⟨1710, [⟨.subject, "戊辰戊戌"⟩, ⟨.site, "上"⟩], ⟨.advice, "苦温"⟩⟩,
  ⟨1710, [⟨.subject, "戊辰戊戌"⟩, ⟨.site, "中"⟩], ⟨.advice, "甘和"⟩⟩,
  ⟨1710, [⟨.subject, "戊辰戊戌"⟩, ⟨.site, "下"⟩], ⟨.advice, "甘温"⟩⟩,
  ⟨1711, [⟨.subject, "己巳己亥"⟩], ⟨.relation, "灾五宫"⟩⟩,
  ⟨1711, [⟨.subject, "己巳己亥"⟩], ⟨.relation, "风化三"⟩⟩,
  ⟨1711, [⟨.subject, "己巳己亥"⟩], ⟨.relation, "湿化五"⟩⟩,
  ⟨1711, [⟨.subject, "己巳己亥"⟩], ⟨.relation, "火化七"⟩⟩,
  ⟨1711, [⟨.subject, "己巳己亥"⟩], ⟨.relation, "正化日"⟩⟩,
  ⟨1711, [⟨.subject, "己巳己亥"⟩, ⟨.site, "上"⟩], ⟨.advice, "辛凉"⟩⟩,
  ⟨1711, [⟨.subject, "己巳己亥"⟩, ⟨.site, "中"⟩], ⟨.advice, "甘和"⟩⟩,
  ⟨1711, [⟨.subject, "己巳己亥"⟩, ⟨.site, "下"⟩], ⟨.advice, "咸寒"⟩⟩,
  ⟨1712, [⟨.subject, "庚午庚子"⟩], ⟨.relation, "热化七"⟩⟩,
  ⟨1712, [⟨.subject, "庚午庚子"⟩], ⟨.relation, "清化九"⟩⟩,
  ⟨1712, [⟨.subject, "庚午庚子"⟩], ⟨.relation, "燥化九"⟩⟩,
  ⟨1712, [⟨.subject, "庚午庚子"⟩], ⟨.relation, "正化日"⟩⟩,
  ⟨1712, [⟨.subject, "庚午庚子"⟩, ⟨.site, "上"⟩], ⟨.advice, "咸寒"⟩⟩,
  ⟨1712, [⟨.subject, "庚午庚子"⟩, ⟨.site, "中"⟩], ⟨.advice, "辛温"⟩⟩,
  ⟨1712, [⟨.subject, "庚午庚子"⟩, ⟨.site, "下"⟩], ⟨.advice, "酸温"⟩⟩,
  ⟨1713, [⟨.subject, "辛未辛丑"⟩], ⟨.relation, "灾一宫"⟩⟩,
  ⟨1713, [⟨.subject, "辛未辛丑"⟩], ⟨.relation, "雨化五"⟩⟩,
  ⟨1713, [⟨.subject, "辛未辛丑"⟩], ⟨.relation, "寒化一"⟩⟩,
  ⟨1713, [⟨.subject, "辛未辛丑"⟩], ⟨.relation, "正化日"⟩⟩,
  ⟨1713, [⟨.subject, "辛未辛丑"⟩, ⟨.site, "上"⟩], ⟨.advice, "苦热"⟩⟩,
  ⟨1713, [⟨.subject, "辛未辛丑"⟩, ⟨.site, "中"⟩], ⟨.advice, "苦和"⟩⟩,
  ⟨1713, [⟨.subject, "辛未辛丑"⟩, ⟨.site, "下"⟩], ⟨.advice, "苦热"⟩⟩,
  ⟨1714, [⟨.subject, "壬申壬寅"⟩], ⟨.relation, "火化二"⟩⟩,
  ⟨1714, [⟨.subject, "壬申壬寅"⟩], ⟨.relation, "风化八"⟩⟩,
  ⟨1714, [⟨.subject, "壬申壬寅"⟩], ⟨.relation, "正化日"⟩⟩,
  ⟨1714, [⟨.subject, "壬申壬寅"⟩, ⟨.site, "上"⟩], ⟨.advice, "咸寒"⟩⟩,
  ⟨1714, [⟨.subject, "壬申壬寅"⟩, ⟨.site, "中"⟩], ⟨.advice, "酸和"⟩⟩,
  ⟨1714, [⟨.subject, "壬申壬寅"⟩, ⟨.site, "下"⟩], ⟨.advice, "辛凉"⟩⟩,
  ⟨1715, [⟨.subject, "癸酉癸卯"⟩], ⟨.relation, "灾九宫"⟩⟩,
  ⟨1715, [⟨.subject, "癸酉癸卯"⟩], ⟨.relation, "燥化九"⟩⟩,
  ⟨1715, [⟨.subject, "癸酉癸卯"⟩], ⟨.relation, "热化二"⟩⟩,
  ⟨1715, [⟨.subject, "癸酉癸卯"⟩], ⟨.relation, "正化日"⟩⟩,
  ⟨1715, [⟨.subject, "癸酉癸卯"⟩, ⟨.site, "上"⟩], ⟨.advice, "苦小温"⟩⟩,
  ⟨1715, [⟨.subject, "癸酉癸卯"⟩, ⟨.site, "中"⟩], ⟨.advice, "咸温"⟩⟩,
  ⟨1715, [⟨.subject, "癸酉癸卯"⟩, ⟨.site, "下"⟩], ⟨.advice, "咸寒"⟩⟩,
  ⟨1716, [⟨.subject, "甲戌甲辰"⟩], ⟨.relation, "寒化六"⟩⟩,
  ⟨1716, [⟨.subject, "甲戌甲辰"⟩], ⟨.relation, "湿化五"⟩⟩,
  ⟨1716, [⟨.subject, "甲戌甲辰"⟩], ⟨.relation, "正化日"⟩⟩,
  ⟨1716, [⟨.subject, "甲戌甲辰"⟩, ⟨.site, "上"⟩], ⟨.advice, "苦热"⟩⟩,
  ⟨1716, [⟨.subject, "甲戌甲辰"⟩, ⟨.site, "中"⟩], ⟨.advice, "苦温"⟩⟩,
  ⟨1716, [⟨.subject, "甲戌甲辰"⟩, ⟨.site, "下"⟩], ⟨.advice, "苦温"⟩⟩,
  ⟨1717, [⟨.subject, "乙亥乙巳"⟩], ⟨.relation, "灾七宫"⟩⟩,
  ⟨1717, [⟨.subject, "乙亥乙巳"⟩], ⟨.relation, "风化八"⟩⟩,
  ⟨1717, [⟨.subject, "乙亥乙巳"⟩], ⟨.relation, "清化四"⟩⟩,
  ⟨1717, [⟨.subject, "乙亥乙巳"⟩], ⟨.relation, "火化二"⟩⟩,
  ⟨1717, [⟨.subject, "乙亥乙巳"⟩], ⟨.relation, "正化度"⟩⟩,
  ⟨1717, [⟨.subject, "乙亥乙巳"⟩, ⟨.site, "上"⟩], ⟨.advice, "辛凉"⟩⟩,
  ⟨1717, [⟨.subject, "乙亥乙巳"⟩, ⟨.site, "中"⟩], ⟨.advice, "酸和"⟩⟩,
  ⟨1717, [⟨.subject, "乙亥乙巳"⟩, ⟨.site, "下"⟩], ⟨.advice, "咸寒"⟩⟩,
  ⟨1718, [⟨.subject, "丙子丙午"⟩], ⟨.relation, "热化二"⟩⟩,
  ⟨1718, [⟨.subject, "丙子丙午"⟩], ⟨.relation, "寒化六"⟩⟩,
  ⟨1718, [⟨.subject, "丙子丙午"⟩], ⟨.relation, "清化四"⟩⟩,
  ⟨1718, [⟨.subject, "丙子丙午"⟩], ⟨.relation, "正化度"⟩⟩,
  ⟨1718, [⟨.subject, "丙子丙午"⟩, ⟨.site, "上"⟩], ⟨.advice, "咸寒"⟩⟩,
  ⟨1718, [⟨.subject, "丙子丙午"⟩, ⟨.site, "中"⟩], ⟨.advice, "咸热"⟩⟩,
  ⟨1718, [⟨.subject, "丙子丙午"⟩, ⟨.site, "下"⟩], ⟨.advice, "酸温"⟩⟩,
  ⟨1719, [⟨.subject, "丁丑丁未"⟩], ⟨.relation, "灾三宫"⟩⟩,
  ⟨1719, [⟨.subject, "丁丑丁未"⟩], ⟨.relation, "雨化五"⟩⟩,
  ⟨1719, [⟨.subject, "丁丑丁未"⟩], ⟨.relation, "风化三"⟩⟩,
  ⟨1719, [⟨.subject, "丁丑丁未"⟩], ⟨.relation, "寒化一"⟩⟩,
  ⟨1719, [⟨.subject, "丁丑丁未"⟩], ⟨.relation, "正化度"⟩⟩,
  ⟨1719, [⟨.subject, "丁丑丁未"⟩, ⟨.site, "上"⟩], ⟨.advice, "苦温"⟩⟩,
  ⟨1719, [⟨.subject, "丁丑丁未"⟩, ⟨.site, "中"⟩], ⟨.advice, "辛温"⟩⟩,
  ⟨1719, [⟨.subject, "丁丑丁未"⟩, ⟨.site, "下"⟩], ⟨.advice, "甘热"⟩⟩]

theorem calendarRows : Supports calendarRules := everyRow _

theorem calendarTest1 : Test calendarRules
    [⟨.subject, "甲子甲午"⟩, ⟨.site, "上"⟩]
    [⟨.subject, "甲子甲午"⟩, ⟨.site, "中"⟩] ⟨.advice, "咸寒"⟩ :=
  test (by decide) (by decide)

theorem calendarTest2 : Test calendarRules
    [⟨.subject, "甲子甲午"⟩, ⟨.site, "下"⟩]
    [⟨.subject, "甲子甲午"⟩, ⟨.site, "上"⟩] ⟨.advice, "酸热"⟩ :=
  test (by decide) (by decide)

theorem calendarTest3 : Test calendarRules
    [⟨.subject, "乙亥乙巳"⟩]
    [⟨.subject, "甲戌甲辰"⟩] ⟨.relation, "正化度"⟩ :=
  test (by decide) (by decide)

def lateYearsRules : List Rule := [
  ⟨1720, [⟨.subject, "戊寅戊申"⟩], ⟨.relation, "火化七"⟩⟩,
  ⟨1720, [⟨.subject, "戊寅戊申"⟩], ⟨.relation, "风化三"⟩⟩,
  ⟨1720, [⟨.subject, "戊寅戊申"⟩], ⟨.relation, "正化度"⟩⟩,
  ⟨1720, [⟨.subject, "戊寅戊申"⟩, ⟨.site, "上"⟩], ⟨.advice, "咸寒"⟩⟩,
  ⟨1720, [⟨.subject, "戊寅戊申"⟩, ⟨.site, "中"⟩], ⟨.advice, "甘和"⟩⟩,
  ⟨1720, [⟨.subject, "戊寅戊申"⟩, ⟨.site, "下"⟩], ⟨.advice, "辛凉"⟩⟩,
  ⟨1721, [⟨.subject, "己卯己酉"⟩], ⟨.relation, "灾五宫"⟩⟩,
  ⟨1721, [⟨.subject, "己卯己酉"⟩], ⟨.relation, "清化九"⟩⟩,
  ⟨1721, [⟨.subject, "己卯己酉"⟩], ⟨.relation, "雨化五"⟩⟩,
  ⟨1721, [⟨.subject, "己卯己酉"⟩], ⟨.relation, "热化七"⟩⟩,
  ⟨1721, [⟨.subject, "己卯己酉"⟩], ⟨.relation, "正化度"⟩⟩,
  ⟨1721, [⟨.subject, "己卯己酉"⟩, ⟨.site, "上"⟩], ⟨.advice, "苦小温"⟩⟩,
  ⟨1721, [⟨.subject, "己卯己酉"⟩, ⟨.site, "中"⟩], ⟨.advice, "甘和"⟩⟩,
  ⟨1721, [⟨.subject, "己卯己酉"⟩, ⟨.site, "下"⟩], ⟨.advice, "咸寒"⟩⟩,
  ⟨1722, [⟨.subject, "庚辰庚戌"⟩], ⟨.relation, "寒化一"⟩⟩,
  ⟨1722, [⟨.subject, "庚辰庚戌"⟩], ⟨.relation, "清化九"⟩⟩,
  ⟨1722, [⟨.subject, "庚辰庚戌"⟩], ⟨.relation, "雨化五"⟩⟩,
  ⟨1722, [⟨.subject, "庚辰庚戌"⟩], ⟨.relation, "正化度"⟩⟩,
  ⟨1722, [⟨.subject, "庚辰庚戌"⟩, ⟨.site, "上"⟩], ⟨.advice, "苦热"⟩⟩,
  ⟨1722, [⟨.subject, "庚辰庚戌"⟩, ⟨.site, "中"⟩], ⟨.advice, "辛温"⟩⟩,
  ⟨1722, [⟨.subject, "庚辰庚戌"⟩, ⟨.site, "下"⟩], ⟨.advice, "甘热"⟩⟩,
  ⟨1723, [⟨.subject, "辛巳辛亥"⟩], ⟨.relation, "灾一宫"⟩⟩,
  ⟨1723, [⟨.subject, "辛巳辛亥"⟩], ⟨.relation, "风化三"⟩⟩,
  ⟨1723, [⟨.subject, "辛巳辛亥"⟩], ⟨.relation, "寒化一"⟩⟩,
  ⟨1723, [⟨.subject, "辛巳辛亥"⟩], ⟨.relation, "火化七"⟩⟩,
  ⟨1723, [⟨.subject, "辛巳辛亥"⟩], ⟨.relation, "正化度"⟩⟩,
  ⟨1723, [⟨.subject, "辛巳辛亥"⟩, ⟨.site, "上"⟩], ⟨.advice, "辛凉"⟩⟩,
  ⟨1723, [⟨.subject, "辛巳辛亥"⟩, ⟨.site, "中"⟩], ⟨.advice, "苦和"⟩⟩,
  ⟨1723, [⟨.subject, "辛巳辛亥"⟩, ⟨.site, "下"⟩], ⟨.advice, "咸寒"⟩⟩,
  ⟨1724, [⟨.subject, "壬午壬子"⟩], ⟨.relation, "热化二"⟩⟩,
  ⟨1724, [⟨.subject, "壬午壬子"⟩], ⟨.relation, "风化八"⟩⟩,
  ⟨1724, [⟨.subject, "壬午壬子"⟩], ⟨.relation, "清化四"⟩⟩,
  ⟨1724, [⟨.subject, "壬午壬子"⟩], ⟨.relation, "正化度"⟩⟩,
  ⟨1724, [⟨.subject, "壬午壬子"⟩, ⟨.site, "上"⟩], ⟨.advice, "咸寒"⟩⟩,
  ⟨1724, [⟨.subject, "壬午壬子"⟩, ⟨.site, "中"⟩], ⟨.advice, "酸凉"⟩⟩,
  ⟨1724, [⟨.subject, "壬午壬子"⟩, ⟨.site, "下"⟩], ⟨.advice, "酸温"⟩⟩,
  ⟨1725, [⟨.subject, "癸未癸丑"⟩], ⟨.relation, "灾九宫"⟩⟩,
  ⟨1725, [⟨.subject, "癸未癸丑"⟩], ⟨.relation, "雨化五"⟩⟩,
  ⟨1725, [⟨.subject, "癸未癸丑"⟩], ⟨.relation, "火化二"⟩⟩,
  ⟨1725, [⟨.subject, "癸未癸丑"⟩], ⟨.relation, "寒化一"⟩⟩,
  ⟨1725, [⟨.subject, "癸未癸丑"⟩], ⟨.relation, "正化度"⟩⟩,
  ⟨1725, [⟨.subject, "癸未癸丑"⟩, ⟨.site, "上"⟩], ⟨.advice, "苦温"⟩⟩,
  ⟨1725, [⟨.subject, "癸未癸丑"⟩, ⟨.site, "中"⟩], ⟨.advice, "咸温"⟩⟩,
  ⟨1725, [⟨.subject, "癸未癸丑"⟩, ⟨.site, "下"⟩], ⟨.advice, "甘热"⟩⟩,
  ⟨1726, [⟨.subject, "甲申甲寅"⟩], ⟨.relation, "火化二"⟩⟩,
  ⟨1726, [⟨.subject, "甲申甲寅"⟩], ⟨.relation, "雨化五"⟩⟩,
  ⟨1726, [⟨.subject, "甲申甲寅"⟩], ⟨.relation, "风化八"⟩⟩,
  ⟨1726, [⟨.subject, "甲申甲寅"⟩], ⟨.relation, "正化度"⟩⟩,
  ⟨1726, [⟨.subject, "甲申甲寅"⟩, ⟨.site, "上"⟩], ⟨.advice, "咸寒"⟩⟩,
  ⟨1726, [⟨.subject, "甲申甲寅"⟩, ⟨.site, "中"⟩], ⟨.advice, "咸和"⟩⟩,
  ⟨1726, [⟨.subject, "甲申甲寅"⟩, ⟨.site, "下"⟩], ⟨.advice, "辛凉"⟩⟩,
  ⟨1727, [⟨.subject, "乙酉乙卯"⟩], ⟨.relation, "灾七宫"⟩⟩,
  ⟨1727, [⟨.subject, "乙酉乙卯"⟩], ⟨.relation, "燥化四"⟩⟩,
  ⟨1727, [⟨.subject, "乙酉乙卯"⟩], ⟨.relation, "清化四"⟩⟩,
  ⟨1727, [⟨.subject, "乙酉乙卯"⟩], ⟨.relation, "热化二"⟩⟩,
  ⟨1727, [⟨.subject, "乙酉乙卯"⟩], ⟨.relation, "正化度"⟩⟩,
  ⟨1727, [⟨.subject, "乙酉乙卯"⟩, ⟨.site, "上"⟩], ⟨.advice, "辛凉"⟩⟩,
  ⟨1727, [⟨.subject, "乙酉乙卯"⟩, ⟨.site, "中"⟩], ⟨.advice, "辛和"⟩⟩,
  ⟨1727, [⟨.subject, "乙酉乙卯"⟩, ⟨.site, "下"⟩], ⟨.advice, "咸寒"⟩⟩,
  ⟨1728, [⟨.subject, "戊子戊午"⟩], ⟨.relation, "热化七"⟩⟩,
  ⟨1728, [⟨.subject, "戊子戊午"⟩], ⟨.relation, "清化九"⟩⟩,
  ⟨1728, [⟨.subject, "戊子戊午"⟩], ⟨.relation, "正化度"⟩⟩,
  ⟨1728, [⟨.subject, "戊子戊午"⟩, ⟨.site, "上"⟩], ⟨.advice, "咸寒"⟩⟩,
  ⟨1728, [⟨.subject, "戊子戊午"⟩, ⟨.site, "中"⟩], ⟨.advice, "甘寒"⟩⟩,
  ⟨1728, [⟨.subject, "戊子戊午"⟩, ⟨.site, "下"⟩], ⟨.advice, "酸温"⟩⟩,
  ⟨1729, [⟨.subject, "己丑己未"⟩], ⟨.relation, "灾五宫"⟩⟩,
  ⟨1729, [⟨.subject, "己丑己未"⟩], ⟨.relation, "雨化五"⟩⟩,
  ⟨1729, [⟨.subject, "己丑己未"⟩], ⟨.relation, "寒化一"⟩⟩,
  ⟨1729, [⟨.subject, "己丑己未"⟩], ⟨.relation, "正化度"⟩⟩,
  ⟨1729, [⟨.subject, "己丑己未"⟩, ⟨.site, "上"⟩], ⟨.advice, "苦热"⟩⟩,
  ⟨1729, [⟨.subject, "己丑己未"⟩, ⟨.site, "中"⟩], ⟨.advice, "甘和"⟩⟩,
  ⟨1729, [⟨.subject, "己丑己未"⟩, ⟨.site, "下"⟩], ⟨.advice, "甘热"⟩⟩,
  ⟨1730, [⟨.subject, "庚寅庚申"⟩], ⟨.relation, "火化七"⟩⟩,
  ⟨1730, [⟨.subject, "庚寅庚申"⟩], ⟨.relation, "清化九"⟩⟩,
  ⟨1730, [⟨.subject, "庚寅庚申"⟩], ⟨.relation, "风化三"⟩⟩,
  ⟨1730, [⟨.subject, "庚寅庚申"⟩], ⟨.relation, "正化度"⟩⟩,
  ⟨1730, [⟨.subject, "庚寅庚申"⟩, ⟨.site, "上"⟩], ⟨.advice, "咸寒"⟩⟩,
  ⟨1730, [⟨.subject, "庚寅庚申"⟩, ⟨.site, "中"⟩], ⟨.advice, "辛温"⟩⟩,
  ⟨1730, [⟨.subject, "庚寅庚申"⟩, ⟨.site, "下"⟩], ⟨.advice, "辛凉"⟩⟩,
  ⟨1731, [⟨.subject, "辛卯辛酉"⟩], ⟨.relation, "灾一宫"⟩⟩,
  ⟨1731, [⟨.subject, "辛卯辛酉"⟩], ⟨.relation, "清化九"⟩⟩,
  ⟨1731, [⟨.subject, "辛卯辛酉"⟩], ⟨.relation, "寒化一"⟩⟩,
  ⟨1731, [⟨.subject, "辛卯辛酉"⟩], ⟨.relation, "热化七"⟩⟩,
  ⟨1731, [⟨.subject, "辛卯辛酉"⟩], ⟨.relation, "正化度"⟩⟩,
  ⟨1731, [⟨.subject, "辛卯辛酉"⟩, ⟨.site, "上"⟩], ⟨.advice, "苦小温"⟩⟩,
  ⟨1731, [⟨.subject, "辛卯辛酉"⟩, ⟨.site, "中"⟩], ⟨.advice, "苦和"⟩⟩,
  ⟨1731, [⟨.subject, "辛卯辛酉"⟩, ⟨.site, "下"⟩], ⟨.advice, "咸寒"⟩⟩,
  ⟨1732, [⟨.subject, "壬辰壬戌"⟩], ⟨.relation, "寒化六"⟩⟩,
  ⟨1732, [⟨.subject, "壬辰壬戌"⟩], ⟨.relation, "风化八"⟩⟩,
  ⟨1732, [⟨.subject, "壬辰壬戌"⟩], ⟨.relation, "雨化五"⟩⟩,
  ⟨1732, [⟨.subject, "壬辰壬戌"⟩], ⟨.relation, "正化度"⟩⟩,
  ⟨1732, [⟨.subject, "壬辰壬戌"⟩, ⟨.site, "上"⟩], ⟨.advice, "苦温"⟩⟩,
  ⟨1732, [⟨.subject, "壬辰壬戌"⟩, ⟨.site, "中"⟩], ⟨.advice, "酸和"⟩⟩,
  ⟨1732, [⟨.subject, "壬辰壬戌"⟩, ⟨.site, "下"⟩], ⟨.advice, "甘温"⟩⟩,
  ⟨1733, [⟨.subject, "癸巳癸亥"⟩], ⟨.relation, "灾九宫"⟩⟩,
  ⟨1733, [⟨.subject, "癸巳癸亥"⟩], ⟨.relation, "风化八"⟩⟩,
  ⟨1733, [⟨.subject, "癸巳癸亥"⟩], ⟨.relation, "火化二"⟩⟩,
  ⟨1733, [⟨.subject, "癸巳癸亥"⟩], ⟨.relation, "正化度"⟩⟩,
  ⟨1733, [⟨.subject, "癸巳癸亥"⟩, ⟨.site, "上"⟩], ⟨.advice, "辛凉"⟩⟩,
  ⟨1733, [⟨.subject, "癸巳癸亥"⟩, ⟨.site, "中"⟩], ⟨.advice, "咸和"⟩⟩,
  ⟨1733, [⟨.subject, "癸巳癸亥"⟩, ⟨.site, "下"⟩], ⟨.advice, "咸寒"⟩⟩]

theorem lateYearsRows : Supports lateYearsRules := everyRow _

theorem lateYearsTest1 : Test lateYearsRules
    [⟨.subject, "甲申甲寅"⟩, ⟨.site, "中"⟩]
    [⟨.subject, "庚寅庚申"⟩, ⟨.site, "中"⟩] ⟨.advice, "咸和"⟩ :=
  test (by decide) (by decide)

theorem lateYearsTest2 : Test lateYearsRules
    [⟨.subject, "甲申甲寅"⟩, ⟨.site, "上"⟩]
    [⟨.subject, "甲申甲寅"⟩, ⟨.site, "下"⟩] ⟨.advice, "咸寒"⟩ :=
  test (by decide) (by decide)

theorem lateYearsTest3 : Test lateYearsRules
    [⟨.subject, "庚寅庚申"⟩, ⟨.site, "上"⟩]
    [⟨.subject, "庚寅庚申"⟩, ⟨.site, "下"⟩] ⟨.advice, "咸寒"⟩ :=
  test (by decide) (by decide)

theorem lateYearsTest4 : Test lateYearsRules
    [⟨.subject, "壬辰壬戌"⟩, ⟨.site, "上"⟩]
    [⟨.subject, "壬辰壬戌"⟩, ⟨.site, "下"⟩] ⟨.advice, "苦温"⟩ :=
  test (by decide) (by decide)

def findings : List Finding := [
  { id := "SW71B.regularity"
    question := "正岁、四畏与气反时的条件能否略去？"
    premises := ["无犯按避免相犯读，异其主小犯和反胜可犯另列。正岁须两项明确否定。",
      "各条按列出的对象与条件单向读取。未载的判断不作否定，不跨表递推。"]
    evidence := [⟨"SW71B", 1681, "帝曰：「善。夫子言可謂悉矣，然何以明其應乎？」"⟩,
      ⟨"SW71B", 1682, "歧伯曰：「昭乎哉問也！夫六氣者，行有次，止有位，故常以正月朔日平旦視之，覩其位而知其所在矣。此天之道，氣之常也。運非有餘非不足，是謂正歲，其至當其時也。」"⟩,
      ⟨"SW71B", 1683, "帝曰：「勝復之氣其常在也，災眚時至，候也奈何？」"⟩,
      ⟨"SW71B", 1684, "歧伯曰：「非氣化者是謂災也。」"⟩,
      ⟨"SW71B", 1685, "帝曰：「天地之數，終始奈何？」"⟩,
      ⟨"SW71B", 1686, "歧伯曰：「悉乎哉問也！是明道也。數之始起於上而終於下，歲半之前，天氣主之，歲半之後，地氣主之。上下交互，氣交主之，歲紀畢矣。故曰：『位明氣月』可知乎？所謂氣也。」"⟩,
      ⟨"SW71B", 1687, "帝曰：「余司其事則而行之，不合其數，何也？」"⟩,
      ⟨"SW71B", 1688, "歧伯曰：「氣用有多少，化治有盛衰，衰盛多少，同其化也。」"⟩,
      ⟨"SW71B", 1689, "帝曰：「願聞同化何如？」"⟩,
      ⟨"SW71B", 1690, "歧伯曰：「風溫，春化同。熱曛昏火，夏化同，勝與復同。燥清烟露，秋化同。雲雨昏暝埃，長夏化同。寒氣霜雪冰，冬化同。此天地五運六氣之化，更用盛衰之常也。」"⟩,
      ⟨"SW71B", 1693, "帝曰：「願聞其所謂也？」"⟩,
      ⟨"SW71B", 1699, "帝曰：「夫子言用寒遠寒，用熱遠熱，余未知其然也。願聞何謂遠？」"⟩,
      ⟨"SW71B", 1700, "歧伯曰：「熱無犯熱，寒無犯寒，從者和，逆者病，不可不敬畏而遠之，所謂時興六位也。」"⟩,
      ⟨"SW71B", 1701, "帝曰：「溫涼何如？」"⟩,
      ⟨"SW71B", 1702, "歧伯曰：「司氣以熱，用熱無犯。司氣以寒，用寒無犯。司氣以涼，用涼無犯。司氣以溫，用溫無犯。間氣同其主，無犯。異其主，則小犯之。是謂四畏，必謹察之。」"⟩,
      ⟨"SW71B", 1703, "帝曰：「善。其犯者何如？」"⟩,
      ⟨"SW71B", 1704, "歧伯曰：「天氣反時，則可依則。及勝其主，則可犯。以平為期，而不可過。是謂邪氣反勝者。故曰：『無失天信，無逆氣宜，無翼其勝，無贊其復，是謂至治。』」"⟩,
      ⟨"SW71B", 1705, "帝曰：「善。五運氣行，主歲之紀，其有常數乎？」"⟩]
    status := .proved
    result := "明言非有余还不能定正岁。间气同主与异主的处理不同，反时可犯仍保留以平为度。"
    proofs := [``SWCore.coherent, ``regularityRows, ``regularityTest1, ``regularityTest2, ``regularityTest3]
    data := describe regularityRules [
      [⟨.absence, "运有余"⟩, ⟨.absence, "运不足"⟩],
      [⟨.absence, "运有余"⟩],
      [⟨.context, "间气"⟩, ⟨.context, "同主"⟩],
      [⟨.context, "间气"⟩, ⟨.context, "异主"⟩],
      [⟨.context, "天气反时"⟩, ⟨.context, "胜主"⟩],
      [⟨.context, "天气反时"⟩]] [
      (1681,"问气应。"),
      (1683,"灾眚问。"),
      (1685,"天地数问。"),
      (1687,"问不合其数。"),
      (1689,"同化问。"),
      (1693,"请列同化岁。"),
      (1699,"用寒远寒问。"),
      (1701,"温凉问。"),
      (1703,"问其犯者。"),
      (1705,"问主岁常数。")] },
  { id := "SW71B.calendar"
    question := "同一岁组的上中下药食、正化日与正化度可以互换吗？"
    premises := ["每行两岁并作一个检索单位。上中下分位，正化明列两数者不补第三数，不将日和度合一。",
      "各条按列出的对象与条件单向读取。未载的判断不作否定，不跨表递推。"]
    evidence := [⟨"SW71B", 1706, "歧伯曰：「臣請次之。甲子、甲午歲，上少陰火，中太宮土運，下陽明金。熱化二，雨化五，燥化四，所謂正化日也。其化，上鹹寒，中苦熱，下酸熱，所謂藥食宜也。"⟩,
      ⟨"SW71B", 1707, "乙丑、乙未歲，上太陰土，中少商金運，下太陽水，熱化寒化，勝復同，所謂邪氣化日也。災七宮，濕化五，清化四，寒化六，所謂正化日也。其化，上苦熱，中酸和，下甘熱，所謂藥食宜也。"⟩,
      ⟨"SW71B", 1708, "丙寅、丙申歲。上少陽相火，中太羽水運，下厥陰木。火化二，寒化六，風化三，所謂正化日也。其化，上鹹寒，中鹹溫，下辛溫，所謂藥食宜也。"⟩,
      ⟨"SW71B", 1709, "丁卯、丁酉歲。上陽明金，中少角木運，下少陰火，清化熱化，勝復同，所謂邪氣化日也。災三宮，燥化九，風化三，熱化七，所謂正化日也。其化，上苦小溫，中辛和，下鹹寒，所謂藥食宜也。"⟩,
      ⟨"SW71B", 1710, "戊辰、戊戌歲。上太陽水，中太徵火運，下太陰土。寒化六，熱化七，濕化五，所謂正化日也。其化，上苦溫，中甘和，下甘溫，所謂藥食宜也。"⟩,
      ⟨"SW71B", 1711, "己巳、己亥歲。上厥陰木，中少宮土運，下少陽相火。風化清化，勝復同，所謂邪氣化日也。災五宮，風化三，濕化五，火化七，所謂正化日也。其化，上辛涼，中甘和，下鹹寒，所謂藥食宜也。"⟩,
      ⟨"SW71B", 1712, "庚午、庚子歲。上少陰火，中太商金運，下陽明金。熱化七。清化九，燥化九，所謂正化日也。其化，上鹹寒，中辛溫，下酸溫，所謂藥食宜也。"⟩,
      ⟨"SW71B", 1713, "辛未、辛丑歲。上太陰土，中少羽水運，下太陽水。雨化風化，勝復同，所謂邪氣化日也。災一宮，雨化五，寒化一，所謂正化日也。其化，上苦熱，中苦和，下苦熱，所謂藥食宜也。"⟩,
      ⟨"SW71B", 1714, "壬申、壬寅歲。上少陽相火，中太角木運，下厥陰木。火化二，風化八，所謂正化日也。其化，上鹹寒，中酸和，下辛涼。所謂藥食宜也。"⟩,
      ⟨"SW71B", 1715, "癸酉、癸卯歲。上陽明金，中少徵火運，下少陰火。寒化雨化，勝復同，所謂邪氣化日也。災九宮，燥化九，熱化二，所謂正化日也。其化，上苦小溫，中鹹溫，下鹹寒，所謂藥食宜也。"⟩,
      ⟨"SW71B", 1716, "甲戌、甲辰歲。上太陽水，中太宮土運，下太陰土。寒化六，濕化五，正化日也。其化，上苦熱，中苦溫，下苦溫，藥食宜也。"⟩,
      ⟨"SW71B", 1717, "乙亥、乙巳歲。上厥陰木，中少商金運，下少陽相火。熱化寒化，勝復同，邪氣化日也。災七宮，風化八，清化四，火化二，正化度也。其化，上辛涼，中酸和，下鹹寒，藥食宜也。"⟩,
      ⟨"SW71B", 1718, "丙子、丙午歲。上少陰火，中太羽水運，下陽明金。熱化二。寒化六，清化四，正化度也。其化，上鹹寒，中鹹熱，下酸溫，藥食宜也。"⟩,
      ⟨"SW71B", 1719, "丁丑、丁未歲。上太陰土，中少角木運，下太陽水。清化熱化，勝復同，邪氣化度也。災三宮，雨化五，風化三，寒化一，正化度也。其化，上苦溫，中辛溫，下甘熱，藥食宜也。"⟩]
    status := .proved
    result := "甲子甲午上咸寒、中苦热、下酸热。乙亥乙巳行虽前言邪气化日，后列正化度，不能逐行统一改成日。"
    proofs := [``SWCore.coherent, ``calendarRows, ``calendarTest1, ``calendarTest2, ``calendarTest3]
    data := describe calendarRules [
      [⟨.subject, "甲子甲午"⟩, ⟨.site, "上"⟩],
      [⟨.subject, "甲子甲午"⟩, ⟨.site, "中"⟩],
      [⟨.subject, "甲子甲午"⟩, ⟨.site, "下"⟩],
      [⟨.subject, "乙亥乙巳"⟩],
      [⟨.subject, "甲戌甲辰"⟩]] [
      ] },
  { id := "SW71B.lateYears"
    question := "岁例后半同一上位用语能决定中位吗？"
    premises := ["逐行保存正化度与宫数，未出现的宫数不填零。",
      "各条按列出的对象与条件单向读取。未载的判断不作否定，不跨表递推。"]
    evidence := [⟨"SW71B", 1720, "戊寅、戊申歲。上少陽相火，中太徵火運，下厥陰木。火化七，風化三，正化度也。其化，上鹹寒，中甘和，下辛涼，藥食宜也。"⟩,
      ⟨"SW71B", 1721, "己卯、己酉歲。上陽明金，中少宮土運，下少陰火。風化清化，勝復同，邪氣化度也。災五宮，清化九、雨化五，熱化七，正化度也。其化，上苦小溫，中甘和，下鹹寒，藥食宜也。"⟩,
      ⟨"SW71B", 1722, "庚辰、庚戌歲。上太陽水，中太商金運，下太陰土。寒化一、清化九，雨化五。正化度也。其化，上苦熱，中辛溫，下甘熱，藥食宜也。"⟩,
      ⟨"SW71B", 1723, "辛巳、辛亥歲。上厥陰木，中少羽水運，下少陽相火。雨化風化，勝復同，邪氣化度也。災一宮，風化三，寒化一，火化七，正化度也。其化，上辛涼，中苦和，下鹹寒，藥食宜也。"⟩,
      ⟨"SW71B", 1724, "壬午、壬子歲，上少陰火，中太角木運，下陽明金。熱化二，風化八，清化四，正化度也。其化，上鹹寒，中酸涼，下酸溫，藥食宜也。"⟩,
      ⟨"SW71B", 1725, "癸未、癸丑歲。上太陰土，中少徵火運，下太陽水。寒化雨化，勝復同，邪氣化度也。災九宮，雨化五，火化二，寒化一，正化度也。其化，上苦溫，中鹹溫，下甘熱，藥食宜也。"⟩,
      ⟨"SW71B", 1726, "甲申、甲寅歲。上少陽相火，中太宮土運，下厥陰木。火化二，雨化五，風化八。正化度也。其化，上鹹寒，中鹹和，下辛涼，藥食宜也。"⟩,
      ⟨"SW71B", 1727, "乙酉、乙卯歲。上陽明金，中少商金運，下少陰火。熱化寒化，勝復同，邪氣化度也。災七宮，燥化四，清化四，熱化二，正化度也。其化，上辛涼，中辛和，下鹹寒，藥食宜也。"⟩,
      ⟨"SW71B", 1728, "戊子、戊午歲。上少陰火，中太徵火運，下陽明金。熱化七，清化九，正化度也。其化，上鹹寒，中甘寒，下酸溫，藥食宜也。"⟩,
      ⟨"SW71B", 1729, "己丑、己未歲。上太陰土，中少宮土運，下太陽水，風化清化，勝復同，邪氣化度也。災五宮、雨化五，寒化一，正化度也。其化，上苦熱，中甘和，下甘熱，藥食宜也。"⟩,
      ⟨"SW71B", 1730, "庚寅、庚申歲。上少陽相火，中太商金運，下厥陰木。火化七，清化九，風化三。正化度也。其化，上鹹寒，中辛溫，下辛涼，藥食宜也。"⟩,
      ⟨"SW71B", 1731, "辛卯、辛酉歲。上陽明金，中少羽水運，下少陰火。雨化風化，勝復同，邪氣化度也。災一宮，清化九，寒化一，熱化七，正化度也。其化，上苦小溫，中苦和，下鹹寒，藥食宜也。"⟩,
      ⟨"SW71B", 1732, "壬辰、壬戌歲，上太陽水，中太角木運，下太陰土。寒化六，風化八，雨化五，正化度也。其化，上苦溫，中酸和，下甘溫，藥食宜也。"⟩,
      ⟨"SW71B", 1733, "癸巳、癸亥。上厥陰木，中少徵火運，下少陽相火。寒化雨化，勝復同，邪氣化度也。災九宮，風化八，火化二，正化度也。其化，上辛涼，中鹹和，下鹹寒，藥食宜也。凡此定期之紀，勝復正化，皆有常數，不可不察，故知其要者，一言而終，不知其要，流散無窮，此之謂也。」"⟩]
    status := .proved
    result := "甲申甲寅与庚寅庚申同为上咸寒，中位分别咸和、辛温。壬辰壬戌的上苦温也不移作下位。"
    proofs := [``SWCore.coherent, ``lateYearsRows, ``lateYearsTest1, ``lateYearsTest2, ``lateYearsTest3, ``lateYearsTest4]
    data := describe lateYearsRules [
      [⟨.subject, "甲申甲寅"⟩, ⟨.site, "中"⟩],
      [⟨.subject, "庚寅庚申"⟩, ⟨.site, "中"⟩],
      [⟨.subject, "甲申甲寅"⟩, ⟨.site, "上"⟩],
      [⟨.subject, "甲申甲寅"⟩, ⟨.site, "下"⟩],
      [⟨.subject, "庚寅庚申"⟩, ⟨.site, "上"⟩],
      [⟨.subject, "庚寅庚申"⟩, ⟨.site, "下"⟩],
      [⟨.subject, "壬辰壬戌"⟩, ⟨.site, "上"⟩],
      [⟨.subject, "壬辰壬戌"⟩, ⟨.site, "下"⟩]] [
      ] }]

end MedicalHarness.Studies.SWMore71B

