import MedicalHarness.Research
import MedicalHarness.Studies.SWCore

namespace MedicalHarness.Studies.SW74A
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.SWCore

def rules : List Rule := [
  ⟨1828, [⟨.subject, "厥阴"⟩, ⟨.context, "司天"⟩], ⟨.relation, "风化"⟩⟩,
  ⟨1828, [⟨.subject, "厥阴"⟩, ⟨.context, "在泉"⟩], ⟨.relation, "酸化"⟩⟩,
  ⟨1828, [⟨.subject, "厥阴"⟩, ⟨.context, "间气"⟩], ⟨.relation, "动化"⟩⟩,
  ⟨1828, [⟨.subject, "厥阴"⟩, ⟨.context, "司气"⟩], ⟨.relation, "苍化"⟩⟩,
  ⟨1829, [⟨.subject, "少阴"⟩, ⟨.context, "司天"⟩], ⟨.relation, "热化"⟩⟩,
  ⟨1829, [⟨.subject, "少阴"⟩, ⟨.context, "在泉"⟩], ⟨.relation, "苦化"⟩⟩,
  ⟨1829, [⟨.subject, "少阴"⟩, ⟨.context, "居气"⟩], ⟨.relation, "灼化"⟩⟩,
  ⟨1830, [⟨.subject, "太阴"⟩, ⟨.context, "司天"⟩], ⟨.relation, "湿化"⟩⟩,
  ⟨1830, [⟨.subject, "太阴"⟩, ⟨.context, "在泉"⟩], ⟨.relation, "甘化"⟩⟩,
  ⟨1830, [⟨.subject, "太阴"⟩, ⟨.context, "间气"⟩], ⟨.relation, "柔化"⟩⟩,
  ⟨1830, [⟨.subject, "太阴"⟩, ⟨.context, "司气"⟩], ⟨.relation, "黅化"⟩⟩,
  ⟨1831, [⟨.subject, "少阳"⟩, ⟨.context, "司天"⟩], ⟨.relation, "火化"⟩⟩,
  ⟨1831, [⟨.subject, "少阳"⟩, ⟨.context, "在泉"⟩], ⟨.relation, "苦化"⟩⟩,
  ⟨1831, [⟨.subject, "少阳"⟩, ⟨.context, "间气"⟩], ⟨.relation, "明化"⟩⟩,
  ⟨1831, [⟨.subject, "少阳"⟩, ⟨.context, "司气"⟩], ⟨.relation, "丹化"⟩⟩,
  ⟨1832, [⟨.subject, "阳明"⟩, ⟨.context, "司天"⟩], ⟨.relation, "燥化"⟩⟩,
  ⟨1832, [⟨.subject, "阳明"⟩, ⟨.context, "在泉"⟩], ⟨.relation, "辛化"⟩⟩,
  ⟨1832, [⟨.subject, "阳明"⟩, ⟨.context, "间气"⟩], ⟨.relation, "清化"⟩⟩,
  ⟨1832, [⟨.subject, "阳明"⟩, ⟨.context, "司气"⟩], ⟨.relation, "素化"⟩⟩,
  ⟨1833, [⟨.subject, "太阳"⟩, ⟨.context, "司天"⟩], ⟨.relation, "寒化"⟩⟩,
  ⟨1833, [⟨.subject, "太阳"⟩, ⟨.context, "在泉"⟩], ⟨.relation, "咸化"⟩⟩,
  ⟨1833, [⟨.subject, "太阳"⟩, ⟨.context, "间气"⟩], ⟨.relation, "藏化"⟩⟩,
  ⟨1833, [⟨.subject, "太阳"⟩, ⟨.context, "司气"⟩], ⟨.relation, "玄化"⟩⟩,
  ⟨1824, [⟨.context, "司左右"⟩], ⟨.title, "间气"⟩⟩,
  ⟨1826, [⟨.context, "主岁"⟩], ⟨.relation, "纪岁"⟩⟩,
  ⟨1826, [⟨.context, "间气"⟩], ⟨.relation, "纪步"⟩⟩,
  ⟨1853, [⟨.context, "北政"⟩, ⟨.context, "在泉"⟩, ⟨.subject, "厥阴"⟩], ⟨.absence, "右应"⟩⟩,
  ⟨1853, [⟨.context, "北政"⟩, ⟨.context, "在泉"⟩, ⟨.subject, "太阴"⟩], ⟨.absence, "左应"⟩⟩,
  ⟨1853, [⟨.context, "南政"⟩, ⟨.context, "司天"⟩, ⟨.subject, "厥阴"⟩], ⟨.absence, "右应"⟩⟩,
  ⟨1853, [⟨.context, "南政"⟩, ⟨.context, "司天"⟩, ⟨.subject, "太阴"⟩], ⟨.absence, "左应"⟩⟩,
  ⟨1855, [⟨.context, "北政"⟩, ⟨.context, "三阴在下"⟩], ⟨.absence, "寸应"⟩⟩,
  ⟨1855, [⟨.context, "北政"⟩, ⟨.context, "三阴在上"⟩], ⟨.absence, "尺应"⟩⟩,
  ⟨1855, [⟨.context, "南政"⟩, ⟨.context, "三阴在天"⟩], ⟨.absence, "寸应"⟩⟩,
  ⟨1855, [⟨.context, "南政"⟩, ⟨.context, "三阴在泉"⟩], ⟨.absence, "尺应"⟩⟩]

theorem seat0 :
    (∀ m, Valid rules [⟨.subject, "厥阴"⟩, ⟨.context, "司天"⟩] m → m ⟨.relation, "风化"⟩) ∧
    OpenAt rules [⟨.subject, "厥阴"⟩, ⟨.context, "在泉"⟩] ⟨.relation, "风化"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem seat1 :
    (∀ m, Valid rules [⟨.subject, "少阴"⟩, ⟨.context, "司天"⟩] m → m ⟨.relation, "热化"⟩) ∧
    OpenAt rules [⟨.subject, "少阴"⟩, ⟨.context, "在泉"⟩] ⟨.relation, "热化"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem seat2 :
    (∀ m, Valid rules [⟨.subject, "太阴"⟩, ⟨.context, "司天"⟩] m → m ⟨.relation, "湿化"⟩) ∧
    OpenAt rules [⟨.subject, "太阴"⟩, ⟨.context, "在泉"⟩] ⟨.relation, "湿化"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem seat3 :
    (∀ m, Valid rules [⟨.subject, "少阳"⟩, ⟨.context, "司天"⟩] m → m ⟨.relation, "火化"⟩) ∧
    OpenAt rules [⟨.subject, "少阳"⟩, ⟨.context, "在泉"⟩] ⟨.relation, "火化"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem seat4 :
    (∀ m, Valid rules [⟨.subject, "阳明"⟩, ⟨.context, "司天"⟩] m → m ⟨.relation, "燥化"⟩) ∧
    OpenAt rules [⟨.subject, "阳明"⟩, ⟨.context, "在泉"⟩] ⟨.relation, "燥化"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem seat5 :
    (∀ m, Valid rules [⟨.subject, "太阳"⟩, ⟨.context, "司天"⟩] m → m ⟨.relation, "寒化"⟩) ∧
    OpenAt rules [⟨.subject, "太阳"⟩, ⟨.context, "在泉"⟩] ⟨.relation, "寒化"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem resident :
    (∀ m, Valid rules [⟨.subject, "少阴"⟩, ⟨.context, "居气"⟩] m → m ⟨.relation, "灼化"⟩) ∧
    OpenAt rules [⟨.subject, "少阴"⟩, ⟨.context, "间气"⟩] ⟨.relation, "灼化"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem year :
    (∀ m, Valid rules [⟨.context, "主岁"⟩] m → m ⟨.relation, "纪岁"⟩) ∧
    OpenAt rules [⟨.context, "间气"⟩] ⟨.relation, "纪岁"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem direction :
    (∀ m, Valid rules [⟨.context, "北政"⟩, ⟨.context, "在泉"⟩, ⟨.subject, "厥阴"⟩] m → m ⟨.absence, "右应"⟩) ∧
    OpenAt rules [⟨.context, "南政"⟩, ⟨.context, "在泉"⟩, ⟨.subject, "厥阴"⟩] ⟨.absence, "右应"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem pulse :
    (∀ m, Valid rules [⟨.context, "北政"⟩, ⟨.context, "三阴在上"⟩] m → m ⟨.absence, "尺应"⟩) ∧
    OpenAt rules [⟨.context, "北政"⟩, ⟨.context, "三阴在下"⟩] ⟨.absence, "尺应"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

def examples := records rules [
  [⟨.subject, "厥阴"⟩, ⟨.context, "司天"⟩],
  [⟨.subject, "厥阴"⟩, ⟨.context, "在泉"⟩],
  [⟨.subject, "少阴"⟩, ⟨.context, "司天"⟩],
  [⟨.subject, "少阴"⟩, ⟨.context, "在泉"⟩],
  [⟨.subject, "太阴"⟩, ⟨.context, "司天"⟩],
  [⟨.subject, "太阴"⟩, ⟨.context, "在泉"⟩],
  [⟨.subject, "少阳"⟩, ⟨.context, "司天"⟩],
  [⟨.subject, "少阳"⟩, ⟨.context, "在泉"⟩],
  [⟨.subject, "阳明"⟩, ⟨.context, "司天"⟩],
  [⟨.subject, "阳明"⟩, ⟨.context, "在泉"⟩],
  [⟨.subject, "太阳"⟩, ⟨.context, "司天"⟩],
  [⟨.subject, "太阳"⟩, ⟨.context, "在泉"⟩],
  [⟨.subject, "少阴"⟩, ⟨.context, "居气"⟩],
  [⟨.subject, "少阴"⟩, ⟨.context, "间气"⟩],
  [⟨.context, "主岁"⟩],
  [⟨.context, "间气"⟩],
  [⟨.context, "北政"⟩, ⟨.context, "在泉"⟩, ⟨.subject, "厥阴"⟩],
  [⟨.context, "南政"⟩, ⟨.context, "在泉"⟩, ⟨.subject, "厥阴"⟩],
  [⟨.context, "北政"⟩, ⟨.context, "三阴在上"⟩],
  [⟨.context, "北政"⟩, ⟨.context, "三阴在下"⟩]]

def findings : List Finding := [
  { id := "SW74A.seats"
    question := "同名六气在司天、在泉、间气是否都作同一化？"
    evidence := [⟨"SW74A", 1820, "歧伯曰：「厥陰司天，其化以風。少陰司天，其化以熱。太陰司天，其化以濕。少陽司天，其化以火。陽明司天，其化以燥。太陽司天，其化以寒。以所臨藏位，命其病者也。」"⟩,
      ⟨"SW74A", 1822, "歧伯曰：「司天同候，間氣皆然。」"⟩,
      ⟨"SW74A", 1823, "帝曰：「間氣何謂？」"⟩,
      ⟨"SW74A", 1824, "歧伯曰：「司左右者，是謂間氣也。」"⟩,
      ⟨"SW74A", 1826, "歧伯曰：「主歲者，紀歲。間氣者，紀步也。」"⟩,
      ⟨"SW74A", 1828, "歧伯曰：「厥陰司天為風化。在泉為酸化。司氣為蒼化。間氣為動化。"⟩,
      ⟨"SW74A", 1829, "少陰司天為熱化。在泉為苦化。不司氣化。居氣為灼化。"⟩,
      ⟨"SW74A", 1830, "太陰司天為濕化。在泉為甘化。司氣為黅化。間氣為柔化。"⟩,
      ⟨"SW74A", 1831, "少陽司天為火化。在泉為苦化。司氣為丹化。間氣為明化。"⟩,
      ⟨"SW74A", 1832, "陽明司天為燥化。在泉為辛化。司氣為素化。間氣為清化。"⟩,
      ⟨"SW74A", 1833, "太陽司天為寒化。在泉為鹹化。司氣為玄化。間氣為藏化。故治病者，必明六化，分治五味，五色所生，五藏所宜，迺可以言盈虛病生之緒也。」"⟩,
      ⟨"SW74A", 1837, "歧伯曰：「司歲備物，則無遺主矣。」"⟩]
    premises := ["分列司天、在泉、司气、间气。少阴句不司气化、居气为灼化保留异文，不依邻行补齐。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "六项由司天换在泉，原化均不再由本表推出。少阴居气的灼化不转给间气。主岁纪岁与间气纪步分开。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``seat0, ``seat1, ``seat2, ``seat3, ``seat4, ``seat5, ``resident, ``year]
    data := examples },
  { id := "SW74A.pulse"
    question := "哪一候不应可以只看阴名吗？"
    evidence := [⟨"SW74A", 1853, "歧伯曰：「北政之歲，少陰在泉，則寸口不應。厥陰在泉，則右不應。太陰在泉，則左不應。南政之歲，少陰司天，則寸口不應。厥陰司天則右不應，太陰司天則左不應。諸不應者，反其診則見矣。」"⟩,
      ⟨"SW74A", 1854, "帝曰：「尺候何如？」"⟩,
      ⟨"SW74A", 1855, "歧伯曰：「北政之歲，三陰在下則寸不應，三陰在上則尺不應。南政之歲，三陰在天則寸不應，三陰在泉則尺不應，左右同。故曰：『知其要者，一言而終，不知其要，流散無窮。』此之謂也。」"⟩]
    premises := ["寸尺条依北政上下、南政天泉原词。左右按前一段的政向与气位配合。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "北政厥阴在泉有右不应，换南政需另核司天条件。北政三阴上下互换则尺、寸判断不同。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``direction, ``pulse]
    data := examples }]

end MedicalHarness.Studies.SW74A

