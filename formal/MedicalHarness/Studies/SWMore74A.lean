import MedicalHarness.Studies.SWMoreCore

namespace MedicalHarness.Studies.SWMore74A
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.SWCore
open MedicalHarness.Studies.SWMoreCore

def materialsRules : List Rule := [
  ⟨1816, [⟨.subject, "天地大纪"⟩], ⟨.relation, "人神通应"⟩⟩,
  ⟨1835, [⟨.context, "本乎天"⟩], ⟨.relation, "天气"⟩⟩,
  ⟨1835, [⟨.context, "本乎地"⟩], ⟨.relation, "地气"⟩⟩,
  ⟨1835, [⟨.context, "天地合气"⟩, ⟨.context, "六节分"⟩], ⟨.effect, "万物化"⟩⟩,
  ⟨1839, [⟨.subject, "先岁物"⟩], ⟨.relation, "天地专精"⟩⟩,
  ⟨1841, [⟨.subject, "司气者"⟩], ⟨.relation, "主岁同然"⟩⟩,
  ⟨1843, [⟨.subject, "非司岁物"⟩], ⟨.relation, "散"⟩⟩,
  ⟨1843, [⟨.subject, "非司岁物"⟩], ⟨.relation, "质同异等"⟩⟩,
  ⟨1843, [⟨.subject, "气味"⟩], ⟨.relation, "有薄厚"⟩⟩,
  ⟨1843, [⟨.subject, "性用"⟩], ⟨.relation, "有躁静"⟩⟩,
  ⟨1845, [⟨.subject, "岁主藏害"⟩], ⟨.relation, "以所不胜命"⟩⟩,
  ⟨1847, [⟨.context, "上淫下"⟩], ⟨.advice, "所胜平之"⟩⟩,
  ⟨1847, [⟨.context, "外淫内"⟩], ⟨.advice, "所胜治之"⟩⟩,
  ⟨1849, [⟨.context, "正者"⟩], ⟨.advice, "正治"⟩⟩,
  ⟨1849, [⟨.context, "反者"⟩], ⟨.advice, "反治"⟩⟩,
  ⟨1851, [⟨.subject, "寸口应否"⟩], ⟨.advice, "视岁南北"⟩⟩]

theorem materialsRows : Supports materialsRules := everyRow _

theorem materialsTest1 : Test materialsRules
    [⟨.subject, "先岁物"⟩]
    [⟨.subject, "非司岁物"⟩] ⟨.relation, "天地专精"⟩ :=
  test (by decide) (by decide)

theorem materialsTest2 : Test materialsRules
    [⟨.subject, "非司岁物"⟩]
    [⟨.subject, "先岁物"⟩] ⟨.relation, "质同异等"⟩ :=
  test (by decide) (by decide)

theorem materialsTest3 : Test materialsRules
    [⟨.context, "正者"⟩]
    [⟨.context, "反者"⟩] ⟨.advice, "正治"⟩ :=
  test (by decide) (by decide)

def findings : List Finding := [
  { id := "SW74A.materials"
    question := "非司岁物、先岁物和诊候正反能否据同一个质字合并？"
    premises := ["先岁物按帝问原字，司岁物另有本段用语，暂不校同。正反分支不改成实际施治。",
      "各条按列出的对象与条件单向读取。未载的判断不作否定，不跨表递推。"]
    evidence := [⟨"SW74A", 1815, "黃帝問曰：「五氣交合，盈虛更作，余知之矣，六氣分治，司天地者，其至何如？」"⟩,
      ⟨"SW74A", 1816, "歧伯再拜對曰：「明乎哉問也！天地之大紀，人神之通應也。」"⟩,
      ⟨"SW74A", 1817, "帝曰：「願聞上合昭昭，下合冥冥，奈何？」"⟩,
      ⟨"SW74A", 1818, "歧伯曰：「此道之所主，工之所疑也。」"⟩,
      ⟨"SW74A", 1819, "帝曰：「願聞其道也。」"⟩,
      ⟨"SW74A", 1821, "帝曰：「地化奈何？」"⟩,
      ⟨"SW74A", 1825, "帝曰：「何以異之？」"⟩,
      ⟨"SW74A", 1827, "帝曰：「善。歲主奈何？」"⟩,
      ⟨"SW74A", 1834, "帝曰：「厥陰在泉而酸化，先余知之矣。風化之行也，何如？」"⟩,
      ⟨"SW74A", 1835, "歧伯曰：「風行于地，所謂本也，餘氣同法。本乎天者，天之氣也。本乎地者，地之氣也。天地合氣，六節分而萬物化生矣。故曰：『謹候氣宜，無失病機。』此之謂也。」"⟩,
      ⟨"SW74A", 1836, "帝曰：「其主病何如？」"⟩,
      ⟨"SW74A", 1838, "帝曰：「先歲物何也？」"⟩,
      ⟨"SW74A", 1839, "歧伯曰：「天地之專精也。」"⟩,
      ⟨"SW74A", 1840, "帝曰：「司氣者何如？」"⟩,
      ⟨"SW74A", 1841, "歧伯曰：「司氣者，主歲同然，有餘不足也。」"⟩,
      ⟨"SW74A", 1842, "帝曰：「非司歲物，何謂也？」"⟩,
      ⟨"SW74A", 1843, "歧伯曰：「散也。故質同而異等也。氣味有薄厚，性用有躁靜，治保有多少力，化有淺深，此之謂也。」"⟩,
      ⟨"SW74A", 1844, "帝曰：「歲主藏害，何謂？」"⟩,
      ⟨"SW74A", 1845, "歧伯曰：「以所不勝命之，則其要也。」"⟩,
      ⟨"SW74A", 1846, "帝曰：「治之奈何？」"⟩,
      ⟨"SW74A", 1847, "歧伯曰：「上淫于下，所勝平之，外淫于內，所勝治之。」"⟩,
      ⟨"SW74A", 1848, "帝曰：「善。平氣何如？」"⟩,
      ⟨"SW74A", 1849, "歧伯曰：「謹察陰陽所在而調之，以平為期，正者正治，反者反治。」"⟩,
      ⟨"SW74A", 1850, "帝曰：「夫子言察陰陽所在而調之，論言人迎與寸口相應，若引繩小大齊等，命曰平。陰之所在，寸口何如？」"⟩,
      ⟨"SW74A", 1851, "歧伯曰：「視歲南北可知之矣。」"⟩,
      ⟨"SW74A", 1852, "帝曰：「願卒聞之。」"⟩]
    status := .proved
    result := "先岁物称天地专精，非司岁物答散、质同异等。质同不足以推出同一强度。正反两项换前提则所宜改变。"
    proofs := [``SWCore.coherent, ``materialsRows, ``materialsTest1, ``materialsTest2, ``materialsTest3]
    data := describe materialsRules [
      [⟨.subject, "先岁物"⟩],
      [⟨.subject, "非司岁物"⟩],
      [⟨.context, "正者"⟩],
      [⟨.context, "反者"⟩]] [
      (1815,"问六气分治。"),
      (1817,"问上下所合。"),
      (1818,"道所主工所疑，承问引答。"),
      (1819,"请言其道。"),
      (1821,"地化问。"),
      (1825,"问主岁间气之异。"),
      (1827,"问岁主。"),
      (1834,"酸化与风化问。"),
      (1836,"主病问。"),
      (1838,"先岁物问。"),
      (1840,"司气问。"),
      (1842,"非司岁物问。"),
      (1844,"岁主藏害问。"),
      (1846,"问治。"),
      (1848,"平气问。"),
      (1850,"帝引人迎寸口齐等之论问阴所在。"),
      (1852,"请详言。")] }]

end MedicalHarness.Studies.SWMore74A

