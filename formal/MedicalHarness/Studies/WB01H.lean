import MedicalHarness.Research
import MedicalHarness.Studies.WBCore
import MedicalHarness.Exceptions

namespace MedicalHarness.Studies.WB01H
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.WBCore
open MedicalHarness.Exceptions

def paths : List Path := [
  ⟨357, ["秋感燥气","右脉数大","伤手太阴气分"], ["桑杏汤"]⟩,
  ⟨361, ["桑杏汤","重"], ["再作服"]⟩,
  ⟨362, ["感燥","咳"], ["桑菊饮"]⟩,
  ⟨365, ["燥伤肺胃阴分","热"], ["沙参麦冬汤"]⟩,
  ⟨365, ["燥伤肺胃阴分","咳"], ["沙参麦冬汤"]⟩,
  ⟨369, ["沙参麦冬汤","久热久咳"], ["加地骨皮"]⟩,
  ⟨370, ["燥气化火","清窍不利"], ["翘荷汤"]⟩,
  ⟨375, ["翘荷汤","耳鸣"], ["加羚羊角苦丁茶"]⟩,
  ⟨375, ["翘荷汤","目赤"], ["加鲜菊叶苦丁茶夏枯草"]⟩,
  ⟨375, ["翘荷汤","咽痛"], ["加牛蒡子黄芩"]⟩,
  ⟨376, ["诸气膹郁","因燥"], ["清燥救肺汤"]⟩,
  ⟨376, ["诸痿喘呕","因燥"], ["清燥救肺汤"]⟩,
  ⟨380, ["清燥救肺汤","痰多"], ["加贝母栝蒌"]⟩,
  ⟨380, ["清燥救肺汤","血枯"], ["加生地黄"]⟩,
  ⟨380, ["清燥救肺汤","热甚"], ["加犀角羚羊角","加牛黄"]⟩]

theorem checked : valid paths = true := by decide

theorem trials (r : Path) (h : r ∈ paths) :
    answers r r.needs ≠ [] ∧ ∀ x ∈ r.needs, answers r (r.needs.filter (· != x)) = [] :=
  trial checked r h

def wind : Path := ⟨108,["太阴风温","但咳","身不甚热","微渴"],["桑菊饮"]⟩

theorem distinct : answers wind wind.needs = answers paths[2] paths[2].needs ∧
    answers wind paths[2].needs = [] ∧ answers paths[2] wind.needs = [] := by decide

theorem still_open (mode : Timing) :
    (∃ s, Faithful s ∧ ByFourth s mode .autumnDryness earlyCold .guizhi ∧
      answers paths[2] paths[2].needs = ["桑菊饮"]) ∧
    (∃ s, Faithful s ∧ ¬ ByFourth s mode .autumnDryness earlyCold .guizhi ∧
      answers paths[2] paths[2].needs = ["桑菊饮"]) := by
  obtain ⟨⟨a,fa,yes⟩,⟨b,fb,no⟩⟩ := autumn_trigger_open mode
  exact ⟨⟨a,fa,yes,by decide⟩,⟨b,fb,no,by decide⟩⟩


def findings : List Finding := [
  { id := "WB01H.branches"
    question := "第五十五条另用桑菊饮，能决定第四条未提的秋燥是否适用吗？"
    evidence := [
      ⟨"WB01H", 357, "五四、秋感燥氣，右脈數大，傷手太陰氣分者，桑杏湯主之。"⟩,
      ⟨"WB01H", 361, "水二杯，煮取一杯，頓服之，重者再作服（輕藥不得重用，重用必過病所。再一次煮成三杯，其二、三次之氣味必變，藥之氣味俱輕故也）。"⟩,
      ⟨"WB01H", 362, "五五、感燥而咳者，桑菊飲主之。"⟩,
      ⟨"WB01H", 364, "桑菊飲（方見前）"⟩,
      ⟨"WB01H", 365, "五六、燥傷肺胃陰分，或熱或咳者，沙參麥冬湯主之。"⟩,
      ⟨"WB01H", 366, "此條較上二條，則病深一層矣，故以甘寒救其津液。"⟩,
      ⟨"WB01H", 369, "水五杯，煮取二杯，日再服。久熱久咳者，加地骨皮三錢。"⟩,
      ⟨"WB01H", 370, "五七、燥氣化火，清竅不利者，翹荷湯主之。"⟩,
      ⟨"WB01H", 371, "清竅不利，如耳鳴目赤，齦脹咽痛之類。翹荷湯者，亦清上焦氣分之燥熱也。"⟩,
      ⟨"WB01H", 375, "〔加減法〕耳鳴者，加羚羊角、苦丁茶；目赤者。加鮮菊葉、苦丁茶、夏枯草；咽痛者，加牛蒡子、黃芩。"⟩,
      ⟨"WB01H", 376, "五八、諸氣膹郁，諸痿喘嘔之因於燥者，喻氏清燥救肺湯主之。"⟩,
      ⟨"WB01H", 377, "喻氏云：諸氣膹郁之屬於肺者，屬於肺之燥也，而古今治氣鬱之方，用辛香行氣，絕無一方治肺之燥者。諸痿喘嘔之屬於上者，亦屬於肺之燥也，而古今治法以痿嘔屬陽明，以喘屬肺，是則嘔與痿屬之中下"⟩,
      ⟨"WB01H", 380, "水一碗，煮六分，頻頻二、三次溫服。痰多加貝母、栝蔞；血枯加生地黃；熱甚加犀角、羚羊角，或加牛黃。"⟩]
    premises := [
      "方见前按第五十五条回指上焦第六条（WB01B，原文第108行）。同名方不移植风温证候。",
      "秋燥节独立成立，未另设后文可回填第四条的原则。第五十六条热、咳取可兼有的两支。"]
    result := "两套第四条范围均容纳第五十五条，却对秋燥初起恶风寒引桂枝汤给出相反答案。第六与第五十五条同方，两组最低证据不能互代。"
    status := .insufficient
    proofs := [``checked, ``trials, ``answers_iff, ``distinct, ``autumn_trigger_open, ``still_open]
    data := Json.obj [("paths", describeAll paths),("wind", describe wind)] }]

end MedicalHarness.Studies.WB01H
