import MedicalHarness.Studies.WBMoreRecipes1
import MedicalHarness.Studies.WBMoreRecipes2
import MedicalHarness.Studies.WBMoreRecipes3

namespace MedicalHarness.Studies.WBMoreChanges
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Display
open MedicalHarness.Studies.WBMoreCore MedicalHarness.Studies.WBMoreRecipes1
open MedicalHarness.Studies.WBMoreRecipes2 MedicalHarness.Studies.WBMoreRecipes3

/-- 限原词比较。原词不合时保留差项，不把剂量变化当作一味新药。 -/
structure Change where
  heading : Nat
  base : Nat
  original : List String
  remove : List String
  add : List String

def absent (c : Change) := c.remove.filter (!c.original.contains ·)
def repeated (c : Change) := c.add.filter (c.original.contains ·)
def after (c : Change) := (c.original.filter fun a => !c.remove.contains a && !c.add.contains a) ++ c.add

theorem membership (c : Change) (x : String) :
    x ∈ after c ↔ (x ∈ c.original ∧ x ∉ c.remove) ∨ x ∈ c.add := by
  by_cases h : x ∈ c.add <;> simp [after,h]

theorem absent_iff (c : Change) (x : String) :
    x ∈ absent c ↔ x ∈ c.remove ∧ x ∉ c.original := by simp [absent]

theorem duplicate_iff (c : Change) (x : String) :
    x ∈ repeated c ↔ x ∈ c.add ∧ x ∈ c.original := by simp [repeated]

def changeJson (c : Change) :=
  Json.obj [("line",.num c.heading),("base_line",.num c.base),("base_names",.strings c.original),
    ("remove",.strings c.remove), ("add",.strings c.add),
    ("remove_display",.strings (c.remove.map simplified)), ("add_display",.strings (c.add.map simplified)),
    ("absent_from_base",.strings (absent c)),("already_listed",.strings (repeated c)),
    ("literal_result",.strings (after c))]

def c122 : Change := ⟨122, 116, names form01B[1], [], ["人參"]⟩
def c162 : Change := ⟨162, 102, names form01A[1], ["豆豉"], ["細生地","大青葉","丹皮","元參"]⟩
def c227 : Change := ⟨227, 116, names form01B[1], [], ["蒼朮"]⟩
def c240 : Change := ⟨240, 235, names form01D[3], [], ["甘草","枯梗","甜杏仁","麥冬","知母"]⟩
def c258 : Change := ⟨258, 235, names form01D[3], [], ["杏仁","滑石末","薏仁"]⟩
def c282 : Change := ⟨282, 102, names form01A[1], ["牛蒡子","元參"], ["杏仁","飛滑石"]⟩
def c284 : Change := ⟨284, 102, names form01A[1], [], ["生地","丹皮","赤芍","麥冬"]⟩
def c286 : Change := ⟨286, 102, names form01A[1], ["牛蒡子","元參","芥穗"], ["杏仁","生石膏","黃芩"]⟩
def c531 : Change := ⟨531, 486, names form02B[1], [], ["大黃","芒硝"]⟩
def c537 : Change := ⟨537, 145, names form01B[5], [], ["甘草"]⟩
def c539 : Change := ⟨539, 145, names form01B[5], [], ["薑汁"]⟩
def c618 : Change := ⟨618, 168, names form01C[1], [], ["知母","銀花","竹瀝"]⟩
def c689 : Change := ⟨689, 642, names form02F[2], [], ["防己","桂枝","薏仁"]⟩
def c828 : Change := ⟨828, 116, names form01B[1], [], ["蒼朮","草果"]⟩
def c878 : Change := ⟨878, 875, names form02J[8], [], ["乾薑","陳皮"]⟩
def c916 : Change := ⟨916, 642, names form02F[2], [], ["寒水石"]⟩
def c994 : Change := ⟨994, 989, names form03A[0], ["麻仁"], ["生龍骨","生牡蠣"]⟩
def c1001 : Change := ⟨1001, 989, names form03A[0], ["麻仁"], ["牡蠣"]⟩
def c1017 : Change := ⟨1017, 989, names form03A[0], [], ["生牡蠣","生鱉甲"]⟩
def c1021 : Change := ⟨1021, 1017, after c1017, [], ["生龜板"]⟩
def c1093 : Change := ⟨1093, 989, names form03A[0], [], ["人參"]⟩

theorem compare01B :
    absent c122 = [] ∧ repeated c122 = [] ∧ (after c122).length = 5 := by decide

theorem compare01C :
    absent c162 = ["豆豉"] ∧ repeated c162 = [] ∧ (after c162).length = 13 := by decide

theorem compare01D :
    absent c227 = [] ∧ repeated c227 = [] ∧ (after c227).length = 5 ∧
    absent c240 = [] ∧ repeated c240 = [] ∧ (after c240).length = 11 ∧
    absent c258 = [] ∧ repeated c258 = [] ∧ (after c258).length = 9 := by decide

theorem compare01E :
    absent c282 = ["元參"] ∧ repeated c282 = [] ∧ (after c282).length = 10 ∧
    absent c284 = [] ∧ repeated c284 = [] ∧ (after c284).length = 13 ∧
    absent c286 = ["元參"] ∧ repeated c286 = [] ∧ (after c286).length = 10 := by decide

theorem compare02B :
    absent c531 = [] ∧ repeated c531 = [] ∧ (after c531).length = 5 := by decide

theorem compare02C :
    absent c537 = [] ∧ repeated c537 = [] ∧ (after c537).length = 3 ∧
    absent c539 = [] ∧ repeated c539 = [] ∧ (after c539).length = 3 := by decide

theorem compare02E :
    absent c618 = [] ∧ repeated c618 = [] ∧ (after c618).length = 9 := by decide

theorem compare02G :
    absent c689 = [] ∧ repeated c689 = ["桂枝"] ∧ (after c689).length = 7 := by decide

theorem compare02J :
    absent c828 = [] ∧ repeated c828 = [] ∧ (after c828).length = 6 ∧
    absent c878 = [] ∧ repeated c878 = [] ∧ (after c878).length = 9 := by decide

theorem compare02K :
    absent c916 = [] ∧ repeated c916 = [] ∧ (after c916).length = 6 := by decide

theorem compare03A :
    absent c994 = [] ∧ repeated c994 = [] ∧ (after c994).length = 7 ∧
    absent c1001 = [] ∧ repeated c1001 = [] ∧ (after c1001).length = 6 := by decide

theorem compare03B :
    absent c1017 = [] ∧ repeated c1017 = [] ∧ (after c1017).length = 8 ∧
    absent c1021 = [] ∧ repeated c1021 = [] ∧ (after c1021).length = 9 := by decide

theorem compare03D :
    absent c1093 = [] ∧ repeated c1093 = [] ∧ (after c1093).length = 7 := by decide

def findings : List Finding := [
  { id := "WB01B.changes"
    question := "本批方后增删逐项对照所指底方，能否按原名直接处理？"
    evidence := [
      ⟨"WB01B", 116, "辛涼重劑白虎湯方"⟩,
      ⟨"WB01B", 117, "生石膏（研，一兩）　知母（五錢）　生甘草（三錢）　白粳米（一合）"⟩,
      ⟨"WB01B", 122, "白虎加人參湯方"⟩,
      ⟨"WB01B", 123, "即於前方內加人參（三錢）。"⟩]
    premises := ["只比对主列原词。去药只移走同名项，新增同名项不重复计数。计算结果是文字差异，不能据此拼制完整处方。"]
    result := "明列的新增名目与底方主列没有同名项，未把原方外的兼证加味一并加入。"
    status := .proved
    proofs := [``compare01B,``membership,``absent_iff,``duplicate_iff]
    data := Json.rows ([c122].map changeJson) },
  { id := "WB01C.changes"
    question := "本批方后增删逐项对照所指底方，能否按原名直接处理？"
    evidence := [
      ⟨"WB01A", 102, "辛涼平劑銀翹散方"⟩,
      ⟨"WB01A", 103, "連翹（一兩）　銀花（一兩）　苦桔梗（六錢）　薄荷（六錢）　竹葉（四錢）　生甘草（五錢）　芥穗（四錢）　淡豆豉（五錢）　牛蒡子（六錢）"⟩,
      ⟨"WB01C", 162, "銀翹散去豆豉加細生地丹皮大青葉倍元參方"⟩,
      ⟨"WB01C", 163, "即於前銀翹散內去豆豉，加："⟩,
      ⟨"WB01C", 164, "細生地（四錢）　大青葉（三錢）　丹皮（三錢）　元參（加至一兩）"⟩]
    premises := ["只比对主列原词。去药只移走同名项，新增同名项不重复计数。计算结果是文字差异，不能据此拼制完整处方。"]
    result := "原方作淡豆豉，不能按严格原词直接删除豆豉。元参也未见于该原方主列。加至一两不据此倒推出原方剂量。"
    status := .proved
    proofs := [``compare01C,``membership,``absent_iff,``duplicate_iff]
    data := Json.rows ([c162].map changeJson) },
  { id := "WB01D.changes"
    question := "本批方后增删逐项对照所指底方，能否按原名直接处理？"
    evidence := [
      ⟨"WB01B", 116, "辛涼重劑白虎湯方"⟩,
      ⟨"WB01B", 117, "生石膏（研，一兩）　知母（五錢）　生甘草（三錢）　白粳米（一合）"⟩,
      ⟨"WB01D", 227, "白虎加蒼朮湯方"⟩,
      ⟨"WB01D", 228, "即於白虎湯內加蒼朮三錢。"⟩,
      ⟨"WB01D", 235, "清絡飲方（辛涼芳香法）"⟩,
      ⟨"WB01D", 236, "鮮荷葉邊（二錢）　鮮銀花（二錢）　西瓜翠衣（二錢）　鮮扁豆花（一枝）　絲瓜皮（二錢）　鮮竹葉心（二錢）"⟩,
      ⟨"WB01D", 240, "清絡飲加甘桔甜杏仁麥冬湯知母方"⟩,
      ⟨"WB01D", 241, "即於清絡飲內，加甘草一錢，枯梗二錢，甜杏仁二錢，麥冬三錢，知母三錢。"⟩,
      ⟨"WB01D", 258, "清絡飲加杏仁薏仁滑石湯方"⟩,
      ⟨"WB01D", 259, "即於清絡飲內加杏仁二錢，滑石末三錢，薏仁三錢，服法如前。"⟩]
    premises := ["只比对主列原词。去药只移走同名项，新增同名项不重复计数。计算结果是文字差异，不能据此拼制完整处方。"]
    result := "原方鲜银花与银花分记。清络饮加味条称桔梗，方后作枯梗，按方后原词记录。"
    status := .proved
    proofs := [``compare01D,``membership,``absent_iff,``duplicate_iff]
    data := Json.rows ([c227,c240,c258].map changeJson) },
  { id := "WB01E.changes"
    question := "本批方后增删逐项对照所指底方，能否按原名直接处理？"
    evidence := [
      ⟨"WB01A", 102, "辛涼平劑銀翹散方"⟩,
      ⟨"WB01A", 103, "連翹（一兩）　銀花（一兩）　苦桔梗（六錢）　薄荷（六錢）　竹葉（四錢）　生甘草（五錢）　芥穗（四錢）　淡豆豉（五錢）　牛蒡子（六錢）"⟩,
      ⟨"WB01E", 282, "銀翹散去牛蒡子元參加杏仁滑石方"⟩,
      ⟨"WB01E", 283, "即於銀翹散內，去牛蒡子、元參，加杏仁六錢，飛滑石一兩。服如銀翹散法。胸悶加鬱金四錢，香豉四錢；嘔而痰多，加半夏六錢，茯苓六錢：小便短，加薏仁八錢，白通草四錢。"⟩,
      ⟨"WB01E", 284, "銀翹散加生地丹皮赤芍麥冬方"⟩,
      ⟨"WB01E", 285, "即於銀翹散內，加生地六錢、丹皮四錢、赤芍四錢、麥冬六錢。服法如前。"⟩,
      ⟨"WB01E", 286, "銀翹散去牛蒡子元參芥穗加杏仁石膏黃芩方"⟩,
      ⟨"WB01E", 287, "即於銀翹散內，去牛蒡子、元參、芥穗，加杏仁（六錢），生石膏（二兩），黃芩（五錢）。服法如前。"⟩]
    premises := ["只比对主列原词。去药只移走同名项，新增同名项不重复计数。计算结果是文字差异，不能据此拼制完整处方。"]
    result := "两处去元参均在银翘散主列找不到同名项。照录加减语，不倒填底方。生地和细生地不互换。"
    status := .proved
    proofs := [``compare01E,``membership,``absent_iff,``duplicate_iff]
    data := Json.rows ([c282,c284,c286].map changeJson) },
  { id := "WB02B.changes"
    question := "本批方后增删逐项对照所指底方，能否按原名直接处理？"
    evidence := [
      ⟨"WB02B", 486, "增液湯方（鹹寒苦甘法）"⟩,
      ⟨"WB02B", 487, "元參（一兩）　麥冬（連心，八錢）　細生地（八錢）"⟩,
      ⟨"WB02B", 531, "增液承氣湯"⟩,
      ⟨"WB02B", 532, "即於增液湯內，加大黃（三錢），芒硝（一錢五分）。"⟩,
      ⟨"WB02B", 533, "水八杯，煮取三杯，先服一杯，不知再服。"⟩]
    premises := ["只比对主列原词。去药只移走同名项，新增同名项不重复计数。计算结果是文字差异，不能据此拼制完整处方。"]
    result := "明列的新增名目与底方主列没有同名项，未把原方外的兼证加味一并加入。"
    status := .proved
    proofs := [``compare02B,``membership,``absent_iff,``duplicate_iff]
    data := Json.rows ([c531].map changeJson) },
  { id := "WB02C.changes"
    question := "本批方后增删逐项对照所指底方，能否按原名直接处理？"
    evidence := [
      ⟨"WB01B", 145, "梔子豉湯方（酸苦法）"⟩,
      ⟨"WB01B", 146, "梔子（搗碎，五枚）　香豆豉（六錢）"⟩,
      ⟨"WB02C", 537, "梔子豉加甘草湯"⟩,
      ⟨"WB02C", 538, "即於梔子豉湯內，加甘草（二錢），煎法如前。"⟩,
      ⟨"WB02C", 539, "梔子豉加薑汁方"⟩,
      ⟨"WB02C", 540, "即於梔子豉湯內，加薑汁（五匙）。"⟩]
    premises := ["只比对主列原词。去药只移走同名项，新增同名项不重复计数。计算结果是文字差异，不能据此拼制完整处方。"]
    result := "明列的新增名目与底方主列没有同名项，未把原方外的兼证加味一并加入。"
    status := .proved
    proofs := [``compare02C,``membership,``absent_iff,``duplicate_iff]
    data := Json.rows ([c537,c539].map changeJson) },
  { id := "WB02E.changes"
    question := "本批方后增删逐项对照所指底方，能否按原名直接处理？"
    evidence := [
      ⟨"WB01C", 168, "清宮湯方"⟩,
      ⟨"WB01C", 169, "元參心（三錢）　蓮子心（五分）　竹葉捲心（二錢）　連翹心（二錢）　犀角尖（磨沖，二錢）　連心麥冬（三錢）"⟩,
      ⟨"WB02E", 618, "加味清宮湯方"⟩,
      ⟨"WB02E", 619, "即於前清宮湯內加知母三錢、銀花二錢、竹瀝五茶匙衝入。"⟩]
    premises := ["只比对主列原词。去药只移走同名项，新增同名项不重复计数。计算结果是文字差异，不能据此拼制完整处方。"]
    result := "明列的新增名目与底方主列没有同名项，未把原方外的兼证加味一并加入。"
    status := .proved
    proofs := [``compare02E,``membership,``absent_iff,``duplicate_iff]
    data := Json.rows ([c618].map changeJson) },
  { id := "WB02G.changes"
    question := "本批方后增删逐项对照所指底方，能否按原名直接处理？"
    evidence := [
      ⟨"WB02F", 642, "五苓散（甘溫淡法）"⟩,
      ⟨"WB02F", 643, "豬苓（一兩）　赤朮（一兩）　茯苓（一兩）　澤瀉（一兩六錢）　桂枝（五錢）"⟩,
      ⟨"WB02G", 689, "五苓散加防己桂枝薏仁方"⟩,
      ⟨"WB02G", 690, "即於前五苓散內，加防己一兩，桂枝一兩半，足前成二兩，薏仁二兩。寒甚者，加附子大者一枚。杵為細末，每服五錢，百沸湯和，日三，劇者日三夜一，得臥則勿令服。"⟩]
    premises := ["只比对主列原词。去药只移走同名项，新增同名项不重复计数。计算结果是文字差异，不能据此拼制完整处方。"]
    result := "五苓散原有桂枝，方后足前成二两指合计量。不得再算一味。"
    status := .proved
    proofs := [``compare02G,``membership,``absent_iff,``duplicate_iff]
    data := Json.rows ([c689].map changeJson) },
  { id := "WB02J.changes"
    question := "本批方后增删逐项对照所指底方，能否按原名直接处理？"
    evidence := [
      ⟨"WB01B", 116, "辛涼重劑白虎湯方"⟩,
      ⟨"WB01B", 117, "生石膏（研，一兩）　知母（五錢）　生甘草（三錢）　白粳米（一合）"⟩,
      ⟨"WB02J", 828, "蒼朮白虎湯加草果方（辛涼復苦溫法）"⟩,
      ⟨"WB02J", 829, "即前白虎湯內加蒼朮，草果。"⟩,
      ⟨"WB02J", 875, "小柴胡湯方（苦辛甘溫法）"⟩,
      ⟨"WB02J", 876, "柴胡（三錢）　黃芩（一錢五分）　半夏（二錢）　人參（一錢）炙甘草（一錢五分）　生薑（三片）　大棗（去核，二枚）"⟩,
      ⟨"WB02J", 878, "小柴胡加乾薑陳皮湯方（苦辛溫法）"⟩,
      ⟨"WB02J", 879, "即於小柴胡湯內，加乾薑（二錢），陳皮（二錢）。"⟩,
      ⟨"WB02J", 880, "水八杯，煮取三杯，分三次，溫服。"⟩]
    premises := ["只比对主列原词。去药只移走同名项，新增同名项不重复计数。计算结果是文字差异，不能据此拼制完整处方。"]
    result := "明列的新增名目与底方主列没有同名项，未把原方外的兼证加味一并加入。"
    status := .proved
    proofs := [``compare02J,``membership,``absent_iff,``duplicate_iff]
    data := Json.rows ([c828,c878].map changeJson) },
  { id := "WB02K.changes"
    question := "本批方后增删逐项对照所指底方，能否按原名直接处理？"
    evidence := [
      ⟨"WB02F", 642, "五苓散（甘溫淡法）"⟩,
      ⟨"WB02F", 643, "豬苓（一兩）　赤朮（一兩）　茯苓（一兩）　澤瀉（一兩六錢）　桂枝（五錢）"⟩,
      ⟨"WB02K", 916, "五苓散加寒水石方（辛溫淡復寒法）"⟩,
      ⟨"WB02K", 917, "即於五苓散內加寒水石三錢，如服五苓散法，久痢不在用之。"⟩]
    premises := ["只比对主列原词。去药只移走同名项，新增同名项不重复计数。计算结果是文字差异，不能据此拼制完整处方。"]
    result := "明列的新增名目与底方主列没有同名项，未把原方外的兼证加味一并加入。"
    status := .proved
    proofs := [``compare02K,``membership,``absent_iff,``duplicate_iff]
    data := Json.rows ([c916].map changeJson) },
  { id := "WB03A.changes"
    question := "本批方后增删逐项对照所指底方，能否按原名直接处理？"
    evidence := [
      ⟨"WB03A", 989, "加減復脈湯方（甘潤存津法）"⟩,
      ⟨"WB03A", 990, "炙甘草（六錢）　乾地黃（六錢）"⟩,
      ⟨"WB03A", 992, "生白芍（六錢）　麥冬（不去心，五錢）　阿膠（三錢）　麻仁（三錢，按柯韻伯謂：舊傳麻仁者誤，當系棗仁。彼從心悸動三字中看出傳寫之誤，不為無見，今治溫熱，有取於麻仁甘益氣，潤去燥，故仍從麻仁）"⟩,
      ⟨"WB03A", 994, "救逆湯方（鎮攝法）"⟩,
      ⟨"WB03A", 995, "即於加減復脈湯內去麻仁，加生龍骨四錢，生牡蠣八錢，煎如復脈法。脈虛大欲散者，加人參二錢。"⟩,
      ⟨"WB03A", 1001, "一甲復脈湯方"⟩,
      ⟨"WB03A", 1002, "即於加減復脈湯內，去麻仁，加牡蠣一兩。"⟩]
    premises := ["只比对主列原词。去药只移走同名项，新增同名项不重复计数。计算结果是文字差异，不能据此拼制完整处方。"]
    result := "两支均去麻仁，加生牡蛎和加牡蛎仍分写，脉虚大欲散的人参加味另有条件。"
    status := .proved
    proofs := [``compare03A,``membership,``absent_iff,``duplicate_iff]
    data := Json.rows ([c994,c1001].map changeJson) },
  { id := "WB03B.changes"
    question := "本批方后增删逐项对照所指底方，能否按原名直接处理？"
    evidence := [
      ⟨"WB03A", 989, "加減復脈湯方（甘潤存津法）"⟩,
      ⟨"WB03A", 990, "炙甘草（六錢）　乾地黃（六錢）"⟩,
      ⟨"WB03A", 992, "生白芍（六錢）　麥冬（不去心，五錢）　阿膠（三錢）　麻仁（三錢，按柯韻伯謂：舊傳麻仁者誤，當系棗仁。彼從心悸動三字中看出傳寫之誤，不為無見，今治溫熱，有取於麻仁甘益氣，潤去燥，故仍從麻仁）"⟩,
      ⟨"WB03B", 1017, "二甲復脈湯方（鹹寒甘潤法）"⟩,
      ⟨"WB03B", 1018, "即於加減復脈湯內，加生牡蠣五錢，生鱉甲八錢。"⟩,
      ⟨"WB03B", 1021, "三甲復脈湯方（同二甲湯法）"⟩,
      ⟨"WB03B", 1022, "即於二甲復脈湯內，加生龜板一兩。"⟩]
    premises := ["只比对主列原词。去药只移走同名项，新增同名项不重复计数。计算结果是文字差异，不能据此拼制完整处方。"]
    result := "二甲以加减复脉汤为底，三甲再从二甲加生龟板。"
    status := .proved
    proofs := [``compare03B,``membership,``absent_iff,``duplicate_iff]
    data := Json.rows ([c1017,c1021].map changeJson) },
  { id := "WB03D.changes"
    question := "本批方后增删逐项对照所指底方，能否按原名直接处理？"
    evidence := [
      ⟨"WB03A", 989, "加減復脈湯方（甘潤存津法）"⟩,
      ⟨"WB03A", 990, "炙甘草（六錢）　乾地黃（六錢）"⟩,
      ⟨"WB03A", 992, "生白芍（六錢）　麥冬（不去心，五錢）　阿膠（三錢）　麻仁（三錢，按柯韻伯謂：舊傳麻仁者誤，當系棗仁。彼從心悸動三字中看出傳寫之誤，不為無見，今治溫熱，有取於麻仁甘益氣，潤去燥，故仍從麻仁）"⟩,
      ⟨"WB03D", 1093, "加減復脈湯仍用參方"⟩,
      ⟨"WB03D", 1094, "即於前復脈湯內，加人參三錢。"⟩]
    premises := ["只比对主列原词。去药只移走同名项，新增同名项不重复计数。计算结果是文字差异，不能据此拼制完整处方。"]
    result := "仍用参暂回指加减复脉汤。不自动加入其余加味。"
    status := .proved
    proofs := [``compare03D,``membership,``absent_iff,``duplicate_iff]
    data := Json.rows ([c1093].map changeJson) }]

end MedicalHarness.Studies.WBMoreChanges
