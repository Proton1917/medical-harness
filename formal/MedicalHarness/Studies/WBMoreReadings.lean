import MedicalHarness.Studies.WBMoreChanges
import MedicalHarness.Studies.WB01I

namespace MedicalHarness.Studies.WBMoreReadings
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.WBCore
open MedicalHarness.Studies.WBMoreCore MedicalHarness.Studies.WBMoreRecipes1
open MedicalHarness.Studies.WBMoreRecipes2 MedicalHarness.Studies.WBMoreRecipes3

/-- 本条按语枚举了四种情形，均有痛，呕泄可以都不兼。 -/
def configurations : List (Bool × Bool) :=
  [(true,true),(false,true),(true,false),(false,false)]

def corePain := ["燥淫传入中焦","脉短涩","无表证","无下证","胸痛","腹胁胀痛"]
def broad : Path := ⟨402,corePain,["苦温甘辛和之"]⟩

theorem all_combinations (vomit loose : Bool) :
    (vomit,loose) ∈ configurations ∧
    answers broad (corePain ++ [if vomit then "呕" else "不呕", if loose then "泄" else "不泄"]) =
      ["苦温甘辛和之"] := by cases vomit <;> cases loose <;> decide

theorem wider {g : List String} {a : String}
    (hit : a ∈ answers WB01I.paths[9] g) : a ∈ answers broad g := by
  obtain ⟨req,out⟩ := (answers_iff _ _ _).mp hit
  apply (answers_iff _ _ _).mpr
  refine ⟨fun x h => req x ?_,out⟩
  change x ∈ corePain ++ ["或呕或泄"]
  exact List.mem_append_left _ h

theorem pain_alone :
    answers WB01I.paths[9] (corePain ++ ["不呕","不泄"]) = [] ∧
    answers broad (corePain ++ ["不呕","不泄"]) = ["苦温甘辛和之"] := by decide

/-- 仅在本段把得到通便的记载和未通便的记载视作同次互斥。 -/
inductive Reply where
  | relieved | unchanged | unknown
  deriving DecidableEq

def nextCup (already : Nat) (elapsed : Bool) (observed : Reply) : Option Nat :=
  match already, elapsed, observed with
  | 1,true,.unchanged => some 2
  | 2,true,.unchanged => some 3
  | _,_,_ => none

theorem advance {already n : Nat} {elapsed : Bool} {r : Reply}
    (yes : nextCup already elapsed r = some n) :
    n = already + 1 ∧ n ≤ 3 ∧ elapsed = true ∧ r = .unchanged := by
  unfold nextCup at yes
  split at yes
  · simp at yes
    subst n
    decide
  · simp at yes
    subst n
    decide
  · contradiction

theorem wait_and_check :
    nextCup 1 true .unchanged = some 2 ∧ nextCup 2 true .unchanged = some 3 ∧
    nextCup 2 false .unchanged = none ∧ nextCup 1 true .relieved = none ∧
    nextCup 1 true .unknown = none ∧ nextCup 3 true .unchanged = none := by decide

def compareNames (r t : Recipe) := (names r).filter (!(names t).contains ·)

theorem same_title_different :
    form01F[3].title = "宣痹湯" ∧ form02I[0].title = "宣痹湯方" ∧
    (compareNames form01F[3] form02I[0]).length = 5 ∧
    (compareNames form02I[0] form01F[3]).length = 9 ∧
    form02J[7].title = form03B[1].title ∧
    compareNames form02J[7] form03B[1] = ["桑葉","花粉"] ∧
    compareNames form03B[1] form02J[7] = ["細生地"] := by decide

def pairInfo (r t : Recipe) := Json.obj [
  ("earlier_line",.num r.heading),("later_line",.num t.heading),("earlier_title",.str r.title),("later_title",.str t.title),
  ("earlier_only",.strings (compareNames r t)),("later_only",.strings (compareNames t r))]

/-- 原五钱，后加一两半，共二两。等式两侧乘二，免去小数。 -/
theorem qian_per_liang (rate : Nat) : 2 * 5 + 3 * rate = 4 * rate ↔ rate = 10 := by omega

theorem repeated_cinnamon :
    WBMoreChanges.repeated WBMoreChanges.c689 = ["桂枝"] ∧
    (WBMoreChanges.after WBMoreChanges.c689).count "桂枝" = 1 ∧
    (2 * 5 + 3 * 10 : Nat) = 4 * 10 := by decide

def findings : List Finding := [
  { id := "WB01I.optional"
    question := "补论第五项的或呕、或泄是否至少须一项？"
    evidence := [
      ⟨"WB01I", 402, "五、燥淫傳入中焦，脈短而澀，無表證，無下證，胸痛，腹脅脹痛，或嘔，或泄，苦溫甘辛以和之。"⟩,
      ⟨"WB01I", 403, "燥雖傳入中焦，既無表裡證，不得誤汗、誤下，但以苦溫甘辛和之足矣。脈短而澀者，長為木，短為金，滑為潤，澀為燥也。胸痛者，肝脈絡胸也。腹痛者，金氣剋木，木病剋土也。脅痛者，肝木之本位也。嘔者，亦金剋木病也。泄者，陽明之上，燥氣治之，中見太陰也。或者，不定之辭；有痛而兼嘔與泄者，有不嘔而但泄者，有不泄而但嘔者，有不兼嘔與泄而但痛者。病情有定，病勢無定，故但出法而不立方，學者隨證化裁可也。藥用苦溫甘辛者，經謂燥淫所勝，治以苦溫，佐以甘辛，以苦下之。蓋苦溫從火化以剋金，甘辛從陽化以勝陰也。以苦下之者，金性堅剛，介然成塊，病深堅結。非下不可。下文即言下之證。"⟩]
    premises := ["保留原 WB01I 表中至少有呕泄之一的窄读作对照，按作者随文列举另建四种情形。两种读法都有中焦、脉短涩、无表证、无下证及胸腹胁痛。"]
    result := "注文明确有但痛而不兼呕泄者。窄读命中均可在宽读保留，反向不成立。因此按注文解释本条时，应去掉呕泄必居其一的限制。"
    status := .refuted
    proofs := [``all_combinations,``wider,``pain_alone]
    data := Json.obj [("narrow",describe WB01I.paths[9]),("commentary",describe broad),
      ("vomit_loose",.array (configurations.map fun (v,l) => .array [.flag v,.flag l]))] },
  { id := "WB02B.review"
    question := "新加黄龙汤第二、第三杯的条件是否可以互换？"
    evidence := [
      ⟨"WB02B", 519, "新加黃龍湯（苦甘鹹法）"⟩,
      ⟨"WB02B", 520, "細生地（五錢）　生甘草（二錢）　人參（一錢五分，另煎）　生大黃（三錢）　芒硝（一錢）　元參（五錢）　麥冬（連心，五錢）　當歸（一錢五分）　海參（洗，二條）　薑汁（六匙）"⟩,
      ⟨"WB02B", 521, "水八杯，煮取三杯。先用一杯，沖參汁五分、薑汁二匙，頓服之，如腹中有響聲，或轉矢氣者。為欲便也；候一、二時不便，再如前法服一杯；候二十四刻，不便，再服第三杯；如服一杯，即得便，止後服，酌服益胃湯一劑（益胃湯方見前），余參或可加入。"⟩]
    premises := ["只看已服杯数和是否有据进入下一杯。第一杯后候一二时，第二杯后候二十四刻。按各段独立判断是否已候足，不换算时与刻。","得便、不便、未记分开。腹响或转矢气只表欲便。无下一杯依据不概括为禁令。"]
    result := "每次有据追加只能递进一杯，最多到第三杯。漏候时或未记结果均不触发。得便后不再触发追加，方后另有止后服之文。"
    status := .proved
    proofs := [``advance,``wait_and_check]
    data := Json.rows ([1,2,3].flatMap fun a => [true,false].flatMap fun e =>
      [(Reply.relieved,"得便"),(.unchanged,"不便"),(.unknown,"未记")].map fun (r,label) =>
        .obj [("taken",.num a),("elapsed",.flag e),("observed",.str label),
          ("next",.optional Json.num (nextCup a e r))]) },
  { id := "WB02I.sameTitle"
    question := "同书同名方的实列药味能否自动继承？"
    evidence := [
      ⟨"WB01F", 311, "四六、太陰濕溫，氣分痹鬱而噦者（俗名為呃），宣痹湯主之。"⟩,
      ⟨"WB01F", 313, "宣痹湯（苦辛通法）"⟩,
      ⟨"WB01F", 314, "枇杷葉（二錢）　鬱金（一錢五分）　射干（一錢）　白通草（一錢）　香豆豉（一錢五分）"⟩,
      ⟨"WB02I", 778, "六五、濕聚熱蒸，蘊於經絡，寒戰熱熾，骨骱煩疼，舌色灰滯，面目萎黃，病名濕痹，宣痹湯主之。"⟩,
      ⟨"WB02I", 780, "宣痹湯方（苦辛通法）"⟩,
      ⟨"WB02I", 781, "防己（五錢）　杏仁（五錢）　滑石（五錢）　連翹（三錢）　山梔（三錢）　薏苡（五錢）　半夏（醋炒，三錢）　晚蠶砂（三錢）　赤小豆皮（三錢，赤小豆乃五穀中之赤小豆，味酸肉赤，涼水浸取皮用。非藥肆中之赤小豆，藥肆中之赤豆乃廣中野豆，赤皮蒂黑肉黃，不入藥者也）"⟩,
      ⟨"WB02J", 868, "八三、脈左弦，暮熱早涼，汗解渴飲，少陽瘧偏於熱重者，青蒿鱉甲湯主之。"⟩,
      ⟨"WB02J", 872, "青蒿鱉甲湯方（苦辛鹹寒法）"⟩,
      ⟨"WB02J", 873, "青蒿（三錢）　知母（二錢）　桑葉（二錢）　鱉甲（五錢）　丹皮（二錢）　花粉（二錢）"⟩,
      ⟨"WB03B", 1010, "十二、夜熱早涼，熱退無汗，熱自陰來者，青蒿鱉甲湯主之。"⟩,
      ⟨"WB03B", 1012, "青蒿鱉甲湯方（辛涼合甘寒法）"⟩,
      ⟨"WB03B", 1013, "青蒿（二錢）　鱉甲（五錢）　細生地（四錢）　知母（二錢）　丹皮（三錢）"⟩]
    premises := ["宣痹汤两题相差一个方字，按上焦第四十六及中焦第六十五条所列方名比较。青蒿鳖甲汤两题相同。仅以主列原词比较，不作同物异名推定。"]
    result := "上、中焦宣痹汤分别列五、九项，按原词无交集。中焦青蒿鳖甲汤多列桑叶、花粉，下焦独列细生地。因此即便方名相同也不能移用整张组成。"
    status := .refuted
    proofs := [``same_title_different]
    data := Json.rows [pairInfo form01F[3] form02I[0],pairInfo form02J[7] form03B[1]] },
  { id := "WB02G.unit"
    question := "五苓散桂枝足前成二两，怎样读前后数量才相容？"
    evidence := [
      ⟨"WB02F", 642, "五苓散（甘溫淡法）"⟩,
      ⟨"WB02F", 643, "豬苓（一兩）　赤朮（一兩）　茯苓（一兩）　澤瀉（一兩六錢）　桂枝（五錢）"⟩,
      ⟨"WB02G", 689, "五苓散加防己桂枝薏仁方"⟩,
      ⟨"WB02G", 690, "即於前五苓散內，加防己一兩，桂枝一兩半，足前成二兩，薏仁二兩。寒甚者，加附子大者一枚。杵為細末，每服五錢，百沸湯和，日三，劇者日三夜一，得臥則勿令服。"⟩]
    premises := ["前方桂枝五钱，另加一两半，二两读为加前量后的总数。局部以一两等于整数钱为参数，等式各项同乘二。"]
    result := "该等式成立当且仅当一两按十钱计。桂枝仍为一个原料名。只核本处数量，不向其他年代、其他药书或现代克数外推。"
    status := .proved
    proofs := [``qian_per_liang,``repeated_cinnamon]
    data := WBMoreChanges.changeJson WBMoreChanges.c689 }]

end MedicalHarness.Studies.WBMoreReadings
