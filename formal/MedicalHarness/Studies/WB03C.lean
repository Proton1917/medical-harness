import MedicalHarness.Research
import MedicalHarness.Studies.WBCore

namespace MedicalHarness.Studies.WB03C
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.WBCore

def paths : List Path := [
  ⟨1037, ["邪气久羁","肌肤甲错","下后邪欲溃或存阴得液蒸汗","正虚不能即出","阴阳互争而战"], ["欲作战汗、复脉汤热饮"]⟩,
  ⟨1037, ["本条虚盛"], ["加人参"]⟩,
  ⟨1037, ["本条肌肉尚盛"], ["但令静勿妄动"]⟩,
  ⟨1039, ["时欲漱口不欲咽","大便黑而易"], ["瘀血、犀角地黄汤"]⟩,
  ⟨1044, ["少腹坚满","小便自利","夜热昼凉","大便闭","脉沉实"], ["蓄血、桃仁承气汤"]⟩,
  ⟨1044, ["本条蓄血","甚"], ["抵当汤"]⟩,
  ⟨1052, ["温病","脉反不数而濡小"], ["热撤里虚"]⟩,
  ⟨1052, ["里虚","下利稀水"], ["桃花汤"]⟩,
  ⟨1052, ["里虚","便脓血"], ["桃花汤"]⟩,
  ⟨1057, ["温病七八日以后","脉虚数","舌绛苔少","下利日数十行","完谷不化","身热"], ["桃花粥"]⟩,
  ⟨1063, ["温病少阴","下利","咽痛","胸满","心烦"], ["猪肤汤"]⟩,
  ⟨1068, ["温病少阴","咽痛"], ["可与甘草汤"]⟩,
  ⟨1068, ["温病少阴","咽痛","已与甘草汤","不瘥"], ["与桔梗汤"]⟩,
  ⟨1076, ["温病入少阴","呕而咽中伤","生疮不能语","声不出"], ["苦酒汤"]⟩]

theorem checked : valid paths = true := by decide

theorem trials (r : Path) (h : r ∈ paths) :
    answers r r.needs ≠ [] ∧ ∀ x ∈ r.needs, answers r (r.needs.filter (· != x)) = [] :=
  trial checked r h

def revisit (given outcome : Option Nat) (recovered : Option Bool) : Bool :=
  match given, outcome with
  | some t, some u => decide (t < u) && recovered == some false
  | _, _ => false

theorem delayed (t u : Nat) (r : Option Bool) :
    revisit (some t) (some u) r = true ↔ t < u ∧ r = some false := by
  simp [revisit]

theorem contrast :
    revisit (some 1) (some 2) (some false) = true ∧
    revisit (some 2) (some 1) (some false) = false ∧
    revisit (some 1) (some 2) none = false ∧ revisit none (some 2) (some false) = false ∧
    answers paths[12] paths[11].needs = [] := by decide


def findings : List Finding := [
  { id := "WB03C.branches"
    question := "第二十五条的桔梗汤能从初见少阴咽痛直接推出吗？"
    evidence := [
      ⟨"WB03C", 1037, "十九、邪氣久羈，肌膚甲錯，或因下後邪欲潰，或因存陰得液蒸汗，正氣已虛，不能即出，陰陽互爭而戰者，欲作戰汗也，復脈湯熱飲之。虛盛者加人參；肌肉尚盛者，但令靜，勿妄動也。"⟩,
      ⟨"WB03C", 1039, "二十、時欲漱口不欲咽，大便黑而易者，有瘀血也，犀角地黃湯主之。"⟩,
      ⟨"WB03C", 1044, "二十一、少腹堅滿，小便自利，夜熱晝涼，大便閉，脈沉實者，蓄血也，桃仁承氣湯主之，甚則抵當湯。"⟩,
      ⟨"WB03C", 1052, "二十二、溫病脈，法當數，今反不數而濡小者，熱撤裡虛也。裡虛下利稀水，或便膿血者，桃花湯主之。"⟩,
      ⟨"WB03C", 1057, "二十三、溫病七、八日以後，脈虛數，舌絳苔少，下利日數十行，完穀不化，身雖熱者，桃花粥主之。"⟩,
      ⟨"WB03C", 1062, "邪熱不殺穀，亦有完穀一證，不可不慎，當於脈之虛實，併兼現之證辨之。"⟩,
      ⟨"WB03C", 1063, "二十四、溫病少陰下利，咽痛胸滿心煩者，豬膚湯主之。"⟩,
      ⟨"WB03C", 1064, "此《傷寒論》原文。按溫病熱入少陰，逼液下走，自利咽痛，亦復不少，故採錄於此。柯氏云：少陰下利，下焦虛矣。少陰脈循喉嚨，其支者出絡心，注胸中，咽痛胸滿心煩者，腎火不藏，循經而上走於陽"⟩,
      ⟨"WB03C", 1068, "二十五、溫病少陰咽痛者，可與甘草湯，不瘥者，與桔梗湯。"⟩,
      ⟨"WB03C", 1069, "柯氏云：但咽痛而無下利胸滿心煩等證，但甘以緩之足矣。不瘥者，配以桔梗，辛以散之也。其熱微，故用此輕劑耳。"⟩,
      ⟨"WB03C", 1074, "甘草（二兩）　桔梗（二兩）"⟩,
      ⟨"WB03C", 1076, "二十六、溫病入少陰，嘔而咽中傷，生瘡不能語，聲不出者，苦酒湯主之。"⟩,
      ⟨"WB03C", 1077, "王氏晉三云：苦酒湯治少陰水虧不能上濟君火，而咽生瘡聲不出者。瘡者，疳也。半夏之辛滑，佐以雞子清之甘潤，有利竅通聲之功，無燥津涸液之慮；然半夏之功能，全賴苦酒，攝入陰分，劫涎斂瘡，即"⟩]
    premises := [
      "不瘥按已与甘草汤后复查仍未瘥读，许可本身不等于已给。未记与明确不瘥分开。",
      "柯氏无下利胸满心烦等限制作为注文，未移入条文。第二十三条身虽热取显示有热的实例，不断言无热时必排除。"]
    result := "须有前次给药和稍后不瘥的记录，单凭少阴咽痛、病情未记或次序相反均不够。本条未自设二三日限制，与他书的病程对照见 X13。"
    status := .proved
    proofs := [``checked, ``trials, ``answers_iff, ``delayed, ``contrast]
    data := describeAll paths }]

end MedicalHarness.Studies.WB03C
