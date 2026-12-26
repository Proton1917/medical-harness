import MedicalHarness.Research
import MedicalHarness.Studies.SH11B
import MedicalHarness.Studies.WB03C

namespace MedicalHarness.Studies.X13
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Export.Json
/-- 两书少阴各有自己的所属判断。其余条件只在指定对照中共享。 -/
structure Signs where
  sh : Bool
  wb : Bool
  diarrhea : Bool
  sore : Bool
  full : Bool
  upset : Bool
  deriving DecidableEq

def skin (d : Bool) (x : Signs) := SH11B.clause310 d x.diarrhea x.sore x.full x.upset

def sample (d : Bool) : Signs := ⟨true,d,true,true,true,true⟩

theorem separate_names : skin true (sample false) ∧ ¬skin false (sample false) ∧
    skin true (sample true) := by decide

theorem linked (x : Signs) (same : x.sh = x.wb) :
    skin x.sh x = skin x.wb x := by rw [same]

theorem skin_iff (d : Bool) (x : Signs) :
    skin d x = true ↔ d ∧ x.diarrhea ∧ x.sore ∧ x.full ∧ x.upset := by
  exact SH11B.exactConditions _ _ _ _ _

def laterSigns (d a b c e : Bool) : List String :=
  [(d,"温病少阴"),(a,"下利"),(b,"咽痛"),(c,"胸满"),(e,"心烦")].filterMap fun (ok,s) =>
    if ok then some s else none

theorem all_inputs (d a b c e : Bool) :
    SH11B.clause310 d a b c e ↔ "猪肤汤" ∈
      WBCore.answers WB03C.paths[10] (laterSigns d a b c e) := by
  cases d <;> cases a <;> cases b <;> cases c <;> cases e <;> decide

theorem bridge (x : Signs) (same : x.sh = x.wb) :
    skin x.sh x ↔ "猪肤汤" ∈ WBCore.answers WB03C.paths[10]
      (laterSigns x.wb x.diarrhea x.sore x.full x.upset) := by
  rw [linked x same]
  exact all_inputs _ _ _ _ _

/-- 当日是否已证处在限定内。无日序时留空，后书未写日限则不加该条件。 -/
def window : Option Nat → Option Bool
  | none => none
  | some n => some (n == 2 || n == 3)

def eligibility (d sore : Bool) (time : Option Bool) :=
  if d && sore then time else some false

def next (first : Option Bool) (taken : Bool) (failed : Option Bool) :=
  match first, taken, failed with
  | some true, true, some true => true
  | _,_,_ => false

theorem eligible_iff (d s : Bool) (time : Option Bool) :
    eligibility d s time = some true ↔ d ∧ s ∧ time = some true := by
  cases d <;> cases s <;> simp [eligibility]

theorem next_iff (first : Option Bool) (taken : Bool) (failed : Option Bool) :
    next first taken failed ↔ first = some true ∧ taken ∧ failed = some true := by
  rcases first with _|(_|_) <;> cases taken <;> rcases failed with _|(_|_) <;> decide

theorem day_iff (n : Nat) :
    eligibility true true (window (some n)) = some true ↔ n = 2 ∨ n = 3 := by
  simp [eligibility,window]

theorem contrast :
    eligibility true true (window none) = none ∧
    eligibility true true (window (some 4)) = some false ∧
    eligibility true true (some true) = some true ∧
    next (window (some 2)) true true ∧ ¬next (window (some 2)) false true ∧
    ¬next (window (some 2)) true none ∧ ¬next (window (some 4)) true true := by decide

/-- “不瘥”须是用前方之后的结果。天数限定在首项，未另定观察截止日。 -/
def sequential (e : Option Bool) (t u : Nat) (recovered : Option Bool) :=
  e == some true && WB03C.revisit (some t) (some u) recovered

theorem chronology (e : Option Bool) (t u : Nat) (recovered : Option Bool) :
    sequential e t u recovered = true ↔
      t < u ∧ next e true (recovered.map (!·)) = true := by
  rw [sequential,Bool.and_eq_true,WB03C.delayed,beq_iff_eq,next_iff]
  rcases recovered with _|(_|_) <;> simp <;> exact and_comm

theorem no_deadline_added :
    sequential (window (some 3)) 3 4 (some false) = true ∧
    sequential (window (some 3)) 3 3 (some false) = false ∧
    sequential (window (some 3)) 3 4 none = false := by decide

def trials := rows ([some 2, some 3, some 4, none].flatMap fun n =>
  [some true,some false,none].map fun failed =>
    let a := eligibility true true (window n)
    let b := eligibility true true (some true)
    obj [("day",optional num n),("after_first_no_recovery",optional flag failed),
      ("song_first",optional flag a),("wen_first",optional flag b),
      ("song_second_supported",flag (next a true failed)),("wen_second_supported",flag (next b true failed))])

def findings : List Finding := [
  ⟨"X13.skin","两书猪肤汤支的症候相合能否省去少阴所属的对应？",
    [⟨"SH11B",1087,"少陰病，下利，咽痛，胸滿，心煩，豬膚湯主之"⟩,
      ⟨"WB03C",1063,"溫病少陰下利，咽痛胸滿心煩者，豬膚湯主之"⟩],
    ["四项症候逐项同指。少阴病与温病少阴分列，另试假定二者在此例同值。"],
    "四项症候缺一不能触发该支。两书少阴所属同值时，三十二种布尔输入的判断逐项相同，撤去对应后有只符合前条的模型。",
    .refuted,[``separate_names,``linked,``skin_iff,``all_inputs,``bridge],obj [("shared",strings ["下利","咽痛","胸满","心烦"])]⟩,
  ⟨"X13.order","二三日和前方不差怎样影响后续分支？",
    [⟨"SH11B",1092,"少陰病，二三日，咽痛者，可與甘草湯；不差者，與桔梗湯"⟩,
     ⟨"WB03C",1068,"溫病少陰咽痛者，可與甘草湯，不瘥者，與桔梗湯"⟩],
    ["已分别满足两书少阴与咽痛。宋本二三日按第二或第三日。后书本句不另加日限。","不差与不瘥在本题读作已用甘草汤后仍未恢复。桔梗汤支须承接前支。"],
    "第四日超出宋本本条范围，日序不知则保留未知。日限只作用于首项，未另限后续观察日期。后书本句未写日限。两书均须已有前项且未恢复才有第二支依据，缺结果时不能判作不差。",
    .proved,[``eligible_iff,``next_iff,``day_iff,``contrast,``chronology,``no_deadline_added],trials⟩]

end MedicalHarness.Studies.X13
