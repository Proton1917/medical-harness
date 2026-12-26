import MedicalHarness.Global.Solver.Options
import MedicalHarness.Studies.NJ16
import MedicalHarness.Studies.NJ53

/-! 对给定条件和一份明确的绑定试验。试加目标不改变采纳表。
    有符号原子中的相反面表示明示反面，未给两面时不自动补入任何一面。 -/
namespace MedicalHarness.Global.Solver.Trials
open MedicalHarness.Global.Joint
open MedicalHarness.Studies

abbrev State := Int → Prop

def Trial (theory : State → Prop) (inputs : List Int) (m : State) :=
  theory m ∧ Replay.consistent m ∧ contains m inputs

variable {T : State → Prop} {xs ys : List Int} {a : Int}

/-- 只保留已对齐条件时，完整见证可以投影。逆向的模型扩展仍需另外证明。 -/
theorem projection (sub : xs ⊆ ys) (m : State) (full : Trial T ys m) : Trial T xs m :=
  ⟨full.1, full.2.1, fun x h => full.2.2 x (sub h)⟩

theorem append_target (m : State) :
    Trial T (a :: xs) m ↔ Trial T xs m ∧ m a := by
  simp [Trial,contains,and_comm,and_left_comm]

theorem two_models (yes : Possible (Trial T (a :: xs)))
    (no : Possible (Trial T (-a :: xs))) :
    Underdetermined (Trial T xs) (fun m => m a) := by
  obtain ⟨v,h⟩ := yes
  obtain ⟨w,g⟩ := no
  obtain ⟨hw,hn⟩ := (append_target w).mp g
  exact ⟨⟨v,(append_target v).mp h⟩,⟨w,hw,fun p => hw.2.1 a p hn⟩⟩

theorem signed_conflict (impossible : ¬Possible (Trial T (a :: xs))) :
    ∀ m, Trial T xs m → ¬m a :=
  fun m h p => impossible ⟨m,(append_target m).mpr ⟨h,p⟩⟩

/-- 分项共用同一诊次时，必须有同一个满足全部实参的赋值。 -/
theorem same_case (m : State) :
    Trial T (xs ++ ys) m ↔ Trial T xs m ∧ Trial T ys m := by
  simp only [Trial,Binding.split_needs]
  grind

theorem separate_cases : (Possible (Trial (fun _ => True) [1])) ∧
    Possible (Trial (fun _ => True) [-1]) ∧
    ¬Possible (Trial (fun _ => True) ([1] ++ [-1])) := by
  refine ⟨⟨(· = 1),trivial,?_,by simp [contains]⟩,
          ⟨(· = -1),trivial,?_,by simp [contains]⟩,?_⟩
  · intro x hx
    change x = 1 at hx
    subst x
    decide
  · intro x hx
    change x = -1 at hx
    subst x
    decide
  · rintro ⟨m,_,ok,g⟩
    exact ok 1 (g _ (by simp)) (g _ (by simp))

/-- 《难经》五十三难。同一起点，按两种传法试算，不假设存在只依赖起点的唯一后继。 -/
theorem path_choice :
    NJ53.walk NJ53.overcomes "心" 5 = ["心","肺","肝","脾","肾","心"] ∧
    NJ53.walk NJ53.nourishes "心" 5 = ["心","脾","肺","肾","肝","心"] ∧
    ¬∃ f : String → String, f "心" = "肺" ∧ f "心" = "脾" := by
  refine ⟨by decide,by decide,?_⟩
  rintro ⟨_,a,b⟩
  exact (by decide : "肺" ≠ "脾") (a.symm.trans b)

/-- 十六难旧表试验与联合表承担不同判断。旧表少一证仍只得未知。 -/
theorem pulse_gap (p : NJCore.Terms) (inTable : p ∈ NJ16.patterns) :
    NJ16.verdict p p [] = some true ∧
    NJ16.verdict p (p.take 1) (p.drop 1) = some false ∧
    ∀ x ∈ p, NJ16.verdict p (p.erase x) [] = none := by
  have ok := List.all_eq_true.mp NJ16.every_organ.2 p inTable
  simpa [NJ16.dropTest,and_assoc] using ok

end MedicalHarness.Global.Solver.Trials
