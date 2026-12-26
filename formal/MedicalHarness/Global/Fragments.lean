import MedicalHarness.Global.OpenReadings
import MedicalHarness.Studies.Conflict

/-! 《素问·针解》残段与《太素》卷十九。只测试有据的分组和附加的序数解释。
    数词出现在存字中，并不表示它就是九分内的第几个位置。 -/
namespace MedicalHarness.Global.Fragments
open MedicalHarness.Studies

def printed : List (Option Nat) :=
  [none,some 1,some 2,none,some 1,none,some 1,some 1,some 1,some 10,
   some 5,some 6,some 3,some 9,some 1,some 1]

def known := printed.filterMap id

theorem differences : printed.length = 16 ∧ known.length = 13 ∧
    known.filter (fun n => !(1 ≤ n && n ≤ 9)) = [10] := by decide

/-- 令“十”按组内序号解释与否，以及每组最多九分，是两个不同的开关。 -/
inductive Assumption | bounded | ordinal deriving DecidableEq

def base (m : Option Nat) := m = none ∨ m = some 10

def constrain (m : Option Nat) : Assumption → Prop
  | .bounded => ∀ n, m = some n → 1 ≤ n ∧ n ≤ 9
  | .ordinal => m = some 10

theorem minimal : Conflict.Minimal base constrain := by
  constructor
  · intro m _ h
    have bound := h .bounded 10 (h .ordinal)
    omega
  · intro k
    cases k with
    | bounded =>
      refine ⟨some 10,Or.inr rfl,?_⟩
      intro j ne
      cases j <;> simp_all [constrain]
    | ordinal =>
      refine ⟨none,Or.inl rfl,?_⟩
      intro j ne
      cases j <;> simp_all [constrain]

theorem branches (keep : Assumption → Prop) :
    Conflict.feasible base constrain keep ↔ ¬(keep .bounded ∧ keep .ordinal) := by
  rw [Conflict.proper_iff minimal]
  constructor
  · rintro ⟨_|_,h⟩ x
    · exact h x.1
    · exact h x.2
  · intro h
    by_cases b : keep .bounded
    · exact ⟨.ordinal,fun o => h ⟨b,o⟩⟩
    · exact ⟨.bounded,b⟩

/-- 只限定在一至九之间不能从九中选定一个替代数。
    此处的一、二是逻辑反例，绝不作为校本补字。 -/
theorem no_unique_replacement : ¬∃ k : Nat, ∀ n : Nat, 1 ≤ n → n ≤ 9 → n = k := by
  rintro ⟨k,h⟩
  have a := h 1 (by decide) (by decide)
  have b := h 2 (by decide) (by decide)
  omega

/-- “分”若作量而不作序号，测量值可以大于组内位置数。 -/
theorem as_quantity : ∃ quantity : Nat, quantity = 10 ∧
    Conflict.feasible base constrain (· = .bounded) := by
  exact ⟨10,rfl,(branches _).mpr (fun h => Assumption.noConfusion h.2)⟩

end MedicalHarness.Global.Fragments
