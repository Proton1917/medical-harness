import MedicalHarness.Studies.JGCore
import MedicalHarness.Evidence

namespace MedicalHarness.Studies.JGReason
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Evidence
open MedicalHarness.Studies.JGCore

/-- 分书选支与公共单向推理的对应。只使用当前输入，不自动串接方名或同义词。 -/
def rules (bs : List Branch) : List (Rule String String) :=
  bs.map (fun b => ⟨b.needs, b.conclusion⟩)

theorem bridge (bs : List Branch) (x : Context) :
    derive (rules bs) x = (select bs x).map (·.conclusion) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have same : applies (Rule.mk b.needs b.conclusion) x = check b x := by
      simp [applies, check]
    change ((List.filter _ (Rule.mk b.needs b.conclusion :: rules bs)).map _) =
      ((List.filter _ (b :: bs)).map _)
    simp only [List.filter_cons, same]
    split
    · exact congrArg (b.conclusion :: ·) ih
    · exact ih

theorem exact (bs : List Branch) (x : Context) (y : String) :
    (∀ m, Valid (rules bs) x m → m y) ↔ Supports bs x y := by
  rw [← derives_iff,bridge,exact_support]

theorem openIfMissing (bs : List Branch) (x : Context) (y : String)
    (h : y ∉ (select bs x).map (·.conclusion)) :
    ∃ m n, Valid (rules bs) x m ∧ Valid (rules bs) x n ∧ m y ∧ ¬n y ∧
       ∀ z, z ≠ y → (m z ↔ n z) :=
  no_derivation_open (by rw [bridge]; exact h)

def outcomes (bs : List Branch) (x : Context) := (select bs x).map (·.conclusion)

def row (batch : String) (line : Nat) (fragment : String) (needs : List String)
    (result : String) (layer : String := "正文") : Branch :=
  ⟨⟨batch,line,fragment⟩,needs,result,layer⟩

end MedicalHarness.Studies.JGReason
