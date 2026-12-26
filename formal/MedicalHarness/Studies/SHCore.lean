import MedicalHarness.Research

/-! 每行是一个独立读法。用行内序号定位条件与选支，文字仅供显示。
同名条件跨行不传递。false 表示未提供该项依据，明文否定本身是独立依据。 -/
namespace MedicalHarness.Studies.SHCore
open MedicalHarness.Research MedicalHarness.Export Json

structure Branch where
  line : Nat
  groups : List (List String)
  claim : String

abbrev Supply := Nat → Nat → Bool

def fires (r : Branch) (s : Supply) : Bool :=
  (List.range r.groups.length).all fun i =>
    (List.range r.groups[i]!.length).any fun j => s i j

def Sufficient (r : Branch) (s : Supply) : Prop :=
  ∀ i, i < r.groups.length → ∃ j, j < r.groups[i]!.length ∧ s i j

theorem exactTest (r : Branch) (s : Supply) :
    fires r s ↔ Sufficient r s := by
  simp [fires, Sufficient, List.all_eq_true, List.any_eq_true]

def firstOnly : Supply := fun _ j => j == 0

def admissible (r : Branch) : Bool :=
  decide (0 < r.groups.length) && r.groups.all fun a => decide (0 < a.length)

theorem witness (r : Branch) (h : admissible r) : fires r firstOnly := by
  simp [admissible, List.all_eq_true] at h
  refine (exactTest _ _).mpr ?_
  intro i hi
  refine ⟨0, ?_, rfl⟩
  rw [getElem!_pos r.groups i hi]
  exact h.2 _ (List.getElem_mem hi)

def withoutGroup (i : Nat) : Supply := fun k j => k != i && firstOnly k j

theorem missing (r : Branch) (i : Nat) (hi : i < r.groups.length) :
    ¬fires r (withoutGroup i) := by
  intro h
  obtain ⟨j, _, hj⟩ := (exactTest _ _).mp h i hi
  simp [withoutGroup] at hj

theorem table {rs : List Branch} (ok : rs.all admissible) :
    ∀ r ∈ rs, fires r firstOnly ∧ ∀ i, i < r.groups.length → ¬fires r (withoutGroup i) :=
  fun r hr => ⟨witness r (List.all_eq_true.mp ok r hr), missing r⟩

def branchData (rs : List Branch) : Json := rows <| rs.map fun r =>
  obj [("line",num r.line),("required_groups",array (r.groups.map strings)),
    ("conclusion",str r.claim),("first_of_each",flag (fires r firstOnly)),
    ("omit_each_group",array ((List.range r.groups.length).map fun i => flag (fires r (withoutGroup i))))]

end MedicalHarness.Studies.SHCore
