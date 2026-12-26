import MedicalHarness.Evidence
import MedicalHarness.Studies.WBCore

/-! 注解中的单向判断只在各自的直接语境中检验。未记条件时保留两种取值。 -/
namespace MedicalHarness.Studies.WBMoreLogic
open MedicalHarness.Studies.WBCore MedicalHarness.Evidence

def isolated (p : Path) := p.options.map fun o =>
  (⟨p.needs, o⟩ : Rule String String)

theorem aligned (p : Path) (g : List String) (o : String) :
    o ∈ answers p g ↔ o ∈ derive (isolated p) g := by
  rw [answers_iff,derive]
  constructor
  · rintro ⟨req,inOpts⟩
    exact List.mem_map.mpr ⟨⟨p.needs,o⟩,List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨o,inOpts,rfl⟩,(applies_iff _ _).mpr req⟩,rfl⟩
  · intro h
    obtain ⟨r,hs,rfl⟩ := List.mem_map.mp h
    obtain ⟨hr,ap⟩ := List.mem_filter.mp hs
    obtain ⟨a,hopt,rfl⟩ := List.mem_map.mp hr
    exact ⟨(applies_iff _ _).mp ap,hopt⟩

theorem outcomes (p : Path) (g : List String) (o : String) :
    o ∈ answers p g ↔ ∀ m, Valid (isolated p) g m → m o :=
  (aligned _ _ _).trans (derives_iff _ _ _)

theorem missing_evidence (p : Path) (x : String) (required : x ∈ p.needs) (o : String) :
    let partialFacts := p.needs.filter (· != x)
    ∃ a b, Valid (isolated p) partialFacts a ∧ Valid (isolated p) partialFacts b ∧
      a o ∧ ¬ b o ∧ ∀ y, y ≠ o → (a y ↔ b y) := by
  apply no_derivation_open
  rw [← aligned, missing p _ x required (by simp)]
  simp

theorem checked_row {rs : List Path} (ok : valid rs = true) (p : Path) (h : p ∈ rs) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  ⟨⟨_,witness _ _⟩,(trial ok p h).1,fun o ho => (outcomes _ _ _).mp (by rw [restore]; exact ho)⟩

end MedicalHarness.Studies.WBMoreLogic
