import MedicalHarness.Unified.LayerCosts.Cases.Private409
import MedicalHarness.Unified.LayerCosts.Cases.LinkCount

/-! 接入保留名单。总顶与五组全部实际范围都不能触发这二十条律。 -/
namespace MedicalHarness.Unified.LayerCosts.Private20
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope.Finite Link

variable {B : Type} {rs xs : List (Rule B)} {r : Rule B} {hidden : Val B → Prop}

theorem Own.exclude_top (h : Own rs r) : ¬contains (ext rs (val top)) r.needs :=
  h.exclude top_valid (far_ok (by decide +kernel))

private theorem allFar : areas.all (fun group => group.all (fun arm => far arm.model)) = true :=
  by decide +kernel

theorem ranges_far {s : Scope.Range Int} {i : Nat} (h : s ∈ ranges i) : Far s.model := by
  unfold ranges at h
  cases eq : areas[i]? with
  | none => simp [eq] at h
  | some as =>
    rw [eq] at h
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp h
    have ok := List.all_eq_true.mp allFar as (List.mem_of_getElem? eq)
    exact far_ok (List.all_eq_true.mp ok a m)

theorem only (own : ∀ r ∈ xs, Own rs r) (pick : Nat → Rule B) (i : Nat)
    (menu : List (List Nat)) : Only rs xs pick i menu := by
  intro j r m s atJ pay
  exact ((own r m).exclude_range pay (ranges_far (List.mem_of_getElem? atJ))).elim

theorem take20 (e : Exact rs source Replay.consistent hidden) (a : M409.Assignment rs) :
    ∃ xs, Taken rs xs 20 ∧ Separate a.list xs ∧ ∀ r ∈ xs, Own rs r := by
  obtain ⟨xs,nd,size,own⟩ := choose e
  exact ⟨xs,⟨nd,fun {_} m => (own _ m).mem,by omega⟩,
    fun r m h => (own r h).exclude_409 a m,own⟩

end MedicalHarness.Unified.LayerCosts.Private20
