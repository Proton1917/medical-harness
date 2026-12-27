import MedicalHarness.Unified.LayerCosts.Section
import MedicalHarness.Unified.LayerCosts.Path
import MedicalHarness.Unified.LayerCosts.Recovery
import MedicalHarness.Unified.LayerCosts.Denial
import MedicalHarness.Unified.LayerCosts.Strong
import MedicalHarness.Unified.LayerCosts.Separation
import MedicalHarness.Unified.LayerCosts.Repeated
import MedicalHarness.Unified.LayerCosts.Eight
import MedicalHarness.Unified.LayerCosts.Three
import MedicalHarness.Unified.LayerCosts.Identification
import MedicalHarness.Unified.LayerCosts.Tight
import MedicalHarness.Unified.LayerCosts.Scope
import MedicalHarness.Unified.LayerCosts.ScopeCases
import MedicalHarness.Unified.LayerCosts.Outlets
import MedicalHarness.Unified.LayerCosts.Shared
import MedicalHarness.Unified.LayerCosts.Cases

/-! 有据联合的最少单后件表示。分块和逆代保留每一份可见赋值。
    支持路径与联合分离给出下界，隐项识别另问最短表示能否确定中间量。 -/

namespace MedicalHarness.Unified.LayerCosts
open Global Global.Joint Irredundance Irredundance.Factor

/-- 要求保留任何一组可见资料的可满足性，与要求逐赋值精确恢复，费用相同。
    检验可以指明整份记录，包括哪些项既未肯定也未否定。只给肯定记录时不作此断言。 -/
theorem Section.cost_iff_tests {A : Type} (visible old : Val A → Prop) (n : Nat) :
    Section.Cost visible old n ↔
      ∃ b : Section.Alphabet, ∃ rs : List (Clause A b.sym), rs.length ≤ n ∧
        ∀ e : Val A → Prop, Reachable old e ↔
          Reachable (fun u : Val A × Val b.sym =>
            visible u.1 ∧ b.legal u.2 ∧ Models rs u.1 u.2) (e ∘ Prod.fst) := by
  refine exists_congr fun b => exists_congr fun rs => ?_
  rw [and_comm,← Core.all_tests]
  apply and_congr_right
  intro _
  constructor
  · intro h
    apply Core.projection
    · exact fun u hu => (h.iff u.1).mpr ⟨hu.1,u.2,hu.2⟩
    intro v hv
    obtain ⟨yes,w,hw⟩ := (h.iff v).mp hv
    exact ⟨(v,w),⟨yes,hw⟩,rfl⟩
  · intro h
    refine ⟨fun _ _ ok le z a d => ok z (le _ a) (le _ d),fun v => (h v).trans ?_⟩
    constructor
    · rintro ⟨⟨v,w⟩,⟨yes,hw⟩,rfl⟩
      exact ⟨yes,w,hw⟩
    · rintro ⟨yes,w,hw⟩
      exact ⟨(v,w),⟨yes,hw⟩,rfl⟩

/-- 551 条余律的逐赋值精确表示。两端使用同一张表及同一正反相斥条件。 -/
theorem bounds (n : Nat) :
    Section.Cost Replay.consistent Scope.Finite.source n ↔ 469 ≤ n := by
  constructor
  · rintro ⟨b,rs,h,le⟩
    exact Nat.le_trans (Link.lower469 h) le
  · intro hn
    obtain ⟨b,rs,h,le⟩ := Upper469.upper
    exact ⟨b,rs,h,Nat.le_trans le hn⟩

/-- 若只从追加可见资料后能否成立来比较，最少律数仍是 469。 -/
theorem minimum (n : Nat) :
    (∃ b : Section.Alphabet, ∃ rs : List (Clause Int b.sym), rs.length ≤ n ∧
      ∀ e : Val Int → Prop, Reachable Scope.Finite.source e ↔
        Reachable (fun u : Val Int × Val b.sym =>
          Replay.consistent u.1 ∧ b.legal u.2 ∧ Models rs u.1 u.2) (e ∘ Prod.fst)) ↔
    469 ≤ n :=
  (Section.cost_iff_tests _ _ n).symm.trans (bounds n)

end MedicalHarness.Unified.LayerCosts
