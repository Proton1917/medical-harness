import MedicalHarness.Unified.LayerCosts.Cases.Private20
import MedicalHarness.Unified.LayerCosts.Cases.MData

/-! 可补的拒绝点用补后的模型排除重合，不可补的拒绝点用必读项排除重合。 -/
namespace MedicalHarness.Unified.LayerCosts.Private20
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope.Finite M409

private def check (p : Point) : Bool :=
  if p.head = 0 then p.key != 0 && !permitted.contains p.key else far p.top

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked : ids.all (fun i => check (row i)) = true := by decide +kernel

variable {B : Type} {rs : List (Clause Int B)} {r : Clause Int B}

private theorem separate {p : Point} (h : Own rs r) (pay : p.Paid rs r)
    (test : check p = true) : False := by
  by_cases dead : p.head = 0
  · simp [check,dead] at test
    have read : ∃ x, p.probe.remove x ∧ Sum.inl x ∈ r.needs := by
      have g := pay.pays.1.2
      cases eq : r.gives with
      | none => rw [eq] at g; exact g
      | some z =>
        rw [eq] at g
        cases z with
        | inl _ =>
          have key : p.probe.remove p.key := ⟨test.1,rfl⟩
          exact ⟨_,key,g.2.2 _ key⟩
        | inr _ => exact g
    obtain ⟨x,⟨_,eq⟩,m⟩ := read
    exact test.2 (eq ▸ h.inputs x m)
  · have fix : p.probe.insert = some p.head := by simp [Point.probe,dead]
    have eq : put p.probe.point p.head = val p.top := by
      funext a
      simp [put,Point.probe,Point.top,val,or_comm]
    have ok := pay.good.2.2.2 (put p.probe.point p.head) (.inl ⟨p.head,fix,rfl⟩)
    have on : contains (ext rs (put p.probe.point p.head)) r.needs :=
      body.mpr ⟨fun x hx => .inl (pay.pays.1.1 x hx), pay.pays.2 _ fix⟩
    rw [eq] at ok on
    exact h.exclude ok (far_ok (by simpa [check,dead] using test)) on

theorem Own.exclude_point {i : Nat} (h : Own rs r) (m : i ∈ ids)
    (pay : (row i).Paid rs r) : False :=
  separate h pay (List.all_eq_true.mp checked i m)

/-- 选出的二十条与任意一份四百零九点分配都不重合。 -/
theorem Own.exclude_409 (h : Own rs r) (a : Assignment rs) : r ∉ a.list := by
  intro mem
  obtain ⟨i,m,eq⟩ := List.mem_map.mp mem
  subst r
  exact h.exclude_point m (a.paid i m)

end MedicalHarness.Unified.LayerCosts.Private20
