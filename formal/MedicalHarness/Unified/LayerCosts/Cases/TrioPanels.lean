import MedicalHarness.Unified.LayerCosts.Cases.Trio
import MedicalHarness.Unified.LayerCosts.Cases.AlphaJoint
import MedicalHarness.Unified.LayerCosts.Cases.BetaValid

/-! 甲、乙、丙的实际收费与三行的精化范围分离。 -/
namespace MedicalHarness.Unified.LayerCosts.Trio
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope Scope.Finite
open Tight Tight.Expanded
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

variable {T : Type} {rs kept : List (Clause Int T)} {r : Clause Int T} {hidden : Val T → Prop}

private def On (rs : List (Clause Int T)) (r : Clause Int T) (v : Val Int) :=
  contains (ext rs v) r.needs

private theorem lift {u v} (le : sub u v) (p : On rs r u) : On rs r v :=
  fun x hx => ext_mono rs le x (p x hx)

private def side := common.erase 35523

private theorem alphaBound (e : Exact rs source Replay.consistent hidden) (m : r ∈ rs)
    (p : Alpha.Paid rs r) :
    On rs r (val common) ∧ (On rs r (val side) ∨ ¬On rs r (val K)) := by
  have front {v : Val Int} (le : sub v (val side)) (on : On rs r v) :
      On rs r (val common) ∧ (On rs r (val side) ∨ ¬On rs r (val K)) := by
    have q := lift le on
    exact ⟨lift (Alpha.sub_iff.mp (by decide +kernel : subset side common = true)) q,.inl q⟩
  have bound : ∀ i ∈ Alpha.alpha.inputs, subset (Alpha.alpha.values i) common = true :=
    by decide +kernel
  have other : ∀ y ∈ Alpha.alpha.targets, subset K (Alpha.alpha.counters y) = true :=
    by decide +kernel
  have row (i) : sub (Alpha.alpha.block.row i) (val common) :=
    fun x h => Alpha.sub_iff.mp (bound _ h.1) _ h.2
  have inner (i : Int) (hi : i ∈ ([33830,33831,34973] : Terms)) :
      sub (Direct.readRange i).model (val side) := by
    intro x h
    have inc : subset [2503,33829,33830,33831,34973,35979,33825] side = true := by decide +kernel
    apply Alpha.sub_iff.mp inc
    simp [Direct.readRange,put,Direct.K] at h
    simp [val]
    simp at hi
    grind
  rcases p with ((⟨a,u⟩|⟨_,u⟩|l)|⟨i,hi,p⟩|⟨_,v,w⟩|⟨z,g,n⟩)
  · have no := u.excludes e Alpha.alpha_valid m
      (w := val K) (fun y h => Alpha.sub_iff.mp (other y h))
    obtain ⟨i,_,_,_,_,on,_⟩ := u
    exact ⟨lift (fun k h => row i k h.1) on,.inr no⟩
  · obtain ⟨i,_,_,_,cell,on,_⟩ := u
    have inc : ∀ j ∈ Alpha.gamma.inputs, subset (Alpha.gamma.values j) side = true :=
      by decide +kernel
    exact front (fun k h => Alpha.sub_iff.mp (inc i cell.1) k h.1.2) on
  · exact front (Alpha.sub_iff.mp (by decide +kernel : subset Alpha.left side = true))
      (body.mpr ⟨l.1,l.2.1⟩)
  · exact front (inner _ hi) p.on
  · exact front (v := Hidden.point) (fun x h => inner 34973 (by simp) x (.inl h))
      (body.mpr ⟨v,w⟩)
  · rcases n with ⟨v,w,_⟩|⟨v,w,off,_⟩
    · exact front (v := Direct.K 33830)
        (fun x h => inner 33830 (by simp) x (.inl (.inl h))) (body.mpr ⟨v,w⟩)
    refine ⟨lift (row 33827) (body.mpr ⟨v,w⟩),.inr ?_⟩
    intro on
    have know := h_closed r m z g (body.mp on).1 (body.mp on).2
    exact off (h_mono rs (Alpha.sub_iff.mp (other 33825 (by decide +kernel))) z know)

private theorem againstWeak {v : Terms} (p : Pays source rs strong.range r)
    (ok : source (val (D ++ v))) (no : (38498 : Int) ∉ D ++ v)
    (on : On rs r (val v)) : False := by
  have h := p.entails (val D,val [38278,38498]) List.mem_cons_self _ ok
    (fun _ h => List.mem_append.mpr (.inl h))
    (lift (fun _ h => List.mem_append.mpr (.inr h)) on)
  exact no (h _ (by simp : (38498 : Int) ∈ ([38278,38498] : Terms)))

private theorem shape (e : Exact rs source Replay.consistent hidden)
    {z : Arm} (s : z ∈ refined) (p : Pays source rs z.range r) :
    (On rs r (val top) ∧ ¬On rs r (val common)) ∨
    Pays source rs strong.range r ∨ Sum.inl 36008 ∈ r.needs := by
  have route {t : Arm} (inc : subset t.model top = true) (a : t.absent = [common])
      (pay : Pays source rs t.range r) :
      On rs r (val top) ∧ ¬On rs r (val common) := by
    refine ⟨lift (Alpha.sub_iff.mp inc) pay.on,?_⟩
    intro on
    obtain ⟨u,g,_,off⟩ := pay.output
    have miss : ¬ext rs (val common) u := off _ (by simp [Arm.range,a])
    have valid : source (val common) := model_ok (by decide +kernel)
    obtain ⟨v,out,h⟩ := e.model valid r pay.mem on
    exact miss (Option.some.inj (out.symm.trans g) ▸ h)
  simp [refined] at s
  rcases s with rfl|rfl|rfl|rfl|rfl
  · exact .inl (route (t := a) (by decide +kernel) rfl p)
  · exact .inl (route (t := b) (by decide +kernel) rfl p)
  · exact .inl (route (t := c) (by decide +kernel) rfl p)
  · exact .inr (.inl p)
  · obtain ⟨x,h,read⟩ := p.required (val [36008]) List.mem_cons_self
    exact .inr (.inr (List.mem_singleton.mp h ▸ read))

theorem noAlpha (e : Exact rs source Replay.consistent hidden) (pay : Alpha.Paid rs r)
    {z : Arm} (s : z ∈ refined) (p : Pays source rs z.range r) : False := by
  obtain ⟨active,other⟩ := alphaBound e p.mem pay
  rcases shape e s p with a|a|a
  · exact a.2 active
  · rcases other with h|h
    · exact againstWeak a (v := side) (model_ok (by decide +kernel)) (by decide +kernel) h
    · exact h a.on
  · exact (by decide +kernel : (36008 : Int) ∉ common) (active _ a)

theorem noBeta (e : Exact rs source Replay.consistent hidden) (pay : Beta.Paid rs r)
    {z : Arm} (s : z ∈ refined) (p : Pays source rs z.range r) : False := by
  rcases shape e s p with a|a|a
  · rcases Beta.Paid.to_three e pay p.mem with no|hit
    · exact no a.1
    · exact a.2 (lift (Alpha.sub_iff.mp (by decide +kernel :
        subset Beta.ghTop common = true)) hit)
  · exact againstWeak a (v := Beta.betaTop) (model_ok (by decide +kernel))
      (by decide +kernel) pay.on
  · exact (by decide +kernel : (36008 : Int) ∉ Beta.betaTop) (pay.on _ a)

theorem withPanels (e : Exact rs source Replay.consistent hidden)
    (pick : Nat → Clause Int T) (prior : List (Clause Int T))
    (limit : Link.Limited rs prior pick (refined.map Arm.range) menu)
    (rest : ∀ t ∈ kept, t ∈ prior ∨ Alpha.Paid rs t ∨ Beta.Paid rs t) :
    Link.Entry rs kept 0 2 := by
  apply entry e pick
  intro j t ht s h p
  rcases rest t ht with m|m|m
  · exact limit j t m s h p
  · obtain ⟨z,k,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? h)
    exact (noAlpha e m k p).elim
  · obtain ⟨z,k,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? h)
    exact (noBeta e m k p).elim

end MedicalHarness.Unified.LayerCosts.Trio
