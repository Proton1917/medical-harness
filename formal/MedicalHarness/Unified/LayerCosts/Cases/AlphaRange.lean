import MedicalHarness.Unified.LayerCosts.Cases.AlphaJoint
import MedicalHarness.Unified.LayerCosts.Cases.BetaValid

/-! 甲丙的实际触发范围及与乙的分离。丙的 J 行不必放入乙的反模型。 -/
namespace MedicalHarness.Unified.LayerCosts.Alpha
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope.Finite
open Tight.Expanded

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {B : Type} {rs : List (Clause Int B)} {r : Clause Int B} {hidden : Val B → Prop}

def Fits (v : Terms) :=
  (∀ i ∈ alpha.inputs, subset (alpha.values i) v = true) ∧ subset left v = true ∧
    ∀ i ∈ ([33830,33831,34973] : Terms), subset [33825,35979,2503,33829,i] v = true

instance (v : Terms) : Decidable (Fits v) := by unfold Fits; infer_instance

private theorem transport {u v : Val Int} (le : sub u v) (on : contains (ext rs u) r.needs) :
    contains (ext rs v) r.needs := fun x hx => ext_mono rs le x (on x hx)

theorem Paid.fits (p : Paid rs r) {v : Terms} (fit : Fits v) :
    Path gamma rs r ∨ contains (ext rs (val v)) r.needs := by
  have row (i : Int) : sub (alpha.block.row i) (val v) :=
    fun x hx => sub_iff.mp (fit.1 i hx.1) x hx.2
  have read (i) (hi : i ∈ ([33830,33831,34973] : Terms)) :
      sub ((Direct.readRange i).model) (val v) := by
    intro x hx
    apply sub_iff.mp (fit.2.2 i hi)
    rcases hx with (h|rfl)|rfl
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    · simp [val]
    · simp [val]
  rcases p with (⟨_,i,y,_,_,_,on,_⟩|path|⟨f,k,_⟩)|⟨i,hi,pay⟩|⟨_,f,k⟩|⟨z,_,need⟩
  · exact .inr (transport (fun x hx => row i x hx.1) on)
  · exact .inl path
  · exact .inr (transport (sub_iff.mp fit.2.1) (body.mpr ⟨f,k⟩))
  · exact .inr (transport (read i hi) pay.on)
  · exact .inr (transport (u := Hidden.point) (fun x h => read 34973 (by decide) x (.inl h))
      (body.mpr ⟨f,k⟩))
  rcases need with ⟨f,k,_⟩|⟨f,k,_⟩
  · exact .inr (transport (u := Direct.K 33830)
      (fun x h => read 33830 (by decide) x (.inl (.inl h))) (body.mpr ⟨f,k⟩))
  exact .inr (transport (row 33827) (body.mpr ⟨f,k⟩))

theorem Paid.on (p : Paid rs r) : contains (ext rs (val Link.top)) r.needs := by
  rcases p.fits (v := Link.top) (by decide +kernel) with ⟨_,i,y,_,_,_,on,_⟩|done
  · have all : ∀ i ∈ gamma.inputs, subset (gamma.values i) Link.top = true := by decide +kernel
    exact transport (fun x hx => sub_iff.mp (all i hx.1.1) x hx.1.2) on
  exact done

theorem Paid.no_beta (p : Paid rs r) (e : Exact rs source Replay.consistent hidden)
    (mem : r ∈ rs) : ¬Beta.Paid rs r := by
  intro beta
  rcases p.fits (v := Beta.alphaTop) (by decide +kernel) with ⟨a,used⟩|on
  · have cells : ∀ i ∈ gamma.inputs, 36486 ∉ gamma.values i ∧
        (i ≠ 35505 → subset (gamma.values i) Beta.alphaTop = true) := by decide +kernel
    have copy := used
    obtain ⟨i,y,z,col,cell,ready,head,_,_,kind⟩ := copy
    have off : Sum.inl 36486 ∉ r.needs :=
      fun h => (cells i cell.1).1 (show erase (gamma.block.row i) y 36486 from ready _ h).1.2
    apply beta.no_gamma off head
    cases z with
    | inl x =>
      have yes : subset gamma.targets Beta.alphaTop = true := by decide +kernel
      exact sub_iff.mp yes x ((show x = y from kind).symm ▸ col)
    | inr z =>
      exact survives mem used head 35505 fun j ne x hx =>
        sub_iff.mp ((cells j hx.1).2 ne) x hx.2
  exact beta.no_alpha e mem on
end MedicalHarness.Unified.LayerCosts.Alpha
