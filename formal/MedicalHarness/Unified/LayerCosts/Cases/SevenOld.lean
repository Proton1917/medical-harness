import MedicalHarness.Unified.LayerCosts.Cases.SevenData
import MedicalHarness.Unified.LayerCosts.Cases.MData

/-! 七组双列与旧试验位置的碰撞上界。只用可见前件、必读项、后件和缺项模型。
    拒绝点不得当作有补回模型的普通点。 -/
namespace MedicalHarness.Unified.LayerCosts.Seven

open Global Global.Joint Irredundance Irredundance.Factor Scope.Finite

variable {B : Type} {rs : List (Clause Int B)} {hidden : Val B → Prop}

private def oldPoint (h k : Int) (w : Terms) : Probe Int :=
  ⟨val w,if h = 0 then none else some h,fun x => k ≠ 0 ∧ x = k⟩

private def feasible (a : Arm) (h k : Int) (w : Terms) : Bool :=
  (k == 0 || a.allowed.contains k) &&
  ((a.gives.contains none && k != 0) ||
    (if h = 0 then a.gives.any fun z => z.any fun x => !w.contains x
     else a.gives.contains (some h))) &&
  a.reads.all (fun q => q.any w.contains) &&
  (h == 0 || !a.absent.any (fun d => subset (h :: w) d))

/-- 凡实际与范围共用一条律的位置，都必须通过这个有限检查。
    在有补回模型的点，若它落在缺项模型内，后件不可能在那里缺失。 -/
private theorem possible (a : Arm) (h k : Int) (w : Terms) {r : Clause Int B}
    (old : (oldPoint h k w).pays rs r) (pay : Scope.Pays source rs a.range r) :
    feasible a h k w = true := by
  obtain ⟨z,g,out,off⟩ := pay.output
  have shape := old.1.2
  rw [g] at shape
  have input (x : Int) (read : Sum.inl x ∈ r.needs) : x ∈ a.allowed :=
    pay.inputs x read
  have kOk : k = 0 ∨ k ∈ a.allowed := by
    by_cases hk : k = 0
    · exact .inl hk
    apply Or.inr
    cases z with
    | inl x => exact input k (shape.2.2 k ⟨hk,rfl⟩)
    | inr b =>
      obtain ⟨x,⟨_,rfl⟩,read⟩ := shape
      exact input x read
  simp only [feasible,Bool.and_eq_true,Bool.or_eq_true,List.contains_iff_mem,
    beq_iff_eq,List.all_eq_true,List.any_eq_true]
  refine ⟨⟨⟨kOk,?_⟩,?_⟩,?_⟩
  · cases z with
    | inl x =>
      right
      split
      · exact List.any_eq_true.mpr ⟨some x,out,by simpa using (show ¬x ∈ w from shape.1)⟩
      · rename_i ne
        have eq := shape.2.1 h (by simp [oldPoint,ne])
        subst x
        exact List.contains_iff_mem.mpr out
    | inr b =>
      obtain ⟨x,⟨nz,_⟩,_⟩ := shape
      exact Or.inl ⟨out,by simpa using nz⟩
  · intro q hq
    obtain ⟨x,read,mem⟩ := pay.required (val q) (List.mem_map.mpr ⟨q,hq,rfl⟩)
    exact ⟨x,read,old.1.1 x mem⟩
  · by_cases zero : h = 0
    · exact .inl zero
    right
    simp only [Bool.not_eq_true',List.any_eq_false]
    intro d hd
    intro sub
    have inc : Irredundance.sub (put (oldPoint h k w).point h) (val d) := by
      have mem := List.all_eq_true.mp sub
      rintro x (xw|rfl)
      · exact List.contains_iff_mem.mp (mem x (.tail _ xw))
      · exact List.contains_iff_mem.mp (mem _ (.head _))
    apply off (val d) (List.mem_map.mpr ⟨d,hd,rfl⟩)
    have insert : (oldPoint h k w).insert = some h := by simp [oldPoint,zero]
    cases z with
    | inl x =>
      have eq := shape.2.1 h insert
      exact inc x (.inr eq.symm)
    | inr b => exact old.supply pay.mem g insert inc

private def scan (i : Nat) : Bool :=
  let p := M409.row i
  entries.all fun c => c.arms.all fun a =>
    !(feasible a p.head p.key p.w) || c.permit a i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
private theorem scanned : M409.ids.all scan = true := by decide +kernel

/-- 45 个候选范围逐个与 409 个旧位置比对。每一条实际占用的律只可能来自
    本组共用位置，或其显后件所指的对应出口。这里不反推这些候选均可占用。 -/
theorem limit (_e : Exact rs source Replay.consistent hidden) (m : M409.Assignment rs)
    (c : Record) (hc : c ∈ entries) (a : Arm) (ha : a ∈ c.arms)
    (i : Nat) (hi : i ∈ M409.ids) (pay : Scope.Pays source rs a.range (m.pick i)) :
    c.permit a i = true := by
  have test := List.all_eq_true.mp scanned i hi
  unfold scan at test
  have inner := List.all_eq_true.mp (List.all_eq_true.mp test c hc) a ha
  have ok := possible a (M409.row i).head (M409.row i).key (M409.row i).w
    (m.paid i hi).pays pay
  simpa only [ok,Bool.not_true,Bool.false_or] using inner

end MedicalHarness.Unified.LayerCosts.Seven
