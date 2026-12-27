import MedicalHarness.Unified.LayerCosts.Cases.MShape

namespace MedicalHarness.Unified.LayerCosts.M409
open Global Global.Joint Irredundance Irredundance.Factor Scope.Finite
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

variable {B : Type} {rs : List (Clause Int B)} {hidden : Val B → Prop}
  {p q : Point} {r : Clause Int B}

/-- 无撤项时直接在本点的最小隐闭包上取触发的显出口，包括 25376。 -/
private theorem direct (e : Exact rs source Replay.consistent hidden)
    (z : Ready p) (k : p.key=0) : ∃ r, p.Paid rs r := by
  have no (x) (hx : p.probe.remove x) := hx.1 k
  obtain ⟨u,hu⟩ := z.good.2.2.1
  obtain ⟨x,hx,eq⟩ := hu.resolve_right (fun ⟨a,h,_⟩ => no a h)
  have live := z.good.2.2.2 _ (.inl ⟨x,hx,rfl⟩)
  obtain ⟨a,m,out,visA,hi⟩ := e.fire z.good.2.1 z.good.1 live
  have absent : ¬p.probe.point x := by
    intro on
    have unchanged : put p.probe.point x = p.probe.point := by
      funext t
      exact propext ⟨fun w => w.elim id (fun e => e.symm ▸ on),fun w => .inl w⟩
    exact z.good.2.1 (unchanged ▸ live)
  have high (a' : Int) : hid a (H rs (put p.probe.point a')) :=
    fun b h => h_mono rs (fun _ v => .inl v) _ (hi b h)
  refine ⟨a,m,z.good,⟨⟨visA,?_⟩,fun y _ => high y⟩,
    z.off,fun n => (n k).elim,fun n => (n k).elim,fun _ => hi,?_⟩
  · rw [out]
    exact ⟨absent,fun _ h => Option.some.inj (h.symm.trans hx),fun t h => (no t h).elim⟩
  · rintro _ _ _ v (⟨y,_,rfl⟩|⟨y,hy,_⟩)
    · exact high y
    · exact (no _ hy).elim

/-- 补回模型与指定撤项模型共同接受的隐前件可同时使用。三处撤项模型含其他
    面板的额外给证，故不能把扩大的撤项模型误当成原点的子集。 -/
private theorem marked (e : Exact rs source Replay.consistent hidden)
    (z : Ready p) (k : p.key ≠ 0) : ∃ r, p.Paid rs r := by
  let m : Val B := fun b => H rs (val p.off) b ∧
      ∀ x, p.probe.insert=some x → H rs (put p.probe.point x) b
  obtain ⟨_,w,legal,ok⟩ := (e.iff _).mp (z.off k)
  have allowed := e.down m w legal (fun _ t => h_sound ok _ t.1)
  have no : ¬Models rs p.probe.point m :=
    fun h => z.good.2.1 ((e.iff _).mpr ⟨z.good.1,_,allowed,h⟩)
  obtain ⟨a,ha,bad⟩ : ∃ a ∈ rs, ¬obey (Sum.elim p.probe.point m) a := by
    simpa only [Models,Classical.not_forall,exists_prop] using no
  obtain ⟨f,deny⟩ := miss bad
  obtain ⟨visA,hidA⟩ := body.mp f
  have nearOff : hid a (H rs (val p.off)) := fun b h => (hidA b h).1
  have nearTop (x) (hx : p.probe.insert=some x) :
      hid a (H rs (put p.probe.point x)) := fun b h => (hidA b h).2 _ hx
  have force (x) (hx : p.probe.insert=some x) :=
    e.model (z.good.2.2.2 _ (.inl ⟨x,hx,rfl⟩)) a ha
      (body.mpr ⟨fun y h => .inl (visA y h),nearTop x hx⟩)
  have absent (b) (out : a.gives=some (.inr b)) : ¬H rs (val p.off) b := by
    intro here
    apply deny _ out
    refine ⟨here,fun x hx => ?_⟩
    obtain ⟨y,eq,yes⟩ := force x hx
    rw [Option.some.inj (eq.symm.trans out)] at yes
    exact yes
  have head (b) (out : a.gives=some (.inl b)) (x) (hx : p.probe.insert=some x) : x=b := by
    obtain ⟨y,eq,yes⟩ := force x hx
    rw [Option.some.inj (eq.symm.trans out)] at yes
    exact ((show put p.probe.point x b from yes).resolve_left (deny _ out)).symm
  have read : Sum.inl p.key ∈ a.needs := by
    apply Classical.byContradiction
    intro missing
    have consume : vis a (val p.off) :=
      fun x h => z.rest k x ⟨visA x h,fun e => missing (e ▸ h)⟩
    obtain ⟨y,eq,yes⟩ := e.model (z.off k) a ha (body.mpr ⟨consume,nearOff⟩)
    cases y with
    | inr b => exact absent b eq yes
    | inl b =>
      by_cases notLive : p.head=0
      · have has : val p.off b := yes
        rw [z.ordinary k (.inr notLive)] at has
        exact deny _ eq has.1
      · have same := head b eq p.head (Point.insert.mpr ⟨notLive,rfl⟩)
        exact z.gone k notLive (same.symm ▸ (show val p.off b from yes))
  refine ⟨a,ha,z.good,⟨⟨visA,?_⟩,nearTop⟩,z.off,fun _ => nearOff,
    fun _ => absent,fun zero => (k zero).elim,?_⟩
  · cases eq : a.gives with
    | none => exact ⟨p.key,⟨k,rfl⟩,read⟩
    | some y =>
      cases y with
      | inr b => exact ⟨p.key,⟨k,rfl⟩,read⟩
      | inl b => exact ⟨deny _ eq,head b eq,fun _ h => h.2.symm ▸ read⟩
  · rintro g l n u (⟨x,h,rfl⟩|⟨x,h,rfl⟩)
    · exact nearTop x h
    · have ordinary : p.enlarged=false := by simp [Point.enlarged,g,l,n]
      rw [h.2,← z.ordinary k (.inl ordinary)]
      exact nearOff

theorem payment (e : Exact rs source Replay.consistent hidden) (z : Ready p) :
    ∃ r, p.Paid rs r := by
  by_cases k : p.key = 0
  · exact direct e z k
  · exact marked e z k

end MedicalHarness.Unified.LayerCosts.M409
