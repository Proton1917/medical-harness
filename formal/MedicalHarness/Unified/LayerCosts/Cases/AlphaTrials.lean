import MedicalHarness.Unified.LayerCosts.Cases.AlphaData

/-! 25337 与 25376 同给 36155，前者的撤项另取能包含八行甲和两行丙的模型。
    25191、25192、25193 分别是 35979 的 E、B、C 三路。 -/
namespace MedicalHarness.Unified.LayerCosts.Alpha
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope.Finite
open Tight.Expanded

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def Test (xs : Terms) (y : Int) :=
  y ∉ xs ∧ model laws (y :: xs) = true ∧ witness xs y = true

instance (xs : Terms) (y : Int) : Decidable (Test xs y) := by unfold Test; infer_instance

theorem hole {xs : Terms} {y : Int} (ok : Test xs y) :
    Section.Hole source Replay.consistent (val xs) y := by
  have m := model_ok ok.2.1
  have back : val (y :: xs) = put (val xs) y := by
    funext a
    simp only [val,put,List.mem_cons,or_comm]
  have same : erase (val xs) y = val xs := by
    funext a
    exact propext ⟨And.left,fun h => ⟨h,fun f => ok.1 (f ▸ h)⟩⟩
  rw [back] at m
  have off := broken ok.2.2
  rw [same] at off
  exact ⟨off,fun x hx hn => m.1 x (.inl hx) (.inl hn),m,ok.1⟩

theorem left_hole : Section.Hole source Replay.consistent (val left) 36155 :=
  hole (by decide +kernel)
theorem right_hole : Section.Hole source Replay.consistent (val right) 36155 :=
  hole (by decide +kernel)
theorem barrier_ok : source (val barrier) := model_ok (by decide +kernel)

theorem direct : Direct.Trials source Replay.consistent alpha.block (val star) := by
  have small : ∀ i ∈ ([33830,33831,34973] : Terms),
      model laws [2503,33829,i] = true ∧ Test [35979,2503,33829,i] 33825 ∧
      i ∈ alpha.inputs ∧ subset [2503,33829,i] (alpha.values i) = true := by decide +kernel
  refine ⟨fun i hi => model_ok (small i hi).1,?_,?_,model_ok (by decide +kernel),?_,?_,?_⟩
  · intro i hi
    have eq : put (Direct.K i) 35979 = val [35979,2503,33829,i] := by
      funext a
      simp only [Direct.K,val,put,List.mem_cons,or_comm]
    rw [eq]
    exact hole (small i hi).2.1
  · intro i hi
    rw [Sheet.row (small i hi).2.2.1]
    exact sub_iff.mp (small i hi).2.2.2
  · change 33825 ∉ star
    decide +kernel
  · exact (sub_iff (x := [2503,33829,35979]) (y := star)).mp (by decide +kernel)
  · rw [Sheet.row (s := alpha) (by decide +kernel)]
    exact sub_iff.mp (by decide +kernel)

theorem indirect : Hidden.Trials source Replay.consistent alpha.block := by
  refine ⟨direct.gap 34973 (by decide),?_,alpha_valid,?_,?_⟩
  · intro x hx
    have inc := (sub_iff (x := [35979,2503,33829,34973]) (y := alpha.counters (-33833))).mp
      (by decide +kernel)
    exact inc x (List.mem_cons.mpr (Or.symm hx))
  · exact (alpha_shape 0 33825 (by decide)).1
  · exact (alpha_shape 0 33825 (by decide)).2

variable {B : Type} {rs : List (Clause Int B)} {r : Clause Int B} {hidden : Val B → Prop}

/-- 只要一份模型含除一行外的各行，就含该块任何严格升弧的隐后件。
    若后件只在一行，启动集只能是同一单行，因而不能严格上升。 -/
theorem survives {b : Block Int Int} {a : Edge Int Int} {z : B}
    (mem : r ∈ rs) (used : b.Uses rs r a) (head : r.gives = some (.inr z))
    (i : Int) {v : Val Int} (wide : ∀ j, j ≠ i → sub (b.row j) v) : H rs v z := by
  obtain ⟨j,_,_,_,_,on,eq,_,_,strict⟩ := used
  obtain rfl := Option.some.inj (eq.symm.trans head)
  have live : b.start rs r j := fun x hx => ext_mono rs (fun _ h => h.1) x (on x hx)
  have gives (k) (h : b.start rs r k) : H rs (b.row k) z :=
    .step r z mem head (body.mp h).1 (body.mp h).2
  apply Classical.byContradiction
  intro miss
  have singleton (k) (h : H rs (b.row k) z) : k = i :=
    Classical.byContradiction fun ne => miss (h_mono rs (wide k ne) z h)
  apply strict
  funext k
  exact propext ⟨gives k,fun hk => (show k = j from
    (singleton k hk).trans (singleton j (gives j live)).symm).symm ▸ live⟩

def LeftCharge (rs : List (Clause Int B)) (r : Clause Int B) :=
  vis r (val left) ∧ hid r (H rs (val left)) ∧ Sum.inl 34973 ∈ r.needs ∧
    (r.gives = some (.inl 36155) ∨ ∃ z, r.gives = some (.inr z) ∧ ¬H rs (val barrier) z)

/-- 由 25337 的实际缺项模型回查，给 36155 或先给缺失隐项均须读取 34973。
    因而它也不能是 25376 已选的那条只读其自身前件的律。 -/
theorem first (e : Exact rs source Replay.consistent hidden) :
    ∃ r ∈ rs, LeftCharge rs r ∧ ¬vis r (val right) := by
  obtain ⟨bad,leg,cap,_⟩ := left_hole
  obtain ⟨t,m,v,w,lost,out⟩ := Section.first_read e bad leg cap barrier_ok
    (by change 36155 ∉ barrier; decide +kernel)
  have cut : ∀ a ∈ left, a ≠ 34973 → a ∈ barrier := by decide +kernel
  have read : Sum.inl 34973 ∈ t.needs := by
    apply Classical.byContradiction
    intro no
    exact lost fun a ha => cut a (v a ha) fun eq => no (eq ▸ ha)
  exact ⟨t,m,⟨v,w,read,out.imp_right fun ⟨z,h,_,n⟩ => ⟨z,h,n⟩⟩,
    fun on => (by decide : 34973 ∉ right) (on _ read)⟩

theorem LeftCharge.apart {s : Sheet} (mem : r ∈ rs) (pay : LeftCharge rs r)
    (which : s = alpha ∨ s = gamma) {a : Edge Int Int} : ¬s.block.Uses rs r a := by
  have test : 36155 ∉ s.targets ∧ ∀ i ∈ s.inputs, i ≠ 34973 →
      subset (s.values i) barrier = true := by
    rcases which with rfl|rfl <;> decide +kernel
  intro used
  rcases pay.2.2.2 with out|⟨z,head,off⟩
  · obtain ⟨_,y,_,col,_,_,eq,_,_,kind⟩ := used
    obtain rfl := Option.some.inj (eq.symm.trans out)
    exact test.1 ((show 36155 = y from kind).symm ▸ col)
  exact off (survives mem used head 34973 fun j ne x hx =>
    sub_iff.mp (test.2 j hx.1 ne) x hx.2)

theorem separate (mem : r ∈ rs) {a c : Edge Int Int}
    (main : alpha.block.Uses rs r a) (other : gamma.block.Uses rs r c) : False := by
  obtain ⟨_,y,z,col,_,_,out,off,_,kind⟩ := main
  cases z with
  | inl x =>
    obtain ⟨_,w,_,hx,_,_,eq,_,_,same⟩ := other
    obtain rfl := Option.some.inj (eq.symm.trans out)
    have dis : ∀ u ∈ alpha.targets, u ∉ gamma.targets := by decide +kernel
    exact dis x ((show x = y from kind).symm ▸ col) ((show x = w from same).symm ▸ hx)
  | inr z =>
    have inc : ∀ y ∈ alpha.targets, ∀ i ∈ gamma.inputs, i ≠ 34973 →
        subset (gamma.values i) (alpha.counters y) = true := by decide +kernel
    exact off (survives mem other out 34973 fun i ne x hx =>
      sub_iff.mp (inc y col i hx.1 ne) x hx.2)

end MedicalHarness.Unified.LayerCosts.Alpha
