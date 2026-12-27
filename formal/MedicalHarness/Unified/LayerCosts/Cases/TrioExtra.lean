import MedicalHarness.Unified.LayerCosts.Cases.TrioPath

/-! 28066 用同一行的双后件，25382 用撤去 36008 后仍可合入前两行的反模型。
    这两步总能取到，且均在三行面板路径外。 -/
namespace MedicalHarness.Unified.LayerCosts.Trio
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope Scope.Finite

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 4096 in
private theorem models : [K,38278 :: D,38498 :: D,E,J,weak].all (model laws) = true := by
  decide +kernel

private theorem ok {xs : Terms} (m : xs ∈ [K,38278 :: D,38498 :: D,E,J,weak]) : source (val xs) :=
  model_ok (List.all_eq_true.mp models xs m)

set_option maxRecDepth 4096 in
theorem double : Strong.Row source D 35523 38278 38498 (val K) := by
  have two : ∀ x ∈ ([38278,38498] : Terms),
      (laws.any fun r => r.needs == [2503,35523,35651] && r.gives == some x) = true :=
    by decide +kernel
  refine ⟨ok (by simp),fun _ h => ?_,by unfold val; decide +kernel,?_,?_,?_⟩
  · exact Alpha.sub_iff.mp (by decide +kernel : subset D K = true) _ h
  · intro v h base hit
    have forced (x) (hx : x ∈ ([38278,38498] : Terms)) : v x := by
      obtain ⟨r,m,t⟩ := List.any_eq_true.mp (two _ hx)
      simp only [Bool.and_eq_true,beq_iff_eq] at t
      obtain ⟨z,g,p⟩ := h.2 r m (by
        intro j hj
        rw [t.1] at hj
        simp at hj
        rcases hj with rfl|rfl|rfl
        · exact base _ (by decide +kernel)
        · exact hit
        · exact base _ (by decide +kernel))
      exact Option.some.inj (g.symm.trans t.2) ▸ p
    exact ⟨forced _ (by simp),forced _ (by simp)⟩
  · exact ⟨_,ok (xs := 38278 :: D) (by simp),fun _ h => .tail _ h,
      List.mem_cons_self,by unfold val; decide +kernel⟩
  · exact ⟨_,ok (xs := 38498 :: D) (by simp),fun _ h => .tail _ h,
      List.mem_cons_self,by unfold val; decide +kernel⟩

variable {T : Type} {rs : List (Clause Int T)} {r : Clause Int T} {hidden : Val T → Prop}

private theorem down (s t : Val Int) (ok : Replay.consistent t) (le : sub s t) :
    Replay.consistent s := fun x h m => ok x (le _ h) (le _ m)

/-- 即便指定的旧收费位置恰是一条强律，仍须另有一条。 -/
theorem another (e : Exact rs source Replay.consistent hidden) (prior : Clause Int T) :
    ∃ r, Pays source rs strong.range r ∧ r ≠ prior := by
  have only : ∀ i ∈ K, i ∈ (35523 :: D) ∨ i = 38278 ∨ i = 38498 := by decide +kernel
  have extra : ∃ r, Strong.paid rs source hidden D 35523 38278 38498 r ∧
      Strong.goal 38278 38498 r ∧ r ≠ prior := by
    apply Classical.byContradiction
    intro none
    apply (Strong.two_goals down e double only prior prior ?_).1 rfl
    intro t a g
    exact .inl (Classical.byContradiction fun ne => none ⟨t,a,g,ne⟩)
  obtain ⟨r,⟨mem,use,z,read,forces⟩,goal,ne⟩ := extra
  have on : contains (ext rs (val K)) r.needs :=
    fun _ h => (Strong.closed e double down).2.2 _ (use _ h)
  refine ⟨r,⟨mem,double.model,on,(body.mp on).1,?_,by simp [strong,Arm.range],?_⟩,ne⟩
  · rcases goal with g|g|⟨a,g⟩
    · exact ⟨_,g,by simp [strong,Arm.range,kind],by simp [strong,Arm.range]⟩
    · exact ⟨_,g,by simp [strong,Arm.range,kind],by simp [strong,Arm.range]⟩
    · exact ⟨_,g,by simp [strong,Arm.range,kind],by simp [strong,Arm.range]⟩
  · intro q h v good b active
    have eq : q = (val D,val [38278,38498]) := List.mem_singleton.mp h
    subst q
    have both := force_step e mem forces (.inl read) good b active
    intro i hi
    simp [val] at hi
    rcases hi with rfl|rfl
    · exact both.1
    · exact both.2

theorem noStrong (p : Pays source rs strong.range r) (u : route rs r) : False := by
  obtain ⟨_,_,i,y,z,_,cell,on,_⟩ := u
  have inc : ∀ i ∈ inputs, subset (terms i) weak = true := by decide +kernel
  have le : sub (erase (sheet.block.row i) y) (val weak) :=
    fun _ h => Alpha.sub_iff.mp (inc i cell.1) _ h.1.2
  have both := p.entails (val D,val [38278,38498]) List.mem_cons_self _ (ok (xs:=weak) (by simp))
    (Alpha.sub_iff.mp (by decide +kernel : subset D weak = true))
    (fun t h => ext_mono rs le t (on t h))
  exact (by decide +kernel : (38498 : Int) ∉ weak) (both 38498 (by simp [val]))

private theorem missing : ¬source (val X) := by
  have eq : val X = erase (val J) 36206 := by
    have nd : J.Nodup := by decide +kernel
    funext i
    exact propext (nd.mem_erase_iff.trans and_comm)
  rw [eq]
  exact Alpha.broken (by decide +kernel)

theorem anotherDirect (e : Exact rs source Replay.consistent hidden) :
    ∃ r, Pays source rs direct.range r ∧ ¬route rs r := by
  have incl : sub (val X) (val J) := Alpha.sub_iff.mp (by decide +kernel)
  have full := ok (xs := J) (by simp)
  have fix : put (val X) 36206 = val J := by
    have nd : J.Nodup := by decide +kernel
    funext i
    apply propext
    change (i ∈ J.erase 36206 ∨ i = 36206) ↔ i ∈ J
    rw [nd.mem_erase_iff]
    exact ⟨fun h => h.elim And.right (fun e => e.symm ▸ (by decide +kernel : (36206 : Int) ∈ J)),
      fun h => (Classical.em (i = 36206)).imp_right (fun n => ⟨n,h⟩) |>.symm⟩
  have rest : sub (erase (val X) 36008) (val E) := by
    have test : ∀ i ∈ X, i ≠ 36008 → i ∈ E := by decide +kernel
    exact fun i h => test i h.1 h.2
  obtain ⟨r,m,read,hid,touch,gap⟩ :=
    Strong.reader_gap e missing (down _ _ full.1 incl)
      (show source (put (val X) 36206) by rw [fix]; exact full)
      (ok (xs := E) (by simp)) (by unfold val; decide +kernel) rest
  have on : contains (ext rs (val J)) r.needs :=
    fun _ h => ext_mono rs incl _ (body.mpr ⟨read,hid⟩ _ h)
  refine ⟨r,⟨m,full,on,read,?_,?_,by simp [direct,Arm.range]⟩,?_⟩
  · rcases gap with g|⟨z,g,_⟩
    · exact ⟨_,g,by simp [kind,direct,Arm.range],by simp [direct,Arm.range]⟩
    · exact ⟨_,g,by simp [kind,direct,Arm.range],by simp [direct,Arm.range]⟩
  · intro q hq
    have eq : q = val [36008] := List.mem_singleton.mp hq
    subst q
    exact ⟨36008,List.mem_cons_self,touch⟩
  · rintro ⟨_,_,i,y,z,col,cell,active,g,_,_,kind⟩
    rcases gap with g'|⟨b,g',absent⟩
    · have eq := Option.some.inj (g.symm.trans g')
      subst z
      change (36206 : Int) = y at kind
      exact (by decide +kernel : (36206 : Int) ∉ targets) (kind.symm ▸ col)
    · have eq := Option.some.inj (g.symm.trans g')
      subst z
      change sheet.block.start rs r ≠ sheet.block.support rs (.inr b) at kind
      apply kind
      funext j
      apply propext
      constructor
      · intro start
        obtain ⟨w,h,v⟩ := e.model (valid.rows j) r m start
        rw [Option.some.inj (h.symm.trans g')] at v
        exact v
      · intro hit
        have ji : j = i := by
          apply Classical.byContradiction
          intro no
          have all : ∀ i ∈ inputs, 36008 ∈ terms i → ∀ j ∈ inputs, j ≠ i →
              subset (terms j) E = true := by decide +kernel
          have c : 36008 ∈ terms i := ((body.mp active).1 _ touch).1.2
          have le : sub (sheet.block.row j) (val E) :=
            fun _ h => Alpha.sub_iff.mp (all _ cell.1 c j h.1 no) _ h.2
          exact absent (h_mono rs le _ hit)
        subst j
        exact fun _ h => ext_mono rs (fun _ k => k.1) _ (active _ h)

end MedicalHarness.Unified.LayerCosts.Trio
