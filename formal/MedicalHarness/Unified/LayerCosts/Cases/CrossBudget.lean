import MedicalHarness.Unified.LayerCosts.Cases.LinkRows

/-! 共同入口的三个范围与 409 旧位。第一点 39531 本可读 51399，
    必须在第二点也由该显出口供给时，才可排除这个读者。 -/
namespace MedicalHarness.Unified.LayerCosts.Link

open Global Global.Joint Irredundance Irredundance.Factor Scope Scope.Finite
open Eleven

variable {B : Type} {rs : List (Rule B)} {hidden : Val B → Prop}

/-- 显出口、可能的读者和不读共同项的隐步分别筛查。
    只检验旧位的必要条件，未把通过筛查当作实际存在。 -/
private def crossScan (i : Nat) : Bool :=
  let p := M409.row i
  ([crossQ,crossR].all fun a =>
    !plausible p a || (p.head != 0 && p.head != 54772) || i == 39531) &&
  ([crossQ,crossZ].all fun a =>
    !plausible p a || !p.w.contains 51399 || i == 39531 || i == 43491) &&
  (!plausible p crossQ || p.key == 0 || p.key == 51399 || i == 27335)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem crossChecked : M409.ids.all crossScan = true := by decide +kernel

theorem old_outlet (e : Exact rs source Replay.consistent hidden) (m : M409.Assignment rs) :
    ∀ t ∈ m.list, ∀ a ∈ [crossQ,crossR], Pays source rs a.range t →
      t.gives = some (.inl 54772) → t = m.pick 39531 := by
  intro t ht a ha pay head
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
  have old := m.paid i hi
  have fit := overlap_possible e old pay
  have test := List.all_eq_true.mp crossChecked i hi
  simp only [crossScan,Bool.and_eq_true] at test
  have gate := List.all_eq_true.mp test.1.1 a ha
  simp only [fit,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,
    bne_iff_ne,beq_iff_eq] at gate
  rcases gate with ⟨nz,other⟩|rfl
  · have shape := old.pays.1.2
    rw [head] at shape
    exact (other (shape.2.1 _ (M409.Point.insert.mpr ⟨nz,rfl⟩))).elim
  · rfl

/-- 43490 也能读 51399，但它必读 59984，在 Q、Z 两个范围内都不许。
    39531 的排除条件由后续对 R 的显出口检查提供。 -/
theorem old_reader (e : Exact rs source Replay.consistent hidden) (m : M409.Assignment rs)
    (noRead : Sum.inl 51399 ∉ (m.pick 39531).needs) :
    ∀ t ∈ m.list, ∀ a ∈ [crossQ,crossZ], Pays source rs a.range t →
      Sum.inl 51399 ∈ t.needs → t = m.pick 43491 := by
  intro t ht a ha pay read
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
  have old := m.paid i hi
  have fit := overlap_possible e old pay
  have seen : (51399 : Int) ∈ (M409.row i).w := old.pays.1.1 _ read
  have test := List.all_eq_true.mp crossChecked i hi
  simp only [crossScan,Bool.and_eq_true] at test
  have gate := List.all_eq_true.mp test.1.2 a ha
  simp [fit,seen] at gate
  rcases gate with rfl|rfl
  · exact (noRead read).elim
  · rfl

/-- 27335 的补回点与 Q 删去共同项后的 crossD 的并已经是原模型。 -/
private def crossBack : Terms := [-6434,2503,3530,38066,38742,38743,38745,54773]

private theorem old_witness (e : Exact rs source Replay.consistent hidden)
    (m : M409.Assignment rs) :
    ∀ t ∈ m.list, Pays source rs crossQ.range t →
      (∃ z, t.gives = some (.inr z)) → Sum.inl 51399 ∉ t.needs →
      ∃ v, source v ∧ sub (val crossD) v ∧ ¬v 54772 ∧ hid t (H rs v) := by
  rintro t ht pay ⟨z,head⟩ noRead
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
  have old := m.paid i hi
  have fit := overlap_possible e old pay
  have marked : (M409.row i).key ≠ 0 := by
    intro zero
    have out := M409.gives_head old zero
    rw [head] at out
    cases out
  have other : (M409.row i).key ≠ 51399 :=
    fun eq => noRead (eq ▸ M409.reads_key old marked)
  have test := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp crossChecked i hi)).2
  have eq : i = 27335 := by simpa [fit,marked,other] using test
  subst i
  refine ⟨val crossBack,model_ok (by decide +kernel),?_,by unfold val; decide,?_⟩
  · intro x hx
    simp [val,crossD,crossBack] at hx ⊢
    grind
  · have back : (M409.row 27335).probe.insert = some (M409.row 27335).head :=
      M409.Point.insert.mpr ⟨by decide +kernel,rfl⟩
    have le : sub (val (M409.row 27335).top) (val crossBack) := by
      have yes : subset (M409.row 27335).top crossBack = true := by decide +kernel
      simpa only [subset,List.all_eq_true,List.contains_iff_mem] using yes
    rw [M409.Point.top_eq] at le
    exact fun b h => h_mono rs le b (old.pays.2 _ back b h)

theorem old_cross (e : Exact rs source Replay.consistent hidden) (m : M409.Assignment rs)
    (noRead : Sum.inl 51399 ∉ (m.pick 39531).needs) : Eleven.CrossBudget rs m.list :=
  ⟨⟨m.pick 39531,old_outlet e m⟩,⟨m.pick 43491,old_reader e m noRead⟩,old_witness e m⟩

end MedicalHarness.Unified.LayerCosts.Link

/-! 共同入口只需检查保留池中的 409 个原位置。
    两面板的总顶和七组双列的实际触发模型分别加上 crossD，
    仍是缺少 51399 和 54772 的完整原模型。二十条专用律不能在三点触发。 -/
namespace MedicalHarness.Unified.LayerCosts.Link
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope Scope.Finite Eleven

variable {B : Type} {rs kept : List (Rule B)} {hidden : Val B → Prop}
    {m : M409.Assignment rs} {take : List Arm → Rule B} {t : Rule B}

private def crossTest (u : Terms) : Bool :=
  let v := crossD ++ u
  !v.contains 51399 && !v.contains 54772 && fast v

set_option maxHeartbeats 4000000 in
private theorem crossEnvironment :
    crossTest top = true ∧
    Seven.blocks.all (fun opts => opts.all (fun a => crossTest a.model)) = true ∧
    crossArms.all (fun a => Private20.far a.model) = true := by decide +kernel

private def crossWitness (rs : List (Rule B)) (t : Rule B) :=
  ∃ v, source v ∧ sub (val crossD) v ∧ ¬v 51399 ∧ ¬v 54772 ∧ contains (ext rs v) t.needs

private theorem cross_valid {u : Terms} (ok : crossTest u)
    (on : contains (ext rs (val u)) t.needs) : crossWitness rs t := by
  simp only [crossTest,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
    ne_eq,List.contains_iff_mem] at ok
  refine ⟨val (crossD ++ u),fast_ok ok.2,fun _ h => List.mem_append.mpr (.inl h),
    ok.1.1,ok.1.2,?_⟩
  have le : sub (val u) (val (crossD ++ u)) := fun _ h => List.mem_append.mpr (.inr h)
  exact fun z hz => ext_mono rs le _ (on z hz)

private theorem cross_split (pair : Selects rs m take) (used : Existing rs m take t)
    {a : Arm} (ha : a ∈ crossArms) (pay : Pays source rs a.range t) :
    t ∈ m.list ∨ crossWitness rs t := by
  rcases used with h|h|h|h|h
  · exact .inl h
  · exact .inr (cross_valid crossEnvironment.1 h.on)
  · exact .inr (cross_valid crossEnvironment.1 h.global_on)
  · obtain ⟨opts,ho,rfl⟩ := List.mem_map.mp h
    obtain ⟨b,hb,hit⟩ := (pair.2 opts ho).2
    have ok := List.all_eq_true.mp (List.all_eq_true.mp crossEnvironment.2.1 opts ho) b hb
    exact .inr (cross_valid ok hit.on)
  exact (h.exclude_range pay
    (Private20.far_ok (List.all_eq_true.mp crossEnvironment.2.2 a ha))).elim

private theorem cross_outlet (e : Exact rs source Replay.consistent hidden)
    (pair : Selects rs m take) (used : Existing rs m take t) {a : Arm} (ha : a ∈ [crossQ,crossR])
    (pay : Pays source rs a.range t) (out : t.gives = some (.inl 54772)) : t ∈ m.list := by
  have inc : [crossQ,crossR] ⊆ crossArms := by simp [List.subset_def,crossArms]
  rcases cross_split pair used (inc ha) pay with old|⟨v,ok,_,_,miss,on⟩
  · exact old
  obtain ⟨z,h,present⟩ := e.model ok _ pay.mem on
  rw [Option.some.inj (h.symm.trans out)] at present
  exact (miss present).elim

private theorem extend_cross (e : Exact rs source Replay.consistent hidden)
    (pair : Selects rs m take) (all : ∀ t ∈ kept, Existing rs m take t)
    (old : CrossBudget rs m.list) : CrossBudget rs kept := by
  obtain ⟨⟨s,exit⟩,⟨r,read⟩,witness⟩ := old
  refine ⟨⟨s,?_⟩,⟨r,?_⟩,?_⟩
  · intro t ht a ha pay out
    exact exit t (cross_outlet e pair (all _ ht) ha pay out) a ha pay out
  · intro t ht a ha pay key
    have inc : [crossQ,crossZ] ⊆ crossArms := by simp [List.subset_def,crossArms]
    rcases cross_split pair (all _ ht) (inc ha) pay with used|⟨v,_,_,miss,_,on⟩
    · exact read _ used a ha pay key
    exact (miss (on _ key)).elim
  · intro t ht pay out off
    rcases cross_split pair (all _ ht) (a:=crossQ) (.head _) pay with used|⟨v,ok,base,_,miss,on⟩
    · exact witness _ used pay out off
    exact ⟨v,ok,base,miss,(body.mp on).2⟩

/-- 用 39532 本身核实第二点，保留给 54772 的显后件信息。 -/
private theorem crossR_exit (e : Exact rs source Replay.consistent hidden) :
    ∃ t, Pays source rs crossR.range t ∧ t.gives = some (.inl 54772) := by
  have bad : ¬source (val crossR.allowed) := by
    intro ok
    have hit : laws[423]? = some ⟨crossR.allowed,some 54772⟩ := rfl
    obtain ⟨z,g,h⟩ := ok.2 _ (List.mem_of_getElem? hit) (fun _ m => m)
    exact (by decide : (54772 : Int) ∉ crossR.allowed) (Option.some.inj g ▸ h)
  have good : source (val crossR.model) := fast_ok (by decide +kernel)
  have eq : val crossR.model = put (val crossR.allowed) 54772 := by
    funext x
    simp [val,crossR,put,or_left_comm,or_comm]
  have le : sub (val crossR.allowed) (val crossR.model) := by
    rw [eq]
    exact fun _ h => .inl h
  have leg : Replay.consistent (val crossR.allowed) :=
    fun x h k => good.1 x (le _ h) (le _ k)
  obtain ⟨t,mem,g,vis,hidden⟩ := e.fire bad leg (eq ▸ good)
  have on := (body (r:=t)).mpr ⟨vis,hidden⟩
  refine ⟨t,⟨mem,good,fun x h => ext_mono rs le x (on x h),vis,⟨_,g,?_,?_⟩,?_,?_⟩,g⟩
  all_goals simp [crossR,Arm.range,kind]

/-- 39531 的已计律若直读 51399，不能用于第二点，故第二点的显出口另计。
    其余情形才使用共同读者的唯一性，导出三点的联合预算。 -/
theorem cross_bridge (e : Exact rs source Replay.consistent hidden)
    (pair : Selects rs m take) (all : ∀ t ∈ kept, Existing rs m take t) :
    CrossBudget rs kept ∨
      ∃ t ∉ kept, Pays source rs crossR.range t ∧ t.gives = some (.inl 54772) := by
  by_cases key : Sum.inl 51399 ∈ (m.pick 39531).needs
  · obtain ⟨r,pay,out⟩ := crossR_exit e
    refine .inr ⟨r,?_,pay,out⟩
    intro used
    have right : crossR ∈ [crossQ,crossR] := .tail _ (.head _)
    have old := cross_outlet e pair (all r used) right pay out
    have same := old_outlet e m r old crossR right pay out
    exact (by decide : (51399 : Int) ∉ crossR.allowed) (pay.inputs _ (same.symm ▸ key))
  · exact .inl (extend_cross e pair all (old_cross e m key))

end MedicalHarness.Unified.LayerCosts.Link

/-! 先把五组的所有可收费律临时并入共同入口的保留名单。
    这些律不会新增读 51399 的位置或给 54772 的出口，
    也不妨碍在共同背景上复用其隐前件。 -/
namespace MedicalHarness.Unified.LayerCosts.Link
open Global Global.Joint Irredundance Irredundance.Factor Scope Scope.Finite SupportPath
open scoped Classical

private def available (a : Arm) : Bool :=
  !(a.gives.contains (some 54772)) && !(a.allowed.contains 51399) &&
    !((Eleven.crossD ++ a.model).contains 54772) && fast (Eleven.crossD ++ a.model)

set_option maxHeartbeats 8000000 in
private theorem tested_cross : configs.all (fun q => q.1.all available) = true :=
  by decide +kernel

variable {B : Type} {rs : List (Rule B)} {hidden : Val B → Prop}

private def active (rs : List (Rule B)) (t : Rule B) :=
  ∃ cfg ∈ configs, ∃ a ∈ cfg.1, Pays source rs a.range t

private theorem active_bounds {t : Rule B} (h : active rs t) :
    t.gives ≠ some (.inl 54772) ∧ Sum.inl 51399 ∉ t.needs ∧
      ∃ v, source v ∧ sub (val Eleven.crossD) v ∧ ¬v 54772 ∧ hid t (H rs v) := by
  obtain ⟨cfg,hc,a,ha,p⟩ := h
  have test := List.all_eq_true.mp (List.all_eq_true.mp tested_cross cfg hc) a ha
  simp [available,-List.mem_append] at test
  obtain ⟨⟨⟨noHead,noKey⟩,miss⟩,ok⟩ := test
  refine ⟨?_,fun h => noKey (p.inputs _ h),val (Eleven.crossD ++ a.model),fast_ok ok,
    fun _ h => List.mem_append_left _ h,miss,?_⟩
  · intro head
    obtain ⟨z,eq,g,_⟩ := p.output
    obtain rfl := Option.some.inj (eq.symm.trans head)
    exact noHead g
  · have incl : sub a.range.model (val (Eleven.crossD ++ a.model)) :=
      fun _ h => List.mem_append_right _ h
    exact fun x h => h_mono rs incl x ((body.mp p.on).2 _ h)

theorem cross_fresh (e : Exact rs source Replay.consistent hidden) (m : M409.Assignment rs)
    {kept : List (Rule B)} (budget : Eleven.CrossBudget rs kept) :
    ∃ t ∉ kept, (∃ a ∈ Eleven.crossArms, Scope.Pays source rs a.range t) ∧
      ∀ gate peer, Tracks rs [t] (label m gate peer) := by
  let larger := kept ++ rs.filter (fun t => decide (active rs t))
  have split (t) (ht : t ∈ larger) : t ∈ kept ∨ active rs t := by
    simp only [larger,List.mem_append,List.mem_filter,decide_eq_true_eq] at ht
    exact ht.imp_right And.right
  have new : Eleven.CrossBudget rs larger := by
    obtain ⟨⟨s,hs⟩,⟨r,hr⟩,w⟩ := budget
    refine ⟨⟨s,?_⟩,⟨r,?_⟩,?_⟩
    · intro t h a ha use head
      exact hs t ((split t h).resolve_right fun k => (active_bounds k).1 head) a ha use head
    · intro t h a ha use read
      exact hr t ((split t h).resolve_right fun k => (active_bounds k).2.1 read) a ha use read
    · intro t h use g avoid
      rcases split t h with old|act
      · exact w t old use g avoid
      exact (active_bounds act).2.2
  obtain ⟨t,fresh,a,ha,p⟩ := Eleven.singleCross e larger new
  refine ⟨t,fun h => fresh (List.mem_append_left _ h),⟨a,ha,p⟩,?_⟩
  intro gate peer cfg hc j r hr s hs pay
  obtain rfl := List.mem_singleton.mp hr
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hs)
  exact (fresh (List.mem_append_right _ (List.mem_filter.mpr
    ⟨p.mem,decide_eq_true ⟨cfg,hc,b,hb,pay⟩⟩))).elim

end MedicalHarness.Unified.LayerCosts.Link
