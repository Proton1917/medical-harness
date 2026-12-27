import MedicalHarness.Unified.LayerCosts.Cases.SevenFacts
import MedicalHarness.Unified.LayerCosts.Cases.SevenApart
import MedicalHarness.Unified.LayerCosts.Cases.SevenOld

/-! 七组各取一条实际律。与旧试验的位置关系由 45 个范围逐项核对。 -/
namespace MedicalHarness.Unified.LayerCosts.Seven
open Global Global.Joint Irredundance Irredundance.Factor Section Section.Outputs DualRoutes
open Scope Scope.Finite SupportPath
open scoped Classical

variable {B : Type} {rs : List (Clause Int B)} {hidden : Val B → Prop}
  {t : Clause Int B} {w : Terms} {h : Int} {d : Lane} {c : Record}
  {m : M409.Assignment rs}

private theorem running (on : On rs (val w) t) (h : Int) :
    contains (ext rs (val (withGoal w h))) t.needs := by
  rw [goal_eq]
  exact fun i hi => ext_mono rs (fun _ a => Or.inl a) i (body.mpr on i hi)

private theorem give (ok : Hole source Replay.consistent (val w) h)
    (mem : t ∈ rs) (out : t.gives = some (.inl h)) (on : On rs (val w) t) :
    Pays source rs (direct w h).range t := by
  refine ⟨mem,?_,running on _,on.1,⟨_,out,.head _,by simp [direct,Arm.range]⟩,
    by simp [direct,Arm.range],by simp [direct,Arm.range]⟩
  change source (val (withGoal w h))
  rw [goal_eq]
  exact ok.2.2.1

private theorem gate (ok : Valid source Replay.consistent d.pair)
    (mem : t ∈ rs) (on : On rs d.pair.left t) (hid : Hidden t) (off : ¬vis t d.pair.bg) :
    Pays source rs d.gate.range t := by
  obtain ⟨z,g⟩ := hid
  refine ⟨mem,?_,running on _,on.1,⟨_,g,.head _,by simp [Lane.gate,Arm.range]⟩,
    ?_,by simp [Lane.gate,Arm.range]⟩
  · change source (val (withGoal d.x d.goal))
    rw [goal_eq]
    exact ok.left.2.2.1
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    obtain ⟨x,m,n⟩ : ∃ i, Sum.inl i ∈ t.needs ∧ ¬d.pair.bg i := by
      simpa only [vis,Classical.not_forall,exists_prop] using off
    exact ⟨x,List.mem_filter.mpr ⟨on.1 _ m,by simpa [Pair.bg,Lane.pair] using n⟩,m⟩

private theorem step (e : Exact rs source Replay.consistent hidden)
    (ok : Valid source Replay.consistent d.pair) (n : Next rs source hidden d.pair t) :
    Pays source rs d.step.range t := by
  obtain ⟨mem,on,y,g,no,z,strong,read⟩ := n
  refine ⟨mem,?_,running on _,on.1,⟨_,g,.head _,?_⟩,by simp [Lane.step,Arm.range],?_⟩
  · change source (val (withGoal d.x d.goal))
    rw [goal_eq]
    exact ok.left.2.2.1
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact no
  · intro a ha
    obtain rfl := List.mem_singleton.mp ha
    intro u hu base ready i hi
    have eq : i = d.goal := List.mem_singleton.mp hi
    subst i
    exact (force_step e mem strong (.inl read) hu base ready).1

private def Used (c : Record) (m : M409.Assignment rs) :=
  ∀ a ∈ c.arms, ∀ t, Pays source rs a.range t → ∃ i, c.permit a i = true ∧ t = m.pick i

private theorem hidden_key (used : Used c m) {a : Arm} (ha : a ∈ c.arms)
    (pay : Pays source rs a.range t) (kind : a.gives = [none]) : t = m.pick c.id := by
  obtain ⟨i,ok,rfl⟩ := used a ha t pay
  simp [Record.permit,kind] at ok
  rw [ok]

private theorem limit_exit (used : Used c m) (ok : Valid source Replay.consistent d.pair)
    (inside : d.Inside c) (use : Exit rs d.pair t)
    (away : (m.pick c.id).gives ≠ some (.inl d.goal)) :
    ∃ i, ((d.goal = c.h ∧ c.left = some i) ∨ (d.goal = c.k ∧ c.right = i)) ∧ t = m.pick i := by
  obtain ⟨mem,g,side⟩ := use
  have a : ∃ w, direct w d.goal ∈ c.arms ∧ Pays source rs (direct w d.goal).range t :=
    side.elim (fun on => ⟨_,inside.1,give ok.left mem g on⟩)
      (fun on => ⟨_,inside.2.1,give ok.right mem g on⟩)
  obtain ⟨w,ha,pay⟩ := a
  obtain ⟨i,yes,rfl⟩ := used _ ha _ pay
  have ne : i ≠ c.id := by rintro rfl; exact away g
  refine ⟨i,?_,rfl⟩
  simp [Record.permit,direct,ne] at yes
  grind

private theorem rigid (used : Used c m) (ok : Valid source Replay.consistent d.pair)
    (inside : d.Inside c) (ne : c.h ≠ c.k) : Rigid rs d.pair (m.pick c.id) := by
  constructor
  · intro t u a b away
    obtain ⟨i,p,rfl⟩ := limit_exit used ok inside a away
    obtain ⟨j,q,rfl⟩ := limit_exit used ok inside b away
    have eq : i = j := by grind
    rw [eq]
  · intro t mem on hid off
    exact hidden_key used inside.2.2 (gate ok mem on hid off) rfl

/-- 两列都各有一个可用的旧显出口时，用共同位置重放两列。
    左列没有独立的旧显出口时，它若不新增，就已经占住了共同位置。 -/
theorem fresh (e : Exact rs source Replay.consistent hidden) (m : M409.Assignment rs)
    (c : Record) (hc : c ∈ entries) :
    ∃ t, t ∉ m.list ∧ ∃ a ∈ c.arms, Pays source rs a.range t := by
  apply Classical.byContradiction
  intro no
  have used : Used c m := by
    intro a ha t pay
    have mem : t ∈ m.list := Classical.byContradiction fun absent =>
      no ⟨t,absent,a,ha,pay⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    exact ⟨i,limit e m c hc a ha i hi pay,rfl⟩
  obtain ⟨p,q,ne,h,k,right,inR,other⟩ := all_fit c hc
  have diff : c.h ≠ c.k := by rw [← h,← k];exact ne
  have r := rigid used right inR diff
  rcases other with ⟨left,inL,extra,incl⟩|⟨hole,visL,none⟩
  · exact incompatible e left right ne incl (rigid used left inL diff) r
      (fun t n => hidden_key used extra (step e left n) rfl)
  · obtain ⟨out,mem,g,on⟩ := e.fire hole.1 hole.2.1 hole.2.2.1
    obtain ⟨i,ok,rfl⟩ := used _ visL _ (give hole mem g on)
    have a : p.goal ≠ c.k := k ▸ ne
    simp [Record.permit,direct,none,a.symm] at ok
    subst i
    obtain ⟨b,yes,_⟩ := force_hidden e right r (by simp [Lane.pair,g,ne])
    simp [g] at yes

/-- 真实七组的选择函数。每一律都在对应范围内，互不重复且未由 409 个旧试验占用。 -/
theorem build (e : Exact rs source Replay.consistent hidden) (m : M409.Assignment rs) :
    ∃ pick : List Arm → Clause Int B, (blocks.map pick).Nodup ∧
      ∀ opts ∈ blocks, pick opts ∉ m.list ∧ ∃ a ∈ opts, Pays source rs a.range (pick opts) := by
  have all (opts : List Arm) :
      ∃ t, opts ∈ blocks → t ∉ m.list ∧ ∃ a ∈ opts, Pays source rs a.range t := by
    by_cases yes : opts ∈ blocks
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp yes
      obtain ⟨t,f⟩ := fresh e m c hc
      exact ⟨t,fun _ => f⟩
    · exact ⟨⟨[],none⟩,fun h => (yes h).elim⟩
  let pick := fun opts => Classical.choose (all opts)
  have chosen := fun opts => Classical.choose_spec (all opts)
  refine ⟨pick,?_,chosen⟩
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp apart)
  intro u v hu hv tests
  obtain ⟨_,a,ma,pa⟩ := chosen u hu
  obtain ⟨_,b,mb,pb⟩ := chosen v hv
  exact separate e (tests _ (List.mem_map_of_mem ma) _ (List.mem_map_of_mem mb)) pa pb

end MedicalHarness.Unified.LayerCosts.Seven
