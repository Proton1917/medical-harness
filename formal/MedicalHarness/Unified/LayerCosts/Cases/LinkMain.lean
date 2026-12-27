import MedicalHarness.Unified.LayerCosts.Cases.LinkSide
import MedicalHarness.Unified.LayerCosts.Cases.AlphaRange
import MedicalHarness.Unified.LayerCosts.Cases.BetaSix

/-! 从真实 409 个试验出发，先并入与其不重叠的入口、面板和双列，
    再由五组的实际范围和各自的位置检查推出合计下界。 -/
namespace MedicalHarness.Unified.LayerCosts.Link
open Global Global.Joint Irredundance Irredundance.Factor Scope Scope.Finite SupportPath

variable {B : Type} {rs xs ys : List (Rule B)} {hidden : Val B → Prop}
    {r : Rule B} {n : Nat} {pick : Nat → Rule B}

def label (m : M409.Assignment rs) (gate peer : Rule B) (i : Nat) : Rule B :=
  if i = 127195 then gate else if i = 27331 then peer else m.pick i

private theorem tag_old (m : M409.Assignment rs) (gate peer : Rule B) :
    ∀ i ∈ M409.ids, label m gate peer i = m.pick i := by
  have fresh : M409.ids.all (fun i => i != 127195 && i != 27331) = true := by decide +kernel
  intro i hi
  have h := List.all_eq_true.mp fresh i hi
  simp at h
  simp [label,h]

private theorem special {q} (mem : q ∈ configs) (same : q.2 = Trio.menu) :
    q.1 = Trio.refined := by
  simp only [configs,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · rfl
  all_goals
    have size := congrArg List.length same
    contradiction

theorem panel_tracks (e : Exact rs source Replay.consistent hidden) (mem : xs ⊆ rs)
    (use : ∀ r ∈ xs, Alpha.Paid rs r ∨ Beta.Paid rs r) : Tracks rs xs pick := by
  intro cfg hc j r hr s hs pay
  obtain ⟨a,m,rfl⟩ := by_index hs
  rcases (test_sides hc m).2 with specialMenu|no
  · have inside : a ∈ Trio.refined := by
      rw [←special hc specialMenu]
      exact List.mem_of_getElem? (i:=j) (by
        obtain ⟨_,len,eq⟩ := List.mem_zipIdx m
        simp at len eq
        exact List.getElem?_eq_some_iff.mpr ⟨len,eq.symm⟩)
    exact ((use r hr).elim (fun h => Trio.noAlpha e h inside pay)
      (fun h => Trio.noBeta e h inside pay)).elim
  · have on := (use r hr).elim Alpha.Paid.on Beta.Paid.global_on
    exact (Scope.separate e no pay (plate_paid e (mem hr) on) rfl).elim

def pairGate : List Arm := (Seven.entries[1]'(by decide)).arms

private theorem gate_unique {u : Seven.Record} (hu : u ∈ Seven.entries) (h : u.id = 27195) :
    u.arms = pairGate := by
  simp only [Seven.entries,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | contradiction

def Selects (rs : List (Rule B)) (m : M409.Assignment rs) (take : List Arm → Rule B) :=
  (Seven.blocks.map take).Nodup ∧ ∀ opts ∈ Seven.blocks,
    take opts ∉ m.list ∧ ∃ a ∈ opts, Pays source rs a.range (take opts)

variable {m : M409.Assignment rs} {take : List Arm → Rule B}

theorem pair_tracks (e : Exact rs source Replay.consistent hidden) (h : Selects rs m take)
    (peer : Rule B) : Tracks rs (Seven.blocks.map take) (label m (take pairGate) peer) := by
  intro cfg hc j r hr s hs pay
  obtain ⟨a,memb,rfl⟩ := by_index hs
  obtain ⟨opts,ho,rfl⟩ := List.mem_map.mp hr
  obtain ⟨b,hb,use⟩ := (h.2 opts ho).2
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ho
  rcases (test_sides hc memb).1 u hu with ⟨same,q⟩|no
  · exact ⟨127195,q,by rw [gate_unique hu same]; rfl⟩
  · exact (Scope.separate e (no b hb) pay use rfl).elim

private theorem offPrivate :
    Seven.blocks.all (fun group => group.all fun a => Private20.far a.model) = true :=
  by decide +kernel

def Existing (rs : List (Rule B)) (m : M409.Assignment rs)
    (take : List Arm → Rule B) (r : Rule B) :=
  r ∈ m.list ∨ Alpha.Paid rs r ∨ Beta.Paid rs r ∨
    r ∈ Seven.blocks.map take ∨ Private20.Own rs r

/-- 这里的合并只用面板的实际触发范围。没有要求所有隐项都依附于某个指定面板。 -/
theorem assemble (e : Exact rs source Replay.consistent hidden) (m : M409.Assignment rs)
    (ac : Taken rs xs n) (outside : ∀ t ∈ xs, t ∉ m.list)
    (alpha : ∀ t ∈ xs, Alpha.Paid rs t) :
    ∃ (kept : List (Rule B)) (take : List Arm → Rule B),
      Taken rs kept (409+n+6+7+20) ∧ Selects rs m take ∧
      (∀ t ∈ kept, Existing rs m take t) ∧
      ∀ peer, Tracks rs kept (label m (take pairGate) peer) := by
  obtain ⟨vs,nd,mem,fresh,six,bs⟩ := Beta.six e m
  obtain ⟨take,pair⟩ : ∃ take, Selects rs m take := Seven.build e m
  obtain ⟨own,private20,away,staff⟩ := Private20.take20 e m
  have ord : Taken rs m.list 409 := by
    refine ⟨m.nodup,?_,by rw [m.size]; exact Nat.le_refl _⟩
    intro r hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    exact m.mem i hi
  have right : Taken rs vs 6 := ⟨nd,mem,six⟩
  have both := ord.append ac (fun r h x => outside r x h)
  have joined : Taken rs (m.list ++ xs ++ vs) (409+n+6) := by
    apply both.append right
    intro r hr h
    rcases List.mem_append.mp hr with a|b
    · exact fresh r h a
    exact (alpha r b).no_beta e (mem h) (bs r h)
  have panel (r) (hr : r ∈ m.list ++ xs ++ vs) (fresh : r ∉ m.list) :
      contains (ext rs (val top)) r.needs := by
    rcases List.mem_append.mp hr with a|a
    · exact (alpha r ((List.mem_append.mp a).resolve_left fresh)).on
    · exact (bs r a).global_on
  have seven : Taken rs (Seven.blocks.map take) 7 := by
    refine ⟨pair.1,?_,by rw [List.length_map,Seven.size.2.1]; exact Nat.le_refl _⟩
    intro r hr
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
    obtain ⟨_,_,h⟩ := (pair.2 u hu).2
    exact h.mem
  have withSeven := joined.append seven (by
    intro r hr hit
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hit
    obtain ⟨a,ha,pay⟩ := (pair.2 u hu).2
    exact Seven.off_top e hu ha pay (panel _ hr (pair.2 u hu).1))
  have all := withSeven.append private20 (by
    intro r hr hit
    rcases List.mem_append.mp hr with old|new
    · exact (staff r hit).exclude_top (panel r old ((staff r hit).exclude_409 m))
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp new
    obtain ⟨a,ha,pay⟩ := (pair.2 u hu).2
    have ok := List.all_eq_true.mp (List.all_eq_true.mp offPrivate u hu) a ha
    exact (staff _ hit).exclude_range pay (Private20.far_ok ok))
  refine ⟨_,take,all,pair,?_,fun peer => ?_⟩
  · intro t ht
    simp only [List.mem_append] at ht
    rcases ht with (((h|h)|h)|h)|h
    · exact .inl h
    · exact .inr (.inl (alpha _ h))
    · exact .inr (.inr (.inl (bs _ h)))
    · exact .inr (.inr (.inr (.inl h)))
    exact .inr (.inr (.inr (.inr (staff _ h))))
  exact ((((probes e m (tag_old m _ peer)).add
    (panel_tracks e ac.member (fun r h => .inl (alpha r h)))).add
    (panel_tracks e mem (fun r h => .inr (bs r h)))).add
    (pair_tracks e pair peer)).add (independent_private staff)

/-- 若尚未选取 27331 的额外位置，其允许名单可重复使用 39106。
    只需它不能直读 35508，重复项不增加已计律数。 -/
theorem lower_with_panel (e : Exact rs source Replay.consistent hidden) (m : M409.Assignment rs)
    (ac : Taken rs xs n) (outside : ∀ t ∈ xs, t ∉ m.list)
    (alpha : ∀ t ∈ xs, Alpha.Paid rs t) : 450+n ≤ rs.length := by
  obtain ⟨kept,take,base,_,_,covered⟩ := assemble e m ac outside alpha
  have no : Sum.inl 35508 ∉ (m.pick 39106).needs := by
    intro read
    have use := (m.paid 39106 (by decide +kernel)).pays.1.1 35508 read
    exact (by decide +kernel : (35508 : Int) ∉ (M409.row 39106).w) use
  have h := phases e m (take pairGate) (m.pick 39106) no (covered _) base.unique base.member
  have := base.size
  omega

theorem lower450 (e : Exact rs source Replay.consistent hidden) : 450 ≤ rs.length := by
  obtain ⟨m⟩ := M409.build e
  exact lower_with_panel (n:=0) (xs:=[]) e m ⟨by simp,by simp,by simp⟩
    (by simp) (by simp)

end MedicalHarness.Unified.LayerCosts.Link
