import MedicalHarness.Unified.LayerCosts.Cases.AlphaJoint

/-! 每个候选使用自己的实际律作为编号。重复出现的同一律只收一次，
    不同律即使形成同一抽象升弧，也分别保留。 -/
namespace MedicalHarness.Unified.LayerCosts.Alpha
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope.Finite
open Tight Tight.Expanded
open scoped Classical

variable {B : Type} {rs : List (Clause Int B)} {r : Clause Int B}

noncomputable def pool (rs : List (Clause Int B)) :=
  Classical.choose (collect rs (Path alpha rs))

theorem pool_nd (rs : List (Clause Int B)) : (pool rs).Nodup :=
  (Classical.choose_spec (collect rs (Path alpha rs))).1

theorem mem_pool : r ∈ pool rs ↔ r ∈ rs ∧ Path alpha rs r :=
  (Classical.choose_spec (collect rs (Path alpha rs))).2 r

def finish (rs : List (Clause Int B)) (r : Clause Int B) : Val Int :=
  match r.gives with
  | some z => alpha.block.support rs z
  | none => fun _ => False

def Shared (rs : List (Clause Int B)) (r : Clause Int B) :=
  ∃ a ∈ options, Edge.rise (alpha.block.start rs r) (finish rs r) = Pairs.arc (A := Int) a ∧
    ∃ z, r.gives = some (.inr z)

def Owned (rs : List (Clause Int B)) (j : Fin 5) (r : Clause Int B) :=
  (∃ z, r.gives = some (.inr z)) ∧ ¬Shared rs r ∧ sub (finish rs r) (val (area j))

noncomputable def code (rs : List (Clause Int B)) (r : Clause Int B) : Int × Int :=
  if h : Shared rs r then Classical.choose h else (0,0)

noncomputable def arcs (rs : List (Clause Int B)) :=
  ((pool rs).filter fun r => decide (Shared rs r)).map (code rs)

noncomputable def groups (rs : List (Clause Int B)) (j : Fin 5) :
    Group Int Int (Clause Int B) where
  area := val (area j)
  shared := (arcs rs).map Pairs.arc
  cols := outputs j
  internal := (pool rs).filter fun r => decide (Owned rs j r)
  exits y := (pool rs).filter fun r => decide (r.gives = some (.inl y))
  start := alpha.block.start rs
  finish := finish rs

theorem code_ok (h : Shared rs r) : code rs r ∈ options ∧
    Edge.rise (alpha.block.start rs r) (finish rs r) = Pairs.arc (A := Int) (code rs r) := by
  rw [code,dif_pos h]
  exact ⟨(Classical.choose_spec h).1,(Classical.choose_spec h).2.1⟩

theorem internal_iff {j : Fin 5} :
    r ∈ (groups rs j).internal ↔ r ∈ pool rs ∧ Owned rs j r := by
  simp only [groups,List.mem_filter,decide_eq_true_eq]

theorem exits_iff {j : Fin 5} {y : Int} :
    r ∈ (groups rs j).exits y ↔ r ∈ pool rs ∧ r.gives = some (.inl y) := by
  simp only [groups,List.mem_filter,decide_eq_true_eq]

end MedicalHarness.Unified.LayerCosts.Alpha

/-! 单列回溯时只保留在本列反模型中缺失的专属隐后件。
    分组依据实际产生律，不必从抽象升弧反推其唯一来源。 -/
namespace MedicalHarness.Unified.LayerCosts.Alpha
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope.Finite
open Tight Tight.Expanded
open scoped Classical

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {B : Type} {rs : List (Clause Int B)} {r : Clause Int B}
    {hidden : Val B → Prop} {i y : Int} {j : Fin 5} {z : B}

private def column (y : Int) : Block Int Int := {alpha.block with col := (· = y)}

private theorem valid_column (col : alpha.block.col y) :
    (column y).Valid source Replay.consistent :=
  ⟨alpha_valid.rows,fun a h => alpha_valid.gap a ((show a = y from h).symm ▸ col),
   fun a h => alpha_valid.counter a ((show a = y from h).symm ▸ col),
   fun a h => alpha_valid.outside a ((show a = y from h).symm ▸ col),
   fun a h => alpha_valid.shared a ((show a = y from h).symm ▸ col)⟩

private theorem paid_rise (hy : y ∈ outputs j) (mem : r ∈ pool rs)
    (head : r.gives = some (.inr z)) (off : ¬H rs (alpha.block.reject y) z) :
    alpha.block.edge rs r (.inr z) ∈ (arcs rs).map Pairs.arc ∨
      (r ∈ (groups rs j).internal ∧ sub (finish rs r) (groups rs j).area) := by
  by_cases common : Shared rs r
  · apply Or.inl
    have inList : code rs r ∈ arcs rs :=
      List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨mem,decide_eq_true common⟩,rfl⟩
    refine List.mem_map.mpr ⟨_,inList,?_⟩
    rw [←(code_ok common).2]
    simp only [finish,head,Block.edge]
  have le : sub (finish rs r) (val (area j)) := by
    obtain ⟨col,eq⟩ := alpha_shape j y hy
    simp only [finish,head]
    change sub (alpha.block.support rs (.inr z)) (· ∈ area j)
    rw [←eq]
    intro k hk
    exact Classical.byContradiction fun n =>
      off (h_mono rs (alpha_valid.outside y col k n) z hk)
  exact .inr ⟨internal_iff.mpr ⟨mem,⟨z,head⟩,common,le⟩,le⟩

private theorem remove_exits {g : List (Edge Int Int)} {l : List (Clause Int B)} {n s : Val Int}
    (f : Clause Int B → Val Int)
    (p : Reach (g ++ l.map (fun t => Edge.out (f t) y)) i n s) :
    Reach g i n s := by
  induction p with
  | first hi => exact .first hi
  | trim _ subT hi ih => exact .trim ih subT hi
  | grow _ arc le ne inside ih =>
    refine .grow ih ((List.mem_append.mp arc).resolve_right ?_) le ne inside
    intro m
    obtain ⟨_,_,e⟩ := List.mem_map.mp m
    cases e

private theorem in_graph {l : List (Clause Int B)} {s : Val Int} :
    Edge.out s y ∉ (groups rs j).graph l := by
  intro h
  rcases List.mem_append.mp h with a|b
  · obtain ⟨_,_,eq⟩ := List.mem_map.mp a
    cases eq
  obtain ⟨_,_,eq⟩ := List.mem_map.mp b
  cases eq

theorem group_serves (e : Exact rs source Replay.consistent hidden)
    (j : Fin 5) (y : Int) (hy : y ∈ outputs j) (l : List (Clause Int B))
    (keep : ∀ r ∈ (groups rs j).internal, ∀ z, r.gives = some (.inr z) →
      ¬H rs (alpha.block.reject y) z → r ∈ l) :
    (groups rs j).serves l y := by
  obtain ⟨col,eq⟩ := alpha_shape j y hy
  let q := groups rs j
  let outs := (q.exits y).map fun t => Edge.out (q.start t) y
  have cover : (column y).Covers (q.graph l ++ outs) := by
    apply paths e (valid_column col)
    intro t mem a used
    obtain ⟨k,w,x,hw,cell,on,head,off,edge,kind⟩ := used
    have same : w = y := hw
    subst w
    have m : t ∈ pool rs := mem_pool.mpr
      ⟨mem,a,k,y,x,col,cell,on,head,off,edge,kind⟩
    rw [←edge]
    cases x with
    | inl x =>
      have xy : x = y := kind
      subst x
      exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨t,exits_iff.mpr ⟨m,head⟩,rfl⟩))
    | inr b =>
      apply List.mem_append.mpr
      apply Or.inl
      apply List.mem_append.mpr
      rcases paid_rise hy m head off with common|⟨own,_⟩
      · exact .inl common
      refine .inr (List.mem_map.mpr ⟨t,keep t own b head off,?_⟩)
      change Edge.rise (alpha.block.start rs t) (finish rs t) =
        alpha.block.edge rs t (.inr b)
      simp only [finish,head,Block.edge]
  intro k hk
  have near : (column y).near y = q.area := eq
  obtain ⟨s,path,out⟩ := cover y rfl k (show (column y).near y k from near.symm ▸ hk)
  obtain ⟨r,m,edge⟩ := List.mem_map.mp ((List.mem_append.mp out).resolve_left in_graph)
  have same : q.start r = s := (Edge.out.inj edge).1
  rw [near,←same] at path
  exact ⟨r,m,remove_exits q.start path⟩

theorem plan (e : Exact rs source Replay.consistent hidden) : Plan (arcs rs) (groups rs) := by
  refine ⟨?_,fun _ => ⟨rfl,rfl,rfl⟩,?_⟩
  · intro a m
    obtain ⟨r,h,rfl⟩ := List.mem_map.mp m
    exact (code_ok (of_decide_eq_true (List.mem_filter.mp h).2)).1
  exact fun j y hy => group_serves e j y hy _ (fun _ m _ _ _ => m)

theorem out_slot (t : Clause Int B) (mem : t ∈ rs) (path : Path alpha rs t)
    (head : t.gives = some (.inl 33825)) : ∃ a ∈ (groups rs 0).exits 33825, id a = t :=
  ⟨t,exits_iff.mpr ⟨mem_pool.mpr ⟨mem,path⟩,head⟩,rfl⟩

theorem rise_slot (t : Clause Int B) (mem : t ∈ rs) (path : Path alpha rs t)
    (z : B) (head : t.gives = some (.inr z)) :
    Hidden.Slot alpha.block rs id (arcs rs) (groups rs) t z := by
  have m := mem_pool.mpr ⟨mem,path⟩
  obtain ⟨_,_,y,_,col,_,_,h,off,_⟩ := path
  obtain rfl := Option.some.inj (h.symm.trans head)
  have all : ∀ y ∈ alpha.targets, ∃ j, y ∈ outputs j := by decide +kernel
  obtain ⟨j,hy⟩ := all y col
  rcases paid_rise hy m head off with common|⟨own,le⟩
  · exact .inl common
  refine .inr ⟨j,t,own,rfl,?_,le⟩
  change alpha.block.edge rs t (.inr z) = Edge.rise (alpha.block.start rs t) (finish rs t)
  simp only [finish,head,Block.edge]

end MedicalHarness.Unified.LayerCosts.Alpha

/-! 甲的共用升弧、各组专属升弧和显出口，按不同实际律计费。 -/
namespace MedicalHarness.Unified.LayerCosts.Alpha
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope.Finite
open Tight Tight.Expanded
open scoped Classical

variable {B : Type} {rs : List (Clause Int B)} {r : Clause Int B} {hidden : Val B → Prop}

/-- 两个不同列组的交集若同时含两行，就恰是 BC 或 CE。
    两种方向分别核验。 -/
private theorem crossing : ∀ j k : Fin 5, j ≠ k →
    ∀ i ∈ area j, i ∈ area k → ∀ h ∈ area j, h ∈ area k → i ≠ h →
    (i,h) ∈ options ∧ ∀ x ∈ area j, x ∈ area k → x = i ∨ x = h := by
  decide +kernel

private theorem pair_arc {s t : Val Int} {j k : Fin 5} (diff : j ≠ k)
    (live : ∃ i, s i) (le : sub s t) (more : s ≠ t)
    (a : sub t (val (area j))) (b : sub t (val (area k))) :
    ∃ u ∈ options, Edge.rise (A := Int) s t = Pairs.arc u := by
  obtain ⟨i,hi⟩ := live
  have extra : ∃ x, t x ∧ ¬s x := by
    apply Classical.byContradiction
    intro none
    exact more (funext fun x => propext ⟨le x,fun m => Classical.byContradiction fun n =>
      none ⟨x,m,n⟩⟩)
  obtain ⟨h,th,off⟩ := extra
  have ti := le i hi
  obtain ⟨choice,either⟩ := crossing j k diff i (a _ ti) (b _ ti) h (a _ th) (b _ th)
    (fun eq => off (eq ▸ hi))
  have both (x) (m : t x) := either x (a _ m) (b _ m)
  have first : s = (· = i) := by
    funext x
    exact propext ⟨fun m => (both x (le x m)).resolve_right (fun eq => off (eq ▸ m)),
      fun eq => eq.symm ▸ hi⟩
  have second : t = (fun x => x = i ∨ x = h) := by
    funext x
    exact propext ⟨both x,fun m => m.elim (fun eq => eq.symm ▸ ti) (fun eq => eq.symm ▸ th)⟩
  exact ⟨(i,h),choice,by rw [first,second]; rfl⟩

private inductive Place where
  | shared
  | internal (j : Fin 5)
  | outlet (y : Int)
  deriving DecidableEq

private def seats (j : Fin 5) := Place.internal j :: (outputs j).map Place.outlet
private def places := Place.shared :: [0,1,2,3,4].flatMap seats

private theorem place_once : places.Nodup := by decide +kernel

private theorem counted {X Y : Type} (xs : List X) (f : X → List Y)
    (nd : xs.Nodup) (each : ∀ x, (f x).Nodup)
    (same : ∀ a b t, t ∈ f a → t ∈ f b → a = b) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨each a,ih rest,?_⟩
    rintro t ht _ h rfl
    obtain ⟨b,hb,m⟩ := List.mem_flatMap.mp h
    exact fresh ((same a b t ht m).symm ▸ hb)

private theorem amount {R : Type} (p : Fin 5 → Group Int Int R)
    (g : Arcs) (f : Place → List R)
    (common : (f .shared).length = g.length)
    (inner : ∀ j, f (.internal j) = (p j).internal)
    (last : ∀ j y, f (.outlet y) = (p j).exits y)
    (cols : ∀ j, (p j).cols = outputs j) :
    (places.flatMap f).length = g.length + sum (fun j => (p j).cost) := by
  have each (j : Fin 5) : ((seats j).flatMap f).length = (p j).cost := by
    rw [seats,List.flatMap_cons,List.length_append,List.flatMap_map,inner,Group.cost,cols]
    have eq : (fun y => f (.outlet y)) = (p j).exits := funext (last j)
    rw [eq]
  rw [places,List.flatMap_cons,List.length_append,common]
  simp only [List.flatMap_cons,List.flatMap_nil,List.flatMap_append,List.length_append,
    List.length_nil,each,sum,Nat.add_zero,Nat.add_assoc]

/-- 若一条隐律的终点同时归入两组，则严格上升只能从单行到两行，
    必属于共用部分。这排除了两个专属位置重复收费。 -/
theorem owned_unique (e : Exact rs source Replay.consistent hidden) (mem : r ∈ rs)
    (path : Path alpha rs r) {j k : Fin 5} (a : Owned rs j r) (b : Owned rs k r) : j = k := by
  apply Classical.byContradiction
  intro diff
  obtain ⟨z,head⟩ := a.1
  obtain ⟨_,i,_,w,_,_,on,h,_,_,strict⟩ := path
  rw [Option.some.inj (h.symm.trans head)] at strict
  have fire : alpha.block.start rs r i :=
    fun x hx => ext_mono rs (fun _ m => m.1) x (on x hx)
  have inc : sub (alpha.block.start rs r) (alpha.block.support rs (.inr z)) := by
    intro t use
    obtain ⟨x,g,got⟩ := e.model (alpha_valid.rows t) r mem use
    exact Option.some.inj (g.symm.trans head) ▸ got
  have eq : finish rs r = alpha.block.support rs (.inr z) := by simp [finish,head]
  obtain ⟨u,hu,edge⟩ := pair_arc diff ⟨i,fire⟩ inc strict (eq ▸ a.2.2) (eq ▸ b.2.2)
  exact a.2.1 ⟨u,hu,by rw [eq]; exact edge,z,head⟩

private def charge (rs : List (Clause Int B)) : Place → Clause Int B → Prop
  | .shared => Shared rs
  | .internal j => Owned rs j
  | .outlet y => fun r => r.gives = some (.inl y)

private theorem only_one (e : Exact rs source Replay.consistent hidden)
    (mem : r ∈ rs) (path : Path alpha rs r)
    {u v : Place} (a : charge rs u r) (b : charge rs v r) : u = v := by
  have conflict {y : Int} (h : r.gives = some (.inl y)) (k : ∃ z, r.gives = some (.inr z)) : False := by
    obtain ⟨_,m⟩ := k
    cases Option.some.inj (h.symm.trans m)
  have hiddenOf (s : Shared rs r) : ∃ z, r.gives = some (.inr z) := by
    obtain ⟨_,_,_,h⟩ := s
    exact h
  cases u <;> cases v <;> simp only [charge] at a b
  · rfl
  · exact (b.2.1 a).elim
  · exact (conflict b (hiddenOf a)).elim
  · exact (a.2.1 b).elim
  · exact congrArg Place.internal (owned_unique e mem path a b)
  · exact (conflict b a.1).elim
  · exact (conflict a (hiddenOf b)).elim
  · exact (conflict a b.1).elim
  · exact congrArg Place.outlet (Sum.inl.inj (Option.some.inj (a.symm.trans b)))

private noncomputable def billed (rs : List (Clause Int B)) : Place → List (Clause Int B)
  | .shared => (pool rs).filter fun t => decide (Shared rs t)
  | .internal j => (groups rs j).internal
  | .outlet y => (groups rs 0).exits y

private theorem billed_iff {x : Place} :
    r ∈ billed rs x ↔ r ∈ pool rs ∧ charge rs x r := by
  cases x with
  | shared => simp only [billed,List.mem_filter,decide_eq_true_eq,charge]
  | internal j => exact internal_iff
  | outlet y => exact exits_iff

/-- 共用弧在映射到有序行对之前按实际产生律计数。两条不同的律
    即使给出同一行对，仍各占一个位置。 -/
theorem book_cost (e : Exact rs source Replay.consistent hidden) :
    ∀ l : List (Clause Int B), l.Nodup → (∀ t ∈ rs, Path alpha rs t → t ∈ l) →
      (arcs rs).length + sum (fun j => (groups rs j).cost) ≤ l.length := by
  intro l _ cover
  have each (x) : (billed rs x).Nodup := by
    cases x <;> exact List.Nodup.sublist List.filter_sublist (pool_nd rs)
  have unique : (places.flatMap (billed rs)).Nodup := by
    apply counted places (billed rs) place_once each
    intro a b t ha hb
    obtain ⟨hx,ca⟩ := billed_iff.mp ha
    obtain ⟨mem,path⟩ := mem_pool.mp hx
    exact only_one e mem path ca (billed_iff.mp hb).2
  have total := amount (groups rs) (arcs rs) (billed rs)
    (by rw [arcs,List.length_map]; rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
  rw [←total]
  apply count unique Eq
  · intro t h
    obtain ⟨_,_,paid⟩ := List.mem_flatMap.mp h
    obtain ⟨mem,path⟩ := mem_pool.mp (billed_iff.mp paid).1
    exact ⟨t,cover t mem path,rfl⟩
  exact fun _ _ _ _ _ a b => a.trans b.symm

end MedicalHarness.Unified.LayerCosts.Alpha

/-! 甲组的负列。只保留给出该列反模型缺失隐项的实际位置，同一隐项的
    不同产生律仍按各自位置处理。没有给未知候选指定隐项编号。 -/
namespace MedicalHarness.Unified.LayerCosts.Alpha
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope.Finite
open Tight Tight.Expanded
open scoped Classical

variable {B : Type} {rs : List (Clause Int B)} {hidden : Val B → Prop}

/-- 从第零组中选取可供 −33833 使用的专属律。
    保留依据检验原律的唯一后件，不以另一条律在抽象图中给出相同升弧代替。 -/
private theorem select_negative {R : Type} (law : R → Clause Int B)
    (p : Fin 5 → Group Int Int R)
    (serve : ∀ l : List R, (∀ a ∈ (p 0).internal, ∀ z,
      (law a).gives = some (.inr z) → ¬H rs (alpha.block.reject (-33833)) z → a ∈ l) →
      (p 0).serves l (-33833)) : Hidden.Negative alpha.block rs law p := by
  let good (a : R) := ∃ z, (law a).gives = some (.inr z) ∧
    ¬H rs (alpha.block.reject (-33833)) z
  let l := (p 0).internal.filter fun a => decide (good a)
  refine ⟨l,List.filter_sublist.subset,serve l ?_,?_⟩
  · intro a m z head missing
    exact List.mem_filter.mpr ⟨m,decide_eq_true (show good a from ⟨z,head,missing⟩)⟩
  · intro a h z head
    obtain ⟨w,e,absent⟩ : good a := of_decide_eq_true (List.mem_filter.mp h).2
    obtain rfl := Sum.inr.inj (Option.some.inj (e.symm.trans head))
    exact absent

/-- −33833 在甲组的实际邻域为 A、B、C、D。按列构造路径时只需核对本列。 -/
theorem minus_rows : alpha.block.col (-33833) ∧
    alpha.block.near (-33833) = val [33827,33830,33831,33832] :=
  alpha_shape 0 (-33833) (by decide)

/-- 在该列的反模型上已经成立的隐项不借给该列的专属部分。 -/
theorem book_minus (e : Exact rs source Replay.consistent hidden) :
    Hidden.Negative alpha.block rs id (groups rs) :=
  select_negative id (groups rs) (group_serves e 0 (-33833) (by decide))

end MedicalHarness.Unified.LayerCosts.Alpha

/-! 五组实际律同时满足逐列覆盖、费用上界和负列反模型约束。 -/
namespace MedicalHarness.Unified.LayerCosts.Alpha
open Global Irredundance Irredundance.Factor Scope.Finite

theorem book {B : Type} {rs : List (Clause Int B)} {hidden : Val B → Prop}
    (e : Exact rs source Replay.consistent hidden) :
    Book rs id (arcs rs) (groups rs) :=
  ⟨plan e,book_cost e,fun _ _ => rfl,book_minus e⟩

end MedicalHarness.Unified.LayerCosts.Alpha
