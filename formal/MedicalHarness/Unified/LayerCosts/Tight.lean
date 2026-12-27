import MedicalHarness.Unified.LayerCosts.Path

/-! 同邻域列组在费用取等时的限制。专属律按实际位置 R 列出，
    其弧型即使相同也不先合并。只在本组内允许使用的律仍由本组支付。 -/
namespace MedicalHarness.Unified.LayerCosts.SupportPath.Tight
open Irredundance
open scoped Classical

variable {I A R : Type} {k : Nat}

/-- 共用升弧在本组能用时，其终点的每一行都能单靠共用弧到达此终点。
    对二行终点，这可以用两个方向的单行入弧给证。 -/
def Complete (shared : List (Edge I A)) (n : Val I) :=
  ∀ u t, Edge.rise u t ∈ shared → sub t n → ∀ i, t i → Reach shared i n t

theorem complete_of_entries {shared : List (Edge I A)} {n : Val I}
    (all : ∀ u t, Edge.rise u t ∈ shared → sub t n → ∀ i, t i →
      Edge.rise (· = i) t ∈ shared) : Complete shared n := by
  intro u t arc le i hi
  have begin : Reach shared i n (· = i) := .first (le i hi)
  by_cases eq : (· = i) = t
  · exact eq ▸ begin
  exact .grow begin (all u t arc le i hi) (fun j h => h.symm ▸ hi) eq le

private theorem every {shared : List (Edge I A)} {n s : Val I} {i j : I}
    (full : Complete shared n) (p : Reach shared i n s) (hj : s j) : Reach shared j n s := by
  induction p with
  | first hi =>
    change j = i at hj
    subst j
    exact .first hi
  | trim _ le _ ih => exact .trim (ih (le _ hj)) le hj
  | grow _ arc _ _ le _ => exact full _ _ arc le _ hj

structure Group (I A R : Type) where
  area : Val I
  shared : List (Edge I A)
  cols : List A
  internal : List R
  exits : A → List R
  start : R → Val I
  finish : R → Val I

def Group.graph (p : Group I A R) (rs : List R) :=
  p.shared ++ rs.map fun r => Edge.rise (p.start r) (p.finish r)

def Group.serves (p : Group I A R) (rs : List R) (y : A) :=
  ∀ i, p.area i → ∃ e ∈ p.exits y, Reach (p.graph rs) i p.area (p.start e)

def Group.cost (p : Group I A R) :=
  p.internal.length + (p.cols.flatMap p.exits).length

variable {p : Group I A R} {rs : List R} {y : A}

private def starts (p : Group I A R) (rs : List R) :=
  ∀ i, p.area i → ∃ r ∈ rs, Reach p.shared i p.area (p.start r)

private theorem enough (bound : CoverBound p.shared p.area k) (all : starts p rs) :
    k ≤ rs.length := by
  rw [←List.length_map (f := p.start)]
  apply bound
  intro i hi
  obtain ⟨r,m,h⟩ := all i hi
  exact ⟨_,List.mem_map.mpr ⟨r,m,rfl⟩,h⟩

/-- 专属升弧或显出口的首步覆盖恰用 k 个位置时，删去任一位置就会失去一行。 -/
private theorem essential (bound : CoverBound p.shared p.area k) (all : starts p rs)
    (len : rs.length ≤ k) {r : R} (m : r ∈ rs) :
    ∃ i, p.area i ∧ Reach p.shared i p.area (p.start r) ∧
      ∀ u ∈ rs.erase r, ¬Reach p.shared i p.area (p.start u) := by
  have lost : ¬starts p (rs.erase r) := by
    intro ok
    have le := enough bound ok
    rw [List.length_erase_of_mem m] at le
    have := List.length_pos_of_mem m
    omega
  obtain ⟨i,hi,no⟩ : ∃ i, p.area i ∧ ¬∃ u ∈ rs.erase r, Reach p.shared i p.area (p.start u) := by
    simpa only [starts,Classical.not_forall,exists_prop] using lost
  obtain ⟨u,mem,hit⟩ := all i hi
  have eq : u = r := Classical.byContradiction fun ne =>
    no ⟨u,(List.mem_erase_of_ne ne).mpr mem,hit⟩
  exact ⟨i,hi,eq ▸ hit,fun a ha h => no ⟨a,ha,h⟩⟩

private theorem cut {s : Val I} {i : I} (path : Reach (p.graph rs) i p.area s) :
    Reach p.shared i p.area s ∨ ∃ r ∈ rs, Reach p.shared i p.area (p.start r) := by
  induction path with
  | first hi => exact .inl (.first hi)
  | trim _ le hj ih => exact ih.imp_left (fun h => .trim h le hj)
  | @grow u t _ arc le ne inc ih =>
    rcases ih with first|done
    · rcases List.mem_append.mp arc with shared|own
      · exact .inl (.grow first shared le ne inc)
      obtain ⟨r,m,e⟩ := List.mem_map.mp own
      exact .inr ⟨r,m,(Edge.rise.inj e).1.symm ▸ first⟩
    exact .inr done

private theorem combined (used : p.serves rs y) : starts p (rs ++ p.exits y) := by
  intro i hi
  obtain ⟨e,m,h⟩ := used i hi
  rcases cut h with path|⟨r,n,first⟩
  · exact ⟨e,List.mem_append.mpr (.inr m),path⟩
  exact ⟨r,List.mem_append.mpr (.inl n),first⟩

/-- 若某列的专属升弧和出口合计不超过 k，它的每个出口都能作首步。
    于是凡是能用该出口的行，都可不经专属升弧到达它，出口本身已足够覆盖。 -/
private theorem exits_alone (bound : CoverBound p.shared p.area k)
    (full : Complete p.shared p.area) (used : p.serves rs y)
    (few : rs.length + (p.exits y).length ≤ k) : k ≤ (p.exits y).length := by
  rw [←List.length_append] at few
  apply enough bound
  intro i hi
  obtain ⟨e,m,path⟩ := used i hi
  obtain ⟨_,_,first,_⟩ :=
    essential bound (combined used) few (List.mem_append.mpr (.inr m))
  exact ⟨e,m,every full first path.inside.1⟩

private theorem total (ys : List A) (out : A → List R) (n : Nat)
    (lb : ∀ y ∈ ys, n ≤ (out y).length) :
    ys.length * n ≤ (ys.flatMap out).length ∧
    ((ys.flatMap out).length ≤ ys.length * n → ∀ y ∈ ys, (out y).length = n) := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    have first := lb y List.mem_cons_self
    obtain ⟨low,ones⟩ := ih fun x h => lb x (List.mem_cons_of_mem _ h)
    rw [List.length_cons,List.flatMap_cons,List.length_append,Nat.succ_mul]
    refine ⟨by omega,?_⟩
    intro le x hx
    rcases List.mem_cons.mp hx with rfl|m
    · omega
    exact ones (by omega) x m

private theorem numbers (bound : CoverBound p.shared p.area k)
    (many : 3 ≤ k) (several : 2 ≤ p.cols.length) (live : ∃ i, p.area i)
    (full : Complete p.shared p.area) (all : ∀ y ∈ p.cols, p.serves p.internal y)
    (budget : p.cost ≤ k + p.cols.length) :
    p.internal.length = k ∧ ∀ y ∈ p.cols, (p.exits y).length = 1 := by
  unfold Group.cost at budget
  have nonzero : 0 < p.internal.length := by
    apply Classical.byContradiction
    intro zero
    have h := (total p.cols p.exits k (by
      intro y hy
      have first := enough bound (combined (all y hy))
      rw [List.length_append] at first
      omega)).1
    have m := Nat.mul_le_mul_right (k-1) several
    rw [Nat.mul_sub p.cols.length,Nat.mul_one] at m
    omega
  have required : k ≤ p.internal.length := by
    apply Classical.byContradiction
    intro small
    have h := (total p.cols p.exits (k - p.internal.length + 1) (by
      intro y hy
      have first := exits_alone bound full (all y hy)
      omega)).1
    rw [Nat.mul_add,Nat.mul_one] at h
    have m := Nat.mul_le_mul_right (k - p.internal.length) several
    omega
  obtain ⟨i,hi⟩ := live
  have count := total p.cols p.exits 1 (by
    intro y hy
    obtain ⟨_,e,_⟩ := all y hy i hi
    exact List.length_pos_of_mem e)
  rw [Nat.mul_one] at count
  exact ⟨by omega,count.2 (by omega)⟩

private theorem whole_exit (live : ∃ i, p.area i) (used : p.serves rs y)
    (one : (p.exits y).length = 1) :
    ∃ e, p.exits y = [e] ∧ p.start e = p.area := by
  obtain ⟨r,eq⟩ := List.length_eq_one_iff.mp one
  have reach (i) (hi : p.area i) : Reach (p.graph rs) i p.area (p.start r) := by
    obtain ⟨e,m,path⟩ := used i hi
    rw [eq,List.mem_singleton] at m
    exact m ▸ path
  obtain ⟨j,hj⟩ := live
  exact ⟨r,eq,funext fun i => propext ⟨(reach j hj).inside.2 i,fun h => (reach i h).inside.1⟩⟩

private theorem at_top (used : p.serves rs y) (unique : ∃ e, p.exits y = [e] ∧ p.start e = p.area)
    {i : I} (hi : p.area i) : Reach (p.graph rs) i p.area p.area := by
  obtain ⟨e,eq,top⟩ := unique
  obtain ⟨r,m,path⟩ := used i hi
  rw [eq,List.mem_singleton] at m
  rw [m,top] at path
  exact path

private theorem no_full (bound : CoverBound p.shared p.area k)
    (many : 3 ≤ k) (full : Complete p.shared p.area) {i : I} :
    ¬Reach p.shared i p.area p.area := by
  intro path
  have one := bound [p.area] (fun _ h => ⟨_,List.mem_cons_self,every full path h⟩)
  simp only [List.length_cons,List.length_nil] at one
  omega

/-- 到达整个邻域的最后一次扩大只可能来自本组专属升弧。 -/
private theorem last_rise (bound : CoverBound p.shared p.area k)
    (many : 3 ≤ k) (full : Complete p.shared p.area) {i : I} {s : Val I}
    (h : Reach (p.graph rs) i p.area s) (top : s = p.area) :
    ∃ r ∈ rs, p.start r i ∧ p.finish r = p.area := by
  induction h with
  | first hi =>
    have path : Reach p.shared i p.area (· = i) := .first hi
    rw [top] at path
    exact (no_full bound many full path).elim
  | trim h le _ ih =>
    subst_vars
    exact ih (funext fun j => propext ⟨h.inside.2 j,le j⟩)
  | grow prev arc _ _ inc _ =>
    rcases List.mem_append.mp arc with common|localArc
    · have atEnd := full _ _ common inc i (top.symm ▸ prev.inside.2 i prev.inside.1)
      rw [top] at atEnd
      exact (no_full bound many full atEnd).elim
    obtain ⟨r,m,eq⟩ := List.mem_map.mp localArc
    obtain ⟨src,dst⟩ := Edge.rise.inj eq
    exact ⟨r,m,src.symm ▸ prev.inside.1,dst.trans top⟩

/-- 取等时，每列恰一个全邻域出口。每条专属升弧都有一行不能用其余专属升弧，
    且终点就是全邻域。任取一列单独取证，也必须用齐全部专属位置。 -/
structure Rigid (p : Group I A R) (k : Nat) : Prop where
  count : p.internal.length = k
  outlet : ∀ y ∈ p.cols, ∃ e, p.exits y = [e] ∧ p.start e = p.area
  first : ∀ i, p.area i → ∃ r ∈ p.internal, Reach p.shared i p.area (p.start r)
  rise : ∀ r ∈ p.internal, sub (p.start r) p.area ∧ p.start r ≠ p.area ∧
    p.finish r = p.area ∧ ∀ i, p.start r i → Reach p.shared i p.area (p.start r)
  witness : ∀ r ∈ p.internal, ∃ i, p.area i ∧ p.start r i ∧
    ∀ s ∈ p.internal.erase r, ¬p.start s i
  necessary : ∀ y ∈ p.cols, ∀ rs ⊆ p.internal, p.serves rs y → p.internal ⊆ rs

theorem rigid (bound : CoverBound p.shared p.area k)
    (many : 3 ≤ k) (several : 2 ≤ p.cols.length) (live : ∃ i, p.area i)
    (full : Complete p.shared p.area) (all : ∀ y ∈ p.cols, p.serves p.internal y)
    (budget : p.cost ≤ k + p.cols.length) : Rigid p k := by
  obtain ⟨count,ones⟩ := numbers bound many several live full all budget
  have exits := fun y hy => whole_exit live (all y hy) (ones y hy)
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil p.cols
    (List.length_pos_iff.mp (show 0 < p.cols.length by omega))
  have atEnd := fun i (hi : p.area i) => at_top (all y hy) (exits y hy) hi
  have begin : starts p p.internal := fun i hi =>
    (cut (atEnd i hi)).resolve_left (no_full bound many full)
  have isolate (r) (m : r ∈ p.internal) :
      ∃ i, p.area i ∧ p.start r i ∧ ∀ s ∈ p.internal.erase r, ¬p.start s i := by
    obtain ⟨i,hi,own,only⟩ := essential bound begin (Nat.le_of_eq count) m
    refine ⟨i,hi,own.inside.1,?_⟩
    intro s mem use
    obtain ⟨_,_,can,_⟩ :=
      essential bound begin (Nat.le_of_eq count) (List.mem_of_mem_erase mem)
    exact only s mem (every full can use)
  have last (r) (m : r ∈ p.internal) (rs : List R) (sublist : rs ⊆ p.internal)
      (reach : ∀ i, p.area i → Reach (p.graph rs) i p.area p.area) :
      r ∈ rs ∧ p.finish r = p.area := by
    obtain ⟨i,hi,_,only⟩ := isolate r m
    obtain ⟨s,mem,atRow,top⟩ := last_rise bound many full (reach i hi) rfl
    have eq : s = r := Classical.byContradiction fun ne =>
      only s ((List.mem_erase_of_ne ne).mpr (sublist mem)) atRow
    subst s
    exact ⟨mem,top⟩
  refine ⟨count,exits,begin,?_,isolate,?_⟩
  · intro r m
    obtain ⟨_,_,p0,_⟩ := essential bound begin (Nat.le_of_eq count) m
    refine ⟨p0.inside.2,?_,(last r m _ (fun _ h => h) atEnd).2,fun _ h => every full p0 h⟩
    intro eq
    rw [eq] at p0
    exact no_full bound many full p0
  intro z hz rs le works r m
  exact (last r m rs le (fun _ hi => at_top works (exits z hz) hi)).1

theorem Rigid.cannot_erase (rig : Rigid p k) {r : R} (m : r ∈ p.internal)
    (hy : y ∈ p.cols) : ¬p.serves (p.internal.erase r) y := by
  intro ok
  obtain ⟨_,_,h,no⟩ := rig.witness r m
  exact no r (rig.necessary y hy _ List.erase_subset ok m) h

/-- 若某列能仅靠满足特定条件的专属律完成，则本组的每条专属律都满足该条件。
    例如某列只选后件缺于本列反模型的实际产生律。 -/
theorem Rigid.transfer (rig : Rigid p k) (hy : y ∈ p.cols) {test : R → Prop}
    (localProof : ∃ rs ⊆ p.internal, p.serves rs y ∧ ∀ r ∈ rs, test r) :
    ∀ r ∈ p.internal, test r := by
  obtain ⟨rs,le,works,ok⟩ := localProof
  exact fun r m => ok r (rig.necessary y hy rs le works m)

end MedicalHarness.Unified.LayerCosts.SupportPath.Tight

/-! 先容许只用单边的共用升弧。按行对选出必须分开的起点，证明取等时
    单边不可能发生，随后才使用同邻域列组的取等定理。 -/
namespace MedicalHarness.Unified.LayerCosts.SupportPath.Tight
open Irredundance

variable {I A R : Type} {k : Nat} {p : Group I A R}

private theorem minimum (bound : CoverBound p.shared p.area k)
    (live : ∃ i, p.area i) (all : ∀ y ∈ p.cols, p.serves p.internal y)
    (multi : 2 ≤ p.cols.length → ∀ i, ¬Reach p.shared i p.area p.area)
    (nonempty : 1 ≤ p.cols.length) :
    (if p.cols.length = 1 then k else k + p.cols.length) ≤ p.cost := by
  unfold Group.cost
  by_cases one : p.cols.length = 1
  · obtain ⟨y,eq⟩ := List.length_eq_one_iff.mp one
    have h := enough bound (combined (all y (by simp [eq])))
    simpa [eq] using h
  rw [if_neg one]
  have two : 2 ≤ p.cols.length := by omega
  obtain ⟨i,hi⟩ := live
  have pos (y) (hy : y ∈ p.cols) : 1 ≤ (p.exits y).length := by
    obtain ⟨_,m,_⟩ := all y hy i hi
    exact List.length_pos_of_mem m
  by_cases unit : ∃ y ∈ p.cols, (p.exits y).length = 1
  · obtain ⟨y,hy,n⟩ := unit
    have full := whole_exit ⟨i,hi⟩ (all y hy) n
    have lb : k ≤ p.internal.length := enough bound fun j hj =>
      (cut (at_top (all y hy) full hj)).resolve_left (multi two j)
    have cnt := (total p.cols p.exits 1 pos).1
    rw [Nat.mul_one] at cnt
    omega
  have extra (y) (hy : y ∈ p.cols) : max 2 (k - p.internal.length) ≤ (p.exits y).length := by
    have h := enough bound (combined (all y hy))
    rw [List.length_append] at h
    have ne : (p.exits y).length ≠ 1 := fun e => unit ⟨y,hy,e⟩
    have := pos y hy
    omega
  have h := (total p.cols p.exits _ extra).1
  have mul := Nat.mul_le_mul_right (max 2 (k - p.internal.length) - 1) two
  rw [Nat.mul_sub p.cols.length,Nat.mul_one] at mul
  omega

namespace Pairs

def arc (a : I × I) : Edge I A := .rise (· = a.1) (fun i => i = a.1 ∨ i = a.2)

variable {arcs : List (I × I)} {i j : I} {n s : Val I}

private theorem link (path : Reach (arcs.map (arc (A := A))) i n s)
    (h : s j) (ne : i ≠ j) : (i,j) ∈ arcs := by
  induction path with
  | first _ => exact (ne h.symm).elim
  | trim _ le _ ih => exact ih (le _ h)
  | grow prev e _ _ _ _ =>
    obtain ⟨⟨a,b⟩,m,eq⟩ := List.mem_map.mp e
    cases eq
    have ia : i = a := prev.inside.1
    subst a
    have jb : j = b := (show j = i ∨ j = b from h).resolve_left (Ne.symm ne)
    exact jb.symm ▸ m

theorem separated (arcs : List (I × I)) (A : Type) (rows : List I) (nd : rows.Nodup)
    (subset : ∀ i ∈ rows, n i)
    (free : ∀ i ∈ rows, ∀ j ∈ rows, i ≠ j → (i,j) ∈ arcs → (j,i) ∉ arcs) :
    CoverBound (arcs.map (arc (A := A))) n rows.length := by
  intro l h
  refine count nd (fun i t => Reach (arcs.map (arc (A := A))) i n t)
    (fun i m => h i (subset i m)) ?_
  intro i a j b t u v
  exact Classical.byContradiction fun ne =>
    free i a j b ne (link u v.inside.1 ne) (link v u.inside.1 (Ne.symm ne))

private theorem small (path : Reach (arcs.map (arc (A := A))) i n s) :
    ∃ a b, ∀ j, s j → j = a ∨ j = b := by
  induction path with
  | first _ => exact ⟨i,i,fun _ h => .inl h⟩
  | trim _ le _ ih =>
    obtain ⟨a,b,h⟩ := ih
    exact ⟨a,b,fun j m => h j (le j m)⟩
  | grow _ h _ _ _ _ =>
    obtain ⟨⟨a,b⟩,_,eq⟩ := List.mem_map.mp h
    cases eq
    exact ⟨a,b,fun _ h => h⟩

theorem no_whole (arcs : List (I × I)) (A : Type) {rows : List I}
    (nd : rows.Nodup) (many : 3 ≤ rows.length) (i : I) :
    ¬Reach (arcs.map (arc (A := A))) i (· ∈ rows) (· ∈ rows) := by
  intro path
  obtain ⟨a,b,loc⟩ := small path
  have h := count (ys := [a,b]) nd Eq
    (fun j m => ⟨j,by simpa using loc j m,rfl⟩)
    (fun _ _ _ _ _ u v => u.trans v.symm)
  simp at h
  omega

theorem complete (arcs : List (I × I)) (A : Type)
    (both : ∀ a ∈ arcs, a.swap ∈ arcs) (n : Val I) :
    Complete (arcs.map (arc (A := A))) n := by
  apply complete_of_entries
  intro u t edge _ i hi
  obtain ⟨⟨a,b⟩,m,eq⟩ := List.mem_map.mp edge
  cases eq
  rcases (show i = a ∨ i = b from hi) with rfl|rfl
  · exact List.mem_map.mpr ⟨_,m,rfl⟩
  refine List.mem_map.mpr ⟨_,both _ m,?_⟩
  simp [arc,or_comm]

end Pairs

namespace Expanded

/-- 第五组是添入的列。每行起点用原有号输入表示。 -/
def area : Fin 5 → List Int
  | 0 => [33827,33830,33831,33832]
  | 1 => [33830,33831,34973,35028]
  | 2 => [33831,34973,38033]
  | 3 => [33830,33831,38720,38721]
  | _ => [33831,34973]

def outputs : Fin 5 → List Int
  | 0 => [-33834,-33833,33825]
  | 1 => [35219,35221]
  | 2 => [38032,38034]
  | 3 => [38719,38722]
  | _ => [36175]

abbrev Arcs := List (Int × Int)
def options : Arcs := [(33830,33831),(33831,33830),(33831,34973),(34973,33831)]

private def choices : Arcs → List Arcs
  | [] => [[]]
  | a :: l => choices l ++ (choices l).map (a :: ·)

private theorem included (l : Arcs) (f : Int × Int → Bool) : l.filter f ∈ choices l := by
  induction l with
  | nil => exact List.mem_cons_self
  | cons a l ih =>
    rw [List.filter_cons,choices]
    split
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,ih,rfl⟩))
    exact List.mem_append.mpr (.inl ih)

def distinctRows (g : Arcs) (c : Fin 5) :=
  if (area c).any (fun j => (33831,j) ∈ g ∧ (j,33831) ∈ g) then
    (area c).erase 33831 else area c

def number (g : Arcs) (c : Fin 5) := (distinctRows g c).length

def localCost (g : Arcs) (c : Fin 5) :=
  if (outputs c).length = 1 then number g c else number g c + (outputs c).length

def sum (f : Fin 5 → Nat) := f 0 + f 1 + f 2 + f 3 + f 4

def RowCheck (g : Arcs) (c : Fin 5) :=
    (area c).Nodup ∧ area c ≠ [] ∧ 1 ≤ (outputs c).length ∧
    (2 ≤ (outputs c).length → 3 ≤ (area c).length) ∧
    (distinctRows g c).Nodup ∧ (∀ i ∈ distinctRows g c, i ∈ area c) ∧
    ∀ i ∈ distinctRows g c, ∀ j ∈ distinctRows g c, i ≠ j → (i,j) ∈ g → (j,i) ∉ g

instance (g : Arcs) (c : Fin 5) : Decidable (RowCheck g c) := by
  unfold RowCheck
  infer_instance

def Check (g : Arcs) :=
  (∀ c, RowCheck g c) ∧
  25 ≤ g.length + sum (localCost g) ∧
  (g.length + sum (localCost g) ≤ 25 →
    (∀ a ∈ g, a.swap ∈ g) ∧ 3 ≤ number g 0 ∧ number g 1 = 3)

instance (g : Arcs) : Decidable (Check g) := by
  unfold Check
  infer_instance

/-- 只核四条共用弧的 16 种选择。选行给出覆盖下界，取等时每条共用弧都有反向。 -/
theorem checked : options.Nodup ∧ ∀ g ∈ choices options, Check g := by decide +kernel

def selected (g : Arcs) := options.filter fun a => decide (a ∈ g)

private theorem retained {g : Arcs} (inside : g ⊆ options) {a : Int × Int} :
    a ∈ selected g ↔ a ∈ g :=
  ⟨fun h => of_decide_eq_true (List.mem_filter.mp h).2,
    fun h => List.mem_filter.mpr ⟨inside h,decide_eq_true h⟩⟩

structure Plan (g : Arcs) (p : Fin 5 → Group Int Int R) : Prop where
  allowed : g ⊆ options
  shape : ∀ c, (p c).area = (· ∈ area c) ∧ (p c).cols = outputs c ∧
    (p c).shared = g.map Pairs.arc
  serves : ∀ c, ∀ y ∈ (p c).cols, (p c).serves (p c).internal y

/-- 共用部分保留实际重数。取等时第一、二组满足刚性，即使专属升弧与共用弧
    的抽象起终点相同，仍须按各自承担的实际律分开计。 -/
theorem optimal {g : Arcs} {p : Fin 5 → Group Int Int R} (ok : Plan g p) :
    25 ≤ g.length + sum (fun c => (p c).cost) ∧
    (g.length + sum (fun c => (p c).cost) ≤ 25 →
      (∀ a ∈ g, a.swap ∈ g) ∧ Rigid (p 0) (number (selected g) 0) ∧ Rigid (p 1) 3) := by
  have valid : Check (selected g) := checked.2 _ (included options _)
  obtain ⟨rules,cost,sharp⟩ := valid
  have width : (selected g).length ≤ g.length :=
    count (List.Nodup.sublist List.filter_sublist checked.1) Eq
      (fun a h => ⟨a,(retained ok.allowed).mp h,rfl⟩) (fun _ _ _ _ _ a b => a.trans b.symm)
  have bound (c) : CoverBound (p c).shared (p c).area (number (selected g) c) := by
    obtain ⟨_,_,_,_,nd,sub,free⟩ := rules c
    rw [(ok.shape c).1,(ok.shape c).2.2]
    apply Pairs.separated g Int _ nd sub
    intro i hi j hj ne a b
    exact free i hi j hj ne ((retained ok.allowed).mpr a) ((retained ok.allowed).mpr b)
  have live (c) : ∃ i, (p c).area i := by
    rw [(ok.shape c).1]
    exact List.exists_mem_of_ne_nil _ (rules c).2.1
  have low (c) : localCost (selected g) c ≤ (p c).cost := by
    obtain ⟨nd,_,many,more,_⟩ := rules c
    unfold localCost
    rw [←(ok.shape c).2.1]
    apply minimum (bound c) (live c) (ok.serves c)
    · rw [(ok.shape c).2.1,(ok.shape c).2.2,(ok.shape c).1]
      exact fun h => Pairs.no_whole g Int nd (more h)
    rw [(ok.shape c).2.1]
    exact many
  have a := low 0
  have b := low 1
  have c := low 2
  have d := low 3
  have e := low 4
  simp only [sum] at cost sharp ⊢
  refine ⟨by omega,?_⟩
  intro eq
  obtain ⟨both,big,n⟩ := sharp (by omega)
  have full : ∀ a ∈ g, a.swap ∈ g := fun u h =>
    (retained ok.allowed).mp (both u ((retained ok.allowed).mpr h))
  have lock (j) (k3 : 3 ≤ number (selected g) j) (two : 2 ≤ (outputs j).length)
      (tight : (p j).cost ≤ localCost (selected g) j) :
      Rigid (p j) (number (selected g) j) := by
    apply rigid (bound j) k3 _ (live j) _ (ok.serves j)
    · rw [(ok.shape j).2.1]
      simpa only [localCost,if_neg (show (outputs j).length ≠ 1 by omega)] using tight
    · rw [(ok.shape j).2.1]
      exact two
    rw [(ok.shape j).2.2]
    exact Pairs.complete g Int full _
  refine ⟨full,lock 0 big (by decide) (by omega),?_⟩
  rw [←n]
  exact lock 1 (by omega) (by decide) (by omega)

end Expanded
end MedicalHarness.Unified.LayerCosts.SupportPath.Tight

/-! 两种背景只换一项。若两块的收费都恰好用完，则只剩一个专属位置；
    它仍须遵守所计路径对启动行数的限制。 -/
namespace MedicalHarness.Unified.LayerCosts.SupportPath.TwoContexts
open Irredundance Irredundance.Factor
open scoped Classical

variable {I A B R : Type}

def Few (s : Val I) := ∃ i j, ∀ k, s k → k = i ∨ k = j

/-- 从两列交集至多两行，知支持超过两行的升弧只供一列。 -/
def Separated (d : Block A I) :=
  ∀ y z, d.col y → d.col z → y ≠ z → Few (meet (d.near y) (d.near z))

def starts : Edge I A → Val I
  | .rise s _ => s
  | .out s _ => s

noncomputable def narrow (g : List (Edge I A)) :=
  g.filter fun a => decide (Few (starts a))

/-- 第一次到达超过两行的支持时，就在这条弧的起点读出唯一可能的列。 -/
noncomputable def shorten (d : Block A I) : Edge I A → Edge I A
  | .out s y => .out s y
  | .rise s t =>
    if Few t then .rise s t
    else if h : ∃ y, d.col y ∧ sub t (d.near y) then .out s (Classical.choose h)
         else .rise s t

variable {d : Block A I} {g : List (Edge I A)} {rs : List (Clause A B)}

theorem short_cover (apart : Separated d) (cover : d.Covers g) :
    d.Covers ((narrow g).map (shorten d)) := by
  let graph := (narrow g).map (shorten d)
  have kept (a : Edge I A) (ha : a ∈ g) (small : Few (starts a)) :
      shorten d a ∈ graph :=
    List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨ha,decide_eq_true small⟩,rfl⟩
  intro y col i cell
  let done := ∃ s, Reach graph i (d.near y) s ∧ Edge.out s y ∈ graph
  have cut {s : Val I} (p : Reach g i (d.near y) s) :
      done ∨ (Reach graph i (d.near y) s ∧ Few s) := by
    induction p with
    | first h => exact .inr ⟨.first h, i,i,fun _ e => .inl e⟩
    | trim _ le here ih =>
      rcases ih with ok|⟨r,l,k,q⟩
      · exact .inl ok
      exact .inr ⟨.trim r le here,l,k,fun j hj => q _ (le j hj)⟩
    | @grow s t _ mem le diff inc ih =>
      rcases ih with ok|⟨r,few⟩
      · exact .inl ok
      have use := kept (.rise s t) mem few
      by_cases small : Few t
      · rw [shorten,if_pos small] at use
        exact .inr ⟨.grow r use le diff inc,small⟩
      have witness : ∃ z, d.col z ∧ sub t (d.near z) := ⟨y,col,inc⟩
      have single : Classical.choose witness = y := by
        apply Classical.byContradiction
        intro ne
        obtain ⟨hz,subz⟩ := Classical.choose_spec witness
        obtain ⟨l,k,q⟩ := apart _ _ hz col ne
        exact small ⟨l,k,fun j hj => q j ⟨subz j hj,inc j hj⟩⟩
      rw [shorten,if_neg small,dif_pos witness,single] at use
      exact .inl ⟨s,r,use⟩
  obtain ⟨s,path,exit⟩ := cover y col i cell
  rcases cut path with ok|⟨p,few⟩
  · exact ok
  exact ⟨s,p,kept (.out s y) exit few⟩

/-- 只计在不超过两行启动、且确实供原路径使用的律。 -/
def Price (d : Block A I) (rs : List (Clause A B)) (r : Clause A B) :=
  Few (d.start rs r) ∧ ∃ a, d.Uses rs r a

noncomputable def tally (p : R → Prop) (pool : List R) :=
  (pool.filter fun r => decide (p r)).length

theorem narrow_cost (w : Network d rs g) (pool : List (Clause A B))
    (all : ∀ r ∈ rs, Price d rs r → r ∈ pool) :
    (narrow g).length ≤ tally (Price d rs) pool := by
  apply count (List.Nodup.sublist List.filter_sublist w.distinct) (fun a r => d.Uses rs r a)
  · intro a ha
    obtain ⟨mem,small⟩ := List.mem_filter.mp ha
    obtain ⟨r,hr,u⟩ := w.actual a mem
    have eq : starts a = d.start rs r := by
      obtain ⟨_,_,z,_,_,_,_,_,rfl,_⟩ := u
      cases z <;> rfl
    have pay : Price d rs r := ⟨eq ▸ of_decide_eq_true small,a,u⟩
    exact ⟨r,List.mem_filter.mpr ⟨all r hr pay,decide_eq_true pay⟩,u⟩
  exact fun _ _ _ _ _ a b => a.unique b

private theorem fills {p : R → Prop} {pool : List R}
    (full : pool.length ≤ tally p pool) : ∀ r ∈ pool, p r := by
  have eq : (pool.filter fun r => decide (p r)) = pool :=
    List.filter_sublist.eq_of_length_le full
  exact fun r h => of_decide_eq_true (List.filter_eq_self.mp eq r h)

/-- 两张表的费用下界相同。可用位置中只换去一个，其余位置和新增位置共用。
    到达总额时，第一张表中不可能在第二张启动的律只能占唯一换出的位置。 -/
theorem sole_position {p q : R → Prop} {a b : R} {pool : List R} {n : Nat}
    (left : n ≤ tally p (a :: pool)) (right : n ≤ tally q (b :: pool))
    (tight : pool.length + 1 ≤ n) :
    p a ∧ q b ∧ (∀ r ∈ pool, p r ∧ q r) ∧ ∀ r ∈ a :: pool, ¬q r → r = a := by
  have l := fills (Nat.le_trans (show (a::pool).length ≤ n from tight) left)
  have t := fills (Nat.le_trans (show (b::pool).length ≤ n from tight) right)
  have both (r) (m : r ∈ pool) := And.intro (l r (List.mem_cons_of_mem _ m))
    (t r (List.mem_cons_of_mem _ m))
  exact ⟨l _ List.mem_cons_self,t _ List.mem_cons_self,both,fun r m no =>
    (List.mem_cons.mp m).resolve_right (fun h => no (both r h).2)⟩

/-- 若必须读取第一条件的行数超过单律覆盖上限，两个对照便迫使联合费用严格增加。 -/
theorem strict_cost {p q : R → Prop} {a b : R} {pool : List R} {n : Nat}
    (left : n ≤ tally p (a :: pool)) (right : n ≤ tally q (b :: pool))
    (obs : List I) (nd : obs.Nodup) (many : 2 < obs.length)
    (fire : R → Val I) (cap : ∀ r, p r → Few (fire r))
    (need : ∀ i ∈ obs, ∃ r ∈ a :: pool, fire r i ∧ ¬q r) :
    n < pool.length + 1 := by
  apply Nat.lt_of_not_ge
  intro tight
  obtain ⟨on,_,_,only⟩ := sole_position left right tight
  obtain ⟨u,v,bound⟩ := cap a on
  have small : obs.length ≤ [u,v].length := by
    apply count nd Eq
    · intro i hi
      obtain ⟨r,m,active,off⟩ := need i hi
      rw [only r m off] at active
      exact ⟨i,by simpa using bound i active,rfl⟩
    exact fun _ _ _ _ _ x y => x.trans y.symm
  exact (Nat.not_le_of_lt many) small

/-- 只查证书列。其他列不会改变实际启动集。 -/
def Matches (d : Block Int Int) :=
  ∀ c ∈ PairBudget.ten, ∀ y ∈ c.cols, d.col y ∧ d.near y = c.area

private theorem two_rows {xs : List Int} (size : xs.length ≤ 2) :
    Few (fun i => i ∈ xs) := by
  match xs with
  | [] => exact ⟨0,0,fun _ h => False.elim (List.not_mem_nil h)⟩
  | [a] => exact ⟨a,a,fun i hi => .inl (List.mem_singleton.mp hi)⟩
  | [a,b] => exact ⟨a,b,fun i hi => by simpa using hi⟩
  | a::b::c::xs => simp at size

/-- 从十列证书取得“只在至多两行启动”的 26 条下界，未限定实际表示的层数及隐项。 -/
theorem ten_cost {d : Block Int Int} {rs : List (Clause Int B)} {g : List (Edge Int Int)}
    (matchRows : Matches d) (w : Network d rs g) (pool : List (Clause Int B))
    (all : ∀ r ∈ rs, Price d rs r → r ∈ pool) :
    26 ≤ tally (Price d rs) pool := by
  have entry : (PairBudget.ten,26) ∈ PairBudget.panels := List.mem_cons_of_mem _ List.mem_cons_self
  have ok : PairBudget.Good PairBudget.ten := (PairBudget.checked _ entry).1
  have one : ∀ c ∈ PairBudget.ten, c.cols.length = 1 := by decide
  let b : Block Int Int := {d with col := fun y => ∃ c ∈ PairBudget.ten, y ∈ c.cols}
  have cov : b.Covers g := by
    rintro y ⟨c,hc,hy⟩
    exact w.covers y (matchRows c hc y hy).1
  have sep : Separated b := by
    rintro y z ⟨c,hc,hy⟩ ⟨e,he,hz⟩ diff
    have ne : c ≠ e := by
      rintro rfl
      obtain ⟨u,eq⟩ := List.length_eq_one_iff.mp (one c hc)
      rw [eq] at hy hz
      exact diff ((List.mem_singleton.mp hy).trans (List.mem_singleton.mp hz).symm)
    obtain ⟨i,j,small⟩ := two_rows ((ok.2 c hc).2.2.2.2.2.1 e he ne).2
    refine ⟨i,j,fun k p => small k (List.mem_filter.mpr ⟨?_,decide_eq_true ?_⟩)⟩
    · exact (congrFun (matchRows c hc y hy).2 k).mp p.1
    · exact (congrFun (matchRows e he z hz).2 k).mp p.2
  have graph : 26 ≤ ((narrow g).map (shorten b)).length :=
    PairBudget.certified entry (short_cover sep cov) fun c hc y hy =>
      ⟨⟨c,hc,hy⟩,(matchRows c hc y hy).2⟩
  rw [List.length_map] at graph
  exact Nat.le_trans graph (narrow_cost w pool all)

/-- 第二种背景的每行都没有指定项，故直接读取该项的律不可能在第二块计费。 -/
theorem cannot_read {r : Clause A B} {x : A}
    (off : ∀ i, ¬d.row i x) (reads : Sum.inl x ∈ r.needs) : ¬ Price d rs r := by
  rintro ⟨_,_,i,y,z,_,_,on,_⟩
  exact off i (show erase (d.row i) y x from on _ reads).1

/-- 乙的两种背景共有二十个旧位置，各另有一个专属位置。只要观测中有三行以上
    必用直接读第一条件的律，合计至少再付六条。五行的原例只用其中三行亦足够。 -/
theorem six_new {d e : Block Int Int} {rs : List (Clause Int B)}
    {g h : List (Edge Int Int)} (first : Matches d) (second : Matches e)
    (left : Network d rs g) (right : Network e rs h)
    (common extra : List (Clause Int B)) (a b : Clause Int B)
    (size : common.length = 20)
    (pays : ∀ r ∈ rs, Price d rs r → r ∈ a :: (common ++ extra))
    (also : ∀ r ∈ rs, Price e rs r → r ∈ b :: (common ++ extra))
    (x : Int) (off : ∀ i, ¬e.row i x) (rows : List Int)
    (nd : rows.Nodup) (many : 2 < rows.length)
    (need : ∀ i ∈ rows, ∃ r ∈ a :: (common ++ extra), d.start rs r i ∧ Sum.inl x ∈ r.needs) :
    6 ≤ extra.length := by
  have cost := strict_cost (ten_cost first left _ pays) (ten_cost second right _ also)
    rows nd many (fun r => d.start rs r) (fun _ h => h.1) (by
      intro i hi
      obtain ⟨r,m,fire,read⟩ := need i hi
      exact ⟨r,m,fire,cannot_read off read⟩)
  rw [List.length_append] at cost
  omega

end MedicalHarness.Unified.LayerCosts.SupportPath.TwoContexts
