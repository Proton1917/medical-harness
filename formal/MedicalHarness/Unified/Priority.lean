import MedicalHarness.Global.Moisture
import MedicalHarness.Studies.Conflict
import MedicalHarness.Studies.WBPassagesAutumn
import MedicalHarness.Studies.SH06C
import MedicalHarness.Studies.JG01B

/-! 有条件的规则撤回。区分候选、仍有依据的判断、最终判断和实际履行。
    边只代表本次对特定依据的优先作用，不自动传递。 -/
namespace MedicalHarness.Unified.Priority
open Global Studies.Conflict
variable {I : Type}

structure Graph (I : Type) where
  active : I → Prop
  defeats : I → I → Prop

/-- 可撤回项的稳定选择。直接有效的上位依据排除下位依据。
    永久有效的要求在选择之外另行检验。 -/
def Stable (g : Graph I) (w : I → Prop) :=
  ∀ i, w i ↔ g.active i ∧ ∀ j, g.defeats j i → ¬w j

/-- 各项分述的局部版本。保留了谁原本可用，谁被谁压下。 -/
def Local (g : Graph I) (w : I → Prop) :=
  (∀ i, w i → g.active i) ∧
  (∀ j i, g.defeats j i → w j → ¬w i) ∧
  ∀ i, g.active i → ¬w i → ∃ j, w j ∧ g.defeats j i

theorem recover (g : Graph I) (w : I → Prop) : Stable g w ↔ Local g w := by
  constructor
  · intro h
    refine ⟨fun i y => ((h i).mp y).1,fun j i e y z => ((h i).mp z).2 j e y,?_⟩
    intro i a no
    exact Classical.byContradiction fun k => no ((h i).mpr ⟨a,fun j d y => k ⟨j,y,d⟩⟩)
  · rintro ⟨act,sep,why⟩ i
    refine ⟨fun y => ⟨act i y,fun j e z => sep j i e z y⟩,?_⟩
    rintro ⟨a,none⟩
    apply Classical.byContradiction
    intro no
    obtain ⟨j,y,e⟩ := why i a no
    exact none j e y

namespace Finite

/-- 只要求列全，不按列表中的重复项计解数。 -/
structure Table (I : Type) where
  keys : List I
  full : ∀ i, i ∈ keys
  enabled : I → Bool
  edge : I → I → Bool

def graph (t : Table I) : Graph I := ⟨fun i => t.enabled i,fun j i => t.edge j i⟩

variable [DecidableEq I]

def accepts (t : Table I) (xs : List I) :=
  t.keys.all fun i => xs.contains i ==
    (t.enabled i && t.keys.all fun j => !t.edge j i || !xs.contains j)

def solutions (t : Table I) := (subsets t.keys).filter (accepts t)

theorem accepts_iff (t : Table I) (xs : List I) :
    accepts t xs ↔ Stable (graph t) (fun i => i ∈ xs) := by
  simp only [accepts,List.all_eq_true,t.full,true_implies,beq_iff_eq,Stable,graph]
  apply forall_congr'
  intro i
  rw [Bool.eq_iff_iff]
  simp [List.all_eq_true,t.full]
  grind

/-- 只要保留整份选择，任何附加限制、联合问题及反事实对照均可复用此式。 -/
theorem complete (t : Table I) (w : I → Prop) :
    Stable (graph t) w ↔ ∃ xs ∈ solutions t, w = (fun i => i ∈ xs) := by
  classical
  constructor
  · intro h
    let xs := t.keys.filter (fun i => decide (w i))
    have eq : w = (fun i => i ∈ xs) := by
      funext i
      simp [xs,t.full]
    refine ⟨xs,List.mem_filter.mpr ⟨subsets_cover _ _,(accepts_iff _ _).mpr ?_⟩,eq⟩
    exact eq ▸ h
  · rintro ⟨xs,m,rfl⟩
    exact (accepts_iff _ _).mp (List.mem_filter.mp m).2

def existsB (t : Table I) := !(solutions t).isEmpty

def uniqueB (t : Table I) :=
  existsB t && (solutions t).all fun x => (solutions t).all fun y =>
    t.keys.all fun i => x.contains i == y.contains i

theorem exists_iff (t : Table I) : existsB t ↔ Possible (Stable (graph t)) := by
  have aux : Possible (Stable (graph t)) ↔ ∃ x, x ∈ solutions t := by
    constructor
    · rintro ⟨w,h⟩
      obtain ⟨x,m,_⟩ := (complete _ _).mp h
      exact ⟨x,m⟩
    · rintro ⟨x,m⟩
      exact ⟨_,(complete _ _).mpr ⟨x,m,rfl⟩⟩
  rw [aux]
  unfold existsB
  cases solutions t <;> simp

theorem unique_iff (t : Table I) :
    uniqueB t ↔ Possible (Stable (graph t)) ∧ ∀ w v,
      Stable (graph t) w → Stable (graph t) v → w = v := by
  simp only [uniqueB,Bool.and_eq_true,exists_iff,List.all_eq_true,beq_iff_eq,t.full,true_implies]
  apply and_congr_right
  intro _
  constructor
  · intro h w v a b
    obtain ⟨x,p,rfl⟩ := (complete _ _).mp a
    obtain ⟨y,q,rfl⟩ := (complete _ _).mp b
    funext i
    exact propext (by simpa using (Bool.eq_iff_iff.mp (h x p y q i)))
  · intro h x p y q i
    have eq := h _ _ ((complete _ _).mpr ⟨x,p,rfl⟩) ((complete _ _).mpr ⟨y,q,rfl⟩)
    rw [Bool.eq_iff_iff]
    simpa using Iff.of_eq (congrFun eq i)

end Finite

/-- 从 i 逆查有 n 条边的活动依据链。允许重复节点，不能把有环当作穷尽。 -/
def Path (g : Graph I) : Nat → I → Prop
  | 0,i => g.active i
  | n+1,i => g.active i ∧ ∃ j, g.defeats j i ∧ Path g n j

theorem shorter (g : Graph I) (n : Nat) (i : I) : Path g (n+1) i → Path g n i := by
  induction n generalizing i with
  | zero => exact And.left
  | succ n ih =>
    rintro ⟨a,j,e,p⟩
    exact ⟨a,j,e,ih j p⟩

/-- 每条递归分支到达截断深度时，可自行取任意活动项。 -/
def Trace (g : Graph I) : Nat → I → Prop → Prop
  | 0,i,value => value → g.active i
  | n+1,i,value => ∃ choices : I → Prop,
      (∀ j, g.defeats j i → Trace g n j (choices j)) ∧
      (value ↔ g.active i ∧ ∀ j, g.defeats j i → ¬choices j)

def unfoldAt (g : Graph I) : Nat → I → Prop
  | 0,_ => False
  | n+1,i => g.active i ∧ ∀ j, g.defeats j i → ¬unfoldAt g n j

theorem trace_canonical (g : Graph I) (n : Nat) (i : I) : Trace g n i (unfoldAt g n i) := by
  induction n generalizing i with
  | zero => exact False.elim
  | succ n ih => exact ⟨_,fun j _ => ih j,Iff.rfl⟩

theorem all_paths {g : Graph I} {n : Nat} {i : I} (cut : ¬Path g n i)
    {v : Prop} (path : Trace g n i v) : v ↔ unfoldAt g n i := by
  induction n generalizing i v with
  | zero => exact ⟨fun h => cut (path h),False.elim⟩
  | succ n ih =>
    obtain ⟨q,t,e⟩ := path
    rw [e,unfoldAt]
    apply and_congr_right
    intro a
    apply forall_congr'
    intro j
    apply imp_congr_right
    intro h
    exact not_congr (ih (fun k => cut ⟨a,j,h,k⟩) (t j h))

theorem trace_stable {g : Graph I} {w : I → Prop} (ok : Stable g w) (n : Nat) (i : I) :
    Trace g n i (w i) := by
  induction n generalizing i with
  | zero => exact fun h => ((ok i).mp h).1
  | succ n ih => exact ⟨w,fun j _ => ih j,ok i⟩

/-- 无任意长活动链足以保证存在且唯一。反向一般不成立。 -/
theorem bounded_unique {g : Graph I} {n : Nat} (bound : ∀ i, ¬Path g n i) :
    Stable g (unfoldAt g n) ∧ ∀ w, Stable g w → w = unfoldAt g n := by
  constructor
  · intro i
    suffices ∀ (k : Nat) (x : I), Trace g k x (unfoldAt g (k+1) x) from
      (all_paths (bound i) (this n i)).symm
    intro k
    induction k with
    | zero => exact fun _ => And.left
    | succ k ih => exact fun _ => ⟨_,fun y _ => ih y,Iff.rfl⟩
  · intro w ok
    exact funext fun i => propext (all_paths (bound i) (trace_stable ok n i))

namespace Finite

def pathB (t : Table I) : Nat → I → Bool
  | 0,i => t.enabled i
  | n+1,i => t.enabled i && t.keys.any (fun j => t.edge j i && pathB t n j)

theorem path_iff (t : Table I) (n : Nat) (i : I) : pathB t n i ↔ Path (graph t) n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [Path,pathB,List.any_eq_true,t.full,ih,graph]

def pending (t : Table I) (n : Nat) := t.keys.filter (pathB t n)

theorem pending_iff (t : Table I) (n : Nat) (i : I) :
    i ∈ pending t n ↔ Path (graph t) n i := by simp [pending,t.full,path_iff]

theorem decline (t : Table I) (n : Nat) : (pending t (n+1)).Sublist (pending t n) := by
  have keep : (pending t n).filter (pathB t (n+1)) = pending t (n+1) := by
    unfold pending
    rw [List.filter_filter]
    congr 1
    funext i
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true,path_iff]
    exact ⟨And.left,fun h => ⟨h,shorter _ _ _ h⟩⟩
  exact keep ▸ (List.filter_sublist (p := pathB t (n+1)) (l := pending t n))

theorem persistent (t : Table I) {n : Nat} (stuck : pending t (n+1) = pending t n)
    (m : Nat) (i : I) : i ∈ pending t n → Path (graph t) m i := by
  induction m generalizing i with
  | zero =>
    intro k
    have a := (pending_iff t (n+1) i).mp (stuck.symm ▸ k)
    exact a.1
  | succ m ih =>
    intro k
    obtain ⟨a,j,e,p⟩ := (pending_iff t (n+1) i).mp (stuck.symm ▸ k)
    exact ⟨a,j,e,ih j ((pending_iff _ _ _).mpr p)⟩

theorem size_drop (t : Table I) (finite : ∃ m, ∀ i, ¬Path (graph t) m i)
    (n : Nat) (i : I) (yes : i ∈ pending t n) :
    (pending t n).length + n ≤ t.keys.length := by
  induction n with
  | zero => exact List.length_filter_le _ _
  | succ n ih =>
    have sub := decline t n
    have le := ih (sub.subset yes)
    have lt : (pending t (n+1)).length < (pending t n).length := by
      apply Nat.lt_of_le_of_ne sub.length_le
      obtain ⟨m,h⟩ := finite
      exact fun eq => h i (persistent t (sub.eq_of_length eq) m i (sub.subset yes))
    omega

def boundedB (t : Table I) := (pending t t.keys.length).isEmpty

theorem bounded_iff (t : Table I) :
    boundedB t ↔ ∃ m, ∀ i, ¬Path (graph t) m i := by
  simp only [boundedB,List.isEmpty_iff]
  constructor
  · exact fun h => ⟨t.keys.length,fun i k => by
      have x := (pending_iff _ _ _).mpr k
      rw [h] at x
      contradiction⟩
  · intro h
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i y
    have le := size_drop t h _ i y
    have pos := List.length_pos_of_mem y
    omega

end Finite

/-- 上界代表至少一种分支选择能保留，下界代表所有选择都保留。
    每向上一步，高位的上界决定低位的下界，反之亦然。 -/
def step (g : Graph I) (w : I → Prop) (i : I) :=
  g.active i ∧ ∀ j, g.defeats j i → ¬w j

def bounds (g : Graph I) : Nat → (I → Prop) × (I → Prop)
  | 0 => (fun _ => False,g.active)
  | n+1 => (step g (bounds g n).2,step g (bounds g n).1)

theorem trace_bounds (g : Graph I) (n : Nat) (i : I) (v : Prop) :
    Trace g n i v ↔ ((bounds g n).1 i → v) ∧ (v → (bounds g n).2 i) := by
  induction n generalizing i v with
  | zero => exact ⟨fun h => ⟨False.elim,h⟩,And.right⟩
  | succ n ih =>
    constructor
    · rintro ⟨w,ok,e⟩
      exact ⟨fun l => e.mpr ⟨l.1,fun j d x => l.2 j d (((ih _ _).mp (ok j d)).2 x)⟩,
        fun x => ⟨(e.mp x).1,fun j d p => (e.mp x).2 j d (((ih _ _).mp (ok j d)).1 p)⟩⟩
    · rintro ⟨l,u⟩
      have incl (j : I) : (bounds g n).1 j → (bounds g n).2 j := by
        have h := (ih _ _).mp (trace_canonical g n j)
        exact h.2 ∘ h.1
      by_cases hv : v
      · exact ⟨(bounds g n).1,fun j _ => (ih _ _).mpr ⟨id,incl j⟩,
          ⟨u,fun _ => hv⟩⟩
      · exact ⟨(bounds g n).2,fun j _ => (ih _ _).mpr ⟨incl j,id⟩,
          ⟨fun x => (hv x).elim,l⟩⟩

theorem inside (g : Graph I) (n : Nat) (i : I) :
    (bounds g n).1 i → (bounds g n).2 i := by
  obtain ⟨a,b⟩ := (trace_bounds g n i _).mp (trace_canonical _ _ _)
  exact b ∘ a

theorem narrower (g : Graph I) (n : Nat) (i : I) :
    ((bounds g n).1 i → (bounds g (n+1)).1 i) ∧
    ((bounds g (n+1)).2 i → (bounds g n).2 i) := by
  induction n generalizing i with
  | zero => exact ⟨False.elim,And.left⟩
  | succ n ih =>
    exact ⟨fun k => ⟨k.1,fun j d x => k.2 j d ((ih j).2 x)⟩,
      fun k => ⟨k.1,fun j d x => k.2 j d ((ih j).1 x)⟩⟩

def Settles (g : Graph I) (n : Nat) :=
  ∀ i p q, Trace g n i p → Trace g n i q → (p ↔ q)

theorem settles_iff (g : Graph I) (n : Nat) :
    Settles g n ↔ ∀ i, (bounds g n).2 i → (bounds g n).1 i := by
  constructor
  · intro h i
    exact (h i _ _ ((trace_bounds g n i _).mpr ⟨inside g n i,id⟩)
      ((trace_bounds g n i _).mpr ⟨id,inside g n i⟩)).mp
  · intro h i p q u v
    obtain ⟨l,r⟩ := (trace_bounds _ _ _ _).mp u
    obtain ⟨a,b⟩ := (trace_bounds _ _ _ _).mp v
    exact ⟨a ∘ h i ∘ r,l ∘ h i ∘ b⟩

theorem settled_unique {g : Graph I} {n : Nat} (ok : Settles g n) :
    Stable g (bounds g n).1 ∧ ∀ w, Stable g w → w = (bounds g n).1 := by
  have same := (settles_iff _ _).mp ok
  constructor
  · intro i
    exact ⟨fun k => inside _ _ _ ((narrower g n i).1 k),
      fun h => same i ((narrower g n i).2 h)⟩
  · intro w h
    funext i
    obtain ⟨l,r⟩ := (trace_bounds _ _ _ _).mp (trace_stable h n i)
    exact propext ⟨same i ∘ r,l⟩

namespace Finite

def stepB (t : Table I) (w : I → Bool) (i : I) :=
  t.enabled i && t.keys.all fun j => !t.edge j i || !w j

def limits (t : Table I) : Nat → (I → Bool) × (I → Bool)
  | 0 => (fun _ => false,t.enabled)
  | n+1 => (stepB t (limits t n).2,stepB t (limits t n).1)

theorem step_iff (t : Table I) (w : I → Bool) (p : I → Prop) (h : ∀ j, w j ↔ p j)
    (i : I) : stepB t w i ↔ step (graph t) p i := by
  simp [stepB,step,graph,List.all_eq_true,t.full]
  grind

theorem limits_iff (t : Table I) (n : Nat) (i : I) :
    ((limits t n).1 i ↔ (bounds (graph t) n).1 i) ∧
    ((limits t n).2 i ↔ (bounds (graph t) n).2 i) := by
  induction n generalizing i with
  | zero => exact ⟨by simp [limits,bounds],Iff.rfl⟩
  | succ n ih =>
    exact ⟨step_iff t _ _ (fun j => (ih j).2) i,step_iff t _ _ (fun j => (ih j).1) i⟩

def openB (t : Table I) (n : Nat) (i : I) := (limits t n).2 i && !(limits t n).1 i

def unresolved (t : Table I) (n : Nat) := t.keys.filter (openB t n)

theorem open_iff (t : Table I) (n : Nat) (i : I) :
    i ∈ unresolved t n ↔ (bounds (graph t) n).2 i ∧ ¬(bounds (graph t) n).1 i := by
  simp only [unresolved,List.mem_filter,t.full,true_and,openB,Bool.and_eq_true,
    (limits_iff t n i).2,← (limits_iff t n i).1]
  simp

theorem incl (t : Table I) (n : Nat) : (unresolved t (n+1)).Sublist (unresolved t n) := by
  have keep : (unresolved t n).filter (openB t (n+1)) = unresolved t (n+1) := by
    unfold unresolved
    rw [List.filter_filter]
    congr 1
    funext i
    rw [Bool.eq_iff_iff,Bool.and_eq_true]
    refine ⟨And.left,fun x => ⟨x,?_⟩⟩
    obtain ⟨u,l⟩ := (open_iff t (n+1) i).mp (List.mem_filter.mpr ⟨t.full _,x⟩)
    exact (List.mem_filter.mp ((open_iff t n i).mpr
      ⟨(narrower _ _ _).2 u,fun y => l ((narrower _ _ _).1 y)⟩)).2
  exact keep ▸ (List.filter_sublist (p := openB t (n+1)) (l := unresolved t n))

theorem plateau (t : Table I) {n : Nat} (stuck : unresolved t (n+1) = unresolved t n) :
    bounds (graph t) (n+1) = bounds (graph t) n := by
  have keep (i) : (bounds (graph t) n).2 i → ¬(bounds (graph t) n).1 i →
      (bounds (graph t) (n+1)).2 i ∧ ¬(bounds (graph t) (n+1)).1 i :=
    fun u l => (open_iff _ _ _).mp (stuck.symm ▸ (open_iff _ _ _).mpr ⟨u,l⟩)
  apply Prod.ext <;> funext i <;> apply propext
  · exact ⟨fun k => Classical.byContradiction fun l =>
      (keep i ((narrower _ _ _).2 (inside _ _ _ k)) l).2 k,(narrower _ _ _).1⟩
  · refine ⟨(narrower _ _ _).2,?_⟩
    intro u
    by_cases l : (bounds (graph t) n).1 i
    · exact inside _ _ _ ((narrower _ _ _).1 l)
    · exact (keep i u l).1

theorem fixed (t : Table I) {n : Nat} (stuck : unresolved t (n+1) = unresolved t n)
    (m : Nat) : bounds (graph t) (n+m) = bounds (graph t) n := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc,bounds,ih]
    exact plateau t stuck

theorem settles_later (g : Graph I) {n : Nat} (h : Settles g n) (m : Nat) :
    Settles g (n+m) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    apply (settles_iff _ _).mpr
    intro i u
    exact (narrower g (n+m) i).1 ((settles_iff _ _).mp ih i ((narrower g _ i).2 u))

theorem progress (t : Table I) (terminates : ∃ m, Settles (graph t) m)
    (n : Nat) (i : I) (yes : i ∈ unresolved t n) :
    (unresolved t n).length + n ≤ t.keys.length := by
  induction n with
  | zero => exact List.length_filter_le _ _
  | succ n ih =>
    have sub := incl t n
    have le := ih (sub.subset yes)
    have lt : (unresolved t (n+1)).length < (unresolved t n).length := by
      apply Nat.lt_of_le_of_ne sub.length_le
      obtain ⟨m,h⟩ := terminates
      intro eq
      have later := (settles_iff _ _).mp (settles_later _ h n) i
      rw [Nat.add_comm m n,fixed t (sub.eq_of_length eq)] at later
      obtain ⟨u,l⟩ := (open_iff _ _ _).mp (sub.subset yes)
      exact l (later u)
    omega

def allB (t : Table I) := (unresolved t t.keys.length).isEmpty

/-- 不需要枚举所有展开树。若仍未定的节点数有一轮不再下降，之后也不会下降。 -/
theorem all_iff (t : Table I) : allB t ↔ ∃ n, Settles (graph t) n := by
  simp only [allB,List.isEmpty_iff,List.eq_nil_iff_forall_not_mem]
  constructor
  · intro h
    refine ⟨t.keys.length,(settles_iff _ _).mpr ?_⟩
    intro i u
    exact Classical.byContradiction fun l => h i ((open_iff _ _ _).mpr ⟨u,l⟩)
  · intro h i y
    have le := progress t h _ i y
    have pos := List.length_pos_of_mem y
    omega

def two (e : Bool → Bool → Bool) : Table Bool :=
  ⟨[false,true],by intro i; cases i <;> decide,fun _ => true,e⟩

/-- 相互抵消给两解。加一条自环可只剩一解，逐层追溯仍未定。
    从外部压住自环则逐层也能决定，尽管图仍有任意长路径。 -/
theorem cycles :
    solutions (two (· != ·)) = [[true],[false]] ∧
    ¬existsB (two (· == ·)) ∧
    uniqueB (two (fun i j => i || j)) ∧ ¬allB (two (fun i j => i || j)) ∧
    allB (two (fun _ j => j)) ∧ ¬boundedB (two (fun _ j => j)) := by decide

end Finite

namespace Cores
variable [DecidableEq I]

/-- 极小性按真子集检验，不假定增加前提必保留拒绝状态。 -/
def leastB (bad : (I → Bool) → Bool) (xs : List I) :=
  bad xs.contains && (subsets xs).all fun ys => xs.all ys.contains || !bad ys.contains

omit [DecidableEq I] in
theorem sub {xs ys : List I} (h : ys ∈ subsets xs) : ∀ i ∈ ys, i ∈ xs := by
  induction xs generalizing ys with
  | nil =>
    simp [subsets] at h
    simp [h]
  | cons x xs ih =>
    simp only [subsets,List.mem_append,List.mem_map] at h
    rcases h with h|⟨z,k,rfl⟩
    · exact fun i m => List.mem_cons_of_mem _ (ih h i m)
    · intro i m
      simp only [List.mem_cons] at m ⊢
      exact m.imp_right (ih k i)

theorem least_iff (bad : (I → Bool) → Bool) (xs : List I) :
    leastB bad xs ↔ bad xs.contains ∧ ∀ k : I → Bool,
      (∀ i, k i → i ∈ xs) → bad k → ∀ i ∈ xs, k i := by
  simp only [leastB,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true]
  apply and_congr_right
  intro _
  constructor
  · intro h k inc no
    have eq : (xs.filter k).contains = k := by
      funext i
      rw [Bool.eq_iff_iff]
      simp
      exact inc i
    have u := h _ (subsets_cover xs k)
    rw [eq,no] at u
    exact u.resolve_right (by decide)
  · intro h ys p
    by_cases b : bad ys.contains = true
    · exact .inl (h _ (fun i x => sub p i (by simpa using x)) b)
    · exact .inr (by simpa using b)

/-- 两项旧依据给相反结论。各加一项优先依据可压下对面旧项，
    两项都加入又出现一对更高层的相反要求。首坐标表示层，次坐标表示方向。 -/
def competing (k : Bool → Bool) : Finite.Table (Bool × Bool) :=
  ⟨[(false,false),(false,true),(true,false),(true,true)],
    by rintro ⟨a,b⟩; cases a <;> cases b <;> decide,
    fun x => !x.1 || k x.2,fun x y => x.1 && !y.1 && x.2 != y.2⟩

def clashB (k : Bool → Bool) := (Finite.solutions (competing k)).all fun s =>
  s.any (fun x => x.2) && s.any (fun x => !x.2)

theorem one_at_a_time_fails :
    clashB [false,true].contains ∧ ¬clashB [false].contains ∧ ¬clashB [true].contains ∧
    clashB [].contains ∧ ¬leastB clashB [false,true] ∧ leastB clashB [] := by decide

end Cores

/-- 固定作用域内的两个候选。true 是后列的限定项，false 是原一般项。
    只给一条有向边，不增补反向或传递关系。 -/
def pair (general special override : Prop) : Graph Bool where
  active i := if i then special else general
  defeats j i := j = true ∧ i = false ∧ override

theorem pair_iff (p q e : Prop) (w : Bool → Prop) :
    Stable (pair p q e) w ↔ (w true ↔ q) ∧ (w false ↔ p ∧ ¬(q ∧ e)) := by
  simp [Stable,pair,Bool.forall_bool]
  grind

def choose (p q e : Prop) (i : Bool) := if i then q else p ∧ ¬(q ∧ e)

theorem pair_unique (p q e : Prop) (w : Bool → Prop) :
    Stable (pair p q e) w ↔ w = choose p q e := by
  rw [pair_iff]
  constructor
  · rintro ⟨a,b⟩
    funext i
    cases i
    · exact propext b
    · exact propext a
  · rintro rfl
    exact ⟨Iff.rfl,Iff.rfl⟩

namespace Liver
open Prevention

/-- 只让“勿补”撤回本句的一项依据。是否撤回不改变《难经》的原始建议。 -/
def Rule (j : JinAdvice) (override : Prop) (w : Bool → Prop) :=
  LiverCase liverOnly true 1 ∧ Stable (pair True (Prevention.Exception j) override) w ∧
  (w false → j.fortify) ∧ (w true → ¬j.supplement)

/-- 逐一恢复旧模型而非只比可满足性。 -/
theorem readings (j : JinAdvice) :
    (Possible (Rule j True) ↔ Jingui liverOnly true 1 j) ∧
    (Possible (Rule j False) ↔ JinguiUnrestricted liverOnly true 1 j) := by
  simp [Possible,Rule,pair_unique,choose,Jingui,JinguiUnrestricted,JinReading]

/-- 后两项单独作用在仍有的判断上。强制转用另一出处的建议时，
    撤回本句“当先”不足以消除其作用。 -/
def Cross (j : JinAdvice) (override carry same : Prop) :=
  Nanjing liverOnly true 1 nan ∧ Possible (Rule j override) ∧
  (carry → nan.fortifyQi → j.fortify) ∧ (same → j.fortify → j.supplement)

def contextAt (s b u : Prop) (j : JinAdvice) :=
  (j.seasonApplies ↔ s) ∧ (j.spleenStrong ↔ b) ∧ (j.resistant ↔ u)

theorem cross_iff (s b u override carry same : Prop) :
    (∃ j, contextAt s b u j ∧ Cross j override carry same) ↔
      ¬(s ∧ b ∧ u ∧ same ∧ (¬override ∨ carry)) := by
  constructor
  · rintro ⟨j,⟨season,strong,immune⟩,n,⟨w,_,ok,f,no⟩,tr,eq⟩ ⟨a,d,c,k,path⟩
    have x : Prevention.Exception j := ⟨season.mpr a,strong.mpr d,immune.mpr c⟩
    obtain ⟨yes,g⟩ := (pair_iff _ _ _ _).mp ok
    apply no (yes.mpr x)
    exact eq k (path.elim (fun l => f (g.mpr ⟨trivial,fun v => l v.2⟩))
      (fun l => tr l n.2.1))
  · intro safe
    let need := ¬((s ∧ b ∧ u) ∧ override) ∨ carry
    let j : JinAdvice := ⟨s,b,u,fun a =>
      (a = fortifySpleen ∧ need) ∨ (a = supplementSpleen ∧ same ∧ need)⟩
    have diff : supplementSpleen ≠ fortifySpleen := by decide
    have f : j.fortify ↔ need :=
      ⟨fun x => x.elim And.right (fun k => k.2.2),fun y => .inl ⟨rfl,y⟩⟩
    refine ⟨j,⟨Iff.rfl,Iff.rfl,Iff.rfl⟩,nanjing_model,
      ⟨_,liver_example,(pair_unique _ _ _ _).mpr rfl,fun y => f.mpr (.inl y.2),?_⟩,
      fun c _ => f.mpr (.inr c),fun a v => .inr ⟨rfl,a,f.mp v⟩⟩
    rintro x (⟨eq,_⟩|⟨_,a,d⟩)
    · exact diff eq
    exact safe ⟨x.1,x.2.1,x.2.2,a,d.imp_left fun k l => k ⟨x,l⟩⟩

end Liver

namespace Moist
open Global.Moisture

/-- 从旧题取已报告的两书立场与同指条件。只改变宜汗的效力。
    可与方、禁火攻均不受此次撤回支配。 -/
def Plan (s : Setting) (override transfer : Prop) (m : World) (rx perm : Prop)
    (w : Bool → Prop) :=
  m.reported ∧ (s.nonCold → ¬m.cold) ∧
  (s.wet ∧ s.painful → rx ∧ m.fireBan) ∧
  Stable (pair (s.wet ∧ s.painful) (applies s m) override) w ∧
  (w false → m.advised) ∧ (w true → m.appliedBan) ∧
  (s.exclusive → m.advised → ¬m.appliedBan) ∧
  (transfer → rx → perm) ∧ (perm → ¬m.appliedBan)

theorem projection (s : Setting) (m : World) :
    (∃ rx perm w, Plan s False False m rx perm w) ↔ TheoryAt s m := by
  constructor
  · rintro ⟨_,_,w,r,c,f,k,j,b,x,_⟩
    obtain ⟨yes,no⟩ := (pair_iff _ _ _ _).mp k
    exact ⟨r,c,fun p => ⟨j (no.mpr ⟨p,fun z => z.2⟩),(f p).2⟩,fun t => b (yes.mpr t),x⟩
  · rintro ⟨r,c,j,b,x⟩
    exact ⟨s.wet ∧ s.painful,False,_,r,c,fun p => ⟨p,(j p).2⟩,
      (pair_unique _ _ _ _).mpr rfl,fun p => (j p.1).1,b,x,False.elim,False.elim⟩

def test (s : Setting) (override transfer : Prop) :=
  {s with exclusive := (s.exclusive ∧ ¬override) ∨ transfer}

/-- 即使一般建议被撤回，强制把方许可转成法许可仍会失败。
    兼寒范围按照已有的原读与采用读分别处理。 -/
theorem plan_iff (s : Setting) (override transfer actual : Prop) :
    (∃ m rx perm w, Plan s override transfer m rx perm w ∧ (m.actual ↔ actual)) ↔
      ¬clash (test s override transfer) := by
  constructor
  · rintro ⟨m,_,_,w,⟨r,c,f,k,j,b,x,v,n⟩,_⟩ ⟨a,d,h,i,t,l,path,u⟩
    obtain ⟨yes,no⟩ := (pair_iff _ _ _ _).mp k
    have ban := b (yes.mpr ⟨r,h,i,t,l,fun z => c (u z)⟩)
    rcases path with ⟨e,q⟩ | tr
    · exact x e (j (no.mpr ⟨⟨a,d⟩,fun z => q z.2⟩)) ban
    · exact n (v tr (f ⟨a,d⟩).1) ban
  · intro ok
    let t := test s override transfer
    let old := sample t actual
    let p := s.wet ∧ s.painful
    let m := {old with advised := p ∧ ¬(old.appliedBan ∧ override)}
    obtain ⟨r,c,j,h,x⟩ := model ok actual
    have hit : applies s m ↔ old.appliedBan := by
      refine ⟨h,?_⟩
      rintro ⟨a,b,d,e,f⟩
      exact ⟨r,a,b,d,e,fun v => c (f v)⟩
    refine ⟨m,p,p ∧ transfer,_,⟨r,c,fun y => ⟨y,(j y).2⟩,
      (pair_unique _ _ _ _).mpr rfl,?_,hit.mp,?_,fun y z => ⟨z,y⟩,?_⟩,Iff.rfl⟩
    · exact fun y => ⟨y.1,fun z => y.2 ⟨hit.mpr z.1,z.2⟩⟩
    · exact fun e y z => y.2 ⟨z,Classical.byContradiction
        fun off => x (.inl ⟨e,off⟩) (j y.1).1 z⟩
    · exact fun y => x (.inr y.2) (j y.1).1

end Moist

namespace Substitute
open Studies.WBCore Studies.WBPassagesAutumn

def row := Studies.WB01F.paths[5]

def ready (g : List String) :=
  "湿温" ∈ g ∧ "邪入心包" ∈ g ∧ "神昏" ∈ g ∧ "肢逆" ∈ g

def optionName (first : Bool) :=
  if first then "清宫汤去莲心麦冬加银花赤小豆皮送至宝丹" else "同方送紫雪丹"

def medicine (first : Bool) := if first then "至宝丹" else "紫雪丹"

theorem options (g : List String) (i : Bool) :
    optionName i ∈ answers row g ↔ ready g := by
  have need : row.needs = ["湿温","邪入心包","神昏","肢逆"] := by decide
  have out : optionName i ∈ row.options := by cases i <;> decide
  simp [answers_iff,need,out,ready]

/-- 条文两种备选不变。试用注文先后时，仅选“本次首选”，并非只许一种。
    至宝的库存须从外部取得。 -/
def selection (g : List String) (inStock : Bool) :=
  pair (optionName false ∈ answers row g) (optionName true ∈ answers row g ∧ inStock) True

theorem one_first (g : List String) (b : Bool) (w : Bool → Prop) :
    Stable (selection g b) w ↔ ∀ i, w i ↔ ready g ∧ i = b := by
  rw [selection,pair_iff,options,options]
  cases b <;> simp [Bool.forall_bool] <;> grind

def picked (g : List String) (stock : Option Bool) (i : Bool) :=
  ∀ b, Completes stock b → ∀ w, Stable (selection g b) w → w i

theorem stock_possible (g : List String) (stock : Option Bool) :
    ∃ b w, Completes stock b ∧ Stable (selection g b) w := by
  have give (b : Bool) (h : Completes stock b) : ∃ c w,
      Completes stock c ∧ Stable (selection g c) w :=
    ⟨b,_,h,(pair_unique _ _ _ _).mpr rfl⟩
  cases stock with
  | none => exact give false (by simp [completes_iff])
  | some b => exact give b (by simp [completes_iff])

/-- 对库存未知的全部补全取共同结论，恰好恢复旧表的 between。 -/
theorem recover_between (g : List String) (stock : Option Bool) (i : Bool) :
    picked g stock i ↔ ready g ∧ medicine i ∈ between stock := by
  have e : picked g stock i ↔ ∀ b, Completes stock b → ready g ∧ i = b := by
    constructor
    · intro h b c
      have ok : Stable (selection g b) _ := (pair_unique _ _ _ _).mpr rfl
      exact ((one_first g b _).mp ok i).mp (h b c _ ok)
    · exact fun h b c _ k => ((one_first g b _).mp k i).mpr (h b c)
  rw [e]
  cases stock with
  | none => cases i <;> simp [Bool.forall_bool,medicine,between,completes_iff]
  | some b => cases i <;> cases b <;> simp [medicine,between,completes_iff]

theorem unknown (g : List String) (h : ready g) :
    (∀ i, optionName i ∈ answers row g ∧ ¬picked g none i ∧
      ∃ b w, Completes none b ∧ Stable (selection g b) w ∧ w i) ∧
    ¬∃ b w, Stable (selection g b) w ∧ w true ∧ w false := by
  constructor
  · intro i
    have ok : Stable (selection g i) _ := (pair_unique _ _ _ _).mpr rfl
    exact ⟨(options _ _).mpr h,by simp [recover_between,between],
      i,_,by simp [completes_iff],ok,((one_first g i _).mp ok i).mpr ⟨h,rfl⟩⟩
  · rintro ⟨b,w,k,a,c⟩
    have z := (one_first _ _ _).mp k
    have eq := ((z true).mp a).2.trans ((z false).mp c).2.symm
    contradiction

end Substitute

namespace Urgent
open Studies

/-- 证据字段为肯定记录。未给不是明否。SH、JG 的时间及痛候词按本段同指。
    第 91 条医下可支持《金匮》“下后”。反向转用医下须另给医下依据。 -/
structure Chart where
  coldDamage : Bool
  purgedByDoctor : Bool
  incessant : Bool
  pain : Bool
  laterPain : Bool
  regular : Bool

def jinFacts (s : Chart) : List String :=
  [(s.purgedByDoctor,"下后"),(s.incessant,"下利清谷不止"),(s.pain,"身体疼痛"),
    (s.laterPain,"后身体疼痛"),(s.regular,"清便自调")].filterMap fun p =>
      if p.1 then some p.2 else none

def hitSH (s : Chart) (late : Bool) :=
  let row := if late then SH06C.readings[22] else SH06C.readings[21]
  let entries := [s.coldDamage,s.purgedByDoctor,s.incessant,s.pain,s.laterPain,s.regular]
  SHCore.fires row fun i j => entries[i]?.getD false && j == 0

def hitJG (s : Chart) (late : Bool) :=
  let row := if late then JG01B.branches[39] else JG01B.branches[38]
  JGCore.check row (jinFacts s)

theorem locations :
    SH06C.readings[21].groups = [["伤寒"],["医下"],["下利清谷不止"],["身痛"]] ∧
    SH06C.readings[22].groups =
      [["伤寒"],["医下"],["先下利清谷不止"],["有身痛"],["后身痛"],["清便自调"]] ∧
    SH06C.readings[21].claim = "急救里宜四逆汤" ∧
    SH06C.readings[22].claim = "急救表宜桂枝汤" ∧
    JG01B.branches[38].conclusion = "急救里" ∧ JG01B.branches[39].conclusion = "急救表" ∧
    JG01B.branches[40].needs = ["痼疾","加卒病"] ∧
    JG01B.branches[40].conclusion = "先卒后痼" := by decide

/-- 固定《金匮》的“下后”只从医下取得，并保留前后疼痛位置。
    两书原来的分支实际执行，非以新规则互相对照。 -/
theorem matching (s : Chart) :
    (hitSH s false ↔ s.coldDamage ∧ hitJG s false) ∧
    (hitSH s true ↔ s.coldDamage ∧ hitJG s false ∧ hitJG s true) := by
  rcases s with ⟨a,b,c,d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem cannot_reverse :
    let s : Chart := ⟨true,true,false,false,true,true⟩
    hitJG s true ∧ ¬hitSH s true ∧ ¬hitJG s false := by decide

/-- 只问此刻哪一项仍是当前急务，不改写前次的原始指示。
    后一组证据须落实在同一发作的后来诊次。 -/
def current (s : Chart) (time : Event → Nat) (x y : Event) :=
  pair (hitSH s false) (hitSH s true ∧ x.Before time y) True

theorem redirected (s : Chart) (time : Event → Nat) (x y : Event) (w : Bool → Prop) :
    Stable (current s time x y) w ↔
      (w true ↔ s.coldDamage ∧ hitJG s false ∧ hitJG s true ∧ x.Before time y) ∧
      (w false ↔ s.coldDamage ∧ hitJG s false ∧ ¬(hitJG s true ∧ x.Before time y)) := by
  rw [current,pair_iff,(matching s).1,(matching s).2]
  grind

theorem different_episode (s : Chart) (time : Event → Nat) (x y : Event)
    (other : x.episode ≠ y.episode) (w : Bool → Prop) (ok : Stable (current s time x y) w) :
    ¬w true ∧ (w false ↔ hitSH s false) := by
  obtain ⟨a,b⟩ := (pair_iff _ _ _ _).mp ok
  exact ⟨fun k => other ((a.mp k).2.1),b.trans
    ⟨And.left,fun p => ⟨p,fun z => other z.1.2.1⟩⟩⟩

/-- 同一患者、同一发作、同样六项资料，只有记录的顺序不同。 -/
theorem reversed_visits :
    let s : Chart := ⟨true,true,true,true,true,true⟩
    let t := Event.occurrence
    let x : Event := ⟨⟨⟨0,0⟩,0⟩,0⟩
    let y := {x with occurrence := 1}
    hitJG s false ∧ hitJG s true ∧ hitSH s false ∧ hitSH s true ∧
      Stable (current s t x y) (· = true) ∧ Stable (current s t y x) (· = false) := by
  dsimp only
  refine ⟨by decide,by decide,by decide,by decide,?_,?_⟩ <;>
    rw [current,pair_iff] <;> simp [Event.Before] <;> decide

/-- 日程是否能同时满足三条先后约束。时刻 0 表示本轮安排的起点。
    inside 和 outside 是此次卒病的两项急务，chronic 是处理痼疾本身。
    fortify 是另列的先实脾。只试安排，不断言其中任何一项实际实施。 -/
structure Order where
  inside : Nat
  outside : Nat
  chronic : Nat
  fortify : Nat

def Fits (t : Nat) (now includeFirst absolute need : Prop) (o : Order) :=
  o.inside < o.outside ∧ o.outside < o.chronic ∧ (now → o.inside = 0) ∧
  (need → o.fortify < o.chronic ∧ o.fortify < t ∧
    (includeFirst → o.outside < o.fortify) ∧ (absolute → o.fortify < o.inside))

theorem schedule_iff (t : Nat) (now includeFirst absolute need : Prop) :
    Possible (Fits t now includeFirst absolute need) ↔
      (need → 0 < t ∧ (includeFirst → 2 < t) ∧ (absolute → ¬now ∧ ¬includeFirst)) := by
  constructor
  · rintro ⟨o,x,_,n,g⟩ required
    obtain ⟨_,f,i,a⟩ := g required
    refine ⟨by omega,fun h => by have := i h; omega,?_⟩
    intro prior
    have p := a prior
    exact ⟨fun h => by have := n h; omega,fun h => by have := i h; omega⟩
  · intro h
    by_cases k : need
    · obtain ⟨pos,enough,first⟩ := h k
      by_cases a : absolute
      · obtain ⟨n,i⟩ := first a
        exact ⟨⟨1,2,3,0⟩,by decide,by decide,fun u => (n u).elim,
          fun _ => ⟨by decide,pos,fun b => (i b).elim,fun _ => by decide⟩⟩
      by_cases i : includeFirst
      · exact ⟨⟨0,1,3,2⟩,by decide,by decide,fun _ => rfl,
          fun _ => ⟨by decide,enough i,fun _ => by decide,fun j => (a j).elim⟩⟩
      exact ⟨⟨0,1,2,0⟩,by decide,by decide,fun _ => rfl,
        fun _ => ⟨by decide,pos,fun b => (i b).elim,fun b => (a b).elim⟩⟩
    · exact ⟨⟨0,1,2,0⟩,by decide,by decide,fun _ => rfl,fun a => (k a).elim⟩

end Urgent

namespace Joint
open Prevention Urgent

/-- 在原假例上只移动所预见的时点。无论如何选择，预期传变都晚于见肝病。 -/
def history (t : Nat) : History Bool :=
  { liverOnly with expects := fun d a b i j =>
    d = true ∧ a = .liver ∧ b = .spleen ∧ i = 1 ∧ j = 1+t }

theorem future (t : Nat) : Nanjing (history t) true 1 nan ↔ 0 < t := by
  constructor
  · rintro ⟨⟨_,j,k,_,_,_,_,e⟩,_⟩
    omega
  · intro h
    exact ⟨⟨liver_example.1,1+t,by omega,rfl,rfl,rfl,rfl,rfl⟩,rfl,trivial⟩

/-- 同一人的既有肝病作痼疾，另加的卒病取第 91 条两段都成立的一例。
    特别假定转来的“先实其脾气”也要落实为本次日程目标。
    读法决定哪些依据能提出目标，额外的建议不倒推为必排项目。 -/
structure Policy where
  withdraw : Prop
  carry : Prop
  same : Prop
  now : Prop
  includeFirst : Prop
  absolute : Prop

def Together (s : Chart) (t : Nat) (season strong resistant : Prop) (p : Policy) :=
  hitSH s false ∧ hitSH s true ∧ hitJG s false ∧ hitJG s true ∧
  Studies.JGCore.Applies Studies.JG01B.branches[40] ["痼疾","加卒病"] ∧
  Nanjing (history t) true 1 nan ∧
  ∃ j w o, Liver.contextAt season strong resistant j ∧
    Stable (pair True (Prevention.Exception j) p.withdraw) w ∧
    (w false → j.fortify) ∧ (w true → ¬j.supplement) ∧
    (p.carry → nan.fortifyQi → j.fortify) ∧ (p.same → j.fortify → j.supplement) ∧
    Fits t p.now p.includeFirst p.absolute (w false ∨ p.carry) o

/-- 规范无解与时间无解分开。撤去某一来源不能撤去另一路独立支持的日程。 -/
theorem together_iff (s : Chart) (t : Nat) (a b c : Prop) (p : Policy) :
    Together s t a b c p ↔
      hitSH s true ∧ 0 < t ∧
      ¬(a ∧ b ∧ c ∧ p.same ∧ (¬p.withdraw ∨ p.carry)) ∧
      ((¬((a ∧ b ∧ c) ∧ p.withdraw) ∨ p.carry) →
        (p.includeFirst → 2 < t) ∧ (p.absolute → ¬p.now ∧ ¬p.includeFirst)) := by
  have need (j : JinAdvice) (w : Bool → Prop) (r : Liver.contextAt a b c j)
      (k : Stable (pair True (Prevention.Exception j) p.withdraw) w) :
      (w false ∨ p.carry) ↔ (¬((a ∧ b ∧ c) ∧ p.withdraw) ∨ p.carry) := by
    simp [(pair_iff _ _ _ _).mp k |>.2,Prevention.Exception,r.1,r.2.1,r.2.2]
  constructor
  · rintro ⟨_,y,_,_,_,n,j,w,o,r,k,f,no,tr,eq,fit⟩
    have cross : Liver.Cross j p.withdraw p.carry p.same :=
      ⟨nanjing_model,⟨w,liver_example,k,f,no⟩,tr,eq⟩
    exact ⟨y,(future t).mp n,(Liver.cross_iff _ _ _ _ _ _).mp ⟨j,r,cross⟩,fun q =>
      ((schedule_iff _ _ _ _ _).mp ⟨o,fit⟩ ((need j w r k).mpr q)).2⟩
  · rintro ⟨y,pos,good,time⟩
    obtain ⟨d,h,l⟩ := (matching s).2.mp y
    obtain ⟨j,r,_,⟨w,_,k,f,no⟩,tr,eq⟩ := (Liver.cross_iff _ _ _ _ _ _).mpr good
    obtain ⟨o,fit⟩ := (schedule_iff t p.now p.includeFirst p.absolute (w false ∨ p.carry)).mpr
      (fun z => ⟨pos,time ((need j w r k).mp z)⟩)
    exact ⟨(matching s).1.mpr ⟨d,h⟩,y,h,l,Studies.JGCore.witness _,(future t).mpr pos,
      j,w,o,r,k,f,no,tr,eq,fit⟩

/-- 保持完整急证和计划时限。补齐脾旺例外能解除一个时间冲突；
    若另一路也要求排入实脾，则同一时间冲突重现。 -/
theorem supplement_changes_order :
    let s : Chart := ⟨true,true,true,true,true,true⟩
    let p : Policy := ⟨True,False,False,True,True,False⟩
    ¬Together s 2 True True False p ∧
      Together s 2 True True True p ∧
      ¬Together s 2 True True True {p with carry := True} ∧
      Together s 3 True True True {p with carry := True} ∧
      ¬Together s 3 True True True {p with carry := True,same := True} := by
  have h : hitSH ⟨true,true,true,true,true,true⟩ true := by decide
  simp [together_iff,h]

end Joint

namespace Liver

def available (override : Bool) (k : Limit → Bool) :=
  ∃ j, ∃ carry same : Prop, Cross j override carry same ∧
    (k .season → j.seasonApplies) ∧ (k .strong → j.spleenStrong) ∧
    (k .resistant → j.resistant) ∧ (k .carry → carry) ∧ (k .equate → same)

def bad (override : Bool) (k : Limit → Bool) :=
  k .season && k .strong && k .resistant && k .equate && (!override || k .carry)

/-- 输入开关只要求所选的项为真。这里不把没给出的医学条件解释为假。 -/
theorem bad_iff (override : Bool) (k : Limit → Bool) :
    bad override k ↔ ¬available override k := by
  have test : bad override k ↔
      k .season ∧ k .strong ∧ k .resistant ∧ k .equate ∧ (¬override = true ∨ k .carry) := by
    simp [bad,and_assoc]
  rw [test]
  constructor
  · rintro ⟨s,b,u,e,q⟩ ⟨j,c,d,r,h,i,l,m,n⟩
    exact (cross_iff j.seasonApplies j.spleenStrong j.resistant override c d).mp
      ⟨j,⟨Iff.rfl,Iff.rfl,Iff.rfl⟩,r⟩ ⟨h s,i b,l u,n e,q.imp_right m⟩
  · intro no
    apply Classical.byContradiction
    intro ok
    obtain ⟨j,x,r⟩ := (cross_iff (k .season) (k .strong) (k .resistant)
      override (k .carry) (k .equate)).mpr ok
    exact no ⟨j,_,_,r,x.1.mpr,x.2.1.mpr,x.2.2.mpr,id,id⟩

/-- 按全体真子集重算两种读法的极小拒绝集。 -/
theorem new_cores :
    (subsets switches).filter (Cores.leastB (bad false)) =
      [[.season,.strong,.resistant,.equate]] ∧
    (subsets switches).filter (Cores.leastB (bad true)) = [switches] := by decide

end Liver

namespace Expansion

/-- 旧节点取 D，允许新旧两方有边。旧节点之间的边保持不变。 -/
def restrict (g : Graph I) (D : I → Prop) : Graph I :=
  ⟨fun i => g.active i ∧ D i,g.defeats⟩

def project (D w : I → Prop) := fun i => w i ∧ D i

/-- 已选定旧解 w。外部不能再选受 w 直接压制的节点。 -/
def residual (g : Graph I) (D w : I → Prop) : Graph I :=
  ⟨fun i => g.active i ∧ ¬D i ∧ ∀ j, g.defeats j i → ¬w j,g.defeats⟩

def Peace (g : Graph I) (w z : I → Prop) :=
  ∀ i, w i → ∀ j, g.defeats j i → ¬z j

theorem outside {g : Graph I} {v : I → Prop} (ok : Stable g v) (D : I → Prop) :
    Stable (residual g D (project D v)) (project (fun i => ¬D i) v) ∧
    Peace g (project D v) (project (fun i => ¬D i) v) := by
  refine ⟨?_,fun i hi j e hj => ((ok i).mp hi.1).2 j e hj.1⟩
  intro i
  constructor
  · rintro ⟨p,n⟩
    obtain ⟨a,b⟩ := (ok i).mp p
    exact ⟨⟨a,n,fun j e k => b j e k.1⟩,fun j e k => b j e k.1⟩
  · rintro ⟨⟨a,n,b⟩,c⟩
    refine ⟨(ok i).mpr ⟨a,?_⟩,n⟩
    intro j e h
    exact (Classical.em (D j)).elim (fun y => b j e ⟨h,y⟩) (fun y => c j e ⟨h,y⟩)

/-- 对任意有来回作用的新增材料，下面的两个条件恰好判定指定旧解能否扩充。 -/
theorem extend {g : Graph I} {D w : I → Prop} (old : Stable (restrict g D) w) :
    (∃ v, Stable g v ∧ project D v = w) ↔
      ∃ z, Stable (residual g D w) z ∧ Peace g w z := by
  constructor
  · rintro ⟨v,h,rfl⟩
    exact ⟨_,outside h D⟩
  · rintro ⟨z,h,calm⟩
    refine ⟨fun i => w i ∨ z i,?_,?_⟩
    · intro i
      constructor
      · rintro (a|b)
        · obtain ⟨⟨x,_⟩,y⟩ := (old i).mp a
          exact ⟨x,fun j e q => q.elim (y j e) (calm i a j e)⟩
        · obtain ⟨⟨x,_,y⟩,t⟩ := (h i).mp b
          exact ⟨x,fun j e q => q.elim (y j e) (t j e)⟩
      · rintro ⟨a,no⟩
        by_cases d : D i
        · exact .inl ((old i).mpr ⟨⟨a,d⟩,fun j e u => no j e (.inl u)⟩)
        · exact .inr ((h i).mpr ⟨⟨a,d,fun j e u => no j e (.inl u)⟩,
            fun j e u => no j e (.inr u)⟩)
    · funext i
      exact propext ⟨fun k => k.1.elim id (fun b => (((h i).mp b).1.2.1 k.2).elim),
        fun k => ⟨.inl k,((old i).mp k).1.2⟩⟩

/-- 旧域中原本能生效而当前没有保留的每一项，须由域内依据说明其撤回。
    如果只能由新增材料说明，则投影不能满足旧理论。 -/
theorem preserved {g : Graph I} {v : I → Prop} (ok : Stable g v) (D : I → Prop) :
    Stable (restrict g D) (project D v) ↔
      ∀ i, D i → g.active i → ¬v i → ∃ j, D j ∧ v j ∧ g.defeats j i := by
  rw [recover]
  constructor
  · rintro ⟨_,_,why⟩ i d a n
    obtain ⟨j,⟨y,k⟩,e⟩ := why i ⟨a,d⟩ (fun u => n u.1)
    exact ⟨j,k,y,e⟩
  · intro h
    refine ⟨fun i u => ⟨((ok i).mp u.1).1,u.2⟩,
      fun j i e x y => ((ok i).mp y.1).2 j e x.1,?_⟩
    rintro i ⟨a,d⟩ n
    obtain ⟨j,k,y,e⟩ := h i d a (fun x => n ⟨x,d⟩)
    exact ⟨j,⟨y,k⟩,e⟩

/-- 对每个旧选择逐一求余图。内部无需无环。新依据可以受旧依据影响，
    若新依据不会撤回旧依据并且每个余图的展开都收敛，即有完整恢复。 -/
theorem conservative (g : Graph I) (D : I → Prop)
    (closed : ∀ j i, D i → g.defeats j i → D j)
    (settles : ∀ w, Stable (restrict g D) w → ∃ n, Settles (residual g D w) n) :
    ExactProjection (Stable (restrict g D)) (Stable g) (project D) := by
  intro w
  constructor
  · intro h
    obtain ⟨n,s⟩ := settles w h
    have r := (settled_unique s).1
    exact (extend h).mpr ⟨_,r,fun i a j e b =>
      ((r j).mp b).1.2.1 (closed j i ((h i).mp a).1.2 e)⟩
  · rintro ⟨v,h,rfl⟩
    apply (preserved h D).mpr
    intro i d a n
    obtain ⟨j,y,e⟩ := ((recover _ _).mp h).2.2 i a n
    exact ⟨j,closed j i d e,y,e⟩

/-- 两个节点均有依据，新增高位项撤回唯一旧项。
    新理论有唯一选择，却不能保守地扩充旧理论。 -/
theorem unique_changes_view :
    let g := pair True True True
    let D := fun i : Bool => i = false
    Stable g (· = true) ∧ Stable (restrict g D) (· = false) ∧
      ¬ExactProjection (Stable (restrict g D)) (Stable g) (project D) := by
  dsimp only
  have final : Stable (pair True True True) (· = true) := by simp [pair_iff]
  refine ⟨final,?_,?_⟩
  · simp [Stable,restrict,pair]
  · intro eq
    have h := (eq _).mpr ⟨_,final,rfl⟩
    simp [Stable,restrict,project,pair,Bool.forall_bool] at h

end Expansion
end MedicalHarness.Unified.Priority
