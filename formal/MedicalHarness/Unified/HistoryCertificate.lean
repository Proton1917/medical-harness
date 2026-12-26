import MedicalHarness.Unified.Progression

/-! 病史与续诊切割。下界由逐列可分的三角子阵给出，上界由同一组列恢复所有列。
    只在原始记录已列出的非零位置上计数。未见轨迹和任意长的续诊统一回零。 -/

namespace MedicalHarness.Unified.HistoryCertificate

variable {A I C X : Type}

def uniq [BEq X] : List X → List X
  | [] => []
  | x :: xs =>
    let tail := uniq xs
    if tail.contains x then tail else x :: tail

abbrev Series (I A : Type) := List (I × List A)

def step [BEq A] (d : Series I A) (a : A) : Series I A :=
  d.filterMap fun
  | (i, b :: w) => if b == a then some (i,w) else none
  | _ => none

def past [BEq A] (d : Series I A) (h : List A) := h.foldl step d

def heads (d : Series I A) : List A := d.filterMap fun x => x.2.head?

def rows [BEq A] : Nat → Series I A → List (Series I A)
  | 0, d => [d]
  | n+1, d => d :: (uniq (heads d)).flatMap (fun a => rows n (step d a))

def bound (d : Series I A) := d.foldr (fun x n => max x.2.length n) 0

def cuts [BEq A] (d : Series I A) := rows (bound d) d

abbrev Pairing (C : Type) := List (List C × C)

def newCols [BEq C] (p : Pairing C) (r : List C) :=
  uniq (r.filter fun c => !(p.any (fun z => z.2 == c)))

def extend [BEq C] (p : Pairing C) (r : List C) : Pairing C :=
  match newCols p r with
  | [c] => (r,c)::p
  | _ => p

def own [BEq C] (t : List (List C)) (r : List C) (c : C) : Bool :=
  t.all (fun s => !(s.contains c) || s == r)

/-- 两次扫描只负责寻找候选。三角性和恢复条件均由独立判据检查。 -/
def select [BEq C] (t : List (List C)) : Pairing C :=
  let p := (t ++ t).foldl extend []
  let residual := t.filter fun r => !(newCols p r).isEmpty
  let aux := residual.filterMap fun r => (r.find? (own t r)).map (fun c => (r,c))
  p.reverse ++ aux

def tri [BEq C] (t : List (List C)) : Pairing C → Bool
  | [] => true
  | (r,c)::p => t.contains r && r.contains c && p.all (fun q => !(r.contains q.2)) && tri t p

def cover [BEq C] (t : List (List C)) (p : Pairing C) : Bool :=
  t.all (fun r => (newCols p r).isEmpty ||
    r.any (fun c => p.any (fun q => q.2 == c) && own t r c))

/-- 通过时，两个界在同一列数组上相遇。检查失败时不作维数判定。 -/
def check [BEq C] (t : List (List C)) (n : Nat) :=
  let p := select t
  p.length == n && tri t p && cover t p

/-! ## 从整条记录得到全部非零行 -/

theorem mem_uniq [BEq X] [LawfulBEq X] {x : X} (xs : List X) :
    x ∈ uniq xs ↔ x ∈ xs := by
  induction xs generalizing x with
  | nil => simp [uniq]
  | cons y ys ih =>
    simp only [uniq]
    split
    · rename_i h
      have hy : y ∈ ys := ih.mp (List.contains_iff_mem.mp h)
      simp only [ih, List.mem_cons]
      grind
    · simp [ih]

section Table
variable [BEq A] [LawfulBEq A]

theorem step_count [BEq I] [LawfulBEq I] (d : Series I A) (a : A) (i : I) (w : List A) :
    (step d a).count (i,w) = d.count (i,a::w) := by
  induction d with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨j,_|⟨b,u⟩⟩
    · simp [step] at ih ⊢
      exact ih
    · by_cases h : b = a
      · subst b
        simp [step,List.count_cons] at ih ⊢
        rw [ih]
        split <;> split <;> grind
      · simp [step,h] at ih ⊢
        exact ih

theorem all_counts [BEq I] [LawfulBEq I] (d : Series I A) (h : List A) (i : I) (u : List A) :
    (past d h).count (i,u) = d.count (i,h ++ u) := by
  induction h generalizing d with
  | nil => rfl
  | cons a h ih =>
    change (past (step d a) h).count _ = _
    rw [ih,step_count]
    rfl

omit [LawfulBEq A] in
theorem origins (n : Nat) (d r : Series I A) (hr : r ∈ rows n d) :
    ∃ h, past d h = r := by
  induction n generalizing d with
  | zero =>
    have h : r = d := by simpa [rows] using hr
    exact ⟨[],h.symm⟩
  | succ n ih =>
    rcases List.mem_cons.mp hr with eq|k
    · exact ⟨[],eq.symm⟩
    obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp k
    obtain ⟨h,e⟩ := ih _ ha
    exact ⟨a::h,e⟩

omit [BEq A] [LawfulBEq A] in
theorem bounded (d : Series I A) : ∀ x ∈ d, x.2.length ≤ bound d := by
  induction d with
  | nil => simp
  | cons x xs ih =>
    intro y hy
    change _ ≤ max x.2.length (bound xs)
    rcases List.mem_cons.mp hy with h|h
    · subst y; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih _ h) (Nat.le_max_right _ _)

omit [LawfulBEq A] in
theorem exhausted (h : List A) : past ([] : Series I A) h = [] := by
  induction h with
  | nil => rfl
  | cons a h ih => exact ih

theorem coverage (d : Series I A) (h : List A) (n : Nat)
    (b : ∀ x ∈ d, x.2.length ≤ n) (ne : past d h ≠ []) :
    past d h ∈ rows n d := by
  induction h generalizing n d with
  | nil => cases n <;> simp [past, rows]
  | cons a h ih =>
    change past (step d a) h ≠ [] at ne
    have prev : ∀ x ∈ step d a, (x.1, a :: x.2) ∈ d := by
      intro x hx
      obtain ⟨⟨i,_|⟨j,u⟩⟩,p,t⟩ := List.mem_filterMap.mp hx
      · contradiction
      · change (if j == a then some (i,u) else none) = some x at t
        split at t
        · rename_i eq
          have := eq_of_beq eq
          subst j
          cases t
          exact p
        · contradiction
    obtain ⟨x,hx⟩ : ∃ x, x ∈ step d a := by
      cases e : step d a with
      | nil => exact False.elim (ne (by rw [e,exhausted]))
      | cons _ _ => exact ⟨_,List.mem_cons_self⟩
    have k := b _ (prev x hx)
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ k)
    | succ n =>
      apply List.mem_cons.mpr
      right
      apply List.mem_flatMap.mpr
      refine ⟨a,(mem_uniq _).mpr ?_,ih _ n ?_ ne⟩
      · exact List.mem_filterMap.mpr ⟨_,prev x hx,rfl⟩
      · exact fun z hz => Nat.le_of_succ_le_succ (b _ (prev z hz))

end Table

/-! ## 线性状态及任意维数的下界

一个坐标是病史上的有理函数。若新增一诊后它仍是原各坐标的固定线性组合，
则各坐标可逐诊更新。空历史上的值给出初值。同一组坐标用于全部输出。 -/

/-- nonneg 成立时，线性组合只许用非负系数。 -/
inductive Blend (nonneg : Prop) (b : List (X → Rat)) : (X → Rat) → Prop where
  | zero : Blend nonneg b (fun _ => 0)
  | base {v} : v ∈ b → Blend nonneg b v
  | combine (k : Rat) {u v} : Blend nonneg b u → Blend nonneg b v →
      (nonneg → 0 ≤ k) → Blend nonneg b (fun x => k * u x + v x)

abbrev Lin (b : List (X → Rat)) := Blend False b

def Dynamics (nonneg : Prop) (m : I → List A → Rat) (b : List (List A → Rat)) : Prop :=
  (∀ i, Blend nonneg b (m i)) ∧
  (∀ v ∈ b, ∀ a, Blend nonneg b (fun h => v (h ++ [a])))

abbrev Realizes (m : I → List A → Rat) := Dynamics False m

def Minimum (m : I → List A → Rat) (d : Nat) : Prop :=
  (∃ b, Realizes m b ∧ b.length = d) ∧ ∀ b, Realizes m b → d ≤ b.length

theorem update {m : I → List A → Rat} {b} (h : Realizes m b)
    {v} (hv : Lin b v) (a : A) : Lin b (fun w => v (w ++ [a])) := by
  induction hv with
  | zero => exact .zero
  | base e => exact h.2 _ e a
  | combine k _ _ _ ih jh => exact .combine k ih jh False.elim

theorem all_columns {m : I → List A → Rat} {b} (h : Realizes m b)
    (i : I) (u : List A) : Lin b (fun w => m i (w ++ u)) := by
  induction u with
  | nil => simpa using h.1 i
  | cons a u ih => simpa using update h ih a

theorem Lin.vanish {b : List (X → Rat)} {v} (hv : Lin b v) (x : X)
    (h : ∀ f ∈ b, f x = 0) : v x = 0 := by
  induction hv with
  | zero => rfl
  | base h' => exact h _ h'
  | combine k _ _ _ ih jh => simp [ih,jh,Rat.mul_zero,Rat.add_zero]

/-- 消去一个非零坐标。这里用交叉乘积，直到恢复其余列时才做除法。 -/
def kill (x : X) (g f : X → Rat) (y : X) := f y * g x - f x * g y

theorem elimination (x : X) (g : X → Rat) (s t : List (X → Rat)) {f}
    (hf : Lin (s ++ g::t) f) : Lin ((s ++ t).map (kill x g)) (kill x g f) := by
  induction hf with
  | zero =>
    have e : kill x g (fun _ => 0) = fun _ => 0 := by funext; unfold kill; grind
    rw [e]
    exact .zero
  | @base v h =>
    rcases List.mem_append.mp h with h|h
    · exact .base (List.mem_map_of_mem (List.mem_append_left _ h))
    rcases List.mem_cons.mp h with h|h
    · subst v
      have e : kill x g g = fun _ => 0 := by funext; unfold kill; grind
      rw [e]
      exact .zero
    · exact .base (List.mem_map_of_mem (List.mem_append_right _ h))
  | @combine k u v _ _ _ ih jh =>
    have e : kill x g (fun y => k * u y + v y) =
        fun y => k * kill x g u y + kill x g v y := by
      funext; unfold kill; grind
    rw [e]
    exact .combine k ih jh False.elim

theorem drop_one (x : X) (b : List (X → Rat)) (v : X → Rat)
    (hv : Lin b v) (ne : v x ≠ 0) :
    ∃ b' : List (X → Rat), b'.length + 1 = b.length ∧
      ∀ f, Lin b f → f x = 0 → Lin b' f := by
  obtain ⟨g,hg,ng⟩ : ∃ g ∈ b, g x ≠ 0 := by
    apply Classical.byContradiction
    intro bad
    exact ne (hv.vanish x (fun f hf => Classical.byContradiction fun n => bad ⟨f,hf,n⟩))
  obtain ⟨s,t,e⟩ := List.mem_iff_append.mp hg
  subst b
  refine ⟨(s ++ t).map (kill x g),by simp [Nat.add_assoc],?_⟩
  intro f hf hz
  have e : f = fun y => (1 / g x) * kill x g f y + 0 := by
    funext y
    unfold kill
    have h : 1 / g x * g x = 1 := Rat.div_mul_cancel ng
    grind
  exact e.symm ▸ Blend.combine (1 / g x) (elimination x g s t hf) .zero False.elim

section Sparse

variable [BEq C] [LawfulBEq C]

/-- 每个主列在本行非零，后选各列在本行全为零。任意换非零权，三角性保持。 -/
theorem triangular_bound (t : List (List C)) (p : Pairing C) (ok : tri t p)
    (row : X → List C) (m : C → X → Rat)
    (real : ∀ r ∈ t, ∃ x, row x = r)
    (support : ∀ c x, m c x ≠ 0 ↔ c ∈ row x)
    (b : List (X → Rat)) (sp : ∀ z ∈ p, Lin b (m z.2)) :
    p.length ≤ b.length := by
  induction p generalizing b with
  | nil => exact Nat.zero_le _
  | cons z p ih =>
    rcases z with ⟨r,c⟩
    simp only [tri, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true,
      Bool.not_eq_true'] at ok
    obtain ⟨⟨⟨hr,hc⟩,rest⟩,next⟩ := ok
    obtain ⟨x,hx⟩ := real r hr
    subst r
    obtain ⟨b',size,below⟩ := drop_one x b (m c) (sp _ List.mem_cons_self)
      ((support _ _).mpr hc)
    have q : p.length ≤ b'.length := by
      apply ih next b'
      intro z hz
      apply below _ (sp z (List.mem_cons_of_mem _ hz))
      apply Classical.byContradiction
      intro n
      have q := List.contains_iff_mem.mpr ((support z.2 x).mp n)
      rw [rest _ hz] at q
      contradiction
    rw [List.length_cons,← size]
    exact Nat.succ_le_succ q

omit [BEq C] [LawfulBEq C] in
/-- 在已出现的行中，一列若只在同一种行上非零，即可读出这种行的指示函数。
    在给定的行表上逐个消去非零值，其余输入由零函数处理。 -/
theorem recover (nn : Prop) (row : X → List C) (m : C → X → Rat)
    (fixed : ∀ c x y, row x = row y → m c x = m c y)
    (support : ∀ c x, m c x ≠ 0 ↔ c ∈ row x)
    (positive : nn → ∀ c y, 0 ≤ m c y)
    (b : List (X → Rat)) (t : List (List C))
    (f : X → Rat) (consistent : ∀ x y, row x = row y → f x = f y)
    (pos : nn → ∀ y, 0 ≤ f y)
    (localize : ∀ x, f x ≠ 0 → row x ∈ t ∧
      ∃ c, Blend nn b (m c) ∧ c ∈ row x ∧ ∀ y, c ∈ row y → row y = row x) :
    Blend nn b f := by
  induction t generalizing f with
  | nil =>
    have e : f = fun _ => 0 := by
      funext x
      exact Classical.byContradiction fun n => List.not_mem_nil (localize x n).1
    rw [e]
    exact .zero
  | cons r t ih =>
    by_cases e : ∃ x, row x = r ∧ f x ≠ 0
    · obtain ⟨x,hx,nx⟩ := e
      subst r
      obtain ⟨_,c,l,p,u⟩ := localize x nx
      let k := f x / m c x
      let g := fun y => f y - k * m c y
      have agree : ∀ y z, row y = row z → g y = g z := by
        intro y z a
        dsimp [g]
        rw [consistent _ _ a, fixed c _ _ a]
      have gx : g x = 0 := by
        have a : k * m c x = f x := Rat.div_mul_cancel ((support _ _).mpr p)
        dsimp [g]
        grind
      have kp : nn → 0 ≤ k := by
        intro hn
        have gt := Rat.lt_of_le_of_ne (positive hn c x) (Ne.symm ((support _ _).mpr p))
        have a := pos hn x
        have e : k < 0 ↔ f x < 0 * m c x := Rat.div_lt_iff gt
        grind
      have gp : nn → ∀ y, 0 ≤ g y := by
        intro hn y
        by_cases m' : m c y = 0
        · have a := pos hn y
          dsimp [g]
          grind
        · rw [agree _ _ (u _ ((support _ _).mp m')),gx]
          exact Rat.le_refl
      have lg : Blend nn b g := by
        apply ih g agree gp
        intro y ny
        have ne : row y ≠ row x := fun a => ny ((agree _ _ a).trans gx)
        have zero : m c y = 0 :=
          Classical.byContradiction fun q => ne (u y ((support _ _).mp q))
        have n : f y ≠ 0 := by
          dsimp [g] at ny
          grind
        obtain ⟨mem,w⟩ := localize y n
        exact ⟨(List.mem_cons.mp mem).resolve_left ne,w⟩
      have h : f = fun y => k * m c y + g y := by
        funext y
        dsimp [g]
        grind
      exact h.symm ▸ Blend.combine k l lg kp
    · apply ih f consistent pos
      intro x n
      obtain ⟨mem,w⟩ := localize x n
      exact ⟨(List.mem_cons.mp mem).resolve_left (fun z => e ⟨x,z,n⟩),w⟩

theorem covered_columns (nn : Prop) (t : List (List C)) (p : Pairing C) (ok : cover t p)
    (row : X → List C) (m : C → X → Rat)
    (complete : ∀ x, row x ≠ [] → row x ∈ t)
    (fixed : ∀ c x y, row x = row y → m c x = m c y)
    (support : ∀ c x, m c x ≠ 0 ↔ c ∈ row x)
    (positive : nn → ∀ j y, 0 ≤ m j y) (c : C) :
    Blend nn (p.map fun z => m z.2) (m c) := by
  by_cases e : ∃ z ∈ p, z.2 = c
  · obtain ⟨z,hz,rfl⟩ := e
    exact .base (List.mem_map_of_mem hz)
  apply recover nn row m fixed support positive _ t _ (fixed c) (fun h => positive h c)
  intro x nx
  have hc := (support c x).mp nx
  have rt := complete x (List.ne_nil_of_mem hc)
  refine ⟨rt,?_⟩
  have k := List.all_eq_true.mp ok _ rt
  have hn : c ∈ newCols p (row x) := by
    apply (mem_uniq _).mpr
    simp [List.mem_filter,hc,List.any_eq_false]
    grind
  rcases Bool.or_eq_true_iff.mp k with impossible|other
  · exact False.elim (List.ne_nil_of_mem hn (List.isEmpty_iff.mp impossible))
  obtain ⟨j,hj,w⟩ := List.any_eq_true.mp other
  obtain ⟨hjp,privateJ⟩ := Bool.and_eq_true_iff.mp w
  obtain ⟨z,hz,q⟩ := List.any_eq_true.mp hjp
  have jz := eq_of_beq q
  subst j
  refine ⟨z.2,.base (List.mem_map_of_mem hz),hj,?_⟩
  intro y hy
  have uniqY := List.all_eq_true.mp privateJ _ (complete y (List.ne_nil_of_mem hy))
  simpa [hy] using uniqY

end Sparse

/-! ## 判据的可靠性

同一计数可按原数读取，也可仅问正数与否。更一般地，允许任意固定赋值，
只要求零恰表示未出现。上界所取坐标均有明确的门类与完整后缀。 -/

def ExactSupport (φ : Nat → Rat) := ∀ n, φ n = 0 ↔ n = 0

def raw (n : Nat) : Rat := n

def presence (n : Nat) : Rat := if n = 0 then 0 else 1

theorem readings : ExactSupport raw ∧ ExactSupport presence := by
  constructor
  · intro n
    exact Rat.natCast_inj (a:=n) (b:=0)
  · intro n
    by_cases h : n = 0
    · simp [presence,h]
    · simp [presence,h]

section Certificate
variable [BEq A] [LawfulBEq A] [BEq I] [LawfulBEq I]

def outputs (d : Series I A) (φ : Nat → Rat) (i : I) (w : List A) :=
  φ (d.count (i,w))

def column (d : Series I A) (φ : Nat → Rat) (c : I × List A) (h : List A) :=
  outputs d φ c.1 (h ++ c.2)

theorem computed (d : Series I A) (φ : Nat → Rat) (c : I × List A) (h : List A) :
    column d φ c h = φ ((past d h).count c) := by
  rw [column, outputs, ← all_counts]

theorem nonzero (d : Series I A) (φ : Nat → Rat) (e : ExactSupport φ)
    (c : I × List A) (h : List A) : column d φ c h ≠ 0 ↔ c ∈ past d h := by
  rw [computed, Ne, e, List.count_eq_zero]
  exact ⟨Classical.byContradiction,fun h n => n h⟩

theorem lower (d : Series I A) (p : Pairing (I × List A)) (t : tri (cuts d) p)
    (φ : Nat → Rat) (e : ExactSupport φ)
    (b : List (List A → Rat)) (real : Realizes (outputs d φ) b) : p.length ≤ b.length :=
  triangular_bound (cuts d) p t (past d) (column d φ)
    (origins (bound d) d) (nonzero d φ e) b (fun z _ => all_columns real z.2.1 z.2.2)

theorem upper_for (nn : Prop) (d : Series I A) (p : Pairing (I × List A)) (t : cover (cuts d) p)
    (φ : Nat → Rat) (e : ExactSupport φ) :
    (nn → ∀ n, 0 ≤ φ n) → Dynamics nn (outputs d φ) (p.map fun z => column d φ z.2) := by
  intro pos
  have cols := covered_columns nn (cuts d) p t (past d) (column d φ)
    (fun h => coverage d h (bound d) (bounded d))
    (fun j h k eq => by rw [computed,computed,eq]) (nonzero d φ e) (fun h _ _ => pos h _)
  constructor
  · intro i
    have eq : column d φ (i,[]) = outputs d φ i := by funext; simp [column]
    exact eq ▸ cols (i,[])
  · intro v hv a
    obtain ⟨⟨r,i,u⟩,_,rfl⟩ := List.mem_map.mp hv
    simpa [column] using cols (i,a::u)

theorem certificate (d : Series I A) (n : Nat) (ok : check (cuts d) n)
    (φ : Nat → Rat) (e : ExactSupport φ) : Minimum (outputs d φ) n := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨eq,t⟩,u⟩ := ok
  subst n
  exact ⟨⟨_,upper_for False d _ u φ e False.elim,List.length_map _⟩,lower d _ t φ e⟩

/-- 同一维数可由非负初值、非负更新和非负末端读出实现。
    最小性针对允许负系数的全部表示。 -/
def PositiveMinimum (m : I → List A → Rat) (n : Nat) :=
  Minimum m n ∧ ∃ b, b.length = n ∧ Dynamics True m b ∧ ∀ v ∈ b, ∀ h, 0 ≤ v h

theorem nonnegative (d : Series I A) (n : Nat) (ok : check (cuts d) n)
    (φ : Nat → Rat) (e : ExactSupport φ) (pos : ∀ k, 0 ≤ φ k) :
    PositiveMinimum (outputs d φ) n := by
  refine ⟨certificate d n ok φ e,?_⟩
  simp only [check, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨eq,_⟩,u⟩ := ok
  refine ⟨_,(List.length_map _).trans eq,upper_for True d _ u φ e (fun _ => pos),?_⟩
  intro v hv h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
  exact pos _

end Certificate

/-! ## 确定状态的独立计数 -/

def same [BEq I] [BEq A] (weighted : Bool) (r s : Series I A) : Bool :=
  r.all (s.contains ·) && s.all (r.contains ·) &&
    (!weighted || r.all (fun a => r.all (fun b =>
      a.1 != b.1 || r.count a * s.count b == r.count b * s.count a)))

def labels [BEq I] [BEq A] (weighted : Bool) :
    List (Series I A) → List (Series I A)
  | [] => []
  | r :: rs =>
    let q := labels weighted rs
    if q.any (same weighted r) then q else r :: q

open Progression

def intensity (weighted : Bool) (n : Nat) :=
  if weighted then n else if n = 0 then 0 else 1

def counts [BEq I] [BEq A] (weighted : Bool) (r : Series I A) : Family I A :=
  fun i u => intensity weighted (r.count (i,u))

section States
variable [BEq I] [LawfulBEq I] [BEq A] [LawfulBEq A]

theorem empty_cell (w : Bool) (r : Series I A) (i : I) (u : List A) :
    counts w r i u = 0 ↔ (i,u) ∉ r := by
  unfold counts intensity
  cases w <;> by_cases e : (i,u) ∈ r <;> simp [List.count_eq_zero,e]

theorem compare_rows (w : Bool) (r s : Series I A) :
    same w r s ↔ ∀ i, proportional (counts w r i) (counts w s i) := by
  simp only [same, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq, cross_iff, empty_cell]
  constructor
  · rintro ⟨⟨rs,sr⟩,h⟩ i
    have eq (u) : (i,u) ∈ r ↔ (i,u) ∈ s := ⟨rs _,sr _⟩
    refine ⟨fun u => not_congr (eq u),?_⟩
    intro u v
    cases w with
    | false =>
      have id (a) : counts false r i a = counts false s i a := by
        simp [counts,intensity,List.count_eq_zero,eq]
      rw [id,id,Nat.mul_comm]
    | true =>
      by_cases a : (i,u) ∈ r
      · by_cases b : (i,v) ∈ r
        · exact (h.resolve_left (by decide) _ a _ b).resolve_left (fun z => z rfl)
        · rw [(empty_cell _ _ _ _).mpr b,(empty_cell _ _ _ _).mpr ((not_congr (eq v)).mp b)]
          simp
      · rw [(empty_cell _ _ _ _).mpr a,(empty_cell _ _ _ _).mpr ((not_congr (eq u)).mp a)]
        simp
  · intro h
    have eq (a : I × List A) : a ∈ r ↔ a ∈ s := by
      have := (h a.1).1 a.2
      exact ⟨fun e => Classical.byContradiction fun n => (this.mpr n) e,
        fun e => Classical.byContradiction fun n => (this.mp n) e⟩
    refine ⟨⟨fun a => (eq a).mp,fun a => (eq a).mpr⟩,?_⟩
    cases w with
    | false => exact Or.inl rfl
    | true =>
      right
      rintro ⟨i,u⟩ _ ⟨j,v⟩ _
      by_cases e : i = j
      · subst j; exact Or.inr ((h i).2 u v)
      · exact Or.inl e

theorem state_iff (w : Bool) (d : Series I A) (h k : List A) :
    Quotient.mk (shared (counts w d)) h = Quotient.mk (shared (counts w d)) k ↔
    same w (past d h) (past d k) := by
  rw [compare_rows]
  have eq (u : List A) : counts w (past d u) = tail (counts w d) u := by
    funext i a
    unfold counts tail
    rw [all_counts]
  rw [eq,eq]
  exact ⟨Quotient.exact, fun a => Quotient.sound (show (shared (counts w d)).r h k from a)⟩

theorem classes (w : Bool) (t : List (Series I A)) :
    ((labels w t).Pairwise (fun r s => ¬ same w r s)) ∧
    (∀ r ∈ labels w t, r ∈ t) ∧
    ∀ r ∈ t, ∃ s ∈ labels w t, same w r s := by
  induction t with
  | nil => simp [labels]
  | cons r rs ih =>
    simp only [labels]
    split
    · rename_i h
      refine ⟨ih.1,fun x hx => List.mem_cons_of_mem _ (ih.2.1 x hx),?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with e|m
      · subst x; exact List.any_eq_true.mp h
      · exact ih.2.2 _ m
    · rename_i h
      refine ⟨List.pairwise_cons.mpr ⟨?_,ih.1⟩,?_,?_⟩
      · exact fun s hs t => h (List.any_eq_true.mpr ⟨s,hs,t⟩)
      · intro x hx
        exact List.mem_cons.mpr ((List.mem_cons.mp hx).imp id (ih.2.1 _))
      · intro x hx
        rcases List.mem_cons.mp hx with e|m
        · subst x
          exact ⟨r,List.mem_cons_self,(compare_rows _ _ _).mpr
            fun _ => ⟨1,1,Nat.zero_lt_one,Nat.zero_lt_one,fun _ => rfl⟩⟩
        · obtain ⟨s,hs,u⟩ := ih.2.2 x m
          exact ⟨s,List.mem_cons_of_mem _ hs,u⟩

omit [LawfulBEq I] [LawfulBEq A] in
def observed (d : Series I A) := (cuts d).filter fun r => !r.isEmpty

omit [BEq I] [LawfulBEq I] in
theorem observed_iff (d r : Series I A) :
    r ∈ observed d ↔ ∃ h, past d h ≠ [] ∧ past d h = r := by
  simp only [observed, List.mem_filter, Bool.not_eq_true']
  constructor
  · rintro ⟨t,u⟩
    obtain ⟨h,e⟩ := origins (bound d) d _ t
    subst r
    exact ⟨h,by simpa using u,rfl⟩
  · rintro ⟨h,n,rfl⟩
    exact ⟨coverage d h _ (bounded d) n,by simpa using n⟩

end States

theorem count_distinct (xs ys : List X) (unique : xs.Nodup)
    (covered : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨ne,rest⟩ := List.nodup_cons.mp unique
    have h := covered _ List.mem_cons_self
    have n := ih (ys.erase x) rest (fun y m =>
      (List.mem_erase_of_ne (show y ≠ x from fun e => ne (e ▸ m))).mpr
        (covered _ (List.mem_cons_of_mem _ m)))
    rw [List.length_erase_of_mem h] at n
    have := List.length_pos_of_mem h
    rw [List.length_cons]
    omega

/-- 任意充分的编码都要区分这些已见历史。库外的全零状态另计。 -/
def StateMinimum [BEq I] [BEq A] (w : Bool) (d : Series I A) (n : Nat) : Prop :=
  (∃ q : List (Quotient (shared (counts w d))), q.length = n ∧ q.Nodup ∧
    ∀ z, z ∈ q ↔ ∃ h, past d h ≠ [] ∧ Quotient.mk (shared (counts w d)) h = z) ∧
  ∀ (Y : Type) (code : List A → Y) (s : List Y),
    (∀ h, past d h ≠ [] → code h ∈ s) →
    (∀ h k, past d h ≠ [] → past d k ≠ [] → code h = code k →
      ∀ i, proportional (tail (counts w d) h i) (tail (counts w d) k i)) → n ≤ s.length

theorem state_certificate [BEq I] [LawfulBEq I] [BEq A] [LawfulBEq A]
    (w : Bool) (d : Series I A) (n : Nat) (size : (labels w (observed d)).length = n) :
    StateMinimum w d n := by
  classical
  let t := labels w (observed d)
  obtain ⟨nd,sub,hit⟩ := classes w (observed d)
  let hist (r) := if h : r ∈ observed d then
      Classical.choose ((observed_iff d r).mp h) else []
  have chosen (r) (m : r ∈ t) : past d (hist r) ≠ [] ∧ past d (hist r) = r := by
    dsimp [hist]
    rw [dif_pos (sub _ m)]
    exact Classical.choose_spec ((observed_iff d r).mp (sub _ m))
  let q := fun h => Quotient.mk (shared (counts w d)) h
  have injective (Y : Type) (c : List A → Y)
      (ok : ∀ h k, past d h ≠ [] → past d k ≠ [] → c h = c k → q h = q k) :
      (t.map (fun r => c (hist r))).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ nd
    intro a b ha hb ne eq
    have sameRow := (state_iff w d _ _).mp (ok _ _ (chosen a ha).1 (chosen b hb).1 eq)
    rw [(chosen a ha).2,(chosen b hb).2] at sameRow
    exact ne sameRow
  constructor
  · refine ⟨t.map (fun r => q (hist r)), (List.length_map _).trans size,
      injective _ q (fun _ _ _ _ h => h),?_⟩
    intro z
    constructor
    · intro hz
      obtain ⟨r,m,e⟩ := List.mem_map.mp hz
      exact ⟨hist r,(chosen r m).1,e⟩
    · rintro ⟨h,p,rfl⟩
      obtain ⟨s,hs,u⟩ := hit _ ((observed_iff d _).mpr ⟨h,p,rfl⟩)
      refine List.mem_map.mpr ⟨s,hs,Eq.symm ((state_iff _ _ _ _).mpr ?_)⟩
      rw [(chosen s hs).2]
      exact u
  · intro Y code s fill fine
    have h := injective Y code fun a b ha hb e =>
      Quotient.sound (show (shared (counts w d)).r a b from fine a b ha hb e)
    have sub' : ∀ y ∈ t.map (fun r => code (hist r)), y ∈ s := by
      intro y hy
      obtain ⟨r,m,rfl⟩ := List.mem_map.mp hy
      exact fill _ (chosen r m).1
    have z := count_distinct _ _ h sub'
    rw [List.length_map] at z
    exact size ▸ z

/-! ## 合查、分门与改动案界的对照 -/

/-- 若后两行都用同一对列，按支集选择独占列的办法可能失效。
    这种失败只说明当前证书没有给出上界。 -/
def overlap : Series Nat Nat :=
  [(0,[0,0]),(0,[0,1]),(0,[1,0]),(0,[1,1]),(0,[1,1])]

theorem cover_failure :
    tri (cuts overlap) (select (cuts overlap)) ∧
    ¬cover (cuts overlap) (select (cuts overlap)) := by decide

open CaseSeries Progression.Evidence

def pooled : Series Nat Report := archive.map (0,·)

def byBook : Series Nat Report :=
  (plain zhang).map (0,·) ++ (plain wang).map (1,·) ++
    (plain wind).map (2,·) ++ testCold.map (3,·)

def firstBooks : Series Nat Report := training.map (0,·)

def continuous : Series Nat Report :=
  (training ++ plain wind ++ plain cold).map (0,·)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

def unsplitByBook : Series Nat Report :=
  (plain zhang).map (0,·) ++ (plain wang).map (1,·) ++
    (plain wind).map (2,·) ++ (plain cold).map (3,·)

/-- C 门下一诊仅明载热且此段完结的次数。右项取另外两门的完整后缀。 -/
def cross (r : Series Nat Report) :=
  r.count (3,[px]) = 2 * r.count (0,[pp,xx,xx,xx,xx,xx,xx]) +
    r.count (1,[px,xx,xx,xx,xx])

theorem cross_book (h : List Report) : cross (past byBook h) := by
  by_cases e : past byBook h = []
  · rw [e]; unfold cross; decide
  · have allRows : (cuts byBook).all (fun r => r.count (3,[px]) ==
        2 * r.count (0,[pp,xx,xx,xx,xx,xx,xx]) + r.count (1,[px,xx,xx,xx,xx])) := by
      decide +kernel
    exact eq_of_beq (List.all_eq_true.mp allRows _ (coverage byBook h _ (bounded byBook) e))

theorem cross_lost :
    (past byBook []).count (3,[px]) = 2 ∧ (past unsplitByBook []).count (3,[px]) = 0 ∧
    ¬ cross (past unsplitByBook []) := by
  unfold cross
  decide +kernel

theorem first_cut : check (cuts firstBooks) 46 := by decide +kernel
theorem continuous_cut : check (cuts continuous) 53 := by decide +kernel
theorem pooled_cut : check (cuts pooled) 48 := by decide +kernel
theorem separate_cut : check (cuts byBook) 63 := by decide +kernel

theorem pooled_minimum (φ) (e : ExactSupport φ) :
    Minimum (outputs pooled φ) 48 := certificate pooled 48 pooled_cut φ e

theorem separate_minimum (φ) (e : ExactSupport φ) :
    Minimum (outputs byBook φ) 63 := certificate byBook 63 separate_cut φ e

theorem four_books :
    Minimum (outputs pooled raw) 48 ∧ Minimum (outputs pooled presence) 48 ∧
    Minimum (outputs byBook raw) 63 ∧ Minimum (outputs byBook presence) 63 :=
  ⟨pooled_minimum _ readings.1,pooled_minimum _ readings.2,
   separate_minimum _ readings.1,separate_minimum _ readings.2⟩

theorem first_minimum (φ) (e : ExactSupport φ) :
    Minimum (outputs firstBooks φ) 46 :=
  certificate firstBooks 46 first_cut φ e

theorem continuous_minimum (φ) (e : ExactSupport φ) :
    Minimum (outputs continuous φ) 53 :=
  certificate continuous 53 continuous_cut φ e

def NonnegativeBoth (d : Series Nat Report) (n : Nat) :=
  PositiveMinimum (outputs d raw) n ∧ PositiveMinimum (outputs d presence) n

theorem both_readings (d : Series Nat Report) (n : Nat) (t : check (cuts d) n) :
    NonnegativeBoth d n := by
  refine ⟨nonnegative d n t _ readings.1 (fun _ => Rat.natCast_nonneg),
    nonnegative d n t _ readings.2 ?_⟩
  intro k
  unfold presence
  split <;> decide

theorem positive_machines :
    NonnegativeBoth firstBooks 46 ∧ NonnegativeBoth pooled 48 ∧
    NonnegativeBoth byBook 63 ∧ NonnegativeBoth continuous 53 :=
  ⟨both_readings _ _ first_cut,both_readings _ _ pooled_cut,
   both_readings _ _ separate_cut,both_readings _ _ continuous_cut⟩

theorem pooled_states :
    StateMinimum false pooled 54 ∧ StateMinimum true pooled 55 :=
  ⟨state_certificate false pooled 54 (by decide +kernel),
   state_certificate true pooled 55 (by decide +kernel)⟩

theorem separate_states :
    StateMinimum false byBook 67 ∧ StateMinimum true byBook 67 :=
  ⟨state_certificate false byBook 67 (by decide +kernel),
   state_certificate true byBook 67 (by decide +kernel)⟩

theorem first_states :
    StateMinimum false firstBooks 47 ∧ StateMinimum true firstBooks 47 :=
  ⟨state_certificate false firstBooks 47 (by decide +kernel),
   state_certificate true firstBooks 47 (by decide +kernel)⟩

theorem continuous_states :
    StateMinimum false continuous 58 ∧ StateMinimum true continuous 58 :=
  ⟨state_certificate false continuous 58 (by decide +kernel),
   state_certificate true continuous 58 (by decide +kernel)⟩

/-! ## 两界未相遇时

无需假设选列成功。候选未通过时，从所有非零位置逐个保留三角见证，
上界至多使用全部不同的非零列。上下界不同就保留这一段范围。 -/

def positions (t : List (List C)) : Pairing C :=
  t.flatMap fun r => r.map (fun c => (r,c))

def thin [BEq C] (t : List (List C)) : Pairing C → Pairing C
  | [] => []
  | (r,c)::p =>
    let q := thin t p
    if t.contains r && r.contains c && q.all (fun a => !(r.contains a.2))
    then (r,c)::q else q

def distinctColumns [BEq C] : Pairing C → Pairing C
  | [] => []
  | z::p =>
    let q := distinctColumns p
    if q.any (fun a => a.2 == z.2) then q else z::q

def narrow [BEq C] (t : List (List C)) :=
  let p := select t
  if tri t p && cover t p then p else thin t (positions t)

def wide [BEq C] (t : List (List C)) :=
  let p := select t
  if cover t p then p else distinctColumns (positions t)

theorem lower_ready [BEq C] (t : List (List C)) : tri t (narrow t) := by
  have ready (p : Pairing C) : tri t (thin t p) := by
    induction p with
    | nil => rfl
    | cons z p ih =>
      rcases z with ⟨r,c⟩
      simp only [thin]
      split
      · rename_i e
        exact Bool.and_eq_true_iff.mpr ⟨e,ih⟩
      · exact ih
  simp only [narrow]
  split
  · rename_i e
    exact (Bool.and_eq_true_iff.mp e).1
  · exact ready _

theorem includes [BEq C] [LawfulBEq C] (p : Pairing C) :
    ∀ z ∈ p, (distinctColumns p).any (fun a => a.2 == z.2) := by
  induction p with
  | nil => simp
  | cons z p ih =>
    intro a m
    simp only [distinctColumns]
    split
    · rename_i e
      rcases List.mem_cons.mp m with eq|h
      · subst a; exact e
      · exact ih _ h
    · rcases List.mem_cons.mp m with eq|h
      · subst a; simp
      · exact Bool.or_eq_true_iff.mpr (.inr (ih _ h))

theorem upper_ready [BEq C] [LawfulBEq C] (t : List (List C)) :
    cover t (wide t) := by
  simp only [wide]
  split
  · assumption
  apply List.all_eq_true.mpr
  intro r hr
  apply Bool.or_eq_true_iff.mpr
  left
  apply List.isEmpty_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c hc
  obtain ⟨m,h⟩ := List.mem_filter.mp ((mem_uniq _).mp hc)
  have e := includes (positions t) (r,c) (List.mem_flatMap.mpr ⟨r,hr,List.mem_map_of_mem m⟩)
  simp only [Bool.not_eq_true'] at h
  exact Bool.false_ne_true (h.symm.trans e)

theorem bounds [BEq A] [LawfulBEq A] [BEq I] [LawfulBEq I] (d : Series I A)
    (φ : Nat → Rat) (e : ExactSupport φ) :
    (∀ b, Realizes (outputs d φ) b → (narrow (cuts d)).length ≤ b.length) ∧
    (∃ b, b.length = (wide (cuts d)).length ∧ Realizes (outputs d φ) b) ∧
    ((∀ n, 0 ≤ φ n) → ∃ b, b.length = (wide (cuts d)).length ∧
      Dynamics True (outputs d φ) b ∧ ∀ v ∈ b, ∀ h, 0 ≤ v h) := by
  refine ⟨lower d _ (lower_ready _) _ e,
    ⟨_,List.length_map _,upper_for False d _ (upper_ready _) φ e False.elim⟩,?_⟩
  intro pos
  refine ⟨_,List.length_map _,upper_for True d _ (upper_ready _) φ e (fun _ => pos),?_⟩
  intro v hv h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hv
  exact pos _

theorem unresolved_interval :
    (narrow (cuts overlap)).length = 3 ∧ (wide (cuts overlap)).length = 7 := by decide

end MedicalHarness.Unified.HistoryCertificate
