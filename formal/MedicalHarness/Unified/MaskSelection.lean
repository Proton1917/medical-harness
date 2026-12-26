import Std

/-! 三方记录只按整串缺录的位置各自筛选。以下证明有限计数界，
    不假设不同位置的医学信息独立。随机量只用于寻找固定筛选表。 -/
namespace MedicalHarness.Unified.MaskSelection

variable {α β : Type} {n M : Nat}

/-! 有限求和。所有均值不等式都先乘去分母。 -/

def total (l : List α) (f : α → Nat) := (l.map f).sum

private theorem add_total (l : List α) (f g : α → Nat) :
    total l (fun x => f x + g x) = total l f + total l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

private theorem mul_total (k : Nat) (l : List α) (f : α → Nat) :
    k * total l f = total l (fun x => k * f x) := by
  induction l with
  | nil => simp [total]
  | cons a l ih =>
    simp only [total, List.map_cons, List.sum_cons, Nat.mul_add] at *
    rw [ih]

private theorem const_total (l : List α) (k : Nat) :
    total l (fun _ => k) = l.length * k := by
  change ((l.map (Function.const α k)).sum) = _
  rw [List.map_const, List.sum_replicate_nat]

private theorem compare_total {l : List α} {f g : α → Nat}
    (h : ∀ x ∈ l, f x ≤ g x) : total l f ≤ total l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (h x (by simp)) (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))

private theorem swap_total (l : List α) (r : List β) (f : α → β → Nat) :
    total l (fun x => total r (f x)) = total r (fun y => total l (fun x => f x y)) := by
  induction l with
  | nil => simp [total, List.map_const', List.sum_replicate_nat]
  | cons x xs ih =>
    change total r (f x) + total xs _ = total r (fun y => f x y + total xs (fun z => f z y))
    rw [add_total, ih]

private theorem bind_total (l : List α) (r : List β) {γ : Type} (g : α → β → γ)
    (f : γ → Nat) : total (l.flatMap fun a => r.map (g a)) f =
    total l (fun a => total r (fun b => f (g a b))) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [total, List.flatMap_cons, List.map_append, List.sum_append_nat, List.map_map,
      List.map_cons, List.sum_cons] at *
    rw [ih]
    rfl

private theorem average (l : List α) (f : α → Nat) (k : Nat) (pos : 0 < l.length)
    (h : l.length * k ≤ total l f) : ∃ x ∈ l, k ≤ f x := by
  apply Classical.byContradiction
  intro no
  have u : ∀ x ∈ l, f x + 1 ≤ (fun _ => k) x :=
    fun x hx => Nat.lt_of_not_ge (fun e => no ⟨x, hx, e⟩)
  have z := compare_total u
  rw [add_total, const_total, const_total, Nat.mul_one] at z
  omega

open scoped Classical

noncomputable def one (P : Prop) := if P then 1 else 0
noncomputable def pick (l : List α) (P : α → Prop) := l.filter fun x => decide (P x)

private theorem pick_iff {l : List α} {P : α → Prop} {x : α} :
    x ∈ pick l P ↔ x ∈ l ∧ P x := by simp [pick]

private theorem pick_length (l : List α) (P : α → Prop) :
    (pick l P).length = total l (fun x => one (P x)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : P a <;> simp [pick, one, h, total, Nat.add_comm] at * <;> exact ih

private theorem subset_size {l r : List α} (uniq : l.Nodup)
    (sub : ∀ x ∈ l, x ∈ r) : l.length ≤ r.length := by
  induction l generalizing r with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    obtain ⟨outside, nodup⟩ := List.nodup_cons.mp uniq
    have ha := sub a (by simp)
    have rest : ∀ x ∈ l, x ∈ r.erase a := by
      intro x hx
      have ne : x ≠ a := by rintro rfl; exact outside hx
      exact (List.mem_erase_of_ne ne).mpr (sub x (by simp [hx]))
    have size := ih nodup rest
    rw [List.length_erase_of_mem ha] at size
    have := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

private theorem map_unique {l : List α} {f : α → β} (h : l.Nodup)
    (inj : ∀ a b, f a = f b → a = b) : (l.map f).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp (fun {a b} ne eq => ne (inj a b eq)) h)

/-! 模 M 算术。模数无需为素数。 -/

private theorem commute (a b : Fin M) : a + b = b + a := by
  apply Fin.ext
  simp only [Fin.val_add, Nat.add_comm]

private theorem regroup (a b c : Fin M) : a + b + c = a + (b + c) := by
  apply Fin.ext
  simp only [Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

private theorem interchange (a b c d : Fin M) : a + b + (c + d) = a + c + (b + d) := by
  rw [regroup, ←regroup b, commute b c, regroup c, ←regroup]

private theorem undo (u a : Fin M) : u - a + a = u := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_sub, Nat.mod_add_mod, Nat.add_right_comm, Nat.sub_add_cancel
    (Nat.le_of_lt a.isLt), Nat.add_mod_left, Nat.mod_eq_of_lt u.isLt]

private theorem cancel (a b c : Fin M) : a + b = a + c ↔ b = c := by
  constructor
  · intro h
    letI : NeZero M := ⟨Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩
    have r := congrArg (fun t => (0 - a) + t) h
    simpa only [←regroup, undo, Fin.zero_add] using r
  · exact fun e => e ▸ rfl

private theorem range_unique (k : Nat) : (List.finRange k).Nodup := by
  induction k with
  | zero => exact List.nodup_nil
  | succ k ih =>
    rw [List.finRange_succ, List.nodup_cons]
    exact ⟨by simp [Fin.succ_ne_zero], map_unique ih (fun _ _ => Fin.succ_inj.mp)⟩

private theorem single (r : Fin M) :
    total (List.finRange M) (fun a => one (a = r)) = 1 := by
  rw [← pick_length]
  have h := (range_unique M).count (a := r)
  rw [List.count_eq_length_filter, if_pos (List.mem_finRange _)] at h
  have e : pick (List.finRange M) (fun a => a = r) = (List.finRange M).filter (fun a => a == r) := by
    apply List.filter_congr
    intro a _
    by_cases he : a = r <;> simp [he]
  rw [e, h]

/-! 每点独立取值，逐点加到各自的缺录集。 -/

abbrev Mask (n : Nat) := Fin n → Bool
abbrev Weights (n M : Nat) := Fin n → Fin M

def draw (M : Nat) : (n : Nat) → List (Weights n M)
  | 0 => [Fin.elim0]
  | n + 1 => (draw M n).flatMap fun w =>
      (List.finRange M).map fun a => Fin.cases (motive := fun _ => Fin M) a w

private theorem sample_size (M n : Nat) : (draw M n).length = M ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [draw, List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
      List.sum_replicate_nat, ih, Nat.pow_succ]

variable [NeZero M]

def weigh : {n : Nat} → Weights n M → Mask n → Fin M
  | 0, _, _ => 0
  | n + 1, w, s => (if s 0 then w 0 else 0) +
      weigh (n := n) (fun i => w i.succ) (fun i => s i.succ)

omit [NeZero M] in
private theorem solve_add (a b c : Fin M) : a + b = c ↔ a = c - b := by
  rw [commute a b, ←cancel b a (c-b), commute b (c-b), undo]

/-- 两个不同的掩码恰以 1/M 的比例同值。遇到差异位时该点的权完全确定。 -/
theorem collision_count {s t : Mask n} (ne : s ≠ t) :
    M * total (draw M n) (fun w => one (weigh w s = weigh w t)) = (draw M n).length := by
  induction n with
  | zero => exact (ne (funext (fun i => Fin.elim0 i))).elim
  | succ n ih =>
    let u : Mask n := fun i => s i.succ
    let v : Mask n := fun i => t i.succ
    rw [draw, bind_total]
    simp only [List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
      List.sum_replicate_nat]
    have clean (a : Fin M) (w : Weights n M) (x : Mask (n+1)) :
        weigh (Fin.cases (motive := fun _ => Fin M) a w) x =
        (if x 0 then a else 0) + weigh w (fun i => x i.succ) := by
      simp only [weigh, Fin.cases_zero, Fin.cases_succ]
    simp only [clean]
    by_cases e : s 0 = t 0
    · have diff : u ≠ v := by
        intro z
        apply ne
        funext i
        exact Fin.cases e (fun j => congrFun z j) i
      simp only [e, cancel, const_total, List.length_finRange, ←mul_total]
      rw [ih diff, Nat.mul_comm]
    · have step (w : Weights n M) :
          total (List.finRange M) (fun a => one
            ((if s 0 then a else 0) + weigh w u = (if t 0 then a else 0) + weigh w v)) = 1 := by
        cases h : s 0 <;> cases g : t 0 <;> simp only [h, g, reduceCtorEq, ↓reduceIte,
          Fin.zero_add] at *
        · contradiction
        · simp only [eq_comm (a := weigh w u), solve_add]
          exact single _
        · simp only [solve_add]
          exact single _
        · contradiction
      unfold u v at step
      simp only [step, const_total, Nat.one_mul, Nat.mul_comm]


/-- s、t、v 分别记录三方在每一列是否整串缺录。 -/
structure Edge (n : Nat) where
  s : Mask n
  t : Mask n
  v : Mask n

def partition (x : Edge n) : Prop :=
  ∀ i, (x.s i).toNat + (x.t i).toNat + (x.v i).toNat = 1

def share (x y : Edge n) : Prop := x.s = y.s ∨ x.t = y.t ∨ x.v = y.v

noncomputable def neighbors (E : List (Edge n)) (x : Edge n) :=
  pick E fun y => share x y ∧ x ≠ y

def clash (w : Weights n M) (x y : Edge n) :=
  weigh w x.s = weigh w y.s ∧ weigh w x.t = weigh w y.t

def clean (E : List (Edge n)) (w : Weights n M) (x : Edge n) :=
  ∀ y ∈ neighbors E x, ¬clash w x y

private theorem two_determine {x y : Edge n} (px : partition x) (py : partition y)
    (s : x.s = y.s) (t : x.t = y.t) : x = y := by
  have v : x.v = y.v := by
    funext i
    have f := px i
    have g := py i
    rw [s, t] at f
    have h := Nat.add_left_cancel (f.trans g.symm)
    cases a : x.v i <;> cases b : y.v i <;> simp [a,b] at h <;> rfl
  cases x
  cases y
  simp_all

/-- 第三方只需知道自己的缺录集。 -/
theorem complement_sum (w : Weights n M) (x : Edge n) (p : partition x) :
    weigh w x.s + weigh w x.t = weigh w (fun i => !x.v i) := by
  induction n with
  | zero => exact Fin.zero_add _
  | succ n ih =>
    let y : Edge n := ⟨fun i => x.s i.succ, fun i => x.t i.succ, fun i => x.v i.succ⟩
    have tail := ih (fun i => w i.succ) y (fun i => p i.succ)
    have head : (if x.s 0 then w 0 else 0) + (if x.t 0 then w 0 else 0) =
        (if !x.v 0 then w 0 else 0) := by
      have h := p 0
      cases s : x.s 0 <;> cases t : x.t 0 <;> cases v : x.v 0 <;> simp_all
    simp only [weigh]
    rw [interchange, head, tail]

private theorem neighbor_bound {x y : Edge n} (px : partition x) (py : partition y) (ne : x ≠ y) :
    M * total (draw M n) (fun w => one (clash w x y)) ≤ (draw M n).length := by
  have oneSide (s t : Mask n) (d : s ≠ t) (f : ∀ w : Weights n M, clash w x y → weigh w s = weigh w t) :
      M * total (draw M n) (fun w => one (clash w x y)) ≤ (draw M n).length := by
    apply Nat.le_trans _ (Nat.le_of_eq (collision_count (M := M) d))
    apply Nat.mul_le_mul_left
    apply compare_total
    intro w _
    by_cases h : clash w x y
    · simp [one, h, f w h]
    · simp [one, h]
  by_cases s : x.s = y.s
  · exact oneSide x.t y.t (fun eq => ne (two_determine px py s eq)) (fun _ h => h.2)
  · exact oneSide x.s y.s s (fun _ h => h.1)

private theorem union_bound (P : α → Prop) (l : List α) :
    1 ≤ one (∀ y ∈ l, ¬P y) + total l (fun y => one (P y)) := by
  induction l with
  | nil => simp [one]
  | cons a l ih =>
    by_cases h : P a
    · simp [one, h, total]
    · have same : (∀ y ∈ a :: l, ¬P y) = (∀ y ∈ l, ¬P y) := by simp [h]
      have zero : one (P a) = 0 := by simp [one, h]
      rw [same]
      simpa only [total, List.map_cons, List.sum_cons, zero, Nat.zero_add] using ih

private theorem edge_bound {E : List (Edge n)} (valid : ∀ x ∈ E, partition x)
    (x : Edge n) (mem : x ∈ E) (sparse : 2 * (neighbors E x).length ≤ M) :
    (draw M n).length ≤ 2 * total (draw M n) (fun w => one (clean E w x)) := by
  let W := draw M n
  let Y := neighbors E x
  let f (w : Weights n M) := one (clean E w x)
  let g (w : Weights n M) (y : Edge n) := one (clash w x y)
  have blocked : M * total W (fun w => total Y (g w)) ≤ Y.length * W.length := by
    rw [swap_total, mul_total, ←const_total]
    apply compare_total
    intro y hy
    obtain ⟨inE, _, ne⟩ := pick_iff.mp hy
    exact neighbor_bound (valid x mem) (valid y inE) ne
  have bound : total W (fun _ => 1) ≤ total W (fun w => f w + total Y (g w)) :=
    compare_total (fun w _ => union_bound (clash w x) Y)
  rw [const_total, Nat.mul_one, add_total] at bound
  have pos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have twice := Nat.mul_le_mul_right W.length sparse
  change 2 * Y.length * W.length ≤ M * W.length at twice
  rw [Nat.mul_assoc] at twice
  have h : M * (2 * total W (fun w => total Y (g w))) ≤ M * W.length := by
    rw [Nat.mul_left_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left _ blocked) twice
  have := Nat.le_of_mul_le_mul_left h pos
  change W.length ≤ 2 * total W f
  omega

/-- 先选点权，至少半数分割不与任何邻边同时同值。
    对称交换前两方的分割也计入邻边。 -/
theorem many_clean {E : List (Edge n)} (valid : ∀ x ∈ E, partition x)
    (sparse : ∀ x ∈ E, 2 * (neighbors E x).length ≤ M) :
    ∃ w : Weights n M, E.length ≤ 2 * (pick E (clean E w)).length := by
  let W := draw M n
  have h : W.length * E.length ≤ total W (fun w => 2 * (pick E (clean E w)).length) := by
    simp only [pick_length, ←mul_total]
    rw [swap_total, mul_total, Nat.mul_comm W.length, ←const_total]
    exact compare_total (fun x hx => edge_bound valid x hx (sparse x hx))
  have pos : 0 < W.length := by
    unfold W
    rw [sample_size]
    exact Nat.pow_pos (Nat.pos_of_ne_zero (NeZero.ne M))
  obtain ⟨w, _, good⟩ := average _ _ _ pos h
  exact ⟨w, good⟩


/-- B 中没有非平凡三项等差数列，三项都按模 M 比较。 -/
def free (B : List (Fin M)) := ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, a + b = c + c → a = c ∧ b = c

abbrev Shift (M : Nat) := Fin M × Fin M

def offsets (M : Nat) :=
  (List.finRange M).flatMap fun a => (List.finRange M).map fun b => (a,b)

private theorem shift_size (M : Nat) : (offsets M).length = M * M := by
  simp only [offsets, List.length_flatMap, List.length_map, List.length_finRange,
    List.map_const', List.sum_replicate_nat]

def accepts (B : List (Fin M)) (w : Weights n M) (d : Shift M) (x : Edge n) :=
  d.1 + weigh w x.s ∈ B ∧ d.2 + weigh w x.t ∈ B ∧
  ∃ u ∈ B, d.1 + d.2 + weigh w (fun i => !x.v i) = u + u

private theorem synchronize {B : List (Fin M)} (f : free B)
    {w : Weights n M} {d : Shift M} {x : Edge n} (p : partition x) (h : accepts B w d x) :
    ∃ u ∈ B, d.1 + weigh w x.s = u ∧ d.2 + weigh w x.t = u ∧
       d.1 + d.2 + weigh w (fun i => !x.v i) = u + u := by
  obtain ⟨a, b, u, hu, eq⟩ := h
  refine ⟨u, hu, ?_⟩
  have pair := f _ a _ b _ hu (by rw [interchange, complement_sum w x p, eq])
  exact ⟨pair.1, pair.2, eq⟩

/-- 共用任一端时，两边都通过初筛就迫使前两处各自碰撞。
    共用第三端时，用 B 中倍数的唯一性。 -/
theorem shared_collision {B : List (Fin M)} (f : free B)
    {w : Weights n M} {d : Shift M} {x y : Edge n} (px : partition x) (py : partition y)
    (hx : accepts B w d x) (hy : accepts B w d y) (same : share x y) : clash w x y := by
  obtain ⟨u, hu, a, b, c⟩ := synchronize f px hx
  obtain ⟨v, hv, i, j, k⟩ := synchronize f py hy
  have eq : u = v := by
    rcases same with hs | ht | hv'
    · rw [←a, ←i, hs]
    · rw [←b, ←j, ht]
    · rw [hv'] at c
      exact (f u hu u hu v hv (c.symm.trans k)).1
  exact ⟨(cancel _ _ _).mp (a.trans (eq.trans i.symm)),
         (cancel _ _ _).mp (b.trans (eq.trans j.symm))⟩

private theorem accepts_count {B : List (Fin M)} (nd : B.Nodup)
    (w : Weights n M) {x : Edge n} (p : partition x) :
    B.length ≤ total (offsets M) (fun d => one (accepts B w d x)) := by
  let choose (u : Fin M) : Shift M := (u - weigh w x.s, u - weigh w x.t)
  have inj : ∀ a b, choose a = choose b → a = b := by
    intro a b eq
    have z := congrArg (fun d : Shift M => d.1 + weigh w x.s) eq
    simpa only [choose, undo] using z
  rw [←pick_length, ←List.length_map (f := choose) (as := B)]
  apply subset_size (map_unique nd inj)
  intro d hd
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hd
  apply pick_iff.mpr
  refine ⟨List.mem_flatMap.mpr ⟨_,List.mem_finRange _,List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩⟩,
          ?_, ?_, u, hu, ?_⟩
  · simpa only [choose, undo] using hu
  · simpa only [choose, undo] using hu
  · simp only [choose, ←complement_sum w x p, interchange (u - weigh w x.s) (u - weigh w x.t),
      undo]

private theorem many_offsets {E : List (Edge n)} (valid : ∀ x ∈ E, partition x)
    {B : List (Fin M)} (nd : B.Nodup) (w : Weights n M) :
    ∃ d : Shift M, E.length * B.length ≤ M * M * (pick E (accepts B w d)).length := by
  have pos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne _)
  have h : (offsets M).length * (E.length * B.length) ≤
      total (offsets M) (fun d => M * M * (pick E (accepts B w d)).length) := by
    simp only [pick_length, ←mul_total, shift_size]
    apply Nat.mul_le_mul_left
    rw [swap_total, ←const_total]
    exact compare_total (fun x hx => accepts_count nd w (valid x hx))
  have size : 0 < (offsets M).length := by rw [shift_size]; exact Nat.mul_pos pos pos
  obtain ⟨d, _, ok⟩ := average _ _ _ size h
  exact ⟨d, ok⟩

/-- 只要各自的掩码出现在保留表，三方就各自放行。 -/
def appears (A : List (Edge n)) (x : Edge n) :=
  (∃ a ∈ A, a.s = x.s) ∧ (∃ b ∈ A, b.t = x.t) ∧ (∃ c ∈ A, c.v = x.v)

def induced (E A : List (Edge n)) :=
  A.Nodup ∧ (∀ x, x ∈ A ↔ x ∈ E ∧ appears A x) ∧
  ∀ x ∈ A, ∀ y ∈ A, share x y → x = y

/-- 三份本地表合并时，不会混用不同分割。 -/
theorem no_mixing {E A : List (Edge n)} (ok : induced E A)
    {x y z : Edge n} (a : x ∈ A) (b : y ∈ A) (c : z ∈ A)
    (permitted : (⟨x.s, y.t, z.v⟩ : Edge n) ∈ E) : x = y ∧ y = z := by
  let r : Edge n := ⟨x.s, y.t, z.v⟩
  have h : r ∈ A := (ok.2.1 r).mpr
    ⟨permitted, ⟨x,a,rfl⟩, ⟨y,b,rfl⟩, ⟨z,c,rfl⟩⟩
  have l := ok.2.2 x a r h (.inl rfl)
  have m := ok.2.2 y b r h (.inr (.inl rfl))
  have u := ok.2.2 z c r h (.inr (.inr rfl))
  exact ⟨l.trans m.symm, m.trans u.symm⟩

noncomputable def selected (E : List (Edge n)) (B : List (Fin M)) (w : Weights n M) (d : Shift M) :=
  pick (pick E (clean E w)) (accepts B w d)

theorem local_selection {E : List (Edge n)} (nd : E.Nodup) (valid : ∀ x ∈ E, partition x)
    {B : List (Fin M)} (f : free B) (w : Weights n M) (d : Shift M) :
    induced E (selected E B w d) := by
  let A := selected E B w d
  have mem (x : Edge n) (hx : x ∈ A) : (x ∈ E ∧ clean E w x) ∧ accepts B w d x :=
    ⟨pick_iff.mp (pick_iff.mp hx).1, (pick_iff.mp hx).2⟩
  have isolated : ∀ x ∈ A, ∀ y ∈ E, accepts B w d y → share x y → x = y := by
    intro x hx y hy pass same
    obtain ⟨⟨inE, good⟩, hit⟩ := mem x hx
    apply Classical.byContradiction
    intro ne
    exact good y (pick_iff.mpr ⟨hy,same,ne⟩)
      (shared_collision f (valid x inE) (valid y hy) hit pass same)
  refine ⟨List.filter_sublist.nodup (List.filter_sublist.nodup nd), ?_, ?_⟩
  · intro x
    constructor
    · intro h
      exact ⟨(mem x h).1.1, ⟨x,h,rfl⟩, ⟨x,h,rfl⟩, ⟨x,h,rfl⟩⟩
    · rintro ⟨hx, ⟨a,ha,sa⟩, ⟨b,hb,tb⟩, ⟨c,hc,vc⟩⟩
      have pass : accepts B w d x := by
        unfold accepts
        rw [←sa, ←tb, ←vc]
        exact ⟨(mem a ha).2.1, (mem b hb).2.2.1, (mem c hc).2.2.2⟩
      exact (isolated a ha x hx pass (.inl sa)) ▸ ha
  · intro x hx y hy
    exact isolated x hx y (mem y hy).1.1 (mem y hy).2

/-- 任意有限分割表。模数至少为最大邻边数的两倍时，
    存在同一套权与两偏移，筛出至少 |E|·|B|/(2·M²) 个互不混配的分割。 -/
theorem mask_bound {E : List (Edge n)} (nd : E.Nodup) (valid : ∀ x ∈ E, partition x)
    (sparse : ∀ x ∈ E, 2 * (neighbors E x).length ≤ M)
    {B : List (Fin M)} (uniq : B.Nodup) (f : free B) :
    ∃ (w : Weights n M) (d : Shift M), induced E (selected E B w d) ∧
      E.length * B.length ≤ 2 * (M * M * (selected E B w d).length) := by
  obtain ⟨w, hw⟩ := many_clean valid sparse
  have valid' (x : Edge n) (hx : x ∈ pick E (clean E w)) := valid x (pick_iff.mp hx).1
  obtain ⟨d, hd⟩ := many_offsets valid' uniq w
  refine ⟨w,d,local_selection nd valid f w d,?_⟩
  have u := Nat.mul_le_mul_right B.length hw
  rw [Nat.mul_assoc] at u
  exact Nat.le_trans u (Nat.mul_le_mul_left 2 hd)


/-! 对 3m 列的全部等分表，直接枚举掩码并证明长度与度数界。 -/

def binom : Nat → Nat → Nat
  | 0, k => if k = 0 then 1 else 0
  | a+1, k => binom a k + if k = 0 then 0 else binom a (k-1)

def tail (s : Mask (n+1)) : Mask n := fun i => s i.succ
def prepend (b : Bool) (s : Mask n) : Mask (n+1) := Fin.cases b s

def size : {n : Nat} → Mask n → Nat
  | 0, _ => 0
  | _+1, s => (s 0).toNat + size (tail s)

def apart (s t : Mask n) := ∀ i, s i = true → t i = false

/-- 任取 k 个尚未被 s 占据的位置。 -/
def choices : {n : Nat} → Mask n → Nat → List (Mask n)
  | 0, _, k => if k = 0 then [Fin.elim0] else []
  | _+1, s, k => (choices (tail s) k).map (prepend false) ++
    (if s 0 then [] else if k = 0 then [] else (choices (tail s) (k-1)).map (prepend true))

private theorem size_le (s : Mask n) : size s ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have h := ih (tail s)
    rw [size]
    cases s 0 <;> simp <;> omega

private theorem mem_prepend {s : Mask (n+1)} {b : Bool} {l : List (Mask n)} :
    s ∈ l.map (prepend b) ↔ s 0 = b ∧ tail s ∈ l := by
  constructor
  · intro h
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h
    exact ⟨rfl, ht⟩
  · rintro ⟨h, mem⟩
    refine List.mem_map.mpr ⟨tail s,mem,?_⟩
    funext i
    exact Fin.cases h.symm (fun _ => rfl) i

private theorem prepend_unique (b : Bool) {l : List (Mask n)} (h : l.Nodup) :
    (l.map (prepend b)).Nodup := map_unique h fun _ _ eq => congrArg tail eq

private theorem choices_unique (s : Mask n) (k : Nat) : (choices s k).Nodup := by
  induction n generalizing k with
  | zero => simp [choices]; split <;> simp
  | succ n ih =>
    rw [choices, List.nodup_append]
    refine ⟨prepend_unique _ (ih _ _), ?_, ?_⟩
    · split
      · exact List.nodup_nil
      · split
        · exact List.nodup_nil
        · exact prepend_unique _ (ih _ _)
    · intro x hx y hy eq
      subst y
      have z := (mem_prepend.mp hx).1
      split at hy
      · contradiction
      · split at hy
        · contradiction
        · exact Bool.false_ne_true (z.symm.trans (mem_prepend.mp hy).1)

private theorem choices_iff (s t : Mask n) (k : Nat) :
    t ∈ choices s k ↔ apart s t ∧ size t = k := by
  induction n generalizing k with
  | zero =>
    have e : t = Fin.elim0 := by funext i; exact Fin.elim0 i
    have p : apart s Fin.elim0 := fun i => Fin.elim0 i
    by_cases h : k = 0 <;> simp [choices, p, size, h, e, eq_comm]
  | succ n ih =>
    have splitA : apart s t ↔ (s 0 = true → t 0 = false) ∧ apart (tail s) (tail t) :=
      ⟨fun h => ⟨h 0, fun i => h i.succ⟩, fun h i => Fin.cases h.1 h.2 i⟩
    cases a : s 0 <;> cases b : t 0 <;> cases k <;>
      simp [choices, a, b, mem_prepend, ih, splitA, size, Nat.one_add]

private theorem choices_size (s : Mask n) (k : Nat) :
    (choices s k).length = binom (n - size s) k := by
  induction n generalizing k with
  | zero => by_cases h : k = 0 <;> simp [choices, size, binom, h]
  | succ n ih =>
    have h := Nat.succ_sub (size_le (tail s))
    cases e : s 0
    · by_cases r : k = 0 <;> simp [choices, e, size, ih, h, binom, r]
    · simp [choices, e, size, ih, Nat.one_add]


def balanced (m : Nat) (x : Edge n) :=
  partition x ∧ size x.s = m ∧ size x.t = m ∧ size x.v = m

def fill (s t : Mask n) : Edge n := ⟨s, t, fun i => !(s i || t i)⟩

def table (m : Nat) : List (Edge (3*m)) :=
  (choices (n := 3*m) (fun _ => false) m).flatMap fun s => (choices s m).map (fill s)

private theorem zero_size (n : Nat) : size (n := n) (fun _ => false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact Nat.zero_add _ |>.trans ih

private theorem empty_apart (s : Mask n) : apart (fun _ => false) s := by
  intro _ h
  contradiction

private theorem parts_apart {x : Edge n} (p : partition x) : apart x.s x.t := by
  intro i h
  have g := p i
  cases k : x.t i
  · rfl
  · simp [h,k] at g
    omega

private theorem fill_valid {s t : Mask n} (h : apart s t) : partition (fill s t) := by
  intro i
  have e := h i
  cases a : s i <;> cases b : t i <;> simp [fill,a,b] at *

private theorem size_total {x : Edge n} (p : partition x) :
    size x.s + size x.t + size x.v = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have head := p 0
    have rest := ih (x := ⟨tail x.s, tail x.t, tail x.v⟩) (fun i => p i.succ)
    change size (tail x.s) + size (tail x.t) + size (tail x.v) = n at rest
    simp only [size]
    omega

theorem table_iff (m : Nat) (x : Edge (3*m)) : x ∈ table m ↔ balanced m x := by
  rw [table, List.mem_flatMap]
  constructor
  · rintro ⟨s, hs, ht0⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht0
    have a := ((choices_iff _ _ _).mp hs).2
    obtain ⟨h, b⟩ := (choices_iff _ _ _).mp ht
    have p := fill_valid h
    refine ⟨p, a, b, ?_⟩
    have q := size_total p
    change size s + size t + size (fill s t).v = _ at q
    omega
  · rintro ⟨p, hs, ht, _⟩
    have h := parts_apart p
    exact ⟨x.s, (choices_iff _ _ _).mpr ⟨empty_apart _, hs⟩,
      List.mem_map.mpr ⟨x.t, (choices_iff _ _ _).mpr ⟨h, ht⟩,
        two_determine (fill_valid h) p rfl rfl⟩⟩

theorem table_unique (m : Nat) : (table m).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro s _
    exact map_unique (choices_unique s m) (fun _ _ h => congrArg Edge.t h)
  · apply List.Pairwise.imp _ (choices_unique _ _)
    intro a b ne x hx y hy eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg Edge.s eq)

theorem table_size (m : Nat) : (table m).length = binom (3*m) m * binom (2*m) m := by
  let l := choices (n := 3*m) (fun _ => false) m
  have eq : l.map (fun s => ((choices s m).map (fill s)).length) =
        l.map (fun _ => binom (2*m) m) := by
    apply List.map_inj_left.mpr
    intro s h
    have hs := ((choices_iff _ _ _).mp h).2
    rw [List.length_map, choices_size, hs, show 3*m - m = 2*m by omega]
  rw [table, List.length_flatMap, eq, List.map_const', List.sum_replicate_nat]
  unfold l
  rw [choices_size, zero_size, Nat.sub_zero]

def rotate (x : Edge n) : Edge n := ⟨x.t, x.v, x.s⟩

private theorem rotate_balanced {m : Nat} {x : Edge n} (p : balanced m x) :
    balanced m (rotate x) := by
  refine ⟨?_, p.2.2.1, p.2.2.2, p.2.1⟩
  intro i
  have z := p.1 i
  simp only [rotate]
  omega

private theorem rotate_inj (x y : Edge n) (e : rotate x = rotate y) : x = y :=
  congrArg (fun a => rotate (rotate a)) e

private theorem degree {m : Nat} (x : Edge (3*m)) (hx : x ∈ table m)
    (r : Edge (3*m) → Edge (3*m)) (valid : ∀ y ∈ table m, balanced m (r y))
    (inj : ∀ y z, r y = r z → y = z) :
    (pick (table m) fun y => (r x).s = (r y).s).length ≤ binom (2*m) m := by
  let L := pick (table m) (fun y => (r x).s = (r y).s)
  let f := fun y => (r y).t
  have A : (L.map f).Nodup := by
    have nd : L.Nodup := List.filter_sublist.nodup (table_unique m)
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro a b ha hb ne he
    obtain ⟨ma,sa⟩ := pick_iff.mp ha
    obtain ⟨mb,sb⟩ := pick_iff.mp hb
    exact ne (inj a b (two_determine (valid a ma).1 (valid b mb).1 (sa.symm.trans sb) he))
  have sub : ∀ t ∈ L.map f, t ∈ choices (r x).s m := by
    intro t ht
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
    obtain ⟨inT,eq⟩ := pick_iff.mp hz
    rw [eq, choices_iff]
    exact ⟨parts_apart (valid z inT).1,(valid z inT).2.2.1⟩
  have z := subset_size A sub
  rw [List.length_map, choices_size, (valid x hx).2.1, show 3*m-m = 2*m by omega] at z
  exact z

theorem neighbors_size {m : Nat} (x : Edge (3*m)) (hx : x ∈ table m) :
    (neighbors (table m) x).length ≤ 3 * binom (2*m) m := by
  have v (y : Edge (3*m)) (h : y ∈ table m) := (table_iff m y).mp h
  have a := degree x hx id v (fun _ _ e => e)
  have b := degree x hx rotate (fun y h => rotate_balanced (v y h)) rotate_inj
  have c := degree x hx (fun y => rotate (rotate y))
    (fun y h => rotate_balanced (rotate_balanced (v y h)))
    (fun y z e => rotate_inj y z (rotate_inj _ _ e))
  let l := pick (table m) (fun y => x.s = y.s)
  let r := pick (table m) (fun y => x.t = y.t)
  let u := pick (table m) (fun y => x.v = y.v)
  have h : ∀ y ∈ neighbors (table m) x, y ∈ l ++ r ++ u := by
    intro y hy
    obtain ⟨mem, same, _⟩ := pick_iff.mp hy
    rw [List.mem_append,List.mem_append]
    rcases same with hs | ht | hv
    · exact .inl (.inl (pick_iff.mpr ⟨mem,hs⟩))
    · exact .inl (.inr (pick_iff.mpr ⟨mem,ht⟩))
    · exact .inr (pick_iff.mpr ⟨mem,hv⟩)
  have z := subset_size (List.filter_sublist.nodup (table_unique m)) h
  rw [List.length_append, List.length_append] at z
  change l.length ≤ _ at a
  change r.length ≤ _ at b
  change u.length ≤ _ at c
  change (neighbors (table m) x).length ≤ _ at z
  omega

/-- 等分全集时的无条件计数与局部性。B 只需逐项检查无非平凡三项等差。 -/
theorem balanced_bound (m : Nat) (large : 6 * binom (2*m) m ≤ M)
    {B : List (Fin M)} (nd : B.Nodup) (f : free B) :
    ∃ (w : Weights (3*m) M) (d : Shift M), induced (table m) (selected (table m) B w d) ∧
      binom (3*m) m * binom (2*m) m * B.length ≤
      2 * (M * M * (selected (table m) B w d).length) := by
  have s (x : Edge (3*m)) (hx : x ∈ table m) : 2 * (neighbors (table m) x).length ≤ M := by
    have z := neighbors_size x hx
    omega
  rw [←table_size]
  exact mask_bound (table_unique m) (fun x h => ((table_iff m x).mp h).1) s nd f


/-- 若两偏移被迫相同，交换前两方后仍通过初筛，两边共用第三端。
    在非空等分表上，本构造因此一条也留不下。 -/
theorem equal_shifts_fail {m : Nat} (pos : 0 < m) {B : List (Fin M)} (f : free B)
    (w : Weights (3*m) M) (a : Fin M) : selected (table m) B w (a,a) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x h
  obtain ⟨hx, raw⟩ := pick_iff.mp h
  obtain ⟨inE, safe⟩ := pick_iff.mp hx
  obtain ⟨p, hs, ht, hv⟩ := (table_iff m x).mp inE
  let y : Edge (3*m) := ⟨x.t,x.s,x.v⟩
  have py : partition y := by
    intro i
    have z := p i
    simp only [y]
    omega
  have ny : x ≠ y := by
    intro eq
    have st : x.s = x.t := congrArg Edge.s eq
    have allZero : x.s = fun _ => false := by
      funext i
      have z := parts_apart p i
      rw [←st] at z
      cases a : x.s i
      · rfl
      · exact (Bool.noConfusion ((z a).symm.trans a))
    rw [allZero, zero_size] at hs
    omega
  have iy := (table_iff m y).mpr ⟨py,ht,hs,hv⟩
  have hy : accepts B w (a,a) y := ⟨raw.2.1,raw.1,raw.2.2⟩
  have sh : share x y := .inr (.inr rfl)
  exact safe y (pick_iff.mpr ⟨iy, sh, ny⟩) (shared_collision f p py raw hy sh)

private theorem same_hits {B : List (Fin M)} {w : Weights n M} {d : Shift M}
    {x y : Edge n} (px : partition x) (py : partition y)
    (hx : accepts B w d x) (same : clash w x y) : accepts B w d y := by
  unfold accepts at *
  rw [←complement_sum w x px, same.1, same.2, complement_sum w y py] at hx
  exact hx

/-- 三列实例。位置编号从零开始。 -/
def point (i : Fin 3) : Mask 3 := fun j => j == i
def first : Edge 3 := ⟨point 0,point 1,point 2⟩
def second : Edge 3 := ⟨point 1,point 2,point 0⟩
def demo (i : Fin 3) : Fin 13 := ⟨i.val, by omega⟩
def two : List (Fin 13) := [1,2]

private theorem demo_hits : ∀ x ∈ table 1, accepts two demo (1,0) x →
    ((∀ i, x.s i = first.s i) ∧ (∀ i, x.t i = first.t i)) ∨
    ((∀ i, x.s i = second.s i) ∧ (∀ i, x.t i = second.t i)) := by
  unfold accepts
  decide

private theorem demo_members : first ∈ table 1 ∧ second ∈ table 1 ∧
    accepts two demo (1,0) first ∧ accepts two demo (1,0) second := by
  rw [table_iff,table_iff]
  unfold accepts balanced partition
  decide

private theorem demo_disjoint : ¬share first second := by
  rintro (s|t|v)
  · exact Bool.noConfusion (congrFun s 0)
  · exact Bool.noConfusion (congrFun t 1)
  · exact Bool.noConfusion (congrFun v 2)


/-- 模 13、点权 0,1,2、偏移 1,0。六种等分中恰保留两个，
    三方筛选后不出现第三个分割。 -/
theorem two_reached :
    let A := selected (table 1) two demo (1,0)
    induced (table 1) A ∧ A.length = 2 ∧ ∀ x, x ∈ A ↔ x = first ∨ x = second := by
  let A := selected (table 1) two demo (1,0)
  have freeB : free two := by unfold free; decide
  have ok : induced (table 1) A :=
    local_selection (table_unique 1) (fun z h => ((table_iff 1 z).mp h).1) freeB demo (1,0)
  obtain ⟨fi,se,hf,hs⟩ := demo_members
  have valid (x : Edge 3) (h : x ∈ table 1) := ((table_iff 1 x).mp h).1
  have raw (x : Edge 3) (h : x ∈ table 1) (pass : accepts two demo (1,0) x) :
      x = first ∨ x = second := by
    rcases demo_hits x h pass with ⟨s,t⟩ | ⟨s,t⟩
    · exact .inl (two_determine (valid x h) (valid first fi) (funext s) (funext t))
    · exact .inr (two_determine (valid x h) (valid second se) (funext s) (funext t))
  have iffA (x : Edge 3) : x ∈ A ↔ x = first ∨ x = second := by
    constructor
    · intro hx
      exact raw x ((ok.2.1 x).mp hx).1 (pick_iff.mp hx).2
    · intro hx
      have h : x ∈ table 1 ∧ accepts two demo (1,0) x := by
        rcases hx with rfl | rfl
        · exact ⟨fi,hf⟩
        · exact ⟨se,hs⟩
      refine pick_iff.mpr ⟨pick_iff.mpr ⟨h.1,?_⟩,h.2⟩
      intro y hy clashXY
      obtain ⟨mem, sh, ne⟩ := pick_iff.mp hy
      have rel := raw y mem (same_hits (valid x h.1) (valid y mem) h.2 clashXY)
      rcases hx with rfl | rfl <;> rcases rel with rfl | rfl
      · exact ne rfl
      · exact demo_disjoint sh
      · exact demo_disjoint (by unfold share at *; simpa only [eq_comm] using sh)
      · exact ne rfl
  have eq (x : Edge 3) : x ∈ A ↔ x ∈ [first,second] := by simp [iffA]
  have nd : [first,second].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil,and_true]
    exact ⟨fun h => demo_disjoint (.inl (congrArg Edge.s h)),id⟩
  exact ⟨ok,Nat.le_antisymm (subset_size ok.1 (fun x => (eq x).mp))
    (subset_size nd (fun x => (eq x).mpr)),iffA⟩


/-! 同平方和数位构造。数位 0 至 r，进制 2r+1。 -/

private theorem draw_unique (d k : Nat) : (draw d k).Nodup := by
  induction k with
  | zero => simp [draw]
  | succ k ih =>
    rw [draw]
    apply List.pairwise_flatMap.mpr
    constructor
    · intro w _
      exact map_unique (range_unique d) (fun _ _ h => congrFun h 0)
    · apply List.Pairwise.imp _ ih
      intro a b ne x hx y hy e
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact ne (funext (fun i => congrFun e i.succ))

variable {k r : Nat}

def digits : {k : Nat} → Weights k (r+1) → Nat
  | 0, _ => 0
  | _+1, w => (w 0).val + (2*r+1) * digits (fun i => w i.succ)

def squareSum : {k : Nat} → Weights k (r+1) → Nat
  | 0, _ => 0
  | _+1, w => (w 0).val * (w 0).val + squareSum (fun i => w i.succ)

private theorem digit_bound (w : Weights k (r+1)) : 2 * digits w < (2*r+1)^k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    let u : Weights k (r+1) := fun i => w i.succ
    have h := Nat.mul_le_mul_left (2*r+1) (Nat.succ_le_of_lt (ih u))
    rw [Nat.mul_succ, Nat.mul_left_comm, Nat.mul_comm (2*r+1) ((2*r+1)^k)] at h
    rw [digits, Nat.pow_succ]
    unfold u at h
    omega

private theorem square_bound (w : Weights k (r+1)) : squareSum w ≤ k * (r*r) := by
  induction k with
  | zero => simp [squareSum]
  | succ k ih =>
    have x : (w 0).val ≤ r := Nat.le_of_lt_succ (w 0).isLt
    rw [squareSum, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih _) (Nat.mul_le_mul x x)

private theorem strict_square (x y z : Nat) (e : x + y = z + z) (l : x < z) :
    z*z + z*z < x*x + y*y := by
  let a := z - x
  have h : 0 < a := by omega
  have sq := Nat.mul_pos h h
  have p : z = x+a := by omega
  have q : y = x+a+a := by omega
  rw [p, q]
  simp only [Nat.add_mul, Nat.mul_add]
  omega

private theorem midpoint (x y z : Nat) (h : x+y = z+z) :
    z*z+z*z ≤ x*x+y*y ∧ (z*z+z*z = x*x+y*y → x = z ∧ y = z) := by
  by_cases a : x < z
  · have p := strict_square x y z h a
    omega
  by_cases b : y < z
  · have p := strict_square y x z (by omega) b
    omega
  have p : x = z := by omega
  have q : y = z := by omega
  simp [p,q]

private theorem split_digit {a b u v base : Nat} (pos : 0 < base)
    (small : a < base) (small' : b < base) (eq : a + base * u = b + base * v) :
    a = b ∧ u = v := by
  have h := congrArg (fun x => x % base) eq
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt small'] at h
  subst b
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel eq)⟩

/-- 整数和相等推出逐位中点条件。同一层上只可能取同一向量。 -/
theorem sphere_midpoint (a b c : Weights k (r+1)) (h : digits a + digits b = digits c + digits c) :
    squareSum c + squareSum c ≤ squareSum a + squareSum b ∧
    (squareSum c + squareSum c = squareSum a + squareSum b → a = c ∧ b = c) := by
  induction k with
  | zero =>
    exact ⟨Nat.le_refl _,fun _ => ⟨funext (fun i => Fin.elim0 i),funext (fun i => Fin.elim0 i)⟩⟩
  | succ k ih =>
    let drop (w : Weights (k+1) (r+1)) : Weights k (r+1) := fun i => w i.succ
    have e : ((a 0).val + (b 0).val) + (2*r+1) * (digits (drop a) + digits (drop b)) =
        ((c 0).val + (c 0).val) + (2*r+1) * (digits (drop c) + digits (drop c)) := by
      simp only [digits] at h
      simp only [Nat.mul_add,drop]
      omega
    obtain ⟨atZero, rest⟩ := split_digit (by omega) (by omega) (by omega) e
    obtain ⟨l,f⟩ := midpoint _ _ _ atZero
    obtain ⟨m,g⟩ := ih _ _ _ rest
    simp only [squareSum]
    unfold drop at m g
    refine ⟨by omega,?_⟩
    intro eq
    obtain ⟨za,zb⟩ := f (by omega)
    obtain ⟨da,db⟩ := g (by omega)
    exact ⟨funext (fun i => Fin.cases (Fin.ext za) (fun j => congrFun da j) i),
           funext (fun i => Fin.cases (Fin.ext zb) (fun j => congrFun db j) i)⟩


def layer (w : Weights k (r+1)) : Fin (k*(r*r)+1) :=
  ⟨squareSum w, Nat.lt_succ_of_le (square_bound w)⟩

private theorem large_layer (k r : Nat) : ∃ i : Fin (k*(r*r)+1),
    (r+1)^k ≤ (k*(r*r)+1) * (pick (draw (r+1) k) (fun w => i = layer w)).length := by
  let D := k*(r*r)+1
  let L := List.finRange D
  let sizeAt (i : Fin D) := (pick (draw (r+1) k) (fun w => i = layer w)).length
  have eq : total L sizeAt = (r+1)^k := by
    unfold sizeAt L
    simp only [pick_length]
    rw [swap_total]
    simp only [single, const_total, Nat.mul_one, sample_size]
  have length : L.length = D := List.length_finRange
  have h : L.length * ((r+1)^k) ≤ total L (fun i => D * sizeAt i) := by
    rw [←mul_total, eq, length]
    exact Nat.le_refl _
  obtain ⟨i,_,ok⟩ := average _ _ _ (by rw [length]; exact Nat.succ_pos _) h
  exact ⟨i, ok⟩

/-- 同平方和层经无进位编码后，在模 M 下仍无非平凡三项等差。 -/
theorem large_free (k r M : Nat) (fits : (2*r+1)^k ≤ M) :
    ∃ B : List (Fin M), B.Nodup ∧ free B ∧ (r+1)^k ≤ (k*(r*r)+1) * B.length := by
  obtain ⟨i, big⟩ := large_layer k r
  let S := pick (draw (r+1) k) (fun w => i = layer w)
  let code (w : Weights k (r+1)) : Fin M := ⟨digits w, by have := digit_bound w; omega⟩
  have norm (w : Weights k (r+1)) (h : w ∈ S) : squareSum w = i.val :=
    congrArg Fin.val (pick_iff.mp h).2.symm
  have small (a b : Weights k (r+1)) : (code a + code b).val = digits a + digits b := by
    rw [Fin.val_add]
    apply Nat.mod_eq_of_lt
    have x := digit_bound a
    have y := digit_bound b
    simp only [code]
    omega
  refine ⟨S.map code, ?_, ?_, ?_⟩
  · have nd : S.Nodup := List.filter_sublist.nodup (draw_unique _ _)
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro a b ha hb ne eq
    have v : digits a = digits b := congrArg Fin.val eq
    exact ne ((sphere_midpoint a a b (by rw [v])).2 (by rw [norm a ha, norm b hb])).1
  · intro x hx y hy z hz eq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hz
    have e := congrArg Fin.val eq
    rw [small,small] at e
    obtain ⟨ac,bc⟩ := (sphere_midpoint a b c e).2 (by rw [norm a ha, norm b hb, norm c hc])
    exact ⟨congrArg code ac, congrArg code bc⟩
  · rw [List.length_map]
    exact big

/-- 数位盒与局部筛选合用，得到完全用自然数表示的有限下界。 -/
theorem finite_bound (m k r : Nat) (large : 6 * binom (2*m) m ≤ M) (fits : (2*r+1)^k ≤ M) :
    ∃ A, induced (table m) A ∧ binom (3*m) m * binom (2*m) m * (r+1)^k ≤
      (k*(r*r)+1) * (2 * (M * M * A.length)) := by
  obtain ⟨B,nd,f,h⟩ := large_free k r M fits
  obtain ⟨w,d,ok,q⟩ := balanced_bound m large nd f
  refine ⟨_,ok,?_⟩
  have p := Nat.mul_le_mul_left (binom (3*m) m * binom (2*m) m) h
  rw [Nat.mul_left_comm] at p
  exact Nat.le_trans p (Nat.mul_le_mul_left _ q)


/-- 任一端必须区分保留的分割，因此无需使用权就有上界。 -/
theorem size_upper {m : Nat} {A : List (Edge (3*m))} (ok : induced (table m) A) :
    A.length ≤ binom (3*m) m := by
  have nd : (A.map Edge.s).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ ok.1
    exact fun {a b} ha hb ne same => ne (ok.2.2 a ha b hb (.inl same))
  have sub : ∀ s ∈ A.map Edge.s, s ∈ choices (fun _ => false) m := by
    intro s hs
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hs
    exact (choices_iff _ _ _).mpr ⟨empty_apart _, ((table_iff m x).mp ((ok.2.1 x).mp hx).1).2.1⟩
  have h := subset_size nd sub
  rw [List.length_map, choices_size, zero_size, Nat.sub_zero] at h
  exact h

private theorem binom_positive {a b : Nat} (le : b ≤ a) : 0 < binom a b := by
  induction a generalizing b with
  | zero =>
    have : b = 0 := by omega
    simp [binom,this]
  | succ a ih =>
    rw [binom]
    split
    · have h := ih (b := b) (by omega)
      omega
    · have h := ih (b := b-1) (by omega)
      omega

theorem bracket (d : Nat) (lo : 2 ≤ d) :
    ∃ u : Nat, 2^((u+1)*(u+1)) ≤ d ∧ d < 2^((u+2)*(u+2)) := by
  have step (k : Nat) : d < 2^((k+2)*(k+2)) →
      ∃ u : Nat, 2^((u+1)*(u+1)) ≤ d ∧ d < 2^((u+2)*(u+2)) := by
    induction k with
    | zero => exact fun h => ⟨0,lo,h⟩
    | succ k ih =>
      intro h
      rcases Nat.lt_or_ge d (2^((k+2)*(k+2))) with p | p
      · exact ih p
      · exact ⟨k+1,p,h⟩
  apply step d
  apply Nat.lt_of_lt_of_le Nat.lt_two_pow_self
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.le_trans (by omega : d ≤ d+2) (Nat.le_mul_of_pos_right _ (by omega))

omit [NeZero M] in
private theorem clean_factor {N D R L X T J : Nat} (dp : 0 < D) (rp : 0 < R)
    (firstBound : N * D * R ≤ L * (2 * (M * M * X))) (close : M ≤ 7*D)
    (ratio : M ≤ T*R) (layerBound : L ≤ J) : N ≤ 14 * J * T * X := by
  apply Nat.le_of_mul_le_mul_right _ rp
  apply Nat.le_of_mul_le_mul_right _ dp
  calc
    N * R * D = N * D * R := by ac_rfl
    _ ≤ L * (2 * (M * M * X)) := firstBound
    _ ≤ J * (2 * ((7*D) * (T*R) * X)) :=
      Nat.mul_le_mul layerBound (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul close ratio)))
    _ = 14 * J * T * X * R * D := by
      rw [show (14 : Nat) = 2 * 7 by decide]
      ac_rfl

/-- 夹住等分掩码数。u+1 是模数二进对数的平方根向下取整。
    右侧只损失 14·(u+2)·2^(5u+4) 倍，u 随列数至多按平方根增长。 -/
theorem mask_rate (m : Nat) :
    ∃ (u : Nat) (A : List (Edge (3*m))),
      2^((u+1)*(u+1)) ≤ 6 * binom (2*m) m + 1 ∧
      6 * binom (2*m) m + 1 < 2^((u+2)*(u+2)) ∧
      induced (table m) A ∧ A.length ≤ binom (3*m) m ∧
      binom (3*m) m ≤ 14 * (u+2) * 2^(5*u+4) * A.length := by
  let D := binom (2*m) m
  have dp : 0 < D := binom_positive (by omega)
  let L := 6*D+1
  obtain ⟨u,lo,hi⟩ := bracket L (by unfold L; omega)
  let r := 2^u - 1
  have pu := Nat.two_pow_pos u
  have first : 2*r+1 ≤ 2^(u+1) := by rw [Nat.pow_succ]; omega
  have fits : (2*r+1)^(u+1) ≤ L := by
    rw [Nat.pow_mul] at lo
    exact Nat.le_trans (Nat.pow_le_pow_left first _) lo
  letI : NeZero L := ⟨by unfold L; omega⟩
  obtain ⟨A,ok,h⟩ := finite_bound m (u+1) r (by unfold L D; omega) fits
  refine ⟨u,A,lo,hi,ok,size_upper ok,?_⟩
  have ratio : L ≤ 2^(3*u+4) * (r+1)^(u+1) := by
    rw [show r+1 = 2^u by omega, ←Nat.pow_mul, ←Nat.pow_add]
    have eq : (u+2)*(u+2) = 3*u+4+u*(u+1) := by simp only [Nat.add_mul, Nat.mul_add]; omega
    rw [←eq]
    exact Nat.le_of_lt hi
  have bound : (u+1)*(r*r)+1 ≤ (u+2) * 2^(u+u) := by
    have small : r ≤ 2^u := by omega
    have a := Nat.mul_le_mul_left (u+1) (Nat.mul_le_mul small small)
    rw [←Nat.pow_add] at a
    rw [show u+2 = (u+1).succ by rfl, Nat.succ_mul (u+1)]
    have z := Nat.two_pow_pos (u+u)
    omega
  have e := clean_factor dp (Nat.pow_pos (Nat.succ_pos _)) h (by unfold L; omega) ratio bound
  rw [Nat.mul_assoc 14, Nat.mul_assoc (u+2), ←Nat.pow_add] at e
  rw [show 5*u+4 = u+u+(3*u+4) by omega, Nat.mul_assoc 14]
  exact e


/-! 不用实数对数。用帕斯卡递推把主项夹在两个整数比之间。 -/

private theorem binom_next (a b : Nat) :
    binom (a+1) (b+1) = binom a (b+1) + binom a b := by
  rw [binom, if_neg (Nat.succ_ne_zero b), Nat.succ_sub_one]

private theorem binom_step (a b : Nat) :
    binom (a+1) (b+1) * (b+1) = (a+1) * binom a b := by
  induction a generalizing b with
  | zero =>
    cases b <;> simp [binom]
  | succ a ih =>
    rw [binom_next, Nat.add_mul, ih b]
    cases b with
    | zero =>
      have zero (k : Nat) : binom k 0 = 1 := by
        induction k with
        | zero => rfl
        | succ k h => simp [binom,h]
      simp [zero]
    | succ b =>
      rw [Nat.mul_succ (binom (a+1) (b+1)), ih b]
      rw [Nat.succ_mul (a+1), binom_next]
      rw [Nat.mul_add]
      omega

private theorem binom_keep (a b : Nat) (h : b ≤ a) :
    binom (a+1) b * (a+1-b) = (a+1) * binom a b := by
  rcases b with _ | b
  · simp [binom,Nat.mul_comm]
  · have step := binom_step a b
    have eq := Nat.mul_add (binom (a+1) (b+1)) (a+1-(b+1)) (b+1)
    rw [Nat.sub_add_cancel (by omega), step, Nat.mul_comm _ (a+1)] at eq
    rw [binom_next,
      Nat.mul_add] at eq
    rw [binom_next]
    omega

private theorem step_thirds (m : Nat) :
    binom (3*(m+1)) (m+1) * ((2*m+2)*(2*m+1)) =
    binom (3*m) m * (3 * (3*m+2) * (3*m+1)) := by
  have a := binom_step (3*m+2) m
  rw [show 3*m+2+1 = 3*(m+1) by omega, Nat.mul_assoc] at a
  have p := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos m)
    (a.trans (by ac_rfl : 3 * ((m + 1) * binom (3 * m + 2) m) =
      3 * binom (3*m+2) m * (m+1)))
  have b := binom_keep (3*m+1) m (by omega)
  have c := binom_keep (3*m) m (by omega)
  rw [show 3*m+1+1-m = 2*m+2 by omega] at b
  rw [show 3*m+1-m = 2*m+1 by omega] at c
  rw [p, Nat.mul_assoc, ←Nat.mul_assoc (binom (3*m+2) m), b, Nat.mul_assoc (3*m+2), c]
  ac_rfl

private theorem thirds_factor (m : Nat) :
    4 * binom (3*(m+1)) (m+1) ≤ 27 * binom (3*m) m ∧
    27 * (3*m+1) * binom (3*m) m ≤ 4 * (3*(m+1)+1) * binom (3*(m+1)) (m+1) := by
  let F := (2*m+2)*(2*m+1)
  have pos : 0 < F := Nat.mul_pos (by omega) (by omega)
  have up : 4 * (3 * (3*m+2) * (3*m+1)) ≤ 27 * F := by
    unfold F
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_one, Nat.mul_left_comm m 2, Nat.mul_left_comm m 3]
    omega
  have low : 27 * F ≤ 4 * (3*(m+1)+1) * (3 * (3*m+2)) := by
    unfold F
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_one, Nat.mul_left_comm m 2, Nat.mul_left_comm m 3]
    omega
  constructor
  · apply Nat.le_of_mul_le_mul_right _ pos
    rw [Nat.mul_assoc, step_thirds]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans
      (Nat.mul_le_mul_right (binom (3*m) m) up) (Nat.le_of_eq (by ac_rfl)))
  · apply Nat.le_of_mul_le_mul_right _ pos
    rw [Nat.mul_assoc (4 * _), step_thirds]
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans
      (Nat.mul_le_mul_right ((3*m+1)*binom (3*m) m) low) (Nat.le_of_eq (by ac_rfl)))


/-- (27/4)^m 与单端掩码数相差至多 3m+1 倍。 -/
theorem thirds_entropy (m : Nat) :
    binom (3*m) m * 4^m ≤ 27^m ∧ 27^m ≤ (3*m+1) * binom (3*m) m * 4^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    obtain ⟨u,v⟩ := thirds_factor m
    rw [Nat.pow_succ, Nat.pow_succ]
    constructor
    · calc
        _ = 4 * binom (3*(m+1)) (m+1) * 4^m := by ac_rfl
        _ ≤ 27 * binom (3*m) m * 4^m := Nat.mul_le_mul_right _ u
        _ = binom (3*m) m * 4^m * 27 := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_right _ ih.1
    · calc
        _ ≤ (3*m+1) * binom (3*m) m * 4^m * 27 := Nat.mul_le_mul_right _ ih.2
        _ = 27 * (3*m+1) * binom (3*m) m * 4^m := by ac_rfl
        _ ≤ 4 * (3*(m+1)+1) * binom (3*(m+1)) (m+1) * 4^m := Nat.mul_le_mul_right _ v
        _ = _ := by ac_rfl

private theorem binom_le (a b : Nat) : binom a b ≤ 2^a := by
  induction a generalizing b with
  | zero => simp [binom]; split <;> decide
  | succ a ih =>
    rw [binom, Nat.pow_succ]
    have i := ih b
    have j := ih (b-1)
    split <;> omega

/-- 3m 列的最终整数界，所有误差因子均显式给出。 -/
theorem synchronized_masks (m : Nat) :
    ∃ (u : Nat) (A : List (Edge (3*m))),
      (u+1)*(u+1) ≤ 2*m+3 ∧ induced (table m) A ∧
      A.length * 4^m ≤ 27^m ∧
      27^m ≤ (3*m+1) * 14 * (u+2) * 2^(5*u+4) * (A.length * 4^m) := by
  obtain ⟨u,A,lo,_,ok,up,down⟩ := mask_rate m
  obtain ⟨l,h⟩ := thirds_entropy m
  refine ⟨u,A,?_,ok,Nat.le_trans (Nat.mul_le_mul_right _ up) l,?_⟩
  · have bound : 2^((u+1)*(u+1)) ≤ 2^(2*m+3) := by
      have y := binom_le (2*m) m
      have z := Nat.two_pow_pos (2*m)
      rw [Nat.pow_add]
      omega
    exact Nat.le_of_not_gt (fun e => Nat.not_lt_of_le bound (Nat.pow_lt_pow_right (by decide) e))
  · apply Nat.le_trans h
    apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ down))
    exact Nat.le_of_eq (by ac_rfl)

end MedicalHarness.Unified.MaskSelection
