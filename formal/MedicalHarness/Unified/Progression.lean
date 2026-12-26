import MedicalHarness.Unified.Trajectories
import MedicalHarness.Unified.CaseSeries

/-! 按病史切开记录，多种检索问题共用同一已见前缀。
    原案号只在病例分组和实际反例处出现。 -/
namespace MedicalHarness.Unified.Progression

variable {A I C : Type}

/-- 计数只比相对比例。全零行表示未见前缀，不能任意归入一条非零行。 -/
def proportional (f g : List A → Nat) :=
  ∃ a b : Nat, 0 < a ∧ 0 < b ∧ ∀ u, a * f u = b * g u

theorem transitive {f g h : List A → Nat} (x : proportional f g) (y : proportional g h) :
    proportional f h := by
  obtain ⟨a,b,p,q,t⟩ := x
  obtain ⟨c,d,r,s,v⟩ := y
  refine ⟨c*a,b*d,Nat.mul_pos r p,Nat.mul_pos q s,?_⟩
  intro u
  rw [Nat.mul_assoc,t,Nat.mul_left_comm,v,Nat.mul_assoc]

theorem support {f g : List A → Nat} (x : proportional f g) (u : List A) :
    f u = 0 ↔ g u = 0 := by
  obtain ⟨a,b,p,q,t⟩ := x
  have e := congrArg (· = 0) (t u)
  simpa [Nat.mul_eq_zero,Nat.ne_of_gt p,Nat.ne_of_gt q] using e

/-- 回答列不相等时，必有一项支持不同，或两列之间有一对交叉乘积不同。 -/
theorem cross_iff (f g : List A → Nat) :
    proportional f g ↔
      (∀ u, f u = 0 ↔ g u = 0) ∧ ∀ u v, f u * g v = f v * g u := by
  constructor
  · intro h
    refine ⟨support h,?_⟩
    obtain ⟨a,b,p,q,t⟩ := h
    intro u v
    apply Nat.eq_of_mul_eq_mul_left p
    rw [← Nat.mul_assoc,t,← Nat.mul_assoc a,t,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm (g u)]
  · rintro ⟨e,k⟩
    by_cases a : ∃ u, f u ≠ 0
    · obtain ⟨u,p⟩ := a
      have q : g u ≠ 0 := fun b => p ((e u).mpr b)
      exact ⟨g u,f u,Nat.pos_of_ne_zero q,Nat.pos_of_ne_zero p,
        fun v => (Nat.mul_comm _ _).trans (k v u)⟩
    · have z (u) : f u = 0 := Classical.byContradiction fun n => a ⟨u,n⟩
      exact ⟨1,1,Nat.zero_lt_one,Nat.zero_lt_one,
        fun u => by rw [z u,(e u).mp (z u)]⟩

abbrev Family (I A : Type) := I → List A → Nat

def tail (m : Family I A) (h : List A) (i : I) (u : List A) := m i (h ++ u)

def shared (m : Family I A) : Setoid (List A) where
  r h k := ∀ i, proportional (tail m h i) (tail m k i)
  iseqv := by
    constructor
    · exact fun _ _ => ⟨1,1,Nat.zero_lt_one,Nat.zero_lt_one,fun _ => rfl⟩
    · intro h k e i
      obtain ⟨a,b,p,q,t⟩ := e i
      exact ⟨b,a,q,p,fun u => (t u).symm⟩
    · exact fun h k i => transitive (h i) (k i)

theorem derivative (m : Family I A) {h k} (e : (shared m).r h k) (a : A) :
    (shared m).r (h ++ [a]) (k ++ [a]) := by
  intro i
  obtain ⟨x,y,p,q,t⟩ := e i
  exact ⟨x,y,p,q,fun u => by simpa [tail] using t (a::u)⟩

def advance (m : Family I A) (q : Quotient (shared m)) (a : A) :=
  Quotient.lift (fun h => Quotient.mk (shared m) (h ++ [a]))
    (fun _ _ t => Quotient.sound (derivative m t a)) q

theorem read_history (m : Family I A) (h u : List A) :
    u.foldl (advance m) (Quotient.mk (shared m) h) = Quotient.mk (shared m) (h ++ u) := by
  induction u generalizing h with
  | nil => simp
  | cons a u ih =>
    change u.foldl (advance m) (Quotient.mk (shared m) (h ++ [a])) = _
    rw [ih,List.append_assoc]
    rfl

/-- 共同状态同时回答所有分组问题。只看实际输入上的编码像。 -/
theorem minimal_common (m : Family I A) (code : List A → C)
    (ok : ∀ h k, code h = code k → ∀ i, proportional (tail m h i) (tail m k i)) :
    ∃ f : {c // ∃ x, code x = c} → Quotient (shared m),
      (∀ x, f ⟨code x,x,rfl⟩ = Quotient.mk (shared m) x) ∧
      (∀ q, ∃ c, f c = q) ∧
      ∀ g : {c // ∃ x, code x = c} → Quotient (shared m),
        (∀ x, g ⟨code x,x,rfl⟩ = Quotient.mk (shared m) x) → g = f :=
  Trajectories.minimal _ _ ok

theorem joint_cut (m : Family I A) (h k : List A) :
    Quotient.mk (shared m) h = Quotient.mk (shared m) k ↔
    ∀ i, (∀ u, tail m h i u = 0 ↔ tail m k i u = 0) ∧
      ∀ u v, tail m h i u * tail m k i v = tail m h i v * tail m k i u := by
  constructor
  · intro e i
    exact (cross_iff _ _).mp ((show (shared m).r h k from Quotient.exact e) i)
  · intro t
    exact Quotient.sound (show (shared m).r h k from fun i => (cross_iff _ _).mpr (t i))

/-- 独立组合只在每一对局部状态能由同一段真实病史实现时成立。 -/
theorem simultaneous_iff {B D : Type} (left : A → B) (right : A → D) :
    (∀ x y : A, ∃ h, left h = left x ∧ right h = right y) ↔
    ∀ b d, (∃ x, left x = b) → (∃ y, right y = d) →
      ∃ h, (left h,right h) = (b,d) := by
  constructor
  · rintro h b d ⟨x,rfl⟩ ⟨y,rfl⟩
    obtain ⟨z,p,q⟩ := h x y
    exact ⟨z,Prod.ext p q⟩
  · intro h x y
    obtain ⟨z,p⟩ := h _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨z,Prod.mk.inj p⟩


/-- 任一组备选回看坐标能恢复共同回答，当且仅当击中每一对不同回答的差异坐标。 -/
theorem visible_iff {X B D : Type} (target : X → D) (get : X → I → B) (use : I → Prop) :
    (∀ x y, (∀ i, use i → get x i = get y i) → target x = target y) ↔
    ∀ x y, target x ≠ target y → ∃ i, use i ∧ get x i ≠ get y i := by
  constructor
  · intro h x y ne
    apply Classical.byContradiction
    intro bad
    exact ne (h x y fun i m => Classical.byContradiction fun no => bad ⟨i,m,no⟩)
  · intro h x y same
    apply Classical.byContradiction
    intro ne
    obtain ⟨i,a,b⟩ := h x y ne
    exact b (same i a)

/-- 撤掉一个坐标恰会破坏全部区分，当且仅当存在只能靠该项分开的记录对。 -/
theorem indispensable {X B D : Type} (target : X → D) (get : X → I → B) (use : I → Prop)
    (fine : ∀ x y, (∀ i, use i → get x i = get y i) → target x = target y) (j : I) :
    (¬ ∀ x y, (∀ i, use i ∧ i ≠ j → get x i = get y i) → target x = target y) ↔
      ∃ x y, target x ≠ target y ∧ get x j ≠ get y j ∧
        ∀ i, use i → i ≠ j → get x i = get y i := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    apply h
    intro x y k
    apply Classical.byContradiction
    intro ne
    refine bad ⟨x,y,ne,?_,fun i a n => k i ⟨a,n⟩⟩
    intro same
    apply ne
    apply fine
    intro i p
    by_cases q : i = j
    · subst i; exact same
    · exact k i ⟨p,q⟩
  · rintro ⟨x,y,n,_,k⟩ h
    exact n (h x y fun i a => k i a.1 a.2)

/-- 整个案组只给一个分数。以其余案组最大值作界，失覆盖只能出现在唯一严格最大处。 -/
def miss (s : I → Nat) (i : I) := ∀ j, j ≠ i → s j < s i

theorem at_most_one (s : I → Nat) {i j} (a : miss s i) (b : miss s j) : i = j := by
  apply Classical.byContradiction
  intro ne
  exact Nat.lt_asymm (a j (Ne.symm ne)) (b i ne)

/-- 把概率的有限可加性和可交换性分开。等权有限样本空间下，按案组总数给出上界。 -/
theorem exchange_bound {Ω : Type} (score : Ω → I → Nat) (sample : List Ω)
    (patients : List I) (nd : patients.Nodup) (count : Nat)
    [∀ w i, Decidable (miss (score w) i)]
    (symm : ∀ i ∈ patients, (sample.filter fun w => decide (miss (score w) i)).length = count)
    :
    patients.length * count ≤ sample.length := by
  let col := fun i w => decide (miss (score w) i)
  have sumcol (xs : List I) :
      ((xs.map fun i => (sample.filter (col i)).length).sum) =
      (sample.map fun w => (xs.filter (fun i => col i w)).length).sum := by
    suffices ∀ t : List Ω, ((xs.map fun i => (t.filter (col i)).length).sum) =
        (t.map fun w => (xs.filter (fun i => col i w)).length).sum from this sample
    intro t
    induction t with
    | nil => induction xs <;> simp_all
    | cons w t ih =>
      rw [List.map_cons,List.sum_cons,← ih]
      clear ih
      induction xs with
      | nil => simp
      | cons i xs ih =>
        by_cases p : col i w <;> simp [p,ih] <;> omega
  have left (xs : List I) (inc : ∀ i ∈ xs, i ∈ patients) :
      (xs.map fun i => (sample.filter (col i)).length).sum = xs.length * count := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      have hit : (sample.filter (col i)).length = count := symm i (inc i (by simp))
      rw [List.map_cons,List.sum_cons,List.length_cons,hit,ih (fun j h => inc j (by simp [h]))]
      rw [Nat.succ_mul,Nat.add_comm]
  rw [← left patients (fun _ h => h),sumcol]
  have one (w : Ω) : (patients.filter (fun i => col i w)).length ≤ 1 := by
    have n := nd.filter (fun i => col i w)
    have eq : ∀ i ∈ patients.filter (fun i => col i w),
        ∀ j ∈ patients.filter (fun i => col i w), i = j := by
      intro i a j b
      exact at_most_one (score w) (of_decide_eq_true (List.mem_filter.mp a).2)
        (of_decide_eq_true (List.mem_filter.mp b).2)
    generalize patients.filter (fun i => col i w) = l at *
    match l with
    | [] | [_] => simp
    | i::j::xs =>
      have t := eq i (by simp) j (by simp)
      subst j
      simp at n
  clear left sumcol symm
  induction sample with
  | nil => simp
  | cons w xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons]
    have := one w
    omega


namespace Evidence

open CaseSeries

abbrev Book := List (List Report)

def plain (book : List (List Row)) : Book := book.map (·.map Prod.snd)

def separate (seen : List Report) : List Row → Book
  | [] => if seen.isEmpty then [] else [seen.reverse]
  | (id,r)::xs =>
      if [9,11,14,49,65,78,92].contains id.2 then
        (r::seen).reverse :: separate [] xs
      else separate (r::seen) xs

def training := plain (zhang ++ wang)
def testCold := cold.flatMap (separate [])
def archive := training ++ plain wind ++ testCold

/-- 列出所有以这段病史开头的原录，截去前缀，保留重复次数和末诊。 -/
def tails (data : Book) (h : List Report) : Book :=
  data.filterMap fun seq => if h.isPrefixOf seq then some (seq.drop h.length) else none

def rate (data : Book) (h : List Report) (u : List Report) := (tails data h).count u

def first (k : Nat) (data : Book) (h : List Report) := (tails data h).map (·.take k)

set_option maxRecDepth 4096 in
theorem segmentation :
    testCold.length = 15 ∧ testCold.flatten.length = 47 ∧ archive.length = 79 ∧
    archive.flatten.length = 216 ∧ training.length = 55 ∧ training.flatten.length = 146 := by
  decide

def z20 := [pm,pm,xm]
def w78 := [pp,xp,xx]
def middle := px :: List.replicate 8 xx

set_option maxHeartbeats 1500000 in
theorem two_continuations :
    tails archive z20 = [middle ++ [pp,px,xx,xp,mp,xx,xx]] ∧
    tails archive w78 = [middle ++ [xp,px]] ∧
    tails archive (z20 ++ middle) = [[pp,px,xx,xp,mp,xx,xx]] ∧
    tails archive (w78 ++ middle) = [[xp,px]] := by decide

/-- 未来九诊以内无从区分。首个不同的回答在第十诊。 -/
theorem horizon :
    (∀ k, k ≤ 9 → first k archive z20 = first k archive w78) ∧
    first 10 archive z20 ≠ first 10 archive w78 := by
  unfold first
  rw [two_continuations.1,two_continuations.2.1]
  constructor
  · intro k hk
    have hk' : k ≤ middle.length := hk
    rw [List.map_singleton,List.map_singleton,
      List.take_append_of_le_length hk',List.take_append_of_le_length hk']
  · decide

/-- 如果只传最后九诊，则读不回这两个前缀的下一诊。 -/
theorem memory :
    (z20 ++ middle).drop 3 = (w78 ++ middle).drop 3 ∧
    first 1 archive (z20 ++ middle) ≠ first 1 archive (w78 ++ middle) := by
  unfold first
  rw [two_continuations.2.2.1,two_continuations.2.2.2]
  decide

set_option maxHeartbeats 1500000 in
theorem frequency_data :
    tails archive (List.replicate 5 xx) = [[],[xx],[xx],[xx],[xx]] ∧
    tails archive [mx] = [[],[xx]] := by decide

theorem same_support :
    (∀ u, rate archive (List.replicate 5 xx) u = 0 ↔ rate archive [mx] u = 0) ∧
    ¬ proportional (rate archive (List.replicate 5 xx)) (rate archive [mx]) := by
  constructor
  · intro u
    unfold rate
    rw [frequency_data.1,frequency_data.2]
    simp [List.count_eq_zero]
  · intro p
    have k := ((cross_iff _ _).mp p).2 [] [xx]
    unfold rate at k
    rw [frequency_data.1,frequency_data.2] at k
    exact (by decide : ¬ ([[],[xx],[xx],[xx],[xx]].count [] * [[],[xx]].count [xx] =
      [[],[xx],[xx],[xx],[xx]].count [xx] * [[],[xx]].count [])) k

set_option maxHeartbeats 1500000 in
theorem pool_loss :
    tails archive [pp,xx,xx,xx] = [[xx,xx,xx]] ∧
    tails archive [xx,xx,px,xx] = [[xx,xx,xx]] ∧
    tails (plain zhang) [pp,xx,xx,xx] = [[xx,xx,xx]] ∧
    tails (plain zhang) [xx,xx,px,xx] = [] ∧
    tails (plain wang) [pp,xx,xx,xx] = [] ∧
    tails (plain wang) [xx,xx,px,xx] = [[xx,xx,xx]] := by decide

/-- 新记录只参与评价。输入相同并不保证下一条记录还在训练时的支持中。 -/
theorem independent_failure :
    first 1 training [xp,xx] = [[xp]] ∧
    first 1 (plain wind) [xp,xx] = [[xx]] ∧
    first 1 testCold [xp,xx] = [[xx],[]] ∧
    first 1 training [xm] = [] ∧ first 1 testCold [xm] = [[xx],[]] := by decide

end Evidence


/-- 给定训练记录后，未见的继续方式可以全部保留或全部截断。
    若要求两者都相容，不能从训练支集唯一恢复下一诊的取值集合。 -/
theorem unseen {X Y : Type} (seen : X → Y → Prop) (x : X) (y : Y) (h : ¬ seen x y) :
    ∃ p q : X → Y → Prop,
      (∀ a b, seen a b → p a b ∧ q a b) ∧
      (∀ a b, a ≠ x → (p a b ↔ q a b)) ∧ ¬ p x y ∧ q x y := by
  refine ⟨seen,fun a b => seen a b ∨ (a = x ∧ b = y),?_,?_,h,.inr ⟨rfl,rfl⟩⟩
  · exact fun _ _ k => ⟨k,.inl k⟩
  · exact fun _ _ n => ⟨Or.inl,fun t => t.resolve_right fun p => n p.1⟩

/-- 均匀随机选一名案组为严格最大者。前述可交换上界不能仅凭对称性再压低。 -/
theorem sharp_exchange [DecidableEq I] (i w : I) (other : ∃ j, j ≠ i) :
    miss (fun j => if j = w then 1 else 0) i ↔ i = w := by
  constructor
  · intro h
    by_cases a : i = w
    · exact a
    · obtain ⟨j,t⟩ := other
      have u := h j t
      simp [a] at u
  · rintro rfl j n
    simp [n]

end MedicalHarness.Unified.Progression
