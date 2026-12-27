import Std

namespace MedicalHarness.Unified.MarginalRank

variable {A : Type} [DecidableEq A]
abbrev Vec (A : Type) := A → Int
abbrev Test (A : Type) := Vec A → Int

def Linear (f : Test A) :=
  ∀ (a b : Int) (x y : Vec A), f (fun i => a*x i - b*y i) = a*f x - b*f y

def unit (r : A) : Vec A := fun i => if i = r then 1 else 0

def remove (r : A) (p : Test A) (x : Vec A) : Vec A :=
  fun i => p (unit r) * x i - p x * unit r i

theorem composition (r : A) (p f : Test A) (hp : Linear p) (hf : Linear f) :
    Linear (fun x => f (remove r p x)) := by
  intro a b x y
  rw [← hf]
  apply congrArg f
  funext i
  unfold remove
  rw [hp]
  simp only [Int.mul_sub,Int.sub_mul,Int.mul_assoc]
  rw [Int.mul_left_comm (p (unit r)) a,Int.mul_left_comm (p (unit r)) b]
  omega

/-- 在整数上逐个消元，不引入除法。 -/
theorem kernel (rows : List A) (nd : rows.Nodup) (qs : List (Test A))
    (lin : ∀ f ∈ qs, Linear f) (short : qs.length < rows.length) :
    ∃ x : Vec A, (∃ r ∈ rows, x r ≠ 0) ∧ (∀ f ∈ qs, f x = 0) := by
  induction rows generalizing qs with
  | nil => simp at short
  | cons r rs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    by_cases h : ∀ f ∈ qs, f (unit r) = 0
    · exact ⟨unit r, ⟨r,by simp,by simp [unit]⟩,h⟩
    have hh : ∃ p ∈ qs, p (unit r) ≠ 0 := by
      apply Classical.byContradiction
      exact fun g => h (fun p hp => Classical.byContradiction (fun k => g ⟨p,hp,k⟩))
    obtain ⟨p,mem,nz⟩ := hh
    have hp := lin p mem
    obtain ⟨l,u,rfl⟩ := List.append_of_mem mem
    let L := l ++ u
    let Q := L.map (fun f => fun x => f (remove r p x))
    have hlin : ∀ f ∈ L, Linear f := by
      intro f hf
      apply lin
      simp [L] at hf
      simp
      grind
    have qlin : ∀ f ∈ Q, Linear f := by
      intro f hf
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
      exact composition r p g hp (hlin g hg)
    obtain ⟨x,⟨s,hs,hx⟩,zero⟩ := ih rest Q qlin (by simp [Q,L] at *; omega)
    refine ⟨remove r p x, ⟨s,by simp [hs],?_⟩,?_⟩
    · have ne : s ≠ r := fun e => fresh (e ▸ hs)
      simp [remove,unit,ne]
      exact ⟨nz,hx⟩
    · intro f hf
      by_cases e : f = p
      · subst f
        unfold remove
        rw [hp,Int.mul_comm]
        simp
      · apply zero (fun v => f (remove r p v))
        exact List.mem_map.mpr ⟨f, by simp [L]; simp [e] at hf; exact hf, rfl⟩

def Separates (rows : List A) (qs : List (Test A)) :=
  ∀ x y : Vec A, (∀ r, 0 ≤ x r) → (∀ r, 0 ≤ y r) →
    (∀ f ∈ qs, f x = f y) → ∀ r ∈ rows, x r = y r

theorem lowerBound (rows : List A) (nd : rows.Nodup) (qs : List (Test A))
    (lin : ∀ f ∈ qs, Linear f) (sep : Separates rows qs) :
    rows.length ≤ qs.length := by
  by_cases h : rows.length ≤ qs.length
  · exact h
  obtain ⟨z,⟨r,hr,nz⟩,hz⟩ := kernel rows nd qs lin (by omega)
  let x : Vec A := fun i => max 0 (z i)
  let y : Vec A := fun i => max 0 (-z i)
  have split : z = (fun i => 1*x i - 1*y i) := by
    funext i
    unfold x y
    omega
  have same : ∀ f ∈ qs, f x = f y := by
    intro f hf
    have a := hz f hf
    rw [split,lin f hf] at a
    omega
  have eq := sep x y (fun i => by unfold x; omega) (fun i => by unfold y; omega) same r hr
  unfold x y at eq
  omega

/-- 用各高阶格对低阶同见人数的贡献构造上三角方程。 -/
def tailSum (k : A → Nat) (contains : A → A → Bool) (r : A) (x : Vec A) : List A → Int
  | [] => 0
  | s::ss => (if k r < k s ∧ contains r s then x s else 0) + tailSum k contains r x ss

def observe (rows : List A) (k : A → Nat) (contains : A → A → Bool) (r : A) : Test A :=
  fun x => x r + tailSum k contains r x rows

omit [DecidableEq A] in
theorem observeLinear (rows : List A) (k : A → Nat) (c : A → A → Bool) (r : A) :
    Linear (observe rows k c r) := by
  intro a b x y
  unfold observe
  induction rows with
  | nil => simp [tailSum]
  | cons s ss ih =>
    simp only [tailSum]
    by_cases h : k r < k s ∧ c r s
    · simp only [if_pos h,Int.mul_add] at *
      omega
    · simp only [if_neg h,Int.zero_add]
      exact ih

omit [DecidableEq A] in
theorem higher (rows : List A) (k : A → Nat) (c : A → A → Bool) (r : A) (x y : Vec A)
    (h : ∀ s ∈ rows, k r < k s → x s = y s) :
    tailSum k c r x rows = tailSum k c r y rows := by
  induction rows with
  | nil => rfl
  | cons s ss ih =>
    simp only [tailSum, ih (fun i hi => h i (by simp [hi]))]
    split
    · rename_i hs
      rw [h s (by simp) hs.1]
    · rfl

def known (rows : List A) (k : A → Nat) (c : A → A → Bool) :=
  (rows.filter (fun r => k r ≤ 2)).map (observe rows k c)

def extra (rows : List A) (k : A → Nat) := rows.filter (fun r => 2 < k r)

theorem minimum (rows : List A) (nd : rows.Nodup) (k : A → Nat) (c : A → A → Bool)
    (qs : List (Test A)) (lin : ∀ f ∈ qs, Linear f)
    (sep : Separates rows (known rows k c ++ qs)) :
    (extra rows k).length ≤ qs.length := by
  have h := lowerBound rows nd _ (by
    intro f hf
    rcases List.mem_append.mp hf with g | g
    · obtain ⟨r,_,rfl⟩ := List.mem_map.mp g
      exact observeLinear _ _ _ _
    · exact lin f g) sep
  simp [known] at h
  have lengths : (rows.filter (fun r => k r ≤ 2)).length + (extra rows k).length = rows.length := by
    simpa [extra,List.countP_eq_length_filter] using
      (List.length_eq_countP_add_countP (fun r => k r ≤ 2) (l := rows)).symm
  omega

section
omit [DecidableEq A]

/-- 起初高阶格已同。每轮只要严格上位格的贡献相同，本格就相同。
    依次确定二项、单项和总数格，既可比较两张候选表，也可比较前后两轮。 -/
private theorem threeSteps (rows : List A) (k : A → Nat) (c : A → A → Bool)
    (x y : Nat → Vec A)
    (start : ∀ r ∈ rows, 2 < k r → x 0 r = y 0 r)
    (step : ∀ j r, r ∈ rows →
      tailSum k c r (x j) rows = tailSum k c r (y j) rows → x (j+1) r = y (j+1) r) :
    ∀ r ∈ rows, x 3 r = y 3 r := by
  suffices ∀ j r, r ∈ rows → 3 ≤ k r + j → x j r = y j r from
    fun r hr => this 3 r hr (by omega)
  intro j
  induction j with
  | zero => exact fun r hr h => start r hr (by omega)
  | succ j ih =>
    exact fun r hr h => step j r hr (higher rows k c r _ _ fun s hs e => ih s hs (by omega))

theorem recover (rows : List A) (k : A → Nat) (c : A → A → Bool) (x y : Vec A)
    (low : ∀ f ∈ known rows k c, f x = f y)
    (up : ∀ s ∈ extra rows k, x s = y s) :
    ∀ r ∈ rows, x r = y r := by
  have high (r) (hr : r ∈ rows) (g : 2 < k r) := up r (by simp [extra,hr,g])
  refine threeSteps rows k c (fun _ => x) (fun _ => y) high ?_
  intro _ r hr e
  dsimp only at e ⊢
  by_cases g : 2 < k r
  · exact high r hr g
  have eq := low (observe rows k c r) (List.mem_map.mpr ⟨r,by simp [hr]; omega,rfl⟩)
  unfold observe at eq
  omega

def cells (rows : List A) (k : A → Nat) : List (Test A) :=
  (extra rows k).map (fun r x => x r)

theorem attained (rows : List A) (k : A → Nat) (c : A → A → Bool) :
    Separates rows (known rows k c ++ cells rows k) ∧
    (cells rows k).length = (extra rows k).length ∧ (∀ f ∈ cells rows k, Linear f) := by
  refine ⟨?_,by simp [cells],?_⟩
  · intro x y _ _ h
    apply recover rows k c x y
    · exact fun f hf => h f (List.mem_append.mpr (.inl hf))
    · exact fun r hr => h (fun z => z r) (List.mem_append.mpr
        (.inr (List.mem_map.mpr ⟨r,hr,rfl⟩)))
  · intro f hf
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hf
    exact fun _ _ _ _ => rfl

/-- 低阶给同见数，高阶给原格的人数。逐层扣去严格上位格。 -/
def decode (rows : List A) (k : A → Nat) (c : A → A → Bool) (given : Vec A) :
    Nat → Vec A
  | 0 => given
  | j+1 => fun r => if k r > 2 then given r else
      given r - tailSum k c r (decode rows k c given j) rows

def data (rows : List A) (k : A → Nat) (c : A → A → Bool) (x : Vec A) : Vec A :=
  fun r => if k r > 2 then x r else observe rows k c r x

theorem inversion (rows : List A) (k : A → Nat) (c : A → A → Bool) (given : Vec A) :
    ∀ r ∈ rows, data rows k c (decode rows k c given 3) r = given r := by
  have stable := threeSteps rows k c (fun j => decode rows k c given (j+1))
    (decode rows k c given) (by intro r _ h; simp [decode,h]) (by
      intro j r _ e
      dsimp only at e ⊢
      rw [decode]
      simp only [e]
      rw [show decode rows k c given (j+1) r = _ from congrFun (decode.eq_2 ..) r])
  intro r hr
  have h := stable r hr
  dsimp only at h
  rw [decode] at h
  simp only at h
  unfold data observe
  split <;> rename_i hi
  · rw [if_pos hi] at h; exact h.symm
  · rw [if_neg hi] at h; omega

theorem feasible (rows : List A) (k : A → Nat) (c : A → A → Bool) (g : Vec A) :
    (∃ x : Vec A, (∀ r ∈ rows, 0 ≤ x r) ∧ (∀ r ∈ rows, data rows k c x r = g r)) ↔
      ∀ r ∈ rows, 0 ≤ decode rows k c g 3 r := by
  constructor
  · rintro ⟨x,hx,hg⟩ r hr
    have h : ∀ i ∈ rows, data rows k c x i = data rows k c (decode rows k c g 3) i :=
      fun i hi => (hg i hi).trans (inversion rows k c g i hi).symm
    rw [← recover rows k c x (decode rows k c g 3) ?_ ?_ r hr]
    · exact hx r hr
    · intro f hf
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
      have ⟨m,l⟩ := List.mem_filter.mp ha
      simpa [data,Nat.not_lt.mpr (of_decide_eq_true l)] using h a m
    · intro a ha
      have ⟨m,l⟩ := List.mem_filter.mp ha
      simpa [data,of_decide_eq_true l] using h a m
  · intro h
    exact ⟨_,h,inversion rows k c g⟩

def pack (b : Int) : List A → Test A
  | [] => fun _ => 0
  | r::rs => fun x => x r + b * pack b rs x

theorem packLinear (b : Int) (rows : List A) : Linear (pack b rows) := by
  induction rows with
  | nil => simp [Linear,pack]
  | cons r rs ih =>
    intro a d x y
    simp only [pack,ih a d x y,Int.mul_add,Int.mul_sub]
    rw [Int.mul_left_comm b a,Int.mul_left_comm b d]
    omega

theorem unpack (b : Int) (hb : 0 < b) (rows : List A) (x y : Vec A)
    (hx : ∀ i, 0 ≤ x i ∧ x i < b) (hy : ∀ i, 0 ≤ y i ∧ y i < b)
    (h : pack b rows x = pack b rows y) : ∀ i ∈ rows, x i = y i := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
    simp only [pack] at h
    have a := hx r
    have d := hy r
    have unique : pack b rs x = pack b rs y := by
      by_cases l : pack b rs x < pack b rs y
      · have g := Int.mul_le_mul_of_nonneg_left (show pack b rs x + 1 ≤ pack b rs y by omega)
          (show 0 ≤ b by omega)
        rw [Int.mul_add, Int.mul_one] at g
        omega
      by_cases u : pack b rs y < pack b rs x
      · have g := Int.mul_le_mul_of_nonneg_left (show pack b rs y + 1 ≤ pack b rs x by omega)
          (show 0 ≤ b by omega)
        rw [Int.mul_add, Int.mul_one] at g
        omega
      omega
    rw [unique] at h
    intro i hi
    rcases List.mem_cons.mp hi with e | e
    · subst i; omega
    · exact ih unique i e

theorem boundedRecovery (rows : List A) (k : A → Nat) (c : A → A → Bool) (b : Int)
    (hb : 0 < b) (x y : Vec A)
    (hx : ∀ i, 0 ≤ x i ∧ x i < b) (hy : ∀ i, 0 ≤ y i ∧ y i < b)
    (low : ∀ f ∈ known rows k c, f x = f y)
    (one : pack b (extra rows k) x = pack b (extra rows k) y) :
    ∀ r ∈ rows, x r = y r :=
  recover rows k c x y low (unpack b hb _ x y hx hy one)

end

/-- 四个坐标依次为肉不坚、粗理、直接记疏理、皮不致密。 -/
abbrev Profile := Bool × Bool × Bool × Bool

def profiles : List Profile :=
  [false,true].flatMap (fun m => [false,true].flatMap (fun c =>
    [false,true].flatMap (fun l => [false,true].map (fun n => (m,c,l,n)))))

def order (r : Profile) := r.1.toNat + r.2.1.toNat + r.2.2.1.toNat + r.2.2.2.toNat

def includes (r s : Profile) :=
  (!r.1 || s.1) && (!r.2.1 || s.2.1) && (!r.2.2.1 || s.2.2.1) && (!r.2.2.2 || s.2.2.2)

theorem fourMin (qs : List (Test Profile)) (lin : ∀ f ∈ qs, Linear f)
    (sep : Separates profiles (known profiles order includes ++ qs)) : 5 ≤ qs.length := by
  have e : (extra profiles order).length = 5 := by decide
  rw [← e]
  exact minimum profiles (by decide) order includes qs lin sep

def even (r : Profile) : Int := if r.1 && order r % 2 == 1 then 1 else 0
def odd (r : Profile) : Int := if r.1 && order r % 2 == 0 then 1 else 0
def both (x : Vec Profile) := x (true,true,true,false) + x (true,true,false,true) +
  x (true,true,true,true)
def sameData (x y : Vec Profile) :=
  ((known profiles order includes).all fun f => f x == f y) = true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem twoWorlds : sameData even odd ∧ both even = 2 ∧ both odd = 1 := by
  unfold sameData
  decide

/-- 保留两个易感判断的共同人数而改变未记肉不坚的一层。 -/
def outside (x : Vec Profile) : Vec Profile := fun r => x (!r.1,r.2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem control :
    sameData (outside even) (outside odd) ∧
    both (outside even) = both (outside odd) ∧
    outside even (false,false,false,false) ≠ outside odd (false,false,false,false) := by
  unfold sameData
  decide

/-- 同一人的一组二值记录。按名单计数，允许不同人有完全相同的行。 -/
abbrev Sample (I : Type) := List (I → Bool)
variable {I : Type}

def select (i : I × Bool) (x : Sample I) :=
  x.filter (fun r => r i.1 == i.2)

def hits (x : Sample I) : List (I × Bool) → Nat
  | [] => x.length
  | i::is => hits (select i x) is

def Agree (k : Nat) (x y : Sample I) :=
  ∀ is : List (I × Bool), is.length ≤ k → hits x is = hits y is

def opposite (i : I × Bool) : I × Bool := (i.1,!i.2)

theorem splitHits (x : Sample I) (i : I × Bool) (is : List (I × Bool)) :
    hits x is = hits (select i x) is + hits (select (opposite i) x) is := by
  induction is generalizing x with
  | nil =>
    have flip : ∀ a b : Bool, (!decide (a = b)) = (a == !b) := by decide
    simpa [hits,select,opposite,List.countP_eq_length_filter,flip] using
      List.length_eq_countP_add_countP (fun r => r i.1 == i.2) (l := x)
  | cons j js ih =>
    have comm (a b : I × Bool) : select a (select b x) = select b (select a x) := by
      simp [select,List.filter_filter,Bool.and_comm]
    simp only [hits,comm j i,comm j (opposite i)]
    exact ih _

theorem splitDifference {x y : Sample I} (tot : x.length = y.length)
    (is : List (I × Bool)) (diff : hits x is ≠ hits y is) :
    ∃ i js, hits (select i x) js ≠ hits (select i y) js ∧
      hits (select (opposite i) x) js ≠ hits (select (opposite i) y) js := by
  induction is with
  | nil => exact (diff tot).elim
  | cons i js ih =>
    by_cases h : hits x js = hits y js
    · refine ⟨i,js,diff,?_⟩
      rw [splitHits x i js,splitHits y i js] at h
      simp only [hits] at diff
      omega
    · exact ih h

/-- 所有至多 k 项的取值人数都相同，仍有不同的组合，则每批至少有二的 k 次方人。 -/
theorem sizeBound (k : Nat) (x y : Sample I) (a : Agree k x y)
    (is : List (I × Bool)) (diff : hits x is ≠ hits y is) : 2^k ≤ x.length := by
  have totals : x.length = y.length := a [] (by simp)
  induction k generalizing x y is with
  | zero =>
    cases x with
    | nil => exact (diff (by rw [List.length_eq_zero_iff.mp totals.symm])).elim
    | cons => simp
  | succ k ih =>
    obtain ⟨i,js,p,q⟩ := splitDifference totals is diff
    have down (j : I × Bool) : Agree k (select j x) (select j y) :=
      fun z hz => a (j::z) (by simp [hz])
    have lo (j : I × Bool) : (select j x).length = (select j y).length :=
      down j [] (by simp)
    have hp := ih _ _ (down i) js p (lo i)
    have hq := ih _ _ (down (opposite i)) js q (lo _)
    have he := splitHits x i []
    simp only [hits] at he
    rw [Nat.pow_succ]
    omega

theorem threeUnique (x y : Sample I) (small : x.length ≤ 3) (a : Agree 2 x y) :
    ∀ is, hits x is = hits y is := by
  intro is
  apply Classical.byContradiction
  intro diff
  have h := sizeBound 2 x y a is diff
  omega

def triple (a b c : Bool) : Fin 3 → Bool :=
  fun i => if i.val = 0 then a else if i.val = 1 then b else c

def evenSample : Sample (Fin 3) :=
  [triple false false false, triple false true true, triple true false true, triple true true false]
def oddSample : Sample (Fin 3) :=
  [triple false false true, triple false true false, triple true false false, triple true true true]

theorem fourSharp : evenSample.length = 4 ∧ oddSample.length = 4 ∧
    Agree 2 evenSample oddSample ∧
    hits evenSample [(0,true),(1,true),(2,true)] = 0 ∧
    hits oddSample [(0,true),(1,true),(2,true)] = 1 := by
  refine ⟨rfl,rfl,?_,rfl,rfl⟩
  intro is h
  match is with
  | [] => rfl
  | [(i,a)] =>
    exact (by decide : ∀ i : Fin 3, ∀ a : Bool,
      hits evenSample [(i,a)] = hits oddSample [(i,a)]) i a
  | [(i,a),(j,b)] =>
    exact (by decide : ∀ i : Fin 3, ∀ a : Bool, ∀ j : Fin 3, ∀ b : Bool,
      hits evenSample [(i,a),(j,b)] = hits oddSample [(i,a),(j,b)]) i a j b
  | _::_::_::_ => simp at h

end MedicalHarness.Unified.MarginalRank
