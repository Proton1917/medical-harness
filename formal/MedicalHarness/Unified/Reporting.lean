import MedicalHarness.Unified.CaseSeries
import MedicalHarness.Unified.ExternalCases

/-! 记载能否跨组预测、下诊漏记与本诊漏记的区别。沿用热汗表和原案边界。
    复原的是给定判读下的可能记录，不推断体温或治疗效果。 -/
namespace MedicalHarness.Unified.Reporting

open CaseSeries

/-! ## 只问是否记明。这里的两项在每一对都能核对。 -/

def cell (xs : List Link) (s t : Bool) : Nat :=
  xs.countP fun x => x.1.2.2.isSome == s && x.2.2.1.isSome == t

def cells (xs : List Link) :=
  [cell xs true true, cell xs true false, cell xs false true, cell xs false false]

def contrast (xs : List Link) : Int :=
  (cell xs true true : Int) * cell xs false false -
    (cell xs true false : Int) * cell xs false true

set_option maxRecDepth 4096 in
theorem observed :
    visits.length = 216 ∧
    cells (links zhang) = [8,5,5,26] ∧ cells (links wang) = [3,6,4,34] ∧
    cells (links wind) = [0,2,1,11] ∧ cells (links cold) = [0,3,6,30] ∧
    cells alignedCold = [0,3,3,26] := by decide

/-- 议论的是有无明文的比例差。两项不明也参加分母。 -/
theorem reversal :
    contrast (links zhang) = 183 ∧ contrast (links wang) = 78 ∧
    contrast (links wind) = -2 ∧ contrast (links cold) = -18 ∧
    contrast alignedCold = -9 ∧
    contrast (allLinks ++ links wind ++ alignedCold) = 859 := by decide

def unknownHeat (xs : List Link) := xs.filter (fun e => e.1.2.1.isNone)

theorem restricted_reversal :
    contrast (unknownHeat (links zhang)) = 39 ∧ contrast (unknownHeat (links wang)) = 10 ∧
    contrast (unknownHeat (links wind)) = -2 ∧ contrast (unknownHeat alignedCold) = -6 :=
  by decide

/-! ## 两项规则在相同输入上的相对成绩

    本诊有热且有汗时，照带报热，依汗报无热。下诊若有热，照带多对一次。
    两法其余共同可判的输入答案相同。 -/

def delta (active hot : Bool) : Int :=
  if active then (if hot then 1 else -1) else 0

theorem score_identity (h w y : Bool) :
    delta (h && w) y =
      if h then
        (wrong afterSweat (z 0 (h,w), z 1 (y,none)) : Int) -
          wrong persist (z 0 (h,w), z 1 (y,none))
      else 0 := by cases h <;> cases w <;> cases y <;> decide

def fits (s : Sign) (x : Bool) : Prop := s = none ∨ s = some x

def choose (s : Sign) (f : Bool → Int) : Int :=
  match s with
  | none => min (f false) (f true)
  | some x => f x

theorem choose_le {s : Sign} {x : Bool} (h : fits s x) (f : Bool → Int) :
    choose s f ≤ f x := by
  rcases h with rfl | rfl
  · cases x <;> simp only [choose] <;> omega
  · exact Int.le_refl _

theorem choose_eq (s : Sign) (f : Bool → Int) :
    ∃ x, fits s x ∧ choose s f = f x := by
  cases s with
  | some x => exact ⟨x, .inr rfl, rfl⟩
  | none =>
    by_cases h : f false ≤ f true
    · exact ⟨false, .inl rfl, by simp only [choose]; omega⟩
    · exact ⟨true, .inl rfl, by simp only [choose]; omega⟩

/-- 选择哪些行可作一对的起点。断开的前一诊和各案末诊不向后计分。 -/
abbrev Gate := Row → Bool

def active (g : Gate) (r : Row) (rs : List Row) (h w : Bool) : Bool :=
  g r && !rs.isEmpty && h && w

def extra (r : Row) (b : Bool) : Nat :=
  if b && r.2 != pp then 1 else 0

/-- 每诊只补一次。传入 b 表示前诊是否进入两法有异的比较；
    传出 active 使用本次同一个 h。d 为照带多对数，k 为补证后新增起点数。 -/
def Path (g : Gate) : List Row → Bool → Int → Nat → Prop
  | [], _, d, k => d = 0 ∧ k = 0
  | r :: rs, b, d, k => ∃ h w x y, fits r.2.1 h ∧ fits r.2.2 w ∧
      Path g rs (active g r rs h w) x y ∧
      d = delta b h + x ∧ k = extra r (active g r rs h w) + y

abbrev Costs := Int × Int

def readCost (t : Costs) (b : Bool) : Int := if b then t.2 else t.1

/-- 对任意两个整数系数求 s*d + t*k 的最小值。
    每个后缀只需保留前诊入选与未入选两个条件最小值。 -/
def step (g : Gate) (s t : Int) (r : Row) (rs : List Row)
    (v : Costs) (b h w : Bool) : Int :=
  let a := active g r rs h w
  s * delta b h + t * extra r a + readCost v a

def best (g : Gate) (s t : Int) (r : Row) (rs : List Row) (v : Costs) (b : Bool) :=
  choose r.2.1 fun h => choose r.2.2 (step g s t r rs v b h)

def table (g : Gate) (s t : Int) : List Row → Costs
  | [] => (0,0)
  | r :: rs =>
    let v := table g s t rs
    (best g s t r rs v false, best g s t r rs v true)

theorem recurrence (g : Gate) (s t : Int) (r : Row) (rs : List Row) (b : Bool) :
    readCost (table g s t (r :: rs)) b =
      best g s t r rs (table g s t rs) b := by cases b <;> rfl

theorem path_bound {g : Gate} (s t : Int) {rows : List Row} {b d k}
    (p : Path g rows b d k) : readCost (table g s t rows) b ≤ s*d + t*k := by
  induction rows generalizing b d k with
  | nil =>
    obtain ⟨rfl, rfl⟩ := p
    cases b <;> simp [table, readCost]
  | cons r rs ih =>
    obtain ⟨h,w,x,y,f,u,q,rfl,rfl⟩ := p
    rw [recurrence, best]
    refine Int.le_trans (choose_le f _) (Int.le_trans (choose_le u _) ?_)
    have z := ih q
    simp only [step, Int.natCast_add, Int.mul_add]
    omega

theorem path_attains (g : Gate) (s t : Int) (rows : List Row) (b : Bool) :
    ∃ d k, Path g rows b d k ∧ readCost (table g s t rows) b = s*d + t*k := by
  induction rows generalizing b with
  | nil =>
    refine ⟨0,0,⟨rfl,rfl⟩,?_⟩
    cases b <;> simp [table, readCost]
  | cons r rs ih =>
    obtain ⟨h,f,e⟩ := choose_eq r.2.1
      (fun h => choose r.2.2 (step g s t r rs (table g s t rs) b h))
    obtain ⟨w,u,j⟩ := choose_eq r.2.2 (step g s t r rs (table g s t rs) b h)
    obtain ⟨x,y,q,z⟩ := ih (active g r rs h w)
    refine ⟨_,_,⟨h,w,x,y,f,u,q,rfl,rfl⟩,?_⟩
    rw [recurrence,best,e,j]
    simp only [step, Int.natCast_add, Int.mul_add]
    omega

abbrev Panel := List (List Row)

def Joint (g : Gate) : Panel → Int → Nat → Prop
  | [], d, k => d = 0 ∧ k = 0
  | a :: rest, d, k => ∃ x y z w, Path g a false x y ∧ Joint g rest z w ∧
      d = x + z ∧ k = y + w

def total (g : Gate) (s t : Int) (data : Panel) : Int :=
  (data.map fun a => readCost (table g s t a) false).sum

theorem joint_bound {g : Gate} (s t : Int) {data : Panel} {d k}
    (p : Joint g data d k) : total g s t data ≤ s*d + t*k := by
  induction data generalizing d k with
  | nil =>
    obtain ⟨rfl,rfl⟩ := p
    simp [total]
  | cons a rest ih =>
    obtain ⟨x,y,z,w,q,h,rfl,rfl⟩ := p
    have m := path_bound s t q
    have n := ih h
    simp only [total,List.map_cons,List.sum_cons,Int.natCast_add,Int.mul_add] at n ⊢
    omega

theorem joint_attains (g : Gate) (s t : Int) (data : Panel) :
    ∃ d k, Joint g data d k ∧ total g s t data = s*d + t*k := by
  induction data with
  | nil => exact ⟨0,0,⟨rfl,rfl⟩, by simp [total]⟩
  | cons a rest ih =>
    obtain ⟨x,y,q,m⟩ := path_attains g s t a false
    obtain ⟨z,w,h,n⟩ := ih
    refine ⟨_,_,⟨x,y,z,w,q,h,rfl,rfl⟩,?_⟩
    simp only [total,List.map_cons,List.sum_cons,Int.natCast_add,Int.mul_add] at n ⊢
    omega

def full := zhang ++ wang ++ wind ++ cold

def aligned (r : Row) : Bool :=
  !(r.1.1 == 3 && [9,11,14,49,65,78,92].contains r.1.2)

def fixed (r : Row) := r.2 == pp && aligned r

def span (g : Gate) (data : Panel) := (total g 1 0 data, -(total g (-1) 0 data))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem data_bounds :
    span fixed full = (1,7) ∧ span aligned full = (-66,121) ∧
    span (fun _ => true) full = (-67,126) ∧ total aligned 1 1 full = 1 ∧
    total aligned 200 1 full = -13133 := by decide

theorem sharp_span (g : Gate) (data : Panel) :
    (∀ d k, Joint g data d k → (span g data).1 ≤ d ∧ d ≤ (span g data).2) ∧
    (∃ k, Joint g data (span g data).1 k) ∧ (∃ k, Joint g data (span g data).2 k) := by
  obtain ⟨x,u,p,m⟩ := joint_attains g 1 0 data
  obtain ⟨y,v,q,n⟩ := joint_attains g (-1) 0 data
  refine ⟨fun d k h => ?_,⟨u,?_⟩,⟨v,?_⟩⟩
  · have a := joint_bound 1 0 h
    have b := joint_bound (-1) 0 h
    simp [span] at a b ⊢
    omega
  · simpa [span,m] using p
  · simpa [span,n] using q

/-! ## 允许本诊漏记。去掉一个补出的起点，净分至多升一分。 -/

theorem skip {g : Gate} {rows : List Row} {d k} (p : Path g rows true d k) :
    ∃ x, Path g rows false x k ∧ x ≤ d + 1 := by
  cases rows with
  | nil =>
    obtain ⟨rfl,rfl⟩ := p
    exact ⟨0,⟨rfl,rfl⟩,by decide⟩
  | cons r rs =>
    obtain ⟨h,w,x,y,f,u,q,rfl,rfl⟩ := p
    refine ⟨_,⟨h,w,x,y,f,u,q,rfl,rfl⟩,?_⟩
    cases h <;> simp only [delta,↓reduceIte, Bool.false_eq_true] <;> omega

theorem reduce_path {g : Gate} {rows : List Row} {b d k}
    (p : Path g rows b d k) (hk : 0 < k) :
    ∃ x, Path g rows b x (k-1) ∧ x ≤ d + 1 := by
  induction rows generalizing b d k with
  | nil =>
    obtain ⟨rfl,rfl⟩ := p
    omega
  | cons r rs ih =>
    obtain ⟨h,w,x,y,f,u,q,rfl,rfl⟩ := p
    by_cases t : 0 < y
    · obtain ⟨z,l,n⟩ := ih q t
      exact ⟨_,⟨h,w,z,y-1,f,u,l,rfl,by omega⟩,by omega⟩
    have a : active g r rs h w = true ∧ r.2 ≠ pp := by
      simp only [extra] at hk
      split at hk
      · have e := ‹(_ && _) = true›
        rw [Bool.and_eq_true] at e
        exact ⟨e.1,fun v => by simp [v] at e⟩
      · omega
    rw [a.1] at q
    obtain ⟨z,l,n⟩ := skip q
    obtain ⟨_,ph,pw⟩ : (g r && !rs.isEmpty) = true ∧ h = true ∧ w = true := by
      simpa [active, and_assoc] using a.1
    subst h w
    have m : r.2.1 = none ∨ r.2.2 = none := by
      rcases f with hf|hf
      · exact .inl hf
      rcases u with hu|hu
      · exact .inr hu
      exact (a.2 (Prod.ext hf hu)).elim
    have e : extra r (active g r rs true true) = 1 := by simp [extra,a.1,a.2]
    rcases m with h | h
    · refine ⟨_,⟨false,true,z,y,.inl h,u,?_,rfl,?_⟩,?_⟩
      · simpa [active] using l
      · rw [e]; simp [extra,active]
      · cases b <;> simp [delta] <;> omega
    · refine ⟨_,⟨true,false,z,y,f,.inl h,?_,rfl,?_⟩,by omega⟩
      · simpa [active] using l
      · rw [e]; simp [extra,active]

theorem reduce_joint {g : Gate} {data : Panel} {d k}
    (p : Joint g data d k) (hk : 0 < k) :
    ∃ x, Joint g data x (k-1) ∧ x ≤ d + 1 := by
  induction data generalizing d k with
  | nil =>
    obtain ⟨rfl,rfl⟩ := p
    omega
  | cons a rest ih =>
    obtain ⟨x,y,z,w,q,h,rfl,rfl⟩ := p
    by_cases t : 0 < y
    · obtain ⟨v,l,n⟩ := reduce_path q t
      exact ⟨_,⟨v,y-1,z,w,l,h,rfl,by omega⟩,by omega⟩
    · obtain ⟨v,l,n⟩ := ih h (by omega)
      exact ⟨_,⟨x,y,v,w-1,q,l,rfl,by omega⟩,by omega⟩

theorem thin {g : Gate} {data : Panel} {d k} (p : Joint g data d k)
    (j : Nat) (hj : j ≤ k) : ∃ v, Joint g data v j ∧ v + j ≤ d + k := by
  induction k generalizing d with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact ⟨d,p,Int.le_refl _⟩
  | succ k ih =>
    by_cases e : j = k+1
    · subst j; exact ⟨d,p,Int.le_refl _⟩
    obtain ⟨x,h,a⟩ := reduce_joint p (by omega)
    obtain ⟨v,l,n⟩ := ih h (by omega)
    exact ⟨v,l,by omega⟩

theorem missing_bound {d k} (h : Joint aligned full d k) :
    -66 ≤ d ∧ d ≤ 121 ∧ 1 ≤ d + k := by
  have a := (sharp_span aligned full).1 _ _ h
  rw [data_bounds.2.1] at a
  have b := joint_bound 1 1 h
  rw [data_bounds.2.2.2.1] at b
  exact ⟨a.1,a.2,by simpa using b⟩

/-- 对任意允许漏记的起点数，给出可达的下界。系数 200 只用于找共同见证。 -/
theorem sharp_budget (c : Nat) :
    (∀ d k, Joint aligned full d k → k ≤ c → max (-66) (1-(c:Int)) ≤ d) ∧
    ∃ k, k ≤ c ∧ Joint aligned full (max (-66) (1-(c:Int))) k := by
  constructor
  · intro d k h u
    have := missing_bound h
    omega
  obtain ⟨d,k,h,m⟩ := joint_attains aligned 200 1 full
  rw [data_bounds.2.2.2.2] at m
  have b := missing_bound h
  have eq : d = -66 := by omega
  have count : k = 67 := by omega
  obtain ⟨v,l,n⟩ := thin h (min c 67) (by omega)
  have u := missing_bound l
  have same : max (-66) (1-(c:Int)) = v := by omega
  exact ⟨min c 67,by omega,same.symm ▸ l⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem upper_certificate :
    total aligned (-1) 1 full = -7 ∧ total aligned (-1) 3 full = -5 := by decide

theorem upper_budget {d k} (h : Joint aligned full d k) :
    d ≤ min 121 (min (7+(k:Int)) (5+3*k)) := by
  have a := joint_bound (-1) 1 h
  have b := joint_bound (-1) 3 h
  rw [upper_certificate.1] at a
  rw [upper_certificate.2] at b
  have c := missing_bound h
  omega

/-! ## 甲占优与两组下诊有热比例的次序不同。 -/

def outcomes (xs : List Link) (r : Report) (s : Sign) :=
  (xs.filter fun e => e.1.2 == r && e.2.2.1 == s).map fun e => e.2.1

theorem observed_groups :
    outcomes allLinks pp true = [(0,42),(0,57),(0,63),(0,65)] ∧
    outcomes allLinks pp false = [] ∧
    outcomes allLinks pp none = [(0,4),(0,126),(1,76)] ∧
    outcomes allLinks pm true = [(0,18),(0,106),(1,153)] ∧
    outcomes allLinks pm false = [(1,154)] ∧
    outcomes allLinks pm none = [(0,20)] ∧
    ((links wind ++ links cold).filter (fun e => e.1.2 == pp || e.1.2 == pm)) = [] :=
  by decide

/-- x、y 为有汗和无汗组中漏记的下诊有热数。等号在该表不可能成立。 -/
theorem rank_sign {x y : Nat} (hx : x ≤ 3) (hy : y ≤ 1) :
    5*(4+x) ≠ 7*(3+y) ∧ (5*(4+x) > 7*(3+y) ↔ x > y) ∧
    1 ≤ 2*(4+x) - 7 ∧ 2*(4+x) - 7 ≤ 7 := by omega

/-! ## 外部含浮脉语。区分最终许汗、用方判断与沉默。 -/

open Global.Interpretation.Regions Global.PulseRegions

/-- 只保留两个兼称中的一个禁例，也足以反对同时把两类都当成最终许可。 -/
theorem one_ban {Ω : Type} (m : Reading Ω) (h : Rules m)
    (evidence : (∃ x, m.b x ∧ m.ban x) ∨ (∃ x, m.c x ∧ m.ban x)) :
    ¬(Included m.b m.permission ∧ Included m.c m.permission) := by
  intro yes
  rcases evidence with ⟨x,u,n⟩|⟨x,u,n⟩
  · exact h.2.2 x n (yes.1 x u)
  · exact h.2.2 x n (yes.2 x u)

theorem preserved_bans {Ω : Type} {m : Reading Ω} {r : ExternalCases.Options}
    {t p : Region Ω} (h : ExternalCases.Preserves r m t p) :
    ¬Included m.b m.permission ∧ ¬Included m.c m.permission := by
  obtain ⟨u,a,b,_⟩ := h.first
  obtain ⟨v,c,d⟩ := h.second
  exact ⟨fun l => h.rules.2.2 u b (l u a),fun l => h.rules.2.2 v d (l v c)⟩

/-- 仅计补入的判断。未补无增量。前项许汗为正，后项主方为正。
    同段同时补许汗、拒方是否允许是待检验的附加条件。 -/
def vote : Sign → Int
  | none => 0
  | some true => 1
  | some false => -1

def sums : List (Sign × Sign) → Int × Int
  | [] => (0,0)
  | a :: rest => (vote a.1 + (sums rest).1, vote a.2 + (sums rest).2)

def separate (xs : List (Sign × Sign)) := (some true, some false) ∉ xs

theorem vote_bound (xs : List (Sign × Sign)) :
    (sums xs).1 ≤ xs.length ∧ -(sums xs).2 ≤ xs.length ∧
      (separate xs → (sums xs).1 - (sums xs).2 ≤ xs.length) := by
  induction xs with
  | nil => simp [sums]
  | cons a rest ih =>
    have aux (a : Sign × Sign) :
        vote a.1 ≤ 1 ∧ -vote a.2 ≤ 1 ∧
        (a ≠ (some true, some false) → vote a.1 - vote a.2 ≤ 1) := by
      rcases a with ⟨_|(_|_),_|(_|_)⟩ <;> decide
    obtain ⟨u,v,w⟩ := aux a
    simp only [sums,List.length_cons,Int.natCast_add,Int.natCast_one]
    refine ⟨by omega,by omega,fun s => ?_⟩
    have m := w (fun e => s (by simp [e]))
    have n := ih.2.2 (fun e => s (List.mem_cons_of_mem _ e))
    omega

/-- 已明判的净数分别为 -2、+2。两者都要翻到严格相反方向。 -/
def flipBoth (limit : Bool) (k : Nat) : Prop :=
  ∃ xs : List (Sign × Sign), xs.length ≤ k ∧ (limit → separate xs) ∧
    2 < (sums xs).1 ∧ (sums xs).2 < -2

theorem flip_budget (limit : Bool) (k : Nat) :
    flipBoth limit k ↔ (if limit then 6 else 3) ≤ k := by
  constructor
  · rintro ⟨xs,h,e,a,b⟩
    obtain ⟨p,_,t⟩ := vote_bound xs
    split
    · have := t (e (by assumption))
      omega
    · omega
  cases limit
  · intro h
    exact ⟨List.replicate 3 (some true, some false),h,by simp,by decide,by decide⟩
  · intro h
    exact ⟨List.replicate 3 (some true, none) ++ List.replicate 3 (none, some false),
      by simpa using h,by intro; unfold separate; decide,by decide,by decide⟩

/-! ## 另书留出。叶案四门有承接的各案，单诊的起点另见复算表。 -/

def yeRow (n : Nat) (s : Report) : Row := ((4,n),s)

def ye : Panel := [
  [yeRow 2616 xx,yeRow 2617 xx],
  [yeRow 2628 xx,yeRow 2631 xx],
  [yeRow 2641 xx,yeRow 2643 xx],
  [yeRow 2659 xx,yeRow 2660 xx,yeRow 2661 xx],
  [yeRow 2690 px,yeRow 2692 xx,yeRow 2694 xp,yeRow 2695 xx,yeRow 2698 pp],
  [yeRow 2708 xx,yeRow 2710 xx],
  [yeRow 2714 xx,yeRow 2716 xx],
  [yeRow 2728 xx,yeRow 2730 xm],
  [yeRow 2735 xx,yeRow 2737 xx,yeRow 2739 xx],
  [yeRow 2741 xx,yeRow 2743 px],
  [yeRow 2758 xx,yeRow 2760 xx],
  [yeRow 2786 mp,yeRow 2789 xx],
  [yeRow 2800 px,yeRow 2802 xx],
  [yeRow 2807 xm,yeRow 2809 px,yeRow 2814 xx,yeRow 2816 xx],
  [yeRow 2872 xx,yeRow 2874 xx,yeRow 2876 xx,yeRow 2878 xx],
  [yeRow 2933 xx,yeRow 2935 xx]]

def withoutYe (n : Nat) := links (ye.filter fun a => a.head?.map Prod.fst != some (4,n))

theorem held_out :
    totals ye = [16,41,16,25,3] ∧ cells (links ye) = [1,2,2,20] ∧
    contrast (links ye) = 16 ∧ cells (unknownHeat (links ye)) = [1,1,2,17] ∧
    cells (withoutYe 2807) = [0,2,2,18] ∧ contrast (withoutYe 2807) = -4 ∧
    ((links ye).filter (fun e => e.1.2 == pp || e.1.2 == pm)) = [] := by decide

theorem held_out_bounds : span fixed ye = (0,0) ∧ span aligned ye = (-16,23) := by decide

/-! ## 上端同时取等

    若前诊已入选，而本诊已记有汗、热未定，撤掉本诊新增的起点将被迫改热，
    前一对也可能失分。只要还有别处可先撤，就绕开这种相连的起点。
    从明记热汗俱有的诊次起，连续数出此类受限位置，给出不能先撤的数量上界。 -/

def keep (r : Row) (b : Bool) : Bool := b && r.2 == xp

def linked : List Row → Bool → Nat
  | [], _ => 0
  | r :: rs, b => (if keep r b then 1 else 0) + linked rs (r.2 == pp || keep r b)

def protectedCount (data : Panel) := (data.map (fun a => linked a false)).sum

theorem skip_cost {g : Gate} {rows : List Row} {d k} (p : Path g rows true d k) :
    ∃ x, Path g rows false x k ∧ d ≤ x + 1 := by
  cases rows with
  | nil =>
    obtain ⟨rfl,rfl⟩ := p
    exact ⟨0,⟨rfl,rfl⟩,by decide⟩
  | cons r rs =>
    obtain ⟨h,w,x,y,f,u,q,rfl,rfl⟩ := p
    refine ⟨_,⟨h,w,x,y,f,u,q,rfl,rfl⟩,?_⟩
    cases h <;> simp [delta] <;> omega

theorem reduce_upper_path {g : Gate} {rows : List Row} {b d k} {mark : Bool}
    (p : Path g rows b d k) (marked : b → mark) (hk : linked rows mark < k) :
    ∃ x, Path g rows b x (k-1) ∧ d ≤ x + 1 := by
  induction rows generalizing b d k mark with
  | nil =>
    obtain ⟨rfl,rfl⟩ := p
    simp [linked] at hk
  | cons r rs ih =>
    obtain ⟨h,w,x,y,f,u,q,rfl,rfl⟩ := p
    rw [linked] at hk
    by_cases can : active g r rs h w ∧ r.2 ≠ pp ∧ ¬keep r mark
    · have activeNow := can.1
      rw [activeNow] at q
      obtain ⟨z,l,n⟩ := skip_cost q
      obtain ⟨_,ph,pw⟩ : (g r && !rs.isEmpty) = true ∧ h = true ∧ w = true := by
        simpa [active, and_assoc] using activeNow
      subst h w
      have e : extra r (active g r rs true true) = 1 := by simp [extra,activeNow,can.2.1]
      rcases u with un | up
      · refine ⟨_,⟨true,false,z,y,f,.inl un,?_,rfl,?_⟩,by omega⟩
        · simpa [active] using l
        · rw [e]; simp [extra,active]
      rcases f with fn | fp
      · have hv : r.2 = xp := Prod.ext fn up
        have nb : b = false := by
          cases b
          · rfl
          · exact (can.2.2 (by simp [keep,hv,marked rfl])).elim
        refine ⟨_,⟨false,true,z,y,.inl fn,.inr up,?_,rfl,?_⟩,?_⟩
        · simpa [active] using l
        · rw [e]; simp [extra,active]
        · simp [nb,delta]; omega
      · exact (can.2.1 (Prod.ext fp up)).elim
    have nextMark : active g r rs h w → (r.2 == pp || keep r mark) = true := by
      intro a
      by_cases n : r.2 = pp
      · simp [n]
      · have y : keep r mark := by
          cases e : keep r mark
          · exact (can ⟨a,n,by simp [e]⟩).elim
          · rfl
        simp [y]
    have le : extra r (active g r rs h w) ≤ (if keep r mark then 1 else 0) := by
      simp only [extra]
      split
      · have e := ‹(_ && _) = true›
        rw [Bool.and_eq_true] at e
        have n : r.2 ≠ pp := fun v => by simp [v] at e
        split
        · exact Nat.le_refl _
        · exact (can ⟨e.1,n,by assumption⟩).elim
      · omega
    obtain ⟨z,l,n⟩ := ih q nextMark (by omega)
    exact ⟨_,⟨h,w,z,y-1,f,u,l,rfl,by omega⟩,by omega⟩

theorem reduce_upper {g : Gate} {data : Panel} {d k} (p : Joint g data d k)
    (hk : protectedCount data < k) : ∃ x, Joint g data x (k-1) ∧ d ≤ x + 1 := by
  induction data generalizing d k with
  | nil =>
    obtain ⟨rfl,rfl⟩ := p
    omega
  | cons a rest ih =>
    obtain ⟨x,y,z,w,q,h,rfl,rfl⟩ := p
    change linked a false + protectedCount rest < y + w at hk
    by_cases t : linked a false < y
    · obtain ⟨v,l,n⟩ := reduce_upper_path q id t
      exact ⟨_,⟨v,y-1,z,w,l,h,rfl,by omega⟩,by omega⟩
    · obtain ⟨v,l,n⟩ := ih h (by omega)
      exact ⟨_,⟨x,y,v,w-1,q,l,rfl,by omega⟩,by omega⟩

theorem upper_thin {g : Gate} {data : Panel} {d k} (p : Joint g data d k)
    (j : Nat) (hj : j ≤ k) (base : protectedCount data ≤ j) :
    ∃ v, Joint g data v j ∧ d + j ≤ v + k := by
  induction k generalizing d with
  | zero =>
    obtain rfl : j = 0 := by omega
    exact ⟨d,p,Int.le_refl _⟩
  | succ k ih =>
    by_cases e : j = k+1
    · subst j; exact ⟨d,p,Int.le_refl _⟩
    obtain ⟨x,h,a⟩ := reduce_upper p (by omega)
    obtain ⟨v,l,n⟩ := ih h (by omega)
    exact ⟨v,l,by omega⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem upper_anchors :
    protectedCount full = 1 ∧ total aligned (-200) 1 full = -24086 ∧
    total aligned (-1) 4 full = -5 := by decide

theorem sharp_upper_budget (c : Nat) :
    (∀ d k, Joint aligned full d k → k ≤ c → d ≤ min 121 (min (7+(c:Int)) (5+3*c))) ∧
    ∃ k, k ≤ c ∧ Joint aligned full (min 121 (min (7+(c:Int)) (5+3*c))) k := by
  constructor
  · intro d k h u
    have := upper_budget h
    omega
  by_cases e : c = 0
  · obtain ⟨d,k,h,m⟩ := joint_attains aligned (-1) 4 full
    rw [upper_anchors.2.2] at m
    have := upper_budget h
    have same : min 121 (min (7+(c:Int)) (5+3*c)) = d := by omega
    exact ⟨k,by omega,same.symm ▸ h⟩
  obtain ⟨d,k,h,m⟩ := joint_attains aligned (-200) 1 full
  rw [upper_anchors.2.1] at m
  have b := upper_budget h
  have eq : d = 121 := by omega
  have count : k = 114 := by omega
  obtain ⟨v,l,n⟩ := upper_thin h (min c 114) (by omega) (by rw [upper_anchors.1]; omega)
  have u := upper_budget l
  have same : min 121 (min (7+(c:Int)) (5+3*c)) = v := by omega
  exact ⟨min c 114,by omega,same.symm ▸ l⟩

end MedicalHarness.Unified.Reporting
