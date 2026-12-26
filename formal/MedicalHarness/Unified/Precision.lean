import MedicalHarness.Unified.Measurement
import MedicalHarness.Studies.LSMorePartC
import Std

/-! 跨部位的折量与明记余数。参照段对齐分别提出，不能由同名寸直接换算。 -/
namespace MedicalHarness.Unified.Precision
open MedicalHarness.Studies

theorem source_anchors :
    LSMore.answers LSMore.widths ["两乳之间"] = [("尺度","九寸半")] ∧
    LSMore.answers LSMore.widths ["膂骨以下至尾骶"] = [("尺度","二十一节、长三尺")] := by decide

/-- 只检验从古数到折数的严格次序映射，单位为分。 -/
def aligns (head back breast upper middle lower : Prop) :=
  ∃ f : Rat → Rat, (∀ x y, x < y → f x < f y) ∧ f 0 = 0 ∧
    (head → f 120 = 120) ∧ (back → f 300 = 300) ∧
    (breast → f 95 = 80) ∧ (upper → f 90 = 84) ∧
    (middle → f 80 = 80) ∧ (lower → f 65 = 50)

/-- 折线只作可延拓的数学见证。 -/
def first (x : Rat) :=
  if x ≤ 65 then 10*x/13 else if x ≤ 80 then 2*x-80 else
  if x ≤ 90 then 80+2*(x-80)/5 else if x ≤ 120 then 84+6*(x-90)/5 else x

def second (x : Rat) :=
  if x ≤ 65 then 10*x/13 else if x ≤ 95 then x-15 else
  if x ≤ 120 then 80+8*(x-95)/5 else x

theorem first_strict (x y : Rat) (h : x < y) : first x < first y := by
  unfold first
  split <;> (repeat' split) <;> grind

theorem second_strict (x y : Rat) (h : x < y) : second x < second y := by
  unfold second
  split <;> (repeat' split) <;> grind

theorem maximal_ranges (head back breast upper middle lower : Prop) :
    aligns head back breast upper middle lower ↔
    ¬(breast ∧ upper) ∧ ¬(breast ∧ middle) := by
  constructor
  · rintro ⟨f,mono,_,_,_,b,u,m,_⟩
    constructor
    · rintro ⟨i,j⟩
      have bad := mono 90 95 (by decide +kernel)
      rw [u j,b i] at bad
      exact (by decide +kernel : ¬(84:Rat) < 80) bad
    · rintro ⟨i,j⟩
      have bad := mono 80 95 (by decide +kernel)
      rw [m j,b i] at bad
      exact (by decide +kernel : ¬(80:Rat) < 80) bad
  · rintro ⟨bu,bm⟩
    by_cases b : breast
    · exact ⟨second,second_strict,by decide +kernel,fun _ => by decide +kernel,
        fun _ => by decide +kernel,fun _ => by decide +kernel,
        fun u => (bu ⟨b,u⟩).elim,fun m => (bm ⟨b,m⟩).elim,fun _ => by decide +kernel⟩
    · exact ⟨first,first_strict,by decide +kernel,fun _ => by decide +kernel,
        fun _ => by decide +kernel,fun i => (b i).elim,fun _ => by decide +kernel,
        fun _ => by decide +kernel,fun _ => by decide +kernel⟩

/-- 同一个标准身长下，取古数每分的实长为 a。
六个折量参照单位的实长需分别满足相应观测方程。 -/
structure Units where
  head : Rat
  back : Rat
  breast : Rat
  upper : Rat
  middle : Rat
  lower : Rat
  eye : Rat
  finger : Rat

def consistent (a : Rat) (u : Units) :=
  0 < a ∧ 0 < u.eye ∧ 0 < u.finger ∧
  120*u.head = 120*a ∧ 300*u.back = 300*a ∧
  80*u.breast = 95*a ∧ 84*u.upper = 90*a ∧ 80*u.middle = 80*a ∧ 50*u.lower = 65*a

def model (a eye finger : Rat) : Units :=
  ⟨a,a,19*a/16,15*a/14,a,13*a/10,eye,finger⟩

theorem extension (a : Rat) (u : Units) :
    consistent a u ↔ 0 < a ∧ 0 < u.eye ∧ 0 < u.finger ∧
      u = model a u.eye u.finger := by
  cases u
  simp [consistent,model]
  grind

theorem strict_units {a u} (h : consistent a u) :
    u.head = u.back ∧ u.middle = u.head ∧
    0 < u.head ∧ u.head < u.upper ∧ u.upper < u.breast ∧ u.breast < u.lower := by
  unfold consistent at h
  grind

def complete (bone eye finger : Prop) :=
  ∀ a b u v, consistent a u → consistent b v →
    (bone → u.back = v.back) → (eye → u.eye = v.eye) →
    (finger → u.finger = v.finger) → u = v

theorem three_measures (bone eye finger : Prop) :
    complete bone eye finger ↔ bone ∧ eye ∧ finger := by
  constructor
  · intro h
    have ok : consistent 1 (model 1 1 1) := by unfold consistent model; decide +kernel
    refine ⟨?_,?_,?_⟩
    · by_cases k : bone
      · exact k
      · have bad := h 1 2 _ (model 2 1 1) ok (by unfold consistent model; decide +kernel)
          (fun j => (k j).elim) (fun _ => rfl) (fun _ => rfl)
        exact (by decide +kernel : (1:Rat) ≠ 2) (congrArg Units.back bad) |>.elim
    · by_cases k : eye
      · exact k
      · have bad := h 1 1 _ (model 1 2 1) ok (by unfold consistent model; decide +kernel)
          (fun _ => rfl) (fun j => (k j).elim) (fun _ => rfl)
        exact (by decide +kernel : (1:Rat) ≠ 2) (congrArg Units.eye bad) |>.elim
    · by_cases k : finger
      · exact k
      · have bad := h 1 1 _ (model 1 1 2) ok (by unfold consistent model; decide +kernel)
          (fun _ => rfl) (fun _ => rfl) (fun j => (k j).elim)
        exact (by decide +kernel : (1:Rat) ≠ 2) (congrArg Units.finger bad) |>.elim
  · rintro ⟨k,l,m⟩ a b u v p q h i j
    have ab : a = b := by
      have := h k
      unfold consistent at p q
      grind
    exact ((extension _ _).mp p).2.2.2.trans (by
      rw [ab,i l,j m]
      exact ((extension _ _).mp q).2.2.2.symm)

/-- 每寸百厘。张氏自记不足四厘。 -/
def listed (n : Nat) :=
  141 * min n 7 + 161 * min (n-7) 7 + 126 * (n-14)

theorem written :
    listed 7 = 987 ∧ listed 14 = 2114 ∧ listed 21 = 2996 ∧
    listed 21 + 4 = 3000 ∧ listed 21 ≠ 3000 := by decide

/-- 只作非负分摊的假设。以每厘分成 m 格工作，不假定七节内逐节相同。
f 是从起点至第 i 节累计补入的格数。 -/
def residual (n total : Nat) (f : Nat → Nat) :=
  f 0 = 0 ∧ f n = total ∧ ∀ i j, i ≤ j → j ≤ n → f i ≤ f j

def jump (q atIndex i : Nat) := if i < atIndex then 0 else q

theorem concentrated (n total atIndex : Nat) (lo : 0 < atIndex) (hi : atIndex ≤ n) :
    residual n total (jump total atIndex) := by
  unfold residual jump
  refine ⟨if_pos lo,if_neg (by omega),?_⟩
  intro i j u v
  split <;> split <;> omega

/-- 给任意若干已测累计余数。存在整条非减分摊当且仅当已测点互相有序，
且端点与总余量相符。端点预先列入观测。 -/
def fill (known : Nat → Prop) [DecidablePred known] (v : Nat → Nat) : Nat → Nat
  | 0 => v 0
  | i+1 => if known (i+1) then v (i+1) else fill known v i

theorem prefix_extension {n total : Nat} {known : Nat → Prop} [DecidablePred known]
    (zero : known 0) (last : known n) (v : Nat → Nat) :
    (∃ f, residual n total f ∧ ∀ i, i ≤ n → known i → f i = v i) ↔
    v 0 = 0 ∧ v n = total ∧
      ∀ i j, i ≤ j → j ≤ n → known i → known j → v i ≤ v j := by
  constructor
  · rintro ⟨f,⟨z,e,mon⟩,h⟩
    rw [← h 0 (by omega) zero,← h n (by omega) last]
    refine ⟨z,e,?_⟩
    intro i j a b u w
    rw [← h i (by omega) u,← h j b w]
    exact mon i j a b
  · rintro ⟨z,e,mon⟩
    have hit : ∀ i, known i → fill known v i = v i := by
      rintro (_|i) h
      · rfl
      · simp [fill,h]
    have prior : ∀ i, ∃ j, j ≤ i ∧ known j ∧ fill known v i = v j := by
      intro i
      induction i with
      | zero => exact ⟨0,by omega,zero,rfl⟩
      | succ i ih =>
        by_cases h : known (i+1)
        · exact ⟨i+1,by omega,h,hit _ h⟩
        · obtain ⟨j,w,k,eq⟩ := ih
          exact ⟨j,by omega,k,by simp [fill,h,eq]⟩
    refine ⟨fill known v,⟨z,(hit _ last).trans e,?_⟩,fun i _ => hit i⟩
    intro i j a b
    induction j with
    | zero =>
      have : i = 0 := by omega
      subst i
      exact Nat.le_refl _
    | succ j ih =>
      by_cases u : known (j+1)
      · obtain ⟨k,w,s,r⟩ := prior i
        rw [r,hit _ u]
        exact mon k _ (by omega) b s u
      · by_cases m : i ≤ j
        · rw [fill,if_neg u]
          exact ih m (by omega)
        · have : i = j+1 := by omega
          subst i
          exact Nat.le_refl _

/-- 当任一内点没有测时，将全部余量从该节移到下一节。
两条轨迹只在这一内点不同。 -/
theorem minimal_prefix (n total : Nat) (pos : 0 < total) (observe : Nat → Prop) :
    (∀ f g, residual n total f → residual n total g →
      (∀ i, i ≤ n → observe i → f i = g i) → ∀ i, i ≤ n → f i = g i) ↔
    ∀ i, 0 < i → i < n → observe i := by
  constructor
  · intro h i lo hi
    by_cases u : observe i
    · exact u
    · have e := h _ _ (concentrated n total i lo (by omega))
        (concentrated n total (i+1) (by omega) (by omega))
        (by
          intro j hj obs
          have ne : j ≠ i := by rintro rfl; contradiction
          unfold jump
          split <;> split <;> omega) i (by omega)
      unfold jump at e
      split at e <;> split at e <;> omega
  · intro all f g hf hg eq i hi
    by_cases z : i = 0
    · subst i
      exact hf.1.trans hg.1.symm
    by_cases e : i = n
    · subst i
      exact hf.2.1.trans hg.2.1.symm
    exact eq i hi (all i (by omega) (by omega))

/-- 对任一固定内点的可行实际位置给出完整投影。 -/
theorem spine_interval (m i x : Nat) (lo : 0 < i) (hi : i < 21) :
    (∃ f, residual 21 (4*m) f ∧ x = m*listed i + f i) ↔
    m*listed i ≤ x ∧ x ≤ m*listed i + 4*m := by
  constructor
  · rintro ⟨f,⟨_,e,mon⟩,rfl⟩
    have := mon i 21 (by omega) (by omega)
    omega
  · intro h
    refine ⟨fun k => if k = 0 then 0 else if k < 21 then x-m*listed i else 4*m,?_,?_⟩
    · refine ⟨rfl,rfl,?_⟩
      intro j k a b
      dsimp only
      repeat' split
      all_goals omega
    · dsimp only
      repeat' split
      all_goals omega

/-- 若将三个段小计也视作无余数的精确值，仍与总数冲突。 -/
theorem exact_segments (top middle bottom whole : Prop) :
    (∃ x y z : Nat, (top → x = 987) ∧ (middle → y = 1127) ∧
      (bottom → z = 882) ∧ (whole → x+y+z = 3000)) ↔
    ¬(top ∧ middle ∧ bottom ∧ whole) := by
  constructor
  · rintro ⟨x,y,z,a,b,c,d⟩ ⟨p,q,r,s⟩
    have := a p
    have := b q
    have := c r
    have := d s
    omega
  · intro h
    by_cases t : top
    · by_cases m : middle
      · by_cases b : bottom
        · exact ⟨987,1127,882,fun _ => rfl,fun _ => rfl,fun _ => rfl,
            fun w => (h ⟨t,m,b,w⟩).elim⟩
        · exact ⟨987,1127,886,fun _ => rfl,fun _ => rfl,fun u => (b u).elim,fun _ => rfl⟩
      · exact ⟨987,1131,882,fun _ => rfl,fun u => (m u).elim,fun _ => rfl,fun _ => rfl⟩
    · exact ⟨991,1127,882,fun u => (t u).elim,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩


open Measurement

/-- 试把“零”读作每一项不足一厘的非负尾数。格距为一厘的 m 分之一。 -/
def tails (n m : Nat) := List.replicate n ((0,m-1) : Band)

theorem tail_width (n m : Nat) : totalBand (tails n m) = (0,n*(m-1)) := by
  induction n with
  | zero => simp [tails,totalBand]
  | succ n ih =>
    rw [show tails (n+1) m = (0,m-1)::tails n m by simp [tails,List.replicate_succ]]
    change combine (0,m-1) (totalBand (tails n m)) = _
    rw [ih]
    simp [combine,Nat.succ_mul,Nat.add_comm]

theorem distribute (n m amount : Nat) :
    (∃ xs, Allocation (tails n m) xs ∧ xs.sum = amount) ↔ amount ≤ n*(m-1) := by
  rw [← band_exact,tail_width]
  simp [inside]

theorem tail_readings (m : Nat) (hm : 0 < m) :
    (¬∃ xs, Allocation (tails 3 m) xs ∧ xs.sum = 4*m) ∧
    ((∃ xs, Allocation (tails 21 m) xs ∧ xs.sum = 4*m) ↔ 2 ≤ m) ∧
    ((∃ xs, Allocation (tails 7 m) xs ∧ xs.sum = 4*m) ↔ 3 ≤ m) := by
  simp only [distribute]
  omega

/-- 给定任意切点，前段余数可行当且仅当前后两段均容得下对应余数。 -/
theorem cut_range (i m x : Nat) :
    (∃ p q, Allocation (tails i m) p ∧ Allocation (tails (21-i) m) q ∧
      p.sum = x ∧ p.sum + q.sum = 4*m) ↔
    x ≤ i*(m-1) ∧ x ≤ 4*m ∧ 4*m ≤ x+(21-i)*(m-1) := by
  constructor
  · rintro ⟨p,q,a,b,rfl,e⟩
    have := (distribute i m p.sum).mp ⟨p,a,rfl⟩
    have := (distribute (21-i) m q.sum).mp ⟨q,b,rfl⟩
    omega
  · rintro ⟨a,b,c⟩
    obtain ⟨p,hp,ep⟩ := (distribute i m x).mpr a
    obtain ⟨q,hq,eq⟩ := (distribute (21-i) m (4*m-x)).mpr (by omega)
    exact ⟨p,q,hp,hq,ep,by omega⟩


/-- 两旁的净距与合计宽度。单位为分，spine 为脊宽，inner 与 outer 是两行净距。 -/
theorem across_back (spine inner outer : Nat) :
    (spine = 10 ∧ spine + 2*inner = 40 ∧ spine + 2*outer = 70) ↔
    spine = 10 ∧ inner = 15 ∧ outer = 30 := by omega

theorem unknown_width (spine inner outer : Nat) :
    (spine + 2*inner = 40 ∧ spine + 2*outer = 70) ↔
    spine + 2*inner = 40 ∧ outer = inner + 15 := by omega

theorem no_multiplier (a b : Nat) (hb : 0 < b)
    (secondRow : 15*a = 20*b) (thirdRow : 30*a = 35*b) : False := by omega

end MedicalHarness.Unified.Precision
