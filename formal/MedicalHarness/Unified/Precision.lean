import MedicalHarness.Unified.VolumeGeometry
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
    have upperOrder := mono 90 95 (by decide +kernel)
    have middleOrder := mono 80 95 (by decide +kernel)
    grind
  · rintro ⟨bu,bm⟩
    by_cases b : breast
    · refine ⟨second,second_strict,?_⟩
      simp [show ¬upper from fun u => bu ⟨b,u⟩,show ¬middle from fun m => bm ⟨b,m⟩]
      repeat' apply And.intro
      all_goals intros; decide +kernel
    · refine ⟨first,first_strict,?_⟩
      simp [b]
      repeat' apply And.intro
      all_goals intros; decide +kernel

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
  let good (x : Rat × Units) := consistent x.1 x.2
  let obs (i : Fin 3) (x : Rat × Units) : Rat :=
    Fin.cases x.2.back (Fin.cases x.2.eye (fun _ => x.2.finger)) i
  let keep : Fin 3 → Prop := Fin.cases bone (Fin.cases eye (fun _ => finger))
  let row (a e f : Rat) := (a,model a e f)
  let change : Fin 3 → Rat × Units :=
    Fin.cases (row 2 1 1) (Fin.cases (row 1 2 1) (fun _ => row 1 1 2))
  have lower : ∀ i, good (change i) ∧ obs i (row 1 1 1) ≠ obs i (change i) ∧
      ∀ j, j ≠ i → obs j (row 1 1 1) = obs j (change i) := by
    unfold good consistent
    decide +kernel
  have key := Core.least good (fun _ => ()) Prod.snd obs (fun _ => True) keep (by
    rintro ⟨a,u⟩ ⟨b,v⟩ hu hv _ eq
    have same : a = b := by
      have back : u.back = v.back := eq 0 trivial
      simp only [good,consistent] at hu hv
      grind
    exact ((extension _ _).mp hu).2.2.2.trans (by
      rw [same,show u.eye = v.eye from eq 1 trivial,show u.finger = v.finger from eq 2 trivial]
      exact ((extension _ _).mp hv).2.2.2.symm)) (by
    intro i _
    refine ⟨row 1 1 1,change i,by unfold good consistent; decide +kernel,(lower i).1,rfl,?_,(lower i).2.2⟩
    exact fun e => (lower i).2.1 (congrArg (fun u => obs i (1,u)) e))
  simp [good,obs,keep,Prod.forall,Fin.forall_fin_succ] at key
  unfold complete
  rw [← key]
  grind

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
    -- 以切点为横坐标，累计补数为纵坐标。用同组非减延拓处理全部已测点。
    let sites := (List.range (n+1)).filter fun i => decide (known i)
    have mem (i : Nat) : i ∈ sites ↔ i ≤ n ∧ known i := by
      simp [sites,Nat.lt_succ_iff]
    obtain ⟨f,ordered,hit⟩ := (VolumeGeometry.curve_iff
      (fun i : {j // j ∈ sites} => i.val) (fun i => v i.val) (fun _ => ())
      sites.attach (fun _ => List.mem_attach ..)).mpr (by
        intro i j _ h
        obtain ⟨hj,kj⟩ := (mem _).mp j.property
        exact mon _ _ h hj ((mem _).mp i.property).2 kj)
    have read (i) (hi : i ≤ n) (k : known i) : f () i = v i :=
      hit ⟨i,(mem _).mpr ⟨hi,k⟩⟩
    exact ⟨f (),⟨(read _ (Nat.zero_le _) zero).trans z,(read _ (Nat.le_refl _) last).trans e,
      fun i j h _ => ordered () i j h⟩,read⟩

/-- 当任一内点没有测时，将全部余量从该节移到下一节。
两条轨迹只在这一内点不同。 -/
theorem minimal_prefix (n total : Nat) (pos : 0 < total) (observe : Nat → Prop) :
    (∀ f g, residual n total f → residual n total g →
      (∀ i, i ≤ n → observe i → f i = g i) → ∀ i, i ≤ n → f i = g i) ↔
    ∀ i, 0 < i → i < n → observe i := by
  let full (f : Nat → Nat) := fun i : {j // j ≤ n} => f i.val
  have key := Core.least (residual n total) (fun _ => ()) full (fun i f => f i)
    (fun i => 0 < i ∧ i < n) (fun i => i ≤ n ∧ observe i) (by
      rintro f g ⟨fz,fn,_⟩ ⟨gz,gn,_⟩ _ same
      funext ⟨i,hi⟩
      change f i = g i
      by_cases cut : 0 < i ∧ i < n
      · exact same i cut
      · grind) (by
      rintro i ⟨lo,hi⟩
      refine ⟨_,_,concentrated n total i lo (by omega),
        concentrated n total (i+1) (by omega) (by omega),rfl,?_,?_⟩
      · intro h
        have e := congrFun h ⟨i,by omega⟩
        simp [full,jump] at e
        omega
      · intro j ne
        simp only [jump]
        split <;> split <;> omega)
  simp [full,funext_iff,Subtype.forall,and_imp] at key
  rw [key]
  grind

/-- 对任一固定内点的可行实际位置给出完整投影。 -/
theorem spine_interval (m i x : Nat) (lo : 0 < i) (hi : i < 21) :
    (∃ f, residual 21 (4*m) f ∧ x = m*listed i + f i) ↔
    m*listed i ≤ x ∧ x ≤ m*listed i + 4*m := by
  constructor
  · rintro ⟨f,⟨_,e,mon⟩,rfl⟩
    have := mon i 21 (by omega) (by omega)
    omega
  · intro h
    let v (j : Nat) := if j = 0 then 0 else if j = i then x-m*listed i else 4*m
    obtain ⟨f,hf,hit⟩ := (prefix_extension (n := 21) (total := 4*m)
      (known := fun j => j = 0 ∨ j = i ∨ j = 21) (.inl rfl) (by simp) v).mpr (by
        unfold v
        grind)
    have e := hit i (by omega) (.inr (.inl rfl))
    exact ⟨f,hf,by unfold v at e; grind⟩

/-- 若将三个段小计也视作无余数的精确值，仍与总数冲突。 -/
theorem exact_segments (top middle bottom whole : Prop) :
    (∃ x y z : Nat, (top → x = 987) ∧ (middle → y = 1127) ∧
      (bottom → z = 882) ∧ (whole → x+y+z = 3000)) ↔
    ¬(top ∧ middle ∧ bottom ∧ whole) := by
  simpa [Measurement.optionalSum,and_imp,not_and] using
    Measurement.optional_sum_iff whole 3000 [(top,987),(middle,1127),(bottom,882)] 0
      (by simp)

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
