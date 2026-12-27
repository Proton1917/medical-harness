import MedicalHarness.Studies.X10
import MedicalHarness.Unified.Core
import MedicalHarness.Unified.Irredundance

/-! 同药目各位已对齐时，问哪些量比、制备与给药问题能互答。
    先在各自量纲中比较。药位缺量、可比性与单位读法须在应用前另核。 -/
namespace MedicalHarness.Unified.FormulaScale

section Ratios
variable {I D : Type} (block : I → D) (x y : I → Rat)

def ratios := ∀ i j, block i = block j → x i * y j = x j * y i

def rescale := ∀ d, ∃ k : Rat, 0 < k ∧ ∀ i, block i = d → y i = k * x i

private theorem cancel_right {a b c : Rat} (hc : 0 < c) (eq : a*c = b*c) : a = b := by
  simpa only [Rat.mul_div_cancel (Rat.ne_of_gt hc)] using congrArg (· / c) eq

/-- 两个药位同倍率的局部判据。只要求作分母的那一方有正量。 -/
private theorem same_rate {a b u v : Rat} (ha : 0 < a) (hb : 0 < b) :
    a*v = b*u ↔ u/a = v/b := by
  have left : u/a*(a*b) = b*u := by
    rw [← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt ha),Rat.mul_comm]
  have right : v/b*(a*b) = a*v := by
    rw [Rat.mul_comm a b,← Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt hb),Rat.mul_comm]
  rw [← left,← right]
  exact ⟨fun eq => cancel_right (Rat.mul_pos ha hb) eq.symm,fun eq => by rw [eq]⟩

/-- 每种量纲的全部量比相同，恰能从任一有量药位恢复本量纲的共同倍率。 -/
theorem ratios_iff (px : ∀ i, 0 < x i) (py : ∀ i, 0 < y i) :
    ratios block x y ↔ rescale block x y := by
  constructor
  · intro r
    let rate (i : I) : {k : Rat // 0 < k} :=
      ⟨y i / x i,(Rat.lt_div_iff (px i)).mpr (by simpa using py i)⟩
    letI : Nonempty {k : Rat // 0 < k} := ⟨⟨1,by decide⟩⟩
    have det : Core.Determines (fun _ => True) block rate :=
      fun i j _ _ h => Subtype.ext ((same_rate (px i) (px j)).mp (r i j h))
    obtain ⟨f,hf⟩ := (Core.recover_iff _ _ _).mpr det
    intro d
    refine ⟨(f d).val,(f d).property,?_⟩
    intro i hi
    rw [← hi,hf i trivial]
    exact (Rat.div_mul_cancel (Rat.ne_of_gt (px i))).symm
  · intro t i j h
    obtain ⟨k,_,eq⟩ := t (block j)
    rw [eq i h, eq j rfl]
    grind

/-- 对任意共同背景，恰好保持全部分量纲缩放不变的问题。反向用一对药位即可分辨。 -/
theorem coarsest (px : ∀ i, 0 < x i) (py : ∀ i, 0 < y i) :
    ratios block x y ↔ ∀ q : (I → Rat) → Prop,
      (∀ v w, rescale block v w → (q v ↔ q w)) → (q x ↔ q y) := by
  constructor
  · exact fun h _ stable => stable x y ((ratios_iff _ _ _ px py).mp h)
  · intro all i j hij
    let q := fun z : I → Rat => x i * z j = x j * z i
    have stable : ∀ v w, rescale block v w → (q v ↔ q w) := by
      intro v w t
      obtain ⟨k,hk,r⟩ := t (block j)
      unfold q
      rw [r i hij,r j rfl]
      constructor
      · intro e
        calc
          _ = x i * v j * k := by grind
          _ = x j * v i * k := by rw [e]
          _ = _ := by grind
      · intro e
        apply cancel_right hk
        grind
    exact (all q stable).mp (Rat.mul_comm _ _)

/-- 给定要保留的一位，在同一量纲内求包含它、可共用倍率的最大药位集。 -/
theorem largest_with (px : ∀ i, 0 < x i) (a : I) :
    let keep := fun i => block i = block a ∧ x i * y a = x a * y i
    keep a ∧ (∀ i, keep i → y i = (y a / x a) * x i) ∧
    ∀ (p : I → Prop) (k : Rat), p a →
      (∀ i, p i → block i = block a ∧ y i = k * x i) → ∀ i, p i → keep i := by
  intro keep
  refine ⟨⟨rfl,rfl⟩,?_,?_⟩
  · intro i hi
    rw [← (same_rate (px i) (px a)).mp hi.2]
    exact (Rat.div_mul_cancel (Rat.ne_of_gt (px i))).symm
  · intro p k pa h i pi
    refine ⟨(h i pi).1,?_⟩
    rw [(h a pa).2,(h i pi).2]
    grind

end Ratios

/-! 五苓散四个共同药目。茯苓量总同猪苓，故只列猪苓、泽泻、桂枝。
    伤寒每两 x 铢，金匮每两 y 分，温病每两 w 钱。各书先用自己的单位。
    以猪苓为基准，交叉相乘。伤寒三量都乘二，消去半两。 -/
def core (a b c u v z : Rat) := a*v = u*b ∧ a*z = u*c

def songJin (x y : Rat) := core 36 (2*x+12) x 3 (y+1) 2
def songWarm (x w : Rat) := core 36 (2*x+12) x w (w+6) 5
def jinWarm (y w : Rat) := core 3 (y+1) 2 w (w+6) 5

theorem song_jin_iff (x y : Rat) : songJin x y ↔ x = 24 ∧ y = 4 := by
  unfold songJin core
  grind

theorem song_warm_iff (x w : Rat) : songWarm x w ↔ x = 30 ∧ w = 6 := by
  unfold songWarm core
  constructor
  · rintro ⟨a,b⟩
    have h : w = 6 := by grind
    subst w
    grind
  · rintro ⟨rfl,rfl⟩
    grind

theorem jin_warm_iff (y w : Rat) : jinWarm y w ↔ y = 22/5 ∧ w = 15/2 := by
  unfold jinWarm core
  constructor
  · rintro ⟨a,b⟩
    have h : w = 15/2 := by grind
    subst w
    grind
  · rintro ⟨rfl,rfl⟩
    grind

/-- 三种成对主张分开各有解。把同一书的尺度固定，任何两个都不能同时成立。 -/
theorem separate_only (x y w : Rat) :
    (songJin 24 4 ∧ songWarm 30 6 ∧ jinWarm (22/5) (15/2)) ∧
    ¬(songJin x y ∧ songWarm x w) ∧ ¬(songJin x y ∧ jinWarm y w) ∧
    ¬(songWarm x w ∧ jinWarm y w) := by
  simp only [song_jin_iff, song_warm_iff, jin_warm_iff]
  grind

/-- 中焦篇桂枝五钱，加一两半，足前二两。另两书不得借用此等式。 -/
theorem calibrated (x y w : Rat) :
    (5 + 3*w/2 = 2*w ↔ w = 10) ∧
    (5 + 3*w/2 = 2*w → ¬songWarm x w ∧ ¬jinWarm y w) := by
  rw [song_warm_iff, jin_warm_iff]
  grind

/-! 一斤折本书的两数，不同书分别记 s、j、w。以下五类等式只讨论
    删去异量纲或缺量药位后仍可核对的量比。每一类可以包含多对制本。 -/
inductive Test where
  | sameSJ | sameJW | fourS | fourJ | sixteenJ
  deriving DecidableEq

def accepts (s j w : Rat) : Test → Prop
  | .sameSJ => s = j
  | .sameJW => j = w
  | .fourS => s = 4
  | .fourJ => j = 4
  | .sixteenJ => j = 16

def serves (need : Test → Prop) (s j w : Rat) :=
  0 < s ∧ 0 < j ∧ 0 < w ∧ ∀ t, need t → accepts s j w t

private theorem tests (P : Test → Prop) : (∀ t, P t) ↔
    P .sameSJ ∧ P .sameJW ∧ P .fourS ∧ P .fourJ ∧ P .sixteenJ :=
  ⟨fun h => ⟨h _,h _,h _,h _,h _⟩,by intro h t; cases t <;> grind⟩

/-- 任意正进率可满足的比较，在这三组中总有一组能全部保留。 -/
theorem cover (p : Test → Prop) (h : ∃ s j w, serves p s j w) :
    serves p 4 4 4 ∨ serves p 16 16 16 ∨ serves p 4 16 16 := by
  obtain ⟨s,j,w,ok⟩ := h
  simp only [serves,tests,accepts] at ok ⊢
  grind

/-- 三组解逐一代回，恰得两组极小障碍。 -/
theorem shared_iff (p : Test → Prop) :
    (∃ s j w, serves p s j w) ↔
    ¬(p .fourJ ∧ p .sixteenJ) ∧ ¬(p .sameSJ ∧ p .fourS ∧ p .sixteenJ) := by
  have choices : (∃ s j w, serves p s j w) ↔
      serves p 4 4 4 ∨ serves p 16 16 16 ∨ serves p 4 16 16 := by
    refine ⟨cover p,?_⟩
    rintro (h|h|h) <;> exact ⟨_,_,_,h⟩
  rw [choices]
  simp only [serves,tests,accepts]
  grind

/-- 三组各自已逼定全部三个量制参数，故不能再添一个原来不通过的比较。 -/
theorem maximal (s j w : Rat) :
    (serves (accepts 4 4 4) s j w ↔ s = 4 ∧ j = 4 ∧ w = 4) ∧
    (serves (accepts 16 16 16) s j w ↔ s = 16 ∧ j = 16 ∧ w = 16) ∧
    (serves (accepts 4 16 16) s j w ↔ s = 4 ∧ j = 16 ∧ w = 16) := by
  simp only [serves,tests,accepts]
  grind

/-- 大承气汤两味对温病、两书乌梅丸两味和小半夏加茯苓汤两味。
    候选量比来自大黄与厚朴、干姜与黄连、生姜与茯苓。 -/
theorem partial_tests (n : Rat) :
    (4*3 = n/2*6 ↔ n = 4) ∧
    (10*n = 16*10 ↔ n = 16) ∧
    (n/2*6 = 3*4 ↔ n = 4) ∧
    (n/2*6 = 4*4 ↔ n = 16/3) := by
  grind

/-- 在量比均可同时通过时，另比绝对投料。质量单位跨三书只能取相等关系的五种划分。
    本函数中的对数由逐药位脚本另验。 -/
def total (a b c liquid part : Bool) : Nat :=
  13 + (if a then 19 else 0) + (if a && liquid then 7 else 0) +
  (if liquid then 1 else 0) + (if b then 3 else 0) + (if c then 3 else 0) +
  (if part then 2 else 0)

def totals : List Nat := [13,14,15,16,17,18,19,32,34,38,40,42,46,48]

/-- 质量的三对相等不独立。反向构造由小整数实现全部相等模式，
    容量、分量各自另给两种选择。 -/
theorem possible_totals (n : Nat) :
    (∃ (s j w : Rat) (l p : Bool), 0 < s ∧ 0 < j ∧ 0 < w ∧
      total (s == j) (s == w) (j == w) l p = n) ↔ n ∈ totals := by
  constructor
  · rintro ⟨s,j,w,l,p,_,_,_,rfl⟩
    have small : ∀ a b c l p : Bool,
        ((a ∧ b → c) ∧ (a ∧ c → b) ∧ (b ∧ c → a)) →
          total a b c l p ∈ totals := by decide
    apply small
    simp
    grind
  · have all : ∀ k ∈ totals, ∃ t ∈ ([(1,1,1),(1,1,2),(1,2,1),(2,1,1),(1,2,3)] :
        List (Rat × Rat × Rat)), ∃ l p : Bool,
          0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
          total (t.1 == t.2.1) (t.1 == t.2.2) (t.2.1 == t.2.2) l p = k := by decide
    intro hn
    obtain ⟨⟨s,j,w⟩,_,l,p,hs,hj,hw,e⟩ := all n hn
    exact ⟨s,j,w,l,p,hs,hj,hw,e⟩

/-- 去桂加白术汤与白术附子汤。药位、用水、煮取量各用原单位，
    依次附子、白术、生姜、甘草、大枣、用水、煮取量。用两倍所记数消去半枚和半两。各量同比，分三服并不保持每服的量。 -/
theorem half_batch :
    ([3,4,3,2,12,6,2] : List Nat).map (2 * ·) = [6,8,6,4,24,12,4] ∧
    (4:Nat)*1 = 2*2 ∧ 2*3 ≠ 1*3 ∧ 3 ≠ (6:Nat) := by decide

/-- 药位投料同最终液量同比，只能恢复单位液量分摊的投料。
    要同时保持每服分摊的投料，若投料皆为正，恰须每服液量相同。 -/
theorem per_dose (a b v w u t : Rat) (ha : 0 < a) (hw : 0 < w) (h : a*w = b*v) :
    a*u*w = b*t*v ↔ u = t := by
  have aux : b*t*v = t*(a*w) := by rw [h]; grind
  rw [aux]
  constructor
  · intro hh
    apply cancel_right (Rat.mul_pos ha hw)
    grind
  · intro e
    grind

/-- 先取枳、朴，再下大黄、芒硝。若后两味不另定先后，三种次序都有见证。 -/
def afterFirst (a b c d : Nat) := a < c ∧ b < c ∧ a < d ∧ b < d

theorem stages (a b c d : Nat) :
    ((a = b ∧ b < c ∧ c < d) → afterFirst a b c d) ∧
    (afterFirst 0 0 1 2 ∧ afterFirst 0 0 1 1 ∧ afterFirst 0 0 2 1) ∧
    ¬(∀ e f, afterFirst 0 0 e f → e < f) := by
  refine ⟨by unfold afterFirst; omega, by unfold afterFirst; decide,?_⟩
  intro h
  have := h 1 1 (by unfold afterFirst; decide)
  omega

/-- 一次取液到各次给药间无再补。k 次后允许有余量。
    若后续分支可提前停止，只检查实际到达的前缀。 -/
theorem every_prefix (stock used n : Nat) :
    (∀ k, k ≤ n → ∃ rest, stock = k * used + rest) ↔ n * used ≤ stock := by
  constructor
  · intro h
    obtain ⟨r,hr⟩ := h n (Nat.le_refl _)
    omega
  · intro h k hk
    have bound := Nat.mul_le_mul_right used hk
    exact ⟨stock - k * used, by omega⟩

/-- 把取二升以后到给药前的体积净变动记为 z 合。不由去滓、烊胶的文字定出 z。 -/
theorem reserve (r z : Rat) :
    (3*7 ≤ 2*r + z ↔ 21 - 2*r ≤ z) ∧
    (3*7 ≤ 2*r ↔ 21/2 ≤ r) ∧
    (3*7 ≤ 2*10 + z ↔ 1 ≤ z) ∧
    (2*7 ≤ (2*10:Rat) ∧ ¬3*7 ≤ (2*10:Rat) ∧ 3*7 ≤ (3*10:Rat)) := by
  grind

/-- “当日恰尽”和“当日足用”应分别检验。在一升、每次五合、日再服的
    排脓汤上加“恰尽”迫使十合。与二升七合三服足用、取后不增三者合用会冲突。 -/
theorem exhaust (r : Rat) :
    ((r = 2*5) ↔ r = 10) ∧ ¬(r = 2*5 ∧ 3*7 ≤ 2*r) ∧
    (2*5 ≤ r ∧ 3*7 ≤ 2*r ↔ 21/2 ≤ r) := by
  grind

/-- 固定吴氏一两十钱。p 选中猪苓或茯苓，z 选泽泻，g 选桂枝。
    只问被选中者在三书中两两量比同时相合，不对齐赤术与白术。 -/
def threeBooks (p z g : Prop) (x y : Rat) :=
  ((p ∧ z) → (x+6)*10 = 18*16 ∧ (y+1)*10 = 3*16) ∧
  ((p ∧ g) → x*10 = 36*5 ∧ (2:Rat)*10 = 3*5) ∧
  ((z ∧ g) → 2*(x+6)*5 = x*16 ∧ (y+1)*5 = 2*16)

theorem maximal_herbs (p z g : Prop) :
    (∃ x y, 0 < x ∧ 0 < y ∧ threeBooks p z g x y) ↔ ¬(p ∧ g) := by
  unfold threeBooks
  constructor
  · rintro ⟨x,y,_,_,_,h,_⟩ hp
    have := (h hp).2
    grind
  · intro e
    by_cases h : p
    · refine ⟨114/5,19/5,?_,?_,?_⟩ <;> grind
    · refine ⟨10,27/5,?_,?_,?_⟩ <;> grind

theorem forced_herbs (x y : Rat) :
    (threeBooks True True False x y ↔ x = 114/5 ∧ y = 19/5) ∧
    (threeBooks False True True x y ↔ x = 10 ∧ y = 27/5) ∧
    (threeBooks True False False x y) := by
  unfold threeBooks
  grind

/-- 四逆汤和通脉四逆汤，按半两计干姜。强人所列可选量加入集合，保留各自正列。
    本题只问两段给出的选择，未列的量不读作禁令。 -/
def ginger (strong : Bool) (dose : Nat) := dose = 3 ∨ (strong ∧ dose = 6)
def gingerTong (strong : Bool) (dose : Nat) := dose = 6 ∨ (strong ∧ dose = 8)

theorem ginger_overlap (strong : Bool) (dose : Nat) :
    ((ginger strong dose ∧ gingerTong strong dose) ↔ strong ∧ dose = 6) ∧
    ¬(∀ q, ginger strong q ↔ gingerTong strong q) := by
  unfold ginger gingerTong
  constructor
  · grind
  · intro h
    have := h 3
    grind

/-- 一位药每次改写为给定终量。没有改写时取初值；有改写时任选合法排列的末项。 -/
def endpoint {α : Type} (start : α) (ops : List α) (y : α) :=
  (ops = [] ∧ y = start) ∨ ∃ front, ops.Perm (front ++ [y])

theorem endpoint_iff {α : Type} (start y : α) (ops : List α) :
    endpoint start ops y ↔ (ops = [] ∧ y = start) ∨ y ∈ ops := by
  refine or_congr_right ?_
  constructor
  · rintro ⟨f,h⟩
    exact h.mem_iff.mpr (by simp)
  · intro mem
    obtain ⟨s,t,rfl⟩ := List.append_of_mem mem
    refine ⟨s ++ t,?_⟩
    rw [List.append_assoc]
    exact List.Perm.append_left s (List.perm_append_comm (l₁ := [y]) (l₂ := t))

/-- 所有顺序有同一终量，等价于全部末项要求有同一个解。 -/
theorem order_iff {α : Type} (start : α) (ops : List α) :
    (∀ y z, endpoint start ops y → endpoint start ops z → y = z) ↔
    ∃ v, ∀ y ∈ ops, y = v := by
  letI : Nonempty α := ⟨start⟩
  have common : (∃ v, ∀ y ∈ ops, y = v) ↔
      Core.Determines (· ∈ ops) (fun _ => ()) id := by
    rw [← Core.recover_iff]
    exact ⟨fun ⟨v,h⟩ => ⟨fun _ => v,fun y hy => (h y hy).symm⟩,
      fun ⟨f,h⟩ => ⟨f (),fun y hy => (h y hy).symm⟩⟩
  rw [common]
  by_cases empty : ops = [] <;> simp [endpoint_iff,empty,Core.Determines]

/-- 理中两段都把术作为多种加减的对象。按半两计，去为零，恢复原量为六，增至为九。 -/
def simultaneous (remove restore raise : Bool) :=
  ∃ n : Nat, (remove → n = 0) ∧ (restore → n = 6) ∧ (raise → n = 9)

theorem compatible_iff (d r t : Bool) :
    simultaneous d r t ↔ ¬(d ∧ r) ∧ ¬(d ∧ t) ∧ ¬(r ∧ t) := by
  let ops := (if d then [0] else []) ++ (if r then [6] else []) ++ (if t then [9] else [])
  have writes : simultaneous d r t ↔ ∃ v, ∀ y ∈ ops, y = v := by
    apply exists_congr
    intro v
    cases d <;> cases r <;> cases t <;> simp [ops,eq_comm]
  rw [writes,← order_iff 6]
  cases d <;> cases r <;> cases t <;> simp [ops,endpoint_iff] <;> grind

/-- 把“还用”弱读为要求有术，只比较最终状态，不硬定恢复后的重量。 -/
theorem present_iff (d r t : Bool) :
    (∃ n : Nat, (d → n = 0) ∧ (r → 0 < n) ∧ (t → n = 9)) ↔ ¬(d ∧ r) ∧ ¬(d ∧ t) := by
  constructor
  · rintro ⟨n,h⟩
    grind
  · intro e
    -- 足前已要求九格时也满足有术，无须再恢复至六格。
    obtain ⟨n,h⟩ := (compatible_iff d (r && !t) t).mpr (by simp; grind)
    exact ⟨n,by cases t <;> simp at h ⊢ <;> grind⟩

/-- 若按行文顺序执行，先去、还用、足前、再去。前两处去术取其析取。 -/
def written (first restore thirst last : Bool) : Nat :=
  if last then 0 else if thirst then 9 else if restore then 6 else if first then 0 else 6

theorem thirst_iff (first restore last s w : Bool) :
    written first restore s last = written first restore w last ↔ last ∨ s = w := by
  unfold written
  grind

/-- 最后去术隐去还用和足前两项。只追加一个有三种回答的问题不够。 -/
theorem one_insufficient (q : Bool → Bool → Fin 3) :
    ∃ r t u v, (r,t) ≠ (u,v) ∧ written true r t true = written true u v true ∧ q r t = q u v := by
  apply Classical.byContradiction
  intro distinguish
  let states := [(false,false),(false,true),(true,false),(true,true)]
  have bound := Irredundance.count (xs := states) (ys := List.finRange 3)
    (by decide) (fun x y => q x.1 x.2 = y)
    (fun _ _ => ⟨_,by simp,rfl⟩)
    (fun x _ y _ _ u v => Classical.byContradiction fun diff =>
      distinguish ⟨x.1,x.2,y.1,y.2,diff,rfl,u.trans v.symm⟩)
  exact (by decide : ¬states.length ≤ (List.finRange 3).length) bound

/-- 两个文本推算问题足够。先另设不触发足前的背景，再保持足前原条件，皆不作末次去术。 -/
theorem two_suffice (r t u v : Bool) :
    (written true r false false = written true u false false ∧
      written true r t false = written true u v false) ↔ (r,t) = (u,v) := by
  unfold written
  grind


/-- 吴氏桂枝汤明确引伤寒煎服法。按第十二条转用用水、取液、每服三者的比例，
    无须把桂枝与芍药的量比也转过去。 -/
def method (water extract serving : Rat) :=
  ∃ k : Rat, 0 < k ∧ water = 7*k ∧ extract = 3*k ∧ serving = k

theorem method_iff (a b c : Rat) :
    method a b c ↔ 0 < c ∧ 3*a = 7*b ∧ b = 3*c := by
  unfold method
  constructor
  · rintro ⟨k,h,h1,h2,rfl⟩
    grind
  · rintro ⟨h,h1,h2⟩
    exact ⟨c,h,by grind,h2,rfl⟩

theorem method_not_formula :
    method 7 3 1 ∧ method 14 6 2 ∧ ¬method 8 3 1 ∧
    ¬∃ k : Rat, 0 < k ∧ 6 = k*3 ∧ 3 = k*3 := by
  simp only [method_iff]
  grind

/-- 在已选本方的一次给药背景中，引用范围含停服条件时才引入相应正向要求。
    允许另一条独立来源。仅未触发不足以否定停服。 -/
theorem stop_narrowing (linked scope first sweat better other : Prop) :
    (∀ q : Prop, ((linked ∧ scope ∧ first ∧ sweat ∧ better → q) ∧ (other → q)) → q) ↔
      (linked ∧ scope ∧ first ∧ sweat ∧ better) ∨ other := by
  constructor
  · intro h
    exact h _ ⟨Or.inl,Or.inr⟩
  · intro h q e
    exact h.elim e.1 e.2

end MedicalHarness.Unified.FormulaScale

namespace MedicalHarness.Unified.FormulaScale.Wuling
open MedicalHarness.Studies.X10

/-! 《伤寒论》〔71〕和《金匮要略》〔12.31〕。同一药名在两书所在的位置要同答。
这里只按药列次序顺读，末位停留。煎服次序另查。 -/

def paired (i j : Fin 5) : Prop :=
  songNames[i.val]'(by rw [same_bag.1.length_eq, same_bag.2.2.2]; exact i.isLt) =
  jinNames[j.val]'(by rw [same_bag.2.2.2]; exact j.isLt)

def advance (_ : Unit) (i : Fin 5) : Fin 5 :=
  ⟨min (i.val + 1) 4, by omega⟩

def atEnd (i : Fin 5) : Bool := i == 4

/-- 不要求顺读时，第一二位、第三四位、第五位恰分三组。 -/
theorem static_iff {Y : Type} (q : Fin 5 → Y) :
    (∀ i j, paired i j → q i = q j) ↔
      Core.Determines (fun _ => True) (fun i : Fin 5 => i.val / 2) q := by
  have shape : ∀ i j : Fin 5, i.val / 2 = j.val / 2 ↔ i = j ∨ paired i j := by
    unfold paired
    decide
  constructor
  · intro h i j _ _ e
    exact ((shape i j).mp e).elim (congrArg q) (h i j)
  · exact fun h i j e => h i j trivial trivial ((shape i j).mpr (.inr e))

/-- 跨书按同一药名给同答且每步能更新，所能保留的问题恰是常量。 -/
theorem stable_answers {Y : Type} (q : Fin 5 → Y) :
    (∃ k : Fin 5 → List Unit → Y, (∀ i j, paired i j → k i = k j) ∧
      Core.stable advance k ∧ Core.Determines (fun _ => True) k q) ↔
      ∀ i, q i = q 0 := by
  rw [Core.stable_iff]
  constructor
  · intro h i
    have step := h 0 1 (by unfold paired; decide)
    have a : q 0 = q 1 := step []
    have b : q 1 = q 2 := step [()]
    have c : q 2 = q 3 := step [(),()]
    have d : q 3 = q 4 := step [(),(),()]
    have cases5 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases cases5 with rfl | rfl | rfl | rfl | rfl <;> simp only [a,b,c,d]
  · intro h i j _ w
    exact (h _).trans (h _).symm

/-- 在 X10 的统一折铢试设下，逐名同量。末位问题现在同答，顺读一步即有反例。 -/
theorem first_difference :
    SameDose 24 6 ∧ (∀ i j, paired i j → atEnd i = atEnd j) ∧
    paired 2 3 ∧ atEnd (advance () 2) ≠ atEnd (advance () 3) := by
  refine ⟨scale_open.1, ?_⟩
  unfold paired
  decide

/-- 任意可顺读的编码能识别末位，当且仅当五个位置各自可辨。 -/
theorem end_iff {Y : Type} (k : Fin 5 → Y) (move : Core.stable advance k) :
    Core.Determines (fun _ => True) k atEnd ↔ Function.Injective k := by
  constructor
  · intro h i j e
    have all := (Core.preserves_steps advance atEnd k move).mp h i j trivial trivial e
    have separate : ∀ u v : Fin 5,
        (∀ n : Fin 5, atEnd (Core.forward advance (List.replicate n.val ()) u) =
          atEnd (Core.forward advance (List.replicate n.val ()) v)) → u = v := by decide
    exact separate i j (fun n => congrFun all (List.replicate n.val ()))
  · exact fun h i j _ _ e => congrArg atEnd (h e)

/-- 无论如何增设分类，只要仍按两书同药同答且能顺读，就不能识别末位。 -/
theorem no_end {Y : Type} (k : Fin 5 → Y)
    (same : ∀ i j, paired i j → k i = k j) (move : Core.stable advance k) :
    ¬Core.Determines (fun _ => True) k atEnd := by
  intro h
  have eq := (end_iff k move).mp h (same 0 1 (by unfold paired; decide))
  exact (by decide : (0 : Fin 5) ≠ 1) eq

end MedicalHarness.Unified.FormulaScale.Wuling
