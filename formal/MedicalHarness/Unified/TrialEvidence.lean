import MedicalHarness.Unified.Validation

/-! 临床试验的公开汇总能限制哪些分层对照？
    只核算术、可能的补全与反例。随机、盲法和资料来源见配套章节。 -/
namespace MedicalHarness.Unified.TrialEvidence

/-! ## 按证加药与安慰剂。计分方向取基线减第14天。 -/

/-- 每档记人数及整数改善值。这里的构造只是相容性见证。 -/
abbrev Hist := List (Nat × Int)

def count (p : Hist) := (p.map fun r => (r.1 : Int)).sum
def total (p : Hist) := (p.map fun r => (r.1 : Int) * r.2).sum
def squares (p : Hist) := (p.map fun r => (r.1 : Int) * (r.2 * r.2)).sum

/-- 整数平方在相邻两点之间的割线，延长后是全体整数上的下界。 -/
theorem chord (x b : Int) : (2*b+1)*x - b*(b+1) ≤ x*x := by
  have h : 0 ≤ (x-b)*(x-b-1) := by
    by_cases h : x ≤ b
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact Int.mul_nonneg (by omega) (by omega)
  grind

theorem moment_bound (p : Hist) (b : Int) :
    (2*b+1)*total p - b*(b+1)*count p ≤ squares p := by
  induction p with
  | nil => simp [count, total, squares]
  | cons r p ih =>
    have h := Int.mul_le_mul_of_nonneg_left (chord r.2 b) (Int.natCast_nonneg r.1)
    simp only [count, total, squares, List.map_cons, List.sum_cons] at ih ⊢
    grind

/-- 下界在任意两相邻档的混合都能达到。 -/
theorem moment_attains (m n : Nat) (b : Int) :
    let p : Hist := [(m,b),(n,b+1)]
    (2*b+1)*total p - b*(b+1)*count p = squares p := by
  simp [count, total, squares]
  grind

/-- 均值与样本标准差均以百分之一分给出，正数按四舍五入显示。 -/
abbrev Rounded (n m d s q : Int) :=
  (2*m-1)*n ≤ 200*s ∧ 200*s < (2*m+1)*n ∧
  (2*d-1)*(2*d-1)*n*(n-1) ≤ 40000*(n*q-s*s) ∧
  40000*(n*q-s*s) < (2*d+1)*(2*d+1)*n*(n-1)

structure Arm where
  a : Hist
  b : Hist
  c : Hist

def sum (v : Arm) := total v.a + total v.b + total v.c
def sq (v : Arm) := squares v.a + squares v.b + squares v.c

abbrev Fits (v : Arm) (a b c m d : Int) :=
  count v.a = a ∧ count v.b = b ∧ count v.c = c ∧
  (v.a ++ v.b ++ v.c).all (fun r => decide (-40 ≤ r.2 ∧ r.2 ≤ 40)) = true ∧
  Rounded (a+b+c) m d (sum v) (sq v)

abbrev Added (v : Arm) := Fits v 27 112 50 769 539
abbrev Sham (v : Arm) := Fits v 29 112 48 558 521

def Plane (a b c x y z q : Int) :=
  ∀ i j k : Int,
    (2*i+1)*x - i*(i+1)*a + ((2*j+1)*y - j*(j+1)*b) +
    ((2*k+1)*z - k*(k+1)*c) ≤ q

theorem projection {v : Arm} {a b c m d : Int} (h : Fits v a b c m d) :
    Plane a b c (total v.a) (total v.b) (total v.c) (sq v) := by
  intro i j k
  rw [← h.1, ← h.2.1, ← h.2.2.1]
  exact Int.add_le_add (Int.add_le_add (moment_bound _ i) (moment_bound _ j)) (moment_bound _ k)

theorem added_cap {s q : Int} (h : Rounded 189 769 539 s q) :
    (s = 1453 ∧ q ≤ 16642) ∨ (s = 1454 ∧ q ≤ 16657) := by
  have hs : s = 1453 ∨ s = 1454 := by omega
  rcases hs with rfl | rfl <;> omega

theorem sham_cap {s q : Int} (h : Rounded 189 558 521 s q) :
    (s = 1054 ∧ q ≤ 10990) ∨ (s = 1055 ∧ q ≤ 11001) := by
  have hs : s = 1054 ∨ s = 1055 := by omega
  rcases hs with rfl | rfl <;> omega

/-- 统一按两组混合构成加权时，只需校正首尾两层的均值之差。 -/
theorem added_limits {x y z q : Int} (p : Plane 27 112 50 x y z q)
    (h : Rounded 189 769 539 (x+y+z) q) :
    1453 ≤ x+y+z ∧ x+y+z ≤ 1454 ∧
    -23772 ≤ 50*x - 27*z ∧ 50*x - 27*z ≤ 23772 := by
  have hs := added_cap h
  have h1 := p (-4) 7 13
  have h2 := p (-5) 7 13
  have h3 := p 18 7 1
  have h4 := p 19 7 1
  have l : -2*x + z ≤ 896 := by omega
  have u : 2*x - z ≤ 956 := by omega
  omega

theorem sham_limits {x y z q : Int} (p : Plane 29 112 48 x y z q)
    (h : Rounded 189 558 521 (x+y+z) q) :
    1054 ≤ x+y+z ∧ x+y+z ≤ 1055 ∧
    -23328 ≤ 48*x - 29*z ∧ 48*x - 29*z ≤ 23328 := by
  have hs := sham_cap h
  have h1 := p (-5) 5 11
  have h2 := p (-5) 5 12
  have h3 := p 15 5 (-1)
  have h4 := p 15 5 (-2)
  omega

/-- 分母为 189 × 313200，三层目标权数为 28、112、49。 -/
def weighted (t p : Arm) :=
  313200 * (sum t - sum p) + 232*(50*total t.a - 27*total t.c) +
    225*(48*total p.a - 29*total p.c)

theorem weighted_identity (t p : Arm) :
    2 * weighted t p =
    22400 * (29*total t.a - 27*total p.a) + 626400 * (total t.b - total p.b) +
    12789 * (48*total t.c - 50*total p.c) := by
  unfold weighted sum
  omega

theorem weighted_bound {t p : Arm} (ht : Added t) (hp : Sham p) :
    113889696 ≤ weighted t p ∧ weighted t p ≤ 136043904 := by
  have a := added_limits (projection ht) ht.2.2.2.2
  have b := sham_limits (projection hp) hp.2.2.2.2
  unfold weighted sum
  omega

def pair (n r : Nat) (k : Int) : Hist := [(n-r,k),(r,k+1)]
def lowT : Arm := ⟨pair 27 3 (-4), pair 112 88 7, pair 50 36 13⟩
def highT : Arm := ⟨pair 27 24 18, pair 112 96 7, pair 50 14 1⟩
def lowP : Arm := ⟨pair 29 7 (-5), pair 112 57 5, pair 48 0 12⟩
def highP : Arm := ⟨pair 29 22 15, pair 112 85 5, pair 48 0 (-1)⟩

theorem weighted_attains :
    Added lowT ∧ Added highT ∧ Sham lowP ∧ Sham highP ∧
    weighted lowT lowP = 113889696 ∧ weighted highT highP = 136043904 := by decide

/-- 任何补全总有一层的组间样本改善差达到 27/14 分。没有指定哪一层。 -/
theorem one_layer {t p : Arm} (ht : Added t) (hp : Sham p) :
    27*27*29 ≤ 14*(29*total t.a - 27*total p.a) ∨
    27*112 ≤ 14*(total t.b - total p.b) ∨
    27*50*48 ≤ 14*(48*total t.c - 50*total p.c) := by
  have a := added_limits (projection ht) ht.2.2.2.2
  have b := sham_limits (projection hp) hp.2.2.2.2
  omega

def closeT : Arm :=
  ⟨pair 27 26 (-4), [(43,7),(65,8),(1,-3),(1,17),(1,-5),(1,19)], pair 50 36 13⟩
def closeP : Arm := ⟨pair 29 1 (-5), pair 112 73 5, pair 48 38 11⟩

theorem layer_attains :
    Added closeT ∧ Sham closeP ∧
    14*(29*total closeT.a - 27*total closeP.a) < 27*27*29 ∧
    14*(total closeT.b - total closeP.b) = 27*112 ∧
    14*(48*total closeT.c - 50*total closeP.c) < 27*50*48 := by decide

/-- 假设影响仅限两组治疗期退出的9人和7人。
    若每个原填补值容许改动至多 k 个整数分，何时合计改动额度才够抹平粗差？
    这里只检查总额度，个别取值是否落在量表内还需另核。 -/
theorem loss_threshold {t p : Arm} (ht : Added t) (hp : Sham p) (k : Int) :
    sum t - sum p ≤ (9+7)*k ↔ 25 ≤ k := by
  have a := added_cap (s := sum t) (q := sq t) ht.2.2.2.2
  have b := sham_cap (s := sum p) (q := sq p) hp.2.2.2.2
  omega

/-- 三个区间分别可达。不允许把不同层各自的端点拼到一次试验里。 -/
theorem added_cells {x y z q : Int} (p : Plane 27 112 50 x y z q)
    (h : Rounded 189 769 539 (x+y+z) q) :
    -147 ≤ x ∧ x ≤ 562 ∧ 363 ≤ y ∧ y ≤ 1360 ∧ -63 ≤ z ∧ z ≤ 831 := by
  have hs := added_cap h
  have h1 := p (-6) 9 9
  have h2 := p 20 5 5
  have h3 := p 14 3 14
  have h4 := p 1 12 1
  have h5 := p 10 10 (-2)
  have h6 := p 4 4 16
  omega

theorem sham_cells {x y z q : Int} (p : Plane 29 112 48 x y z q)
    (h : Rounded 189 558 521 (x+y+z) q) :
    -191 ≤ x ∧ x ≤ 514 ∧ 144 ≤ y ∧ y ≤ 1106 ∧ -158 ≤ z ∧ z ≤ 693 := by
  have hs := sham_cap h
  have h1 := p (-7) 7 7
  have h2 := p 17 3 3
  have h3 := p 11 1 11
  have h4 := p (-1) 9 (-1)
  have h5 := p 8 8 (-4)
  have h6 := p 2 2 14
  omega

/-- 按外寒内饮、痰热、痰湿的次序列出分子。分母为 27×29、112、50×48。 -/
theorem cell_bound {t p : Arm} (ht : Added t) (hp : Sham p) :
    -18141 ≤ 29*total t.a - 27*total p.a ∧ 29*total t.a - 27*total p.a ≤ 21455 ∧
    -743 ≤ total t.b - total p.b ∧ total t.b - total p.b ≤ 1216 ∧
    -37674 ≤ 48*total t.c - 50*total p.c ∧ 48*total t.c - 50*total p.c ≤ 47788 := by
  have a := added_cells (projection ht) ht.2.2.2.2
  have b := sham_cells (projection hp) hp.2.2.2.2
  omega

abbrev Cell (t p : Arm) (f : Arm → Hist) (a b x : Int) :=
  Added t ∧ Sham p ∧ b*total (f t) - a*total (f p) = x

theorem cell_attains :
    Cell ⟨pair 27 15 (-6),pair 112 7 10,pair 50 23 9⟩
      ⟨pair 29 21 17,pair 112 67 3,pair 48 41 2⟩ Arm.a 27 29 (-18141) ∧
    Cell ⟨pair 27 22 20,pair 112 83 5,pair 50 49 4⟩
      ⟨pair 29 12 (-7),pair 112 5 8,pair 48 8 7⟩ Arm.a 27 29 21455 ∧
    Cell ⟨pair 27 25 13,pair 112 27 3,pair 50 14 14⟩
      ⟨pair 29 27 (-2),pair 112 98 9,pair 48 27 (-1)⟩ Arm.b 1 1 (-743) ∧
    Cell ⟨pair 27 0 1,pair 112 16 12,pair 50 17 1⟩
      ⟨pair 29 7 11,pair 112 32 1,pair 48 8 12⟩ Arm.b 1 1 1216 ∧
    Cell ⟨pair 27 11 10,pair 112 3 11,pair 50 37 (-2)⟩
      ⟨pair 29 22 1,pair 112 86 2,pair 48 21 14⟩ Arm.c 50 48 (-37674) ∧
    Cell ⟨pair 27 0 4,pair 112 66 4,pair 50 31 16⟩
      ⟨pair 29 25 7,pair 112 88 8,pair 48 34 (-4)⟩ Arm.c 50 48 47788 := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## 同一证层内没有比较过的活性方 -/

abbrev SplitColumn (a b z : Int) :=
  ∃ i j : Int, 0 ≤ i ∧ i ≤ a ∧ 0 ≤ j ∧ j ≤ b ∧ i+j = z

/-- 未试用某个固定方的两个层。每层人数非负，整数结局总数可任意拆回。
    不同方的反事实结果暂不附加相互约束。 -/
theorem split_column {a b z : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    SplitColumn a b z ↔ 0 ≤ z ∧ z ≤ a+b := by
  -- 从第二层全失败起算，增加第一层失败数，扣除第二层未失败数。
  have net := Validation.correction b a.toNat b.toNat (a+b).toNat z
  simp only [Prod.exists] at net
  constructor
  · rintro ⟨i,j,h⟩
    omega
  · intro h
    obtain ⟨i,j,g⟩ := net.mp (by omega)
    exact ⟨i,b-j,by omega⟩

/-- 三层人数 n₁、n₂、n₃。按证使用各方的总失败数为 r。
    固定方在本层分别沿用 a、b、c，其余两层合计各有 x、y、z 次失败。
    g 取失败数最少的固定方减按证用方。w 要求各固定方的失败数均不更少。 -/
def Gain (n₁ n₂ n₃ r g : Int) (w : Bool) :=
  ∃ a b c x y z : Int,
    a+b+c = r ∧ 0 ≤ a ∧ a ≤ n₁ ∧ 0 ≤ b ∧ b ≤ n₂ ∧ 0 ≤ c ∧ c ≤ n₃ ∧
    SplitColumn n₂ n₃ x ∧ SplitColumn n₁ n₃ y ∧ SplitColumn n₁ n₂ z ∧
    (w = true → r ≤ a+x ∧ r ≤ b+y ∧ r ≤ c+z) ∧
    min (a+x) (min (b+y) (c+z)) - r = g

theorem gain_iff (n₁ n₂ n₃ r g : Int) (w : Bool)
    (hr : 0 ≤ r) (ha : r ≤ n₁) (hc : r ≤ n₃)
    (hab : r+n₁ ≤ n₂) (hcb : r+n₃ ≤ n₂) :
    Gain n₁ n₂ n₃ r g w ↔ (if w then 0 else -r) ≤ g ∧ g ≤ n₁+n₃ := by
  have h₁ : 0 ≤ n₁ := by omega
  have h₂ : 0 ≤ n₂ := by omega
  have h₃ : 0 ≤ n₃ := by omega
  simp only [Gain, split_column h₂ h₃, split_column h₁ h₃, split_column h₁ h₂]
  constructor
  · rintro ⟨a,b,c,x,y,z,h⟩
    cases w <;> simp at h ⊢ <;> omega
  · intro h
    by_cases h0 : g < 0
    · refine ⟨r,0,0,0,g+r,g+r,?_⟩
      cases w <;> simp at h ⊢ <;> omega
    · exact ⟨0,r,0,g+r,g,g+r,by omega⟩

theorem fixed_formula (g : Int) :
    (Gain 27 112 50 7 g false ↔ -7 ≤ g ∧ g ≤ 77) ∧
    (Gain 27 112 50 7 g true ↔ 0 ≤ g ∧ g ≤ 77) := by
  constructor <;> apply gain_iff <;> decide

/-! ## 两组人数相同，报告以外还有未定的二元结局 -/

def Complete (a b ma mb d : Int) :=
  ∃ x y : Int, 0 ≤ x ∧ x ≤ ma ∧ 0 ≤ y ∧ y ≤ mb ∧ (a+x)-(b+y) = d

theorem complete_iff {a b ma mb d : Int} (ha : 0 ≤ ma) (hb : 0 ≤ mb) :
    Complete a b ma mb d ↔ a-b-mb ≤ d ∧ d ≤ a-b+ma := by
  rw [show (a-b-mb ≤ d ∧ d ≤ a-b+ma) ↔
    (0 ≤ d-a+b+mb ∧ d-a+b+mb ≤ ma+mb) by omega, ← split_column ha hb]
  constructor <;> rintro ⟨x,y,h⟩ <;> exact ⟨x,mb-y,by omega⟩

theorem pilot (d : Int) : Complete 13 10 2 1 d ↔ 2 ≤ d ∧ d ≤ 5 :=
  complete_iff (by decide) (by decide)

/-! ## 类风湿关节炎论文图 1(b)。先检查原数，再明确撤去哪些约束。 -/

theorem reported_rates (k : Nat) :
    ¬ Validation.displayed 8261 58 50 ∧ ¬ Validation.displayed 5320 204 k ∧
    Validation.displayed 8621 58 50 ∧ Validation.displayed 6959 194 135 := by
  unfold Validation.displayed
  omega

/-- 仅以图中整数为必须包含的下界，另试设一组共同边际。
    依次为中药寒、中药热、对照寒、对照热四格的应答人数。
    组和证层交叉人数分别试设为104、100、103、91。
    109 是反例自设的边际数，不能与原报53.20%同作约束。 -/
abbrev Shared (x y z u : Int) :=
  24 ≤ x ∧ x ≤ 24+(104-47) ∧ 31 ≤ y ∧ y ≤ 31+(100-43) ∧
  50 ≤ z ∧ z ≤ 50+(103-58) ∧ 23 ≤ u ∧ u ≤ 23+(91-45) ∧
  x+y = 109 ∧ z+u = 135 ∧ x+z = 144 ∧ y+u = 100

/-- 热层中药减对照的应答率差再减寒层差，乘以四个正分母的乘积。 -/
def interaction (x y z u : Int) :=
  y*(91*104*103) - u*(100*104*103) - x*(100*91*103) + z*(100*91*104)

theorem residual_range {x y z u : Int} :
    Shared x y z u ↔ ∃ k : Int, 0 ≤ k ∧ k ≤ 29 ∧
      x = 78-k ∧ y = 31+k ∧ z = 66+k ∧ u = 69-k := by
  constructor
  · intro h
    exact ⟨y-31, by omega⟩
  · rintro ⟨k,h⟩
    unfold Shared
    omega

theorem sign_switch {x y z u : Int} (h : Shared x y z u) :
    (0 < interaction x y z u ↔ 45 ≤ y) ∧ (interaction x y z u < 0 ↔ y ≤ 44) := by
  obtain ⟨k,_,_,rfl,rfl,rfl,rfl⟩ := residual_range.mp h
  unfold interaction
  omega

theorem opposing_tables :
    Shared 65 44 79 56 ∧ Shared 64 45 80 55 ∧
    interaction 65 44 79 56 < 0 ∧ 0 < interaction 64 45 80 55 := by
  have l : Shared 65 44 79 56 := residual_range.mpr ⟨13, by decide⟩
  have r : Shared 64 45 80 55 := residual_range.mpr ⟨14, by decide⟩
  exact ⟨l,r,(sign_switch l).2.mpr (by decide),(sign_switch r).1.mpr (by decide)⟩

end MedicalHarness.Unified.TrialEvidence
