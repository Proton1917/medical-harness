import MedicalHarness.Unified.Core

/-! 配对评定、预测集合的代价与干预结局的不可识别性。
    数值前提只取发表的汇总数。校读和资料真实性由文献对照负责。 -/
namespace MedicalHarness.Unified.Validation

variable {X A : Type} [DecidableEq A]

/-- 预测只读首次评定时已有的资料，始终保留首次读数。 -/
structure Rule (X A : Type) where
  first : X → A
  extra : X → List A
  unique : ∀ x, (first x :: extra x).Nodup

def width (r : Rule X A) (s : List (X × A)) : Nat :=
  (s.map fun p => (r.first p.1 :: r.extra p.1).length).sum

def disagreements (r : Rule X A) (s : List (X × A)) : Nat :=
  (s.filter fun p => decide (r.first p.1 ≠ p.2)).length

def misses (r : Rule X A) (s : List (X × A)) : Nat :=
  (s.filter fun p => decide (p.2 ∉ r.first p.1 :: r.extra p.1)).length

/-- 每次分歧至少多报一个值，或者漏掉第二次评定。配对间不需要独立。 -/
theorem width_bound (r : Rule X A) (s : List (X × A)) :
    s.length + disagreements r s ≤ width r s + misses r s := by
  induction s with
  | nil => simp [width, disagreements, misses]
  | cons p s ih =>
    rcases p with ⟨x, y⟩
    by_cases h : r.first x = y
    · simp [width, disagreements, misses, h] at ih ⊢
      omega
    · by_cases m : y ∈ r.extra x
      · have hlen := List.length_pos_of_mem m
        simp [width, disagreements, misses, h, Ne.symm h, m] at ih ⊢
        omega
      · simp [width, disagreements, misses, h, Ne.symm h, m] at ih ⊢
        omega

/-- Ko 等图 1 的五类辨证配对。任何保留首评且全中的规则都须给出至少 804 个标签。 -/
theorem pattern_bound (r : Rule X A) (s : List (X × A))
    (pairs : s.length = 658 - 30) (different : disagreements r s = s.length - 452)
    (full : misses r s = 0) : 804 ≤ width r s := by
  have := width_bound r s
  omega

/-- 只报首评。 -/
def singleton : Rule Bool Bool := ⟨id, fun _ => [], by simp⟩

def broad : Rule Bool Bool :=
  ⟨id, fun x => [!x], by intro x; cases x <;> decide⟩

theorem width_witness :
    let s := [(false, false), (false, true)]
    disagreements singleton s = 1 ∧ width singleton s = 2 ∧ misses singleton s = 1 ∧
    disagreements broad s = 1 ∧ width broad s = 4 ∧ misses broad s = 0 := by
  decide

/-- 仅作计数相容性见证。取 a = 452、b = 176 时分歧总数与界取等可共存。
    第二类输入有不同的可见首评，允许按首评选宽度。没有推断论文的实际分布。 -/
def selective : Rule Bool Bool :=
  ⟨id, fun x => if x then [false] else [], by intro x; cases x <;> decide⟩

theorem count_witness (a b : Nat) :
    let s := List.replicate a (false, false) ++ List.replicate b (true, false)
    s.length = a + b ∧ disagreements selective s = b ∧
    misses selective s = 0 ∧ width selective s = a + b * 2 := by
  simp [disagreements, misses, width, selective]

/-- 在同一批配对上，两个分项分别一致 a、b 次。仅凭边际数，联合一致所有可行值。 -/
def joint (n a b j : Nat) : Prop :=
  ∃ left right neither : Nat, j + left = a ∧ j + right = b ∧
    j + left + right + neither = n

theorem joint_iff (n a b j : Nat) :
    joint n a b j ↔ a + b ≤ n + j ∧ j ≤ a ∧ j ≤ b := by
  constructor
  · rintro ⟨_, _, _, _, _, _⟩
    omega
  · intro h
    exact ⟨a - j, b - j, n + j - (a + b), by omega, by omega, by omega⟩

theorem pulse_bounds (k j : Nat) :
    (joint (94*k) (73*k) (76*k) j ↔ 55*k ≤ j ∧ j ≤ 73*k) ∧
    (joint 167 147 135 j ↔ 115 ≤ j ∧ j ≤ 135) := by
  simp only [joint_iff]
  omega

/-- 同一次补表至多增加 up 例、减少 down 例，合计至多 cap 例。
    只问净变化时，反向构造只需补一侧。两个名额独立时可取 cap = up + down。 -/
theorem correction (base : Int) (up down cap : Nat) :
    Global.ExactProjection
      (fun d : Int => base - min down cap ≤ d ∧ d ≤ base + min up cap)
      (fun p : Nat × Nat => p.1 ≤ up ∧ p.2 ≤ down ∧ p.1 + p.2 ≤ cap)
      (fun p => base + p.1 - p.2) := by
  apply Core.projection
  · rintro ⟨x,y⟩ h
    simp only at h ⊢
    omega
  · intro d h
    exact ⟨((d-base).toNat,(base-d).toNat),by simp only; omega⟩

/-- 能否以给定分母得到发表百分比的百分之一，分别试四舍五入和截断。 -/
def displayed (p n a : Nat) : Prop :=
  (2*p*n ≤ 20000*a+n ∧ 20000*a < (2*p+1)*n) ∨
  (p*n ≤ 10000*a ∧ 10000*a < (p+1)*n)

theorem floating_denominators (a : Nat) :
    ¬ displayed 7766 628 a ∧ ¬ displayed 8802 168 a := by
  unfold displayed
  omega

/-- 判定能否从一个每分钟脉搏数同时读出两种“数”。
    采用一分钟平均数，比较每息大于五次与每分钟大于七十五次。 -/
theorem rate_equivalence (breaths : Nat) :
    (∀ beats : Nat, 5 * breaths < beats ↔ 75 < beats) ↔ breaths = 15 := by
  constructor
  · intro h
    have := h 76
    have := h 75
    omega
  · rintro rfl beats
    exact Iff.rfl

theorem rate_counterexamples :
    (5 * 12 < 72 ∧ ¬ 75 < 72) ∧ (75 < 80 ∧ ¬ 5 * 20 < 80) := by decide

/-- 固定有限总体和两种干预。好结局在两种干预下均出现、仅在干预下出现、
    仅在对照下出现或均未出现。第三格人数为个体层面的受损数。 -/
def margins (n treated control harmed : Nat) : Prop :=
  ∃ both helped neither : Nat,
    both + helped + harmed + neither = n ∧
    both + helped = treated ∧ both + harmed = control

/-- 受损恰为“对照好”和“干预不好”的交集。显式保留人数上限，防止自然数减法截断。 -/
theorem margins_joint (n treated control harmed : Nat) :
    margins n treated control harmed ↔
      treated ≤ n ∧ joint n control (n-treated) harmed := by
  constructor
  · rintro ⟨both,helped,neither,h⟩
    exact ⟨by omega,both,neither,helped,by omega⟩
  · rintro ⟨_,both,neither,helped,h⟩
    exact ⟨both,helped,neither,by omega⟩

/-- 即使两种干预下的总体边际已完全知道，受损人数仍只有如下精确界。 -/
theorem harm_iff (n treated control harmed : Nat) :
    margins n treated control harmed ↔
      control ≤ treated + harmed ∧ harmed ≤ control ∧ treated + harmed ≤ n := by
  rw [margins_joint, joint_iff]
  omega

/-- 边际内部有余量时，可实现受损人数的两个不同取值。 -/
theorem harm_ambiguous (n treated control : Nat)
    (t : 0 < treated) (c : 0 < control) (ht : treated < n) (hc : control < n) :
    margins n treated control (control - treated) ∧
    margins n treated control (control - treated + 1) := by
  rw [harm_iff, harm_iff]
  omega

theorem harm_witness :
    margins 3 2 1 0 ∧ margins 3 2 1 1 ∧ ¬ margins 3 2 1 2 := by
  simp [harm_iff]

end MedicalHarness.Unified.Validation
