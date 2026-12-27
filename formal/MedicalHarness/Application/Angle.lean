import MedicalHarness.Unified.FormulaScale

/-! 固定药位身份、量纲和坐标系后的方向比较。只需有理内积和两范数平方，
    无须在证明中计算反余弦。 -/
namespace MedicalHarness.Application.Angle
open MedicalHarness.Unified

variable {I : Type}

def dot : List I → (I → Rat) → (I → Rat) → Rat
  | [], _, _ => 0
  | i :: is, x, y => x i * y i + dot is x y

variable (is : List I) (x y : I → Rat)

def gap := dot is x x * dot is y y - dot is x y * dot is x y

private theorem norm :
    0 ≤ dot is x x ∧ (dot is x x = 0 ↔ ∀ i ∈ is, x i = 0) := by
  induction is with
  | nil => simp [dot]; decide
  | cons i is ih =>
    have sq : 0 ≤ x i * x i := by
      rcases Rat.le_total (a := 0) (b := x i) with h|h
      · exact Rat.mul_nonneg h h
      · have n : 0 ≤ -x i := by grind
        have z := Rat.mul_nonneg n n
        rwa [show -x i * -x i = x i * x i by grind] at z
    have zero : x i * x i = 0 ↔ x i = 0 := by grind
    simp only [dot, List.forall_mem_cons]
    grind

private theorem error_form (p q : Rat) :
    dot is (fun i => p * y i - q * x i) (fun i => p * y i - q * x i) =
    p*p*dot is y y - 2*p*q*dot is x y + q*q*dot is x x := by
  induction is with
  | nil => simp [dot]; grind
  | cons i is ih =>
    simp only [dot,ih]
    grind

private theorem identity :
    let p := dot is x x
    let q := dot is x y
    p * gap is x y =
      dot is (fun i => p * y i - q * x i) (fun i => p * y i - q * x i) := by
  dsimp only
  rw [error_form]
  unfold gap
  grind

/-- 不限稀疏支撑。非零参考列足以给出余弦平方的上界。 -/
theorem cauchy (hx : 0 < dot is x x) : 0 ≤ gap is x y := by
  have p : 0 ≤ dot is x x * gap is x y := by
    rw [identity]
    exact (norm _ _).1
  apply Classical.byContradiction
  intro n
  have bad := Rat.mul_lt_mul_of_pos_left (show gap is x y < 0 by grind) hx
  rw [Rat.mul_zero] at bad
  grind

/-- 对同向比较，夹角为零当且仅当两列相差一个共同正倍率。 -/
theorem zero_iff (hx : 0 < dot is x x) (hxy : 0 < dot is x y) :
    gap is x y = 0 ↔ ∃ r : Rat, 0 < r ∧ ∀ i ∈ is, y i = r * x i := by
  constructor
  · intro h
    have e := identity is x y
    dsimp only at e
    rw [h,Rat.mul_zero] at e
    have same := (norm _ _).2.mp e.symm
    refine ⟨dot is x y / dot is x x,(Rat.lt_div_iff hx).mpr (by simpa using hxy),?_⟩
    intro i hi
    have prod := same i hi
    calc
      y i = (dot is x x * y i) / dot is x x := by
        rw [Rat.mul_comm,Rat.mul_div_cancel (Rat.ne_of_gt hx)]
      _ = (dot is x y * x i) / dot is x x := by rw [show dot is x x * y i = dot is x y * x i by grind]
      _ = _ := by
        have eq : dot is x y * x i = (dot is x y / dot is x x * x i) * dot is x x := by
          rw [Rat.mul_assoc, Rat.mul_comm (x i), ← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt hx)]
        rw [eq, Rat.mul_div_cancel (Rat.ne_of_gt hx)]
  · rintro ⟨r,_,h⟩
    have h1 : dot is x y = r * dot is x x := by
      clear hx hxy
      induction is with
      | nil => simp [dot]
      | cons i is ih =>
        simp only [List.forall_mem_cons] at h
        rw [dot,dot,h.1,ih h.2]
        grind
    have h2 : dot is y y = r * dot is x y := by
      clear hx hxy h1
      induction is with
      | nil => simp [dot]
      | cons i is ih =>
        simp only [List.forall_mem_cons] at h
        rw [dot,dot,h.1,ih h.2]
        grind
    unfold gap
    rw [h2,h1]
    grind

/-- 如果药量仅知支撑上界，去掉许可范围之外的参考坐标即给方向相合度的上界。
    截得的参考列本身可行且非零时到界。 -/
theorem support_bound (p : I → Bool) (hx : 0 < dot is x x)
    (outside : ∀ i ∈ is, p i = false → x i = 0) :
    let t := fun i => if p i then y i else 0
    dot is x y * dot is x y ≤ dot is x x * dot is t t ∧
    dot is t y = dot is t t := by
  let t := fun i => if p i then y i else 0
  have equal (f : I → Rat) (h : ∀ i ∈ is, p i = false → f i = 0) :
      dot is f y = dot is f t := by
    clear hx outside
    induction is with
    | nil => rfl
    | cons i is ih =>
      simp only [List.forall_mem_cons] at h
      rw [dot,dot,ih h.2]
      cases a : p i with
      | true => simp [t,a]
      | false => simp [h.1 a]
  have b := cauchy is x t hx
  unfold gap at b
  rw [← equal x outside] at b
  exact ⟨by change _ ≤ _ * dot is t t; grind,equal t (by intro i _ u; simp [t,u])⟩
section Choice
variable {A : Type} (legal : A → Prop) (size weight : A → Nat)

/-- 比较非负方向与二值药列，参考方向的平方范数是共同正因子。
    按药位数保留最大点积，再用整数交叉积比较，不限制只能取最少味。 -/
def peak (a : A) := legal a ∧ ∀ b, legal b → size b = size a → weight b ≤ weight a
def maximal (f : A → Prop) (a : A) := f a ∧
  ∀ b, f b → weight b * weight b * size a ≤ weight a * weight a * size b

theorem by_size (nonempty : ∀ a, legal a → 0 < size a)
    (attain : ∀ b, legal b → ∃ v, peak legal size weight v ∧ size v = size b)
    (a : A) :
    maximal size weight legal a ↔ maximal size weight (peak legal size weight) a := by
  constructor
  · rintro ⟨ok,h⟩
    refine ⟨⟨ok,fun b hb e => ?_⟩,fun b hb => h b hb.1⟩
    have t := h b hb
    rw [e] at t
    have bound := Nat.le_of_mul_le_mul_right t (nonempty a ok)
    exact Nat.le_of_not_lt fun lt => Nat.not_lt_of_ge bound (Nat.mul_self_lt_mul_self lt)
  · rintro ⟨⟨ok,_⟩,h⟩
    refine ⟨ok,fun b hb => ?_⟩
    obtain ⟨v,peakV,e⟩ := attain b hb
    have t := peakV.2 b hb e.symm
    have best := h v peakV
    rw [e] at best
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul t t)) best

end Choice

end MedicalHarness.Application.Angle
