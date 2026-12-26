import MedicalHarness.Global.StateSpace

/-! 在只给一项分类的条件下，检验是否能恢复另一项二值判断。
每行是一种不同输入的全部有效配对数。规则同一行只能选同一个输出集合。 -/
namespace MedicalHarness.Unified.External

structure Row where
  yes : Nat
  no : Nat

def size (r : Row) := r.yes + r.no

inductive Answer
  | yes
  | no
  | both

def lost (r : Row) : Answer → Nat
  | .yes => r.no
  | .no => r.yes
  | .both => 0

def extra (r : Row) : Answer → Nat
  | .both => size r
  | _ => 0

/-- 对每种可见输入选一个非空集合，不允许依照该行内的结果分别决定。 -/
inductive Plan : List Row → Type
  | empty : Plan []
  | next {r : Row} {rs : List Row} (a : Answer) (tail : Plan rs) : Plan (r :: rs)

def errors : {rs : List Row} → Plan rs → Nat
  | [], .empty => 0
  | r :: _, .next a t => lost r a + errors t

def budget : {rs : List Row} → Plan rs → Nat
  | [], .empty => 0
  | r :: _, .next a t => extra r a + budget t

/-- 保留单值时可取多数结果。放宽时必须为整行付出额外宽度。 -/
def optimum : List Row → Nat → Nat
  | [], _ => 0
  | r :: rs, b =>
    let single := min r.yes r.no + optimum rs b
    if size r ≤ b then min single (optimum rs (b - size r)) else single

/-- 下界覆盖任意有限张表和任意按输入选集合的规则。 -/
theorem lower {rs : List Row} (p : Plan rs) (b : Nat) (h : budget p ≤ b) :
    optimum rs b ≤ errors p := by
  induction p generalizing b with
  | empty => simp [optimum, errors]
  | @next r rs a t ih =>
    cases a with
    | yes =>
      simp only [budget, extra, Nat.zero_add] at h
      have := ih b h
      rw [optimum, errors]
      simp only [lost]
      split <;> omega
    | no =>
      simp only [budget, extra, Nat.zero_add] at h
      have := ih b h
      rw [optimum, errors]
      simp only [lost]
      split <;> omega
    | both =>
      simp only [budget, extra] at h
      have := ih (b - size r) (by omega)
      rw [optimum, errors]
      simp only [lost]
      split <;> omega

theorem attainable (rs : List Row) (b : Nat) :
    ∃ p : Plan rs, budget p ≤ b ∧ errors p = optimum rs b := by
  induction rs generalizing b with
  | nil => exact ⟨.empty, Nat.zero_le _, rfl⟩
  | cons r rs ih =>
    obtain ⟨p, hp, ep⟩ := ih b
    have single : ∃ q : Plan (r :: rs), budget q ≤ b ∧
        errors q = min r.yes r.no + optimum rs b := by
      by_cases h : r.yes ≤ r.no
      · exact ⟨.next .no p, by simpa [budget, extra], by simp [errors, lost, ep, h]⟩
      · exact ⟨.next .yes p, by simpa [budget, extra], by simp [errors, lost, ep, Nat.min_eq_right (by omega : r.no ≤ r.yes)]⟩
    rw [optimum]
    split
    · rename_i h
      by_cases e : min r.yes r.no + optimum rs b ≤ optimum rs (b - size r)
      · rw [Nat.min_eq_left e]
        exact single
      · rw [Nat.min_eq_right (Nat.le_of_not_ge e)]
        obtain ⟨q,hq,eq⟩ := ih (b - size r)
        exact ⟨.next .both q, by simp only [budget, extra]; omega, by simp [errors, lost, eq]⟩
    · exact single

theorem feasible_iff (rs : List Row) (b e : Nat) :
    (∃ p : Plan rs, budget p ≤ b ∧ errors p ≤ e) ↔ optimum rs b ≤ e := by
  constructor
  · rintro ⟨p, h, h'⟩
    exact Nat.le_trans (lower p b h) h'
  · intro h
    obtain ⟨p, hp, ep⟩ := attainable rs b
    exact ⟨p, hp, ep ▸ h⟩

/-- 每个可见标签都出现过两种结果时，要对所有样本命中，只能逐行报全。 -/
theorem complete_iff (rs : List Row) (mixed : ∀ r ∈ rs, 0 < r.yes ∧ 0 < r.no) (b : Nat) :
    optimum rs b = 0 ↔ (rs.map size).sum ≤ b := by
  induction rs generalizing b with
  | nil => simp [optimum]
  | cons r rs ih =>
    have hr := mixed r (by simp)
    have ht := ih (fun x hx => mixed x (by simp [hx])) (b - size r)
    rw [optimum, List.map_cons, List.sum_cons]
    split <;> omega

/-- 任何一行内有两个相反见证，均已触发既有的恢复反例。 -/
theorem mixed_obstruction {X K : Type} (code : X → K) (q : X → Prop) (k : K)
    (yes : ∃ x, code x = k ∧ q x) (no : ∃ y, code y = k ∧ ¬q y) :
    ¬∃ f : K → Prop, ∀ x, f (code x) ↔ q x := by
  obtain ⟨x,ex,hx⟩ := yes
  obtain ⟨y,ey,hy⟩ := no
  exact MedicalHarness.Global.StateSpace.indistinguishable code q x y (ex.trans ey.symm) hx hy

/-- Wong 等表 11，气虚项。行按量表是否判入排列，列为医师判断。 -/
def hongKong : List Row := [⟨69,524⟩, ⟨64,391⟩]

theorem questionnaire_limits :
    optimum hongKong 0 = 133 ∧ optimum hongKong 524 = 69 ∧
    optimum hongKong 593 = 64 ∧ optimum hongKong 1047 = 64 ∧
    optimum hongKong 1048 = 0 := by decide

/-- Wu 等表 2，八种主偏颇体质分别有、无兼夹的人数。 -/
def hangzhou : List Row := [
  ⟨692,733⟩, ⟨417,540⟩, ⟨505,308⟩, ⟨278,249⟩,
  ⟨231,164⟩, ⟨156,60⟩, ⟨62,36⟩, ⟨47,22⟩]

theorem primary_limits :
    optimum hangzhou 0 = 1948 ∧ optimum hangzhou 2250 = 925 ∧
    optimum hangzhou 4499 = 22 ∧ optimum hangzhou 4500 = 0 := by decide

theorem primary_impossible :
    ¬∃ p : Plan hangzhou, budget p ≤ 2250 ∧ errors p ≤ 924 := by
  rw [feasible_iff, primary_limits.2.1]
  decide

/-- 把逐类判定的未配对者补入四格。比较原样转录与全报否，差值只看首评为是的一行。 -/
def gap (a b missing : Nat) (d : Int) : Prop :=
  ∃ x y : Nat, x + y ≤ missing ∧ d = (b : Int) + y - a - x

theorem gap_iff (a b missing : Nat) (d : Int) :
    gap a b missing d ↔
    (b : Int) - a - missing ≤ d ∧ d ≤ (b : Int) - a + missing := by
  constructor
  · rintro ⟨_, _, _, _⟩
    omega
  · intro h
    refine ⟨((b : Int) - a - d).toNat, (d + a - b).toNat, ?_, ?_⟩ <;> omega

/-- 以参与总人数为上限，量表与医师间的方向差稳健，远期重测的方向差可反转。 -/
theorem completion_sensitivity :
    (∀ d, gap 69 524 (1084 - 1048) d → 419 ≤ d) ∧
    gap 109 123 (1084 - 403) (-1) ∧ gap 109 123 (1084 - 403) 1 := by
  simp only [gap_iff]
  constructor
  · intro d h
    omega
  · omega

/-- 每一类型的判入与倾向互斥。同一人不同类型可以分属两者。 -/
def expanded {A : Type} (definite tendency : A → Prop) (a : A) :=
  definite a ∨ tendency a

theorem changed_iff {A : Type} (d t : A → Prop) (exclusive : ∀ a, t a → ¬d a) :
    (∃ a, expanded d t a ∧ ¬d a) ↔ ∃ a, t a := by
  constructor
  · rintro ⟨a, h, hn⟩
    exact ⟨a, h.resolve_left hn⟩
  · rintro ⟨a, h⟩
    exact ⟨a, Or.inr h, exclusive a h⟩

theorem compression_loss :
    let d := fun x : Bool => x = true
    let t := fun x : Bool => x = false
    (∀ a, t a → ¬d a) ∧ (∃ a, d a) ∧ (∃ a, expanded d t a ∧ ¬d a) := by
  exact ⟨fun a h => by cases a <;> simp_all, ⟨true, rfl⟩, ⟨false, Or.inr rfl, by decide⟩⟩

end MedicalHarness.Unified.External
