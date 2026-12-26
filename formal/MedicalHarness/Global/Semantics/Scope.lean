import Std

namespace MedicalHarness.Global

/-- 各标识在上一级对象内编号，与出处、显示名、记录次序无关。 -/
structure Course where
  person : Nat
  course : Nat
  deriving Repr, DecidableEq

structure Episode where
  course : Course
  episode : Nat
  deriving Repr, DecidableEq

structure Event where
  episode : Episode
  occurrence : Nat
  deriving Repr, DecidableEq

/-- 时间由模型补全，按同一发作内的时标比较。跨发作需另给对齐。 -/
def Event.Before (time : Event → Nat) (x y : Event) : Prop :=
  x.episode = y.episode ∧ time x < time y

def Event.Simultaneous (time : Event → Nat) (x y : Event) : Prop :=
  x.episode = y.episode ∧ time x = time y

/-- 只在给出以日计的时标时使用。零日差只表示同日。 -/
def Event.DayGap (day : Event → Nat) (x y : Event) (days : Nat) : Prop :=
  x.episode = y.episode ∧ day x + days = day y

/-- 闭区间内的每个时点都须满足，不能只检验两端。 -/
def Event.Persists (time : Event → Nat) (x y : Event) (holds : Episode → Nat → Prop) :=
  x.episode = y.episode ∧ time x ≤ time y ∧
    ∀ t, time x ≤ t → t ≤ time y → holds x.episode t

theorem Event.before_scope {time : Event → Nat} {x y : Event} (h : Before time x y) :
    x.episode.course.person = y.episode.course.person ∧
    x.episode.course = y.episode.course ∧ x ≠ y ∧ ¬Before time y x := by
  refine ⟨by rw [h.1], by rw [h.1], ?_, fun rev => Nat.lt_asymm h.2 rev.2⟩
  rintro rfl
  exact Nat.lt_irrefl _ h.2

theorem Event.gap_positive {day : Event → Nat} {x y : Event} {days : Nat}
    (h : DayGap day x y days) (pos : 0 < days) : Before day x y :=
  ⟨h.1, h.2 ▸ Nat.lt_add_of_pos_right pos⟩

def Completes (known : Option Bool) (b : Bool) : Prop :=
  ∀ k, known = some k → k = b

theorem completes_iff (known : Option Bool) (b : Bool) :
    Completes known b ↔ known = none ∨ known = some b := by
  cases known <;> simp [Completes]

end MedicalHarness.Global
