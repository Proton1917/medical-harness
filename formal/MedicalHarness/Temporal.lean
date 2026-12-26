import Std

/-! 《伤寒论》〈辨陽明病脈證並治第八〉第 182 至 184 条。
病程由 p 标识，日序由 t 标识。身热与发热先分开记录。 -/
namespace MedicalHarness.Temporal

universe u

structure History (Course : Type u) where
  yangming : Course → Nat → Prop
  exterior : Course → Nat → Prop
  chills : Course → Nat → Prop
  fever : Course → Nat → Prop
  bodyHeat : Course → Nat → Prop
  sweat : Course → Nat → Prop
  averseHeat : Course → Nat → Prop

variable {Course : Type u} (h : History Course)

/-- 第 182 条“不惡寒”不加阶段限制的读法。 -/
def StaticAt (p : Course) (t : Nat) := h.yangming p t → ¬h.chills p t

def Static := ∀ p t, StaticAt h p t

/-- 外证读法保留问句限定及答句四项。 -/
def ExteriorAt (p : Course) (t : Nat) := h.yangming p t → h.exterior p t →
  h.bodyHeat p t ∧ h.sweat p t ∧ ¬h.chills p t ∧ h.averseHeat p t

def Clause182 := ∀ p t, ExteriorAt h p t

def Onset (p : Course) (i : Nat) := ¬h.fever p i ∧ h.chills p i

/-- 第 183 条取一个较晚的观察点，“即”在这里按同次观察处理。 -/
def Clause183 (p : Course) (i : Nat) := Onset h p i ∧
  ∃ j, i < j ∧ ¬h.chills p j ∧ h.sweat p j ∧ h.averseHeat p j

def Change (p : Course) (i j : Nat) := h.chills p i ∧ ¬h.chills p j

/-- 第 184 条的一种实例读法。这里只要求在后一个观察点已经停止。 -/
def Clause184 (p : Course) (i j : Nat) :=
  i < j ∧ Change h p i j ∧ h.yangming p j

/-- 把起点也归入阳明，且把后一点对应到外证。两个对应另外明列。 -/
def Reading (p : Course) (i j : Nat) :=
  Clause182 h ∧ Clause183 h p i ∧ Clause184 h p i j ∧ h.yangming p i ∧ h.exterior p j

/-- 只取同一病程同一时刻，静态读法的冲突已经成立。 -/
theorem static_conflict (rule : Static h) {p : Course} {i : Nat}
    (y : h.yangming p i) (c : h.chills p i) : False :=
  rule p i y c

theorem reading_refutes_static {p : Course} {i j : Nat} (r : Reading h p i j) :
    ¬Static h := fun rule => static_conflict h rule r.2.2.2.1 r.2.1.1.2

theorem exterior_excludes_onset (rule : Clause182 h) {p : Course} {i : Nat}
    (y : h.yangming p i) (c : h.chills p i) : ¬h.exterior p i :=
  fun stage => (rule p i y stage).2.2.1 c

theorem all_exterior_implies_static (rule : Clause182 h)
    (all : ∀ p t, h.yangming p t → h.exterior p t) : Static h :=
  fun p t y => (rule p t y (all p t y)).2.2.1

theorem same_time_impossible (p : Course) (i : Nat) : ¬Change h p i i :=
  fun both => both.2 both.1

/-- 给定两个日序时的一条病程。仅为相容性选取一组完整赋值。 -/
def course (i j : Nat) : History Unit where
  yangming := fun _ t => t = i ∨ t = j
  exterior := fun _ t => t = j
  chills := fun _ t => t = i
  fever := fun _ t => t = j
  bodyHeat := fun _ t => t = j
  sweat := fun _ t => t = j
  averseHeat := fun _ t => t = j

/-- 第一日、第二日直接验证。 -/
theorem two_day_model : Reading (course 1 2) () 1 2 := by
  have ne : 1 ≠ 2 := by decide
  refine ⟨?_, ⟨⟨ne, rfl⟩, 2, by decide, Ne.symm ne, rfl, rfl⟩,
    ⟨by decide, ⟨rfl, Ne.symm ne⟩, .inr rfl⟩, .inl rfl, rfl⟩
  intro _ t _ stage
  change t = 2 at stage
  subst t
  exact ⟨rfl, rfl, Ne.symm ne, rfl⟩

theorem two_day_static_conflict : ¬Static (course 1 2) :=
  reading_refutes_static _ two_day_model

/-- 推广只用 i < j，不要求相邻。 -/
theorem ordered_model {i j : Nat} (lt : i < j) : Reading (course i j) () i j := by
  have ne : i ≠ j := Nat.ne_of_lt lt
  refine ⟨?_, ⟨⟨ne, rfl⟩, j, lt, Ne.symm ne, rfl, rfl⟩,
    ⟨lt, ⟨rfl, Ne.symm ne⟩, .inr rfl⟩, .inl rfl, rfl⟩
  intro _ t _ stage
  change t = j at stage
  subst t
  exact ⟨rfl, rfl, Ne.symm ne, rfl⟩

/-- 只问症状的正负能否共存时，两个时间指标相异已经足够。 -/
theorem change_possible_iff (i j : Nat) :
    (∃ k : History Unit, Change k () i j) ↔ i ≠ j := by
  constructor
  · rintro ⟨k, change⟩ rfl
    exact same_time_impossible k () i change
  · exact fun ne => ⟨course i j, rfl, Ne.symm ne⟩

/-- 若仅后一点被归入阳明，静态规则和起点恶寒也能共存。 -/
def lateOnly (i j : Nat) : History Unit :=
  { course i j with yangming := fun _ t => t = j }

theorem late_only_model {i j : Nat} (lt : i < j) :
    Static (lateOnly i j) ∧ Clause182 (lateOnly i j) ∧ Clause183 (lateOnly i j) () i ∧
    Clause184 (lateOnly i j) () i j ∧ ¬(lateOnly i j).yangming () i ∧
    (lateOnly i j).exterior () j := by
  have r := ordered_model lt
  have rule : Static (lateOnly i j) := by
    intro _ t y c
    exact Nat.ne_of_lt lt (Eq.trans (Eq.symm (show t = i from c)) (show t = j from y))
  exact ⟨rule, fun p t y => r.1 p t (.inr y), r.2.1, ⟨lt, r.2.2.1.2.1, rfl⟩,
    Nat.ne_of_lt lt, rfl⟩

/-- 两个病程的同日对照，分别用 true 与 false 标记病程。 -/
def parallelCourses : History Bool :=
  ⟨fun _ _ => True, fun p _ => p = false, fun p _ => p = true,
    fun _ _ => False, fun _ _ => True, fun _ _ => True, fun _ _ => True⟩

/-- 相同日序的两条不同病程可以分别恶寒和不恶寒。 -/
theorem different_courses (i : Nat) :
    ∃ k : History Bool, Clause182 k ∧ k.yangming true i ∧ k.yangming false i ∧
      k.chills true i ∧ ¬k.chills false i ∧ k.exterior false i := by
  refine ⟨parallelCourses, ?_, trivial, trivial, rfl, Bool.false_ne_true, rfl⟩
  intro p _ _ stage
  exact ⟨trivial, trivial, fun c => Bool.false_ne_true (Eq.trans (Eq.symm stage) c), trivial⟩

end MedicalHarness.Temporal
