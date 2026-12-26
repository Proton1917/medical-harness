import MedicalHarness.Global.Books.JG

/-! 两书病程核验。日序按起病或服药后明列的日数，事件顺序用另一时标。
    不以日序相同推出事件同时，不假设治疗已经发生。 -/
namespace MedicalHarness.Global.Books.SH.Courses

structure Window where
  first : Nat
  last : Option Nat

def within (w : Window) (d : Nat) : Prop :=
  w.first ≤ d ∧ ∀ hi, w.last = some hi → d ≤ hi

theorem window_iff (w : Window) :
    (∃ d, within w d) ↔ within w w.first := by
  constructor
  · rintro ⟨_,lo,hi⟩
    exact ⟨Nat.le_refl _, fun n h => Nat.le_trans lo (hi n h)⟩
  · exact fun h => ⟨_,h⟩

theorem shared_day (a b : Window) :
    (∃ d, within a d ∧ within b d) ↔
    within a (max a.first b.first) ∧ within b (max a.first b.first) := by
  constructor
  · rintro ⟨d,⟨l,h⟩,⟨m,n⟩⟩
    have le : max a.first b.first ≤ d := by omega
    exact ⟨⟨by omega,fun i e => Nat.le_trans le (h i e)⟩,
      ⟨by omega,fun i e => Nat.le_trans le (n i e)⟩⟩
  · exact fun h => ⟨_,h⟩

/-- 只对各自给出上下界的事件使用，不为缺省事件补时标。 -/
theorem separated {a b x y : Nat} (u : within ⟨a,some b⟩ x)
    {s : Window} (v : within s y) (gap : b < s.first) : x < y :=
  Nat.lt_of_le_of_lt (u.2 _ rfl) (Nat.lt_of_lt_of_le gap v.1)

/-- 《伤寒论》第251条。先见脉证与后两次方量各自有时限，不能在同日合并。
    《金匮》第3.13条的两段目候同理。 -/
theorem visits {x y z : Nat} (h : within ⟨2,some 3⟩ x)
    (m : within ⟨4,some 5⟩ y) (d : within ⟨6,some 6⟩ z) :
    x < y ∧ y < z ∧ z = 6 :=
  ⟨separated h m (by decide),separated m d (by decide),Nat.le_antisymm (d.2 _ rfl) d.1⟩

theorem eyes {a b : Nat} (early : within ⟨3,some 4⟩ a) (late : within ⟨7,some 8⟩ b) :
    a < b := separated early late (by decide)

/-- 对同一对事件检验同一次发作。时标不具唯一性，复发时必须选定所比较的一对。 -/
def follows (clock : Event → Nat) (before after : Event) (gap : Nat) :=
  before.episode.course = after.episode.course ∧ clock before + gap = clock after

theorem unique_gap {clock a b i j} (one : follows clock a b i) (two : follows clock a b j) :
    i = j := Nat.add_left_cancel (one.2.trans two.2.symm)

theorem different_occurrences {clock a b g} (h : follows clock a b g) (pos : 0 < g) :
    a ≠ b ∧ clock a < clock b := by
  have lt : clock a < clock b := h.2 ▸ Nat.lt_add_of_pos_right pos
  exact ⟨fun eq => Nat.lt_irrefl _ (eq ▸ lt),lt⟩

/-- 乌头煎（10.17）方后：明日更服的时点不能同时是本日再服。
    第一服和候选下一服均须属于同一处方的同一病程。 -/
theorem tomorrow_not_today {day a b} (h : follows day a b 1) : ¬follows day a b 0 :=
  fun zero => (by decide : (1:Nat) ≠ 0) (unique_gap h zero)

/-- 第12.24条。已服、复发、再与、仍未愈按同一病程的指定事件比较。
    未限定复诊的绝对日期。复发另起一次并不取消病程同一性。 -/
def retry (time : Event → Nat) (initial relapse repeatVisit reassess : Event) :=
  initial.episode.course = relapse.episode.course ∧
  time initial < time relapse ∧ Event.Before time relapse repeatVisit ∧
  Event.Before time repeatVisit reassess

theorem retry_order {time a b c d} (r : retry time a b c d) :
    a.episode.course = d.episode.course ∧ time a < time d ∧ b ≠ d ∧
    ¬retry time a c b d := by
  obtain ⟨s,l,⟨q,m⟩,⟨u,n⟩⟩ := r
  have lt := Nat.lt_trans m n
  exact ⟨by rw [s,q,u],Nat.lt_trans l lt,fun e => Nat.lt_irrefl _ (e ▸ lt),
    fun h => Nat.lt_asymm m h.2.2.1.2⟩

theorem retry_exists (x y : Episode) (same : x.course = y.course) :
    ∃ time a b c d, a.episode = x ∧ b.episode = y ∧ retry time a b c d :=
  ⟨Event.occurrence,⟨x,0⟩,⟨y,1⟩,⟨y,2⟩,⟨y,3⟩,rfl,rfl,same,Nat.lt_succ_self 0,⟨rfl,Nat.lt_succ_self 1⟩,rfl,Nat.lt_succ_self 2⟩

/-- 第142条，持续五日需五个相继的日位。仅终点同见不足以消灭中间的反例。 -/
theorem continuous (p : Nat → Prop) (start : Nat) :
    (∀ j, start ≤ j → j ≤ start + 4 → p j) ↔
    (∀ k : Fin 5, p (start+k.val)) := by
  constructor
  · intro h k
    exact h _ (by omega) (by omega)
  · intro h j low high
    have z := h ⟨j-start, by omega⟩
    simpa [Nat.add_sub_of_le low] using z

end MedicalHarness.Global.Books.SH.Courses
