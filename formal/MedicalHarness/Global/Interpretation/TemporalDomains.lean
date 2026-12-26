import MedicalHarness.Global.Books.SH.Courses
import MedicalHarness.Global.Semantics.Theory

/-! 时钟按经过同指审定的一组事件解释。整数只表示给定单位的顺序或差，
    不以病例号代时刻，不把先于的一格当成一日。 -/
namespace MedicalHarness.Global.Interpretation.TemporalDomains
open MedicalHarness.Global.Books.SH.Courses

variable {V : Type u}

structure Edge (V : Type u) where
  source : V
  target : V
  lower : Int

def Edge.Holds (e : Edge V) (clock : V → Int) :=
  clock e.source + e.lower ≤ clock e.target

def Fits (edges : List (Edge V)) (clock : V → Int) :=
  ∀ e ∈ edges, e.Holds clock

/-- 下界边可表达严格先后，也可用双向边完整表达相等的间隔。 -/
theorem strict_iff (clock : V → Int) (x y : V) :
    Edge.Holds ⟨x,y,1⟩ clock ↔ clock x < clock y := by
  simp [Edge.Holds]
  omega

theorem offset_iff (clock : V → Int) (x y : V) (d : Int) :
    Fits [⟨x,y,d⟩,⟨y,x,-d⟩] clock ↔ clock y - clock x = d := by
  simp [Fits,Edge.Holds]
  omega

/-- 平移不改变同一时标内的差。没有已知原点，不能反推绝对日次。 -/
theorem translation (edges : List (Edge V)) (clock : V → Int) (shift : Int) :
    Fits edges (fun x => clock x + shift) ↔ Fits edges clock := by
  unfold Fits Edge.Holds
  exact forall_congr' fun e => forall_congr' fun _ => by
    change (clock e.source + shift + e.lower ≤ clock e.target + shift) ↔ _
    omega

theorem unfixed_origin (edges : List (Edge V)) (m : V → Int) (ok : Fits edges m)
    (x : V) (n : Int) : ∃ k, Fits edges k ∧ k x = n :=
  ⟨_,(translation edges m (n - m x)).mpr ok,by omega⟩

inductive Path (edges : List (Edge V)) : V → V → Int → Prop where
  | zero (x : V) : Path edges x x 0
  | more {x y z d w} : Path edges x y d → ⟨y,z,w⟩ ∈ edges → Path edges x z (d+w)

theorem path_bound {edges : List (Edge V)} {x y : V} {d : Int}
    (p : Path edges x y d) {clock : V → Int} (m : Fits edges clock) :
    clock x + d ≤ clock y := by
  induction p with
  | zero => omega
  | more _ h ih =>
    have next := m _ h
    simp only [Edge.Holds] at next
    omega

theorem cycle_conflict {edges : List (Edge V)} {x : V} {d : Int}
    (path : Path edges x x d) (pos : 0 < d) : ¬Possible (Fits edges) := by
  rintro ⟨clock,h⟩
  have bound := path_bound path h
  omega

/-- 同一输入中要求相反先后时，先检查两个标记是否确实指向同一对事件。 -/
theorem reverse_iff (x y z : Event) :
    (∃ clock, Event.Before clock x y ∧ Event.Before clock y z) ↔
    x.episode = y.episode ∧ y.episode = z.episode ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z := by
  constructor
  · rintro ⟨clock,p,q⟩
    refine ⟨p.1,q.1,(Event.before_scope p).2.2.1,(Event.before_scope q).2.2.1,?_⟩
    intro h
    exact Nat.lt_irrefl _ (h ▸ Nat.lt_trans p.2 q.2)
  · rintro ⟨p,q,xy,yz,xz⟩
    let clock := fun a => if a = x then 0 else if a = y then 1 else 2
    exact ⟨clock,⟨p,by simp [clock,Ne.symm xy]⟩,
      ⟨q,by simp [clock,Ne.symm xy,Ne.symm xz,Ne.symm yz]⟩⟩

theorem separate_episodes (a b : Episode) (distinct : a ≠ b) :
    ∃ clock, Event.Before clock ⟨a,0⟩ ⟨a,1⟩ ∧ Event.Before clock ⟨b,1⟩ ⟨b,0⟩ ∧
      ¬Event.Before clock ⟨a,0⟩ ⟨b,0⟩ :=
  ⟨fun e => if e.episode = a then e.occurrence else 1 - e.occurrence,⟨rfl,by simp⟩,
    ⟨rfl,by simp [Ne.symm distinct]⟩,fun h => distinct h.1⟩

/-- 若以起算日为第 1 日，同一日序下两次事件的日差由两个日号共同决定。 -/
def ordinal (day : Event → Nat) (origin : Nat) (e : Event) (n : Nat) :=
  0 < n ∧ day e + 1 = origin + n

theorem ordinal_gap {day : Event → Nat} {origin i j : Nat} {x y : Event}
    (a : ordinal day origin x i) (b : ordinal day origin y j)
    (same : x.episode.course = y.episode.course) (gap : Nat) :
    follows day x y gap ↔ i + gap = j := by
  simp only [follows,same,true_and]
  unfold ordinal at *
  omega

/-- 候选日位可以不连续，只有每个中间日都在原表中才能用闭区间代替。 -/
theorem discrete_days (d : Nat) :
    (d ∈ [3,5] ↔ within ⟨3,some 5⟩ d ∧ d ≠ 4) := by
  simp [within]
  omega

/-- n 个连续观察位覆盖半开区间。持续与单个时点出现不能互换。 -/
def Continuous (p : Nat → Prop) (start n : Nat) :=
  ∀ i, start ≤ i → i < start + n → p i

theorem span_iff (p : Nat → Prop) (start n : Nat) :
    Continuous p start n ↔ ∀ i : Fin n, p (start + i.val) := by
  constructor
  · intro h i
    exact h _ (by omega) (by omega)
  · intro h i lo hi
    simpa [Nat.add_sub_of_le lo] using h ⟨i-start,by omega⟩

theorem point_insufficient (start n : Nat) (length : 1 < n) :
    Underdetermined (fun p : Nat → Prop => p start) (fun p => Continuous p start n) := by
  exact ⟨⟨fun _ => True,trivial,fun _ _ _ => trivial⟩,
    ⟨(· = start),rfl,fun h => Nat.succ_ne_self start (h (start+1) (by omega) (by omega))⟩⟩

end MedicalHarness.Global.Interpretation.TemporalDomains
