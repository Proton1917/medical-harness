import MedicalHarness.Studies.X05
import MedicalHarness.Studies.SWMore03

/-! 同一病程自冬至秋。温病两引共用一条规则。注家所说的伏藏、应验和
“秋成风疟”能否落到“秋病风疟”，均须逐一给出。 -/
namespace MedicalHarness.Global.Books.SW
open MedicalHarness.Studies

theorem autumn_sources :
    (∀ m, SWCore.Valid SWMore03.quartersRules [⟨.absence, "冬按蹻"⟩] m →
      m ⟨.absence, "秋病风疟"⟩) ∧
    (∀ m, SWCore.Valid SW03.rules [⟨.time, "夏暑"⟩, ⟨.absence, "汗出"⟩] m →
      m ⟨.expected, "秋成风疟"⟩) :=
  ⟨SWCore.entails.mpr (by decide), SW03.sweat.1⟩

/-- 一次输入固定一个病程的一个冬季及其随后三季。各项为正面给定的证据。
未给时不据此断言相应事件不可能发生。 -/
structure Cycle where
  cold : Prop
  stored : Prop
  noPress : Prop
  heat : Prop
  noSweat : Prop

structure Scope where
  commentary : Prop
  warmLink : Prop
  autumnScope : Prop
  autumnLink : Prop

structure Completion where
  stored : Prop
  warm : Prop
  illWarm : Prop
  develops : Prop
  malaria : Prop

def Fits (s : Scope) (i : Cycle) (m : Completion) :=
  (i.stored → m.stored) ∧
  (s.commentary → i.noPress → m.stored) ∧
  (i.cold → m.warm) ∧
  (s.warmLink → m.warm → m.illWarm) ∧
  (m.stored → ¬m.illWarm) ∧
  (s.autumnScope → i.noPress → ¬m.malaria) ∧
  (i.heat → i.noSweat → m.develops) ∧
  (s.autumnLink → m.develops → m.malaria)

def minimal (s : Scope) (i : Cycle) : Completion :=
  ⟨i.stored ∨ s.commentary ∧ i.noPress, i.cold, s.warmLink ∧ i.cold,
   i.heat ∧ i.noSweat, s.autumnLink ∧ i.heat ∧ i.noSweat⟩

def NoCollision (s : Scope) (i : Cycle) :=
  ¬(s.warmLink ∧ i.cold ∧ i.stored) ∧
  ¬(s.warmLink ∧ i.cold ∧ s.commentary ∧ i.noPress) ∧
  ¬(s.autumnScope ∧ i.noPress ∧ s.autumnLink ∧ i.heat ∧ i.noSweat)

theorem necessary {s i m} (h : Fits s i m) : NoCollision s i := by
  obtain ⟨a,b,c,d,e,f,g,k⟩ := h
  exact ⟨fun ⟨l,x,y⟩ => e (a y) (d l (c x)),
         fun ⟨l,x,v,y⟩ => e (b v y) (d l (c x)),
         fun ⟨u,x,l,y,z⟩ => f u x (k l (g y z))⟩

theorem sufficient {s i} (h : NoCollision s i) : Fits s i (minimal s i) := by
  refine ⟨Or.inl,fun a b => Or.inr ⟨a,b⟩, id, And.intro, ?_, ?_, And.intro, And.intro⟩
  · rintro (a|⟨u,b⟩) ⟨l,c⟩
    · exact h.1 ⟨l,c,a⟩
    · exact h.2.1 ⟨l,c,u,b⟩
  · rintro u a ⟨l,b,c⟩
    exact h.2.2 ⟨u,a,l,b,c⟩

/-- 任意人数、任意年数共用一组解释。以冬为零点，第 n 个冬在 4n。 -/
theorem all_cycles_iff {α : Type} (s : Scope) (input : α → Nat → Cycle) :
    (∃ model : α → Nat → Completion, ∀ p n, Fits s (input p n) (model p n)) ↔
    ∀ p n, NoCollision s (input p n) :=
  ⟨fun ⟨_,h⟩ p n => necessary (h p n),
   fun h => ⟨fun p n => minimal s (input p n),fun p n => sufficient (h p n)⟩⟩

/-- 投影到旧的季序模型。这里只构造所需事件的见证，并未把其他时刻定为阴性事实。 -/
def asCourse (input : Nat → Cycle) (m : Nat → Completion) : SW03.Course :=
  ⟨fun t => ∃ n, t = 4*n ∧ (input n).cold,
   fun t => ∃ n, t = 4*n ∧ (m n).stored,
   fun t => ∃ n, t = 4*n+1 ∧ (m n).warm,
   fun t => ∃ n, t = 4*n+1 ∧ (m n).illWarm⟩

theorem as_course_valid {s input m} (h : ∀ n, Fits s (input n) (m n)) :
    SW03.Seasons (asCourse input m) ∧ (s.warmLink → X05.linked (asCourse input m)) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rintro _ ⟨n,rfl,c⟩
    exact ⟨n,rfl,(h n).2.2.1 c⟩
  · rintro _ ⟨n,rfl,a⟩ ⟨j,e,b⟩
    have eq : j = n := by omega
    subst j
    exact (h n).2.2.2.2.1 a b
  · rintro link _ ⟨n,rfl,w⟩
    exact ⟨n,rfl,(h n).2.2.2.1 link w⟩

def bothSeasons : Scope := ⟨True,True,True,True⟩

/-- 同一个解释下可并存两个有实际触发的年例。合到同年时秋季两支相冲。 -/
theorem separate_cycles :
    (∃ m, Fits bothSeasons ⟨False,True,True,False,False⟩ m ∧ ¬m.illWarm ∧ ¬m.malaria) ∧
    (∃ m, Fits bothSeasons ⟨True,False,False,True,True⟩ m ∧ m.illWarm ∧ m.malaria) ∧
    ¬∃ m, Fits bothSeasons ⟨False,False,True,True,True⟩ m := by
  refine ⟨⟨_,sufficient (by simp [NoCollision,bothSeasons]),?_,?_⟩,
          ⟨_,sufficient (by simp [NoCollision,bothSeasons]),?_,?_⟩,?_⟩
  · simp [minimal]
  · simp [minimal]
  · exact ⟨trivial,trivial⟩
  · exact ⟨trivial,trivial,trivial⟩
  · rintro ⟨_,h⟩
    exact (necessary h).2.2 ⟨trivial,trivial,trivial,trivial,trivial⟩

end MedicalHarness.Global.Books.SW
