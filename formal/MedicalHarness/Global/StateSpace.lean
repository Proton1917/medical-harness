import MedicalHarness.Global.Acceptance
import MedicalHarness.Global.Interpretation.Classification
import MedicalHarness.Global.Solver.Agreement

/-! 临床状态、观察记录与分类关系。不同分类作用于同一患者的同一病程。
记录可不全，分类可多值。相同名称不定义状态相同，改换一套名称不改变临床约束。 -/
namespace MedicalHarness.Global.StateSpace
open Interpretation.Classification

variable {State Patient Feature Scheme Meaning : Type}
variable {Label : Scheme → Type}

/-- 临床解释还需同时满足病例资料、各分类体系的要求以及共同判断。
共同判断可依赖各分类，故不能只算各自投影。 -/
structure TheoryAt (State Scheme : Type) (Label : Scheme → Type) where
  clinical : Theory State
  positive : View State Scheme Label
  negative : View State Scheme Label
  common : Theory (Result State Scheme Label)

def Fits (t : TheoryAt State Scheme Label) (x : Result State Scheme Label) :=
  Accepts t.clinical t.positive t.negative x ∧ t.common x

def Extension (t : TheoryAt State Scheme Label) (s : State) :=
  ∃ r, Fits t r ∧ r.state = s

theorem joint_projection (t : TheoryAt State Scheme Label) :
    ExactProjection t.clinical (Fits t) Result.state ↔
    ∀ s, t.clinical s → Extension t s := by
  constructor
  · exact fun proj s => (proj s).mp
  · intro ext s
    exact ⟨ext s,fun ⟨r,h,e⟩ => e ▸ h.1.1⟩

theorem necessary (t : TheoryAt State Scheme Label) (s : State)
    (h : Extension t s) : Clinical t.clinical t.positive t.negative s := by
  obtain ⟨r,h,e⟩ := h
  exact (clinical_projection _ _ _ _).mpr ⟨r,h.1,e⟩

/-- 固定共同解释，允许各状态有自己的多值分类。每个跨体系约束在同一行检查。 -/
theorem family_iff {Θ : Type} (theory : Θ → TheoryAt State Scheme Label)
    (admissible : Θ → Prop) (patients : Patient → State) :
    (∃ θ, ∃ data : Patient → Result State Scheme Label, admissible θ ∧
      ∀ p, Fits (theory θ) (data p) ∧ (data p).state = patients p) ↔
    ∃ θ, admissible θ ∧ ∀ p, Extension (theory θ) (patients p) :=
  join_iff (X := fun _ : Patient => Result State Scheme Label) admissible
    (fun p θ row => Fits (theory θ) row ∧ row.state = patients p)

/-- 把命名表作任意逐体系双射，所有依赖名称的规则必须同时改写。 -/
def Change {Other : Scheme → Type} (t : TheoryAt State Scheme Label) (f : Rename Label Other) :
    TheoryAt State Scheme Other where
  clinical := t.clinical
  positive := relabel f t.positive
  negative := relabel f t.negative
  common := t.common ∘ restore f

theorem change_exact {Other : Scheme → Type} (t : TheoryAt State Scheme Label)
    (f : Rename Label Other) : ExactProjection (Fits t) (Fits (Change t f)) (restore f) := by
  intro x
  have h := rename_projection f t.clinical t.positive t.negative
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨y,ok,e⟩ := (h x).mp a
    exact ⟨y,⟨ok,show t.common (restore f y) from e.symm ▸ b⟩,e⟩
  · rintro ⟨y,⟨a,b⟩,rfl⟩
    exact ⟨(h _).mpr ⟨y,a,rfl⟩,b⟩

theorem invariant {Other : Scheme → Type} (t : TheoryAt State Scheme Label)
    (f : Rename Label Other) (q : Theory State) :
    Forced (Fits t) (q ∘ Result.state) ↔ Forced (Fits (Change t f)) (q ∘ Result.state) :=
  projection_forced (change_exact t f) (q ∘ Result.state)

/-- 同一个病名能否决定某观察，恰等于该观察在分类相同的状态上不变。
    存在这种函数不要求每个标签都有人，也不要求把患者恢复出来。 -/
theorem descends {Code : Type} (classify : State → Code) (q : State → Prop) :
    (∃ g : Code → Prop, ∀ x, g (classify x) ↔ q x) ↔
    ∀ x y, classify x = classify y → (q x ↔ q y) := by
  constructor
  · rintro ⟨g,h⟩ x y e
    rw [←h,←h,e]
  · intro h
    refine ⟨fun c => ∃ y, classify y = c ∧ q y, fun x => ⟨?_,fun hx => ⟨x,rfl,hx⟩⟩⟩
    rintro ⟨y,e,hy⟩
    exact (h y x e).mp hy

theorem indistinguishable {Code : Type} (classify : State → Code) (q : State → Prop)
    (s t : State) (e : classify s = classify t) (a : q s) (b : ¬q t) :
    ¬∃ g : Code → Prop, ∀ x, g (classify x) ↔ q x :=
  fun h => b (((descends classify q).mp h s t e).mp a)

/-- 正反要求来自任意分类体系或推导路径。仅对已完成同指的目标求交。 -/
def compatible (pos neg : Scheme → State → Meaning → Prop) :=
  ∃ m : State → Meaning → Prop, ∀ i s a, (pos i s a → m s a) ∧ (neg i s a → ¬m s a)

theorem agreement_iff (pos neg : Scheme → State → Meaning → Prop) :
    compatible pos neg ↔ ∀ i j s a, pos i s a → ¬neg j s a := by
  constructor
  · rintro ⟨m,ok⟩ i j s a p n
    exact (ok j s a).2 n ((ok i s a).1 p)
  · intro h
    exact ⟨fun s a => ∃ i, pos i s a, fun i s a =>
      ⟨fun p => ⟨i,p⟩,fun n ⟨j,p⟩ => h j i s a p n⟩⟩

/-- 本例可由同一观察给出三种不同判断。F 为面目俱赤，G 为面赤。
第181条的三候、温病中焦首条的其余条件和十六难假例的其余条件各成一组。
不由面赤补足目赤，不由题中假令推出一般人群事实。 -/
theorem three_sources (sh wb nj f g : Prop) (project : f → g)
    (x y z : Prop) (a : sh → x) (b : wb → f → y) (c : nj → g → z)
    (given : sh ∧ wb ∧ nj ∧ f) : x ∧ y ∧ z :=
  ⟨a given.1,b given.2.1 given.2.2.2,c given.2.2.1 (project given.2.2.2)⟩

theorem one_way :
    (∃ eye face : Prop, face ∧ ¬(eye ∧ face)) ∧
    (∀ eye face : Prop, eye ∧ face → face) :=
  ⟨⟨False,True,trivial,fun h => h.1⟩,fun _ _ => And.right⟩

/-- 同时上焦未清、已入中焦的见证直接排除当次只有一个部位的假设。 -/
theorem two_sites {Site : Type} (here : State → Site → Prop) (x : State) (upper middle : Site)
    (separate : upper ≠ middle) (a : here x upper) (b : here x middle) :
    ¬∃ code : State → Site, ∀ s k, here s k ↔ code s = k := by
  rintro ⟨code,ok⟩
  exact separate (((ok _ _).mp a).symm.trans ((ok _ _).mp b))

end MedicalHarness.Global.StateSpace
