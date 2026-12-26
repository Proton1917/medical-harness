import MedicalHarness.Global.Semantics.Theory

/-! 当一个后件给出若干可能项而未指定哪一个时，显式保留备选见证。
    前件不得由补值激活，否定和禁令的对象各按其本身的作用域判断。 -/
namespace MedicalHarness.Global.Options

variable {M I A : Type}

def Allowed (fired : M → I → Prop) (choices : I → List A)
    (blocked : M → A → Prop) (m : M) (i : I) (a : A) :=
  fired m i ∧ a ∈ choices i ∧ ¬blocked m a

def Compatible (fired : M → I → Prop) (choices : I → List A)
    (blocked : M → A → Prop) (m : M) :=
  ∀ i, fired m i → ¬(∀ a ∈ choices i, blocked m a)

def Selects (fired : M → I → Prop) (choices : I → List A)
    (blocked : M → A → Prop) (m : M) (w : I → A → Prop) :=
  (∀ i, fired m i → ∃ a, w i a) ∧
  (∀ i a, w i a → Allowed fired choices blocked m i a)

theorem compatible_iff (fired : M → I → Prop) (choices : I → List A)
    (blocked : M → A → Prop) (m : M) :
    Compatible fired choices blocked m ↔ ∃ w, Selects fired choices blocked m w := by
  constructor
  · intro ok
    refine ⟨Allowed fired choices blocked m,?_,fun _ _ => id⟩
    intro i on
    apply Classical.byContradiction
    intro no
    exact ok i on fun a h => Classical.byContradiction fun n => no ⟨a,on,h,n⟩
  · rintro ⟨w,has,valid⟩ i on all
    obtain ⟨a,k⟩ := has i on
    have h := valid i a k
    exact h.2.2 (all a h.2.1)

theorem projection (background : Theory M) (fired : M → I → Prop) (choices : I → List A)
    (blocked : M → A → Prop) :
    ExactProjection (fun m => background m ∧ Compatible fired choices blocked m)
      (fun z : M × (I → A → Prop) => background z.1 ∧ Selects fired choices blocked z.1 z.2) Prod.fst := by
  intro m
  constructor
  · rintro ⟨b,ok⟩
    obtain ⟨w,h⟩ := (compatible_iff fired choices blocked m).mp ok
    exact ⟨(m,w),⟨b,h⟩,rfl⟩
  · rintro ⟨⟨x,w⟩,⟨bg,ok⟩,rfl⟩
    exact ⟨bg,(compatible_iff _ _ _ _).mpr ⟨w,ok⟩⟩

theorem neither_forced (x y : A) (ne : x ≠ y) :
    (∃ w : A → Prop, (w x ∨ w y) ∧ ¬w y) ∧
    (∃ w : A → Prop, (w x ∨ w y) ∧ ¬w x) :=
  ⟨⟨(· = x),.inl rfl,Ne.symm ne⟩,⟨(· = y),.inr rfl,ne⟩⟩

end MedicalHarness.Global.Options
