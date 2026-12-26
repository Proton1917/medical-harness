import Std

namespace MedicalHarness.Global

abbrev Theory (M : Type u) := M → Prop

variable {M : Type u} {S : Type v} {Θ : Type w} {H : Type z}

/-- T 包含固定配置下所有启用的约束与要求共存的实例。 -/
def Possible (T : Theory M) := ∃ m, T m

def Reachable (T g : Theory M) := ∃ m, T m ∧ g m

def Forced (T q : Theory M) := Possible T ∧ ∀ m, T m → q m

def Underdetermined (T q : Theory M) :=
  Reachable T q ∧ Reachable T (fun m => ¬q m)

/-- 输入域在选定共享解释之前给定，非空性另验。 -/
def Uniform (D : S → Prop) (Fits : Θ → S → H → Prop) :=
  ∃ θ, ∀ s, D s → ∃ h, Fits θ s h

theorem forced_iff (T q : Theory M) :
    Forced T q ↔ Reachable T q ∧ ¬Reachable T (fun m => ¬q m) := by
  constructor
  · rintro ⟨⟨m,h⟩,p⟩
    exact ⟨⟨m,h,p m h⟩, fun ⟨x,hx,n⟩ => n (p x hx)⟩
  · rintro ⟨⟨m,h,_⟩,n⟩
    exact ⟨⟨m,h⟩,fun x hx => Classical.byContradiction fun l => n ⟨x,hx,l⟩⟩

theorem conflict_iff_neither (T q : Theory M) :
    ¬Possible T ↔ ¬Reachable T q ∧ ¬Reachable T (fun m => ¬q m) := by
  constructor
  · intro n
    exact ⟨fun ⟨x,h,_⟩ => n ⟨x,h⟩,fun ⟨x,h,_⟩ => n ⟨x,h⟩⟩
  · rintro ⟨n,k⟩ ⟨x,h⟩
    exact k ⟨x,h, fun hx => n ⟨x,h,hx⟩⟩

theorem uniform_requires_model {D : S → Prop} {Fits : Θ → S → H → Prop}
    (inputs : ∃ s, D s) (ok : Uniform D Fits) :
    ∃ θ s h, D s ∧ Fits θ s h := by
  obtain ⟨s,hs⟩ := inputs
  obtain ⟨θ,hθ⟩ := ok
  obtain ⟨h,hh⟩ := hθ s hs
  exact ⟨θ,s,h,hs,hh⟩

/-- 每例都有解甚至两个输入都出现，仍未必能共用解释。 -/
theorem shared_parameter_matters :
    (∀ s : Bool, ∃ θ : Bool, θ = s) ∧
    ¬Uniform (fun _ : Bool => True) (fun θ s (_ : Unit) => θ = s) := by
  refine ⟨fun s => ⟨s,rfl⟩, ?_⟩
  rintro ⟨θ,h⟩
  obtain ⟨_,p⟩ := h true trivial
  obtain ⟨_,n⟩ := h false trivial
  exact Bool.noConfusion (p.symm.trans n)

/-- 分量间的所有联系须经同一个 θ。在这个前提下局部见证能拼成整体见证。 -/
theorem join_iff {I : Type v} {X : I → Type u} (background : Θ → Prop)
    (piece : (i : I) → Θ → X i → Prop) :
    (∃ θ, ∃ x : ∀ i, X i, background θ ∧ ∀ i, piece i θ (x i)) ↔
    ∃ θ, background θ ∧ ∀ i, ∃ xi, piece i θ xi := by
  constructor
  · rintro ⟨θ,x,h,p⟩
    exact ⟨θ,h,fun i => ⟨x i,p i⟩⟩
  · rintro ⟨θ,h,p⟩
    exact ⟨θ,fun i => Classical.choose (p i),h,fun i => Classical.choose_spec (p i)⟩

/-- 带辅助量的约束恰好投影成原模型。 -/
def ExactProjection (T : Theory M) (U : Theory H) (project : H → M) :=
  ∀ m, T m ↔ ∃ h, U h ∧ project h = m

theorem projection_reachable {T : Theory M} {U : Theory H} {p : H → M}
    (exactly : ExactProjection T U p) (q : Theory M) :
    Reachable T q ↔ Reachable U (q ∘ p) := by
  constructor
  · rintro ⟨m,h,v⟩
    obtain ⟨x,hx,rfl⟩ := (exactly m).mp h
    exact ⟨x,hx,v⟩
  · rintro ⟨x,h,v⟩
    exact ⟨p x,(exactly _).mpr ⟨x,h,rfl⟩,v⟩

theorem projection_forced {T : Theory M} {U : Theory H} {p : H → M}
    (exactly : ExactProjection T U p) (q : Theory M) :
    Forced T q ↔ Forced U (q ∘ p) := by
  rw [forced_iff,forced_iff,projection_reachable exactly,projection_reachable exactly]
  rfl

end MedicalHarness.Global
