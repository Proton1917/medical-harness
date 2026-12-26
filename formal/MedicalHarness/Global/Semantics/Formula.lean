import MedicalHarness.Global.Semantics.Gate
import MedicalHarness.Global.Semantics.Theory

namespace MedicalHarness.Global

/-- 量词的论域显式给定，变量类型由绑定处决定。开放论域直接使用 Theory。 -/
inductive Formula (α : Type) where
  | atom (a : α)
  | neg (p : Formula α)
  | conj (p q : Formula α)
  | disj (p q : Formula α)
  | implies (p q : Formula α)
  | all {β : Type} (domain : List β) (body : β → Formula α)
  | someOf {β : Type} (domain : List β) (body : β → Formula α)

variable {α β : Type}

def Formula.Holds (v : α → Prop) : Formula α → Prop
  | .atom a => v a
  | .neg p => ¬p.Holds v
  | .conj p q => p.Holds v ∧ q.Holds v
  | .disj p q => p.Holds v ∨ q.Holds v
  | .implies p q => p.Holds v → q.Holds v
  | .all xs p => ∀ x ∈ xs, (p x).Holds v
  | .someOf xs p => ∃ x ∈ xs, (p x).Holds v

def Gate.every (xs : List β) (p : β → Gate α) : Gate α :=
  xs.foldr (fun x g => .conj (p x) g) .top

def Gate.anyOf (xs : List β) (p : β → Gate α) : Gate α :=
  xs.foldr (fun x g => .disj (p x) g) .bot

def Formula.compile : Formula α → Gate α
  | .atom a => .atom a
  | .neg p => .neg p.compile
  | .conj p q => .conj p.compile q.compile
  | .disj p q => .disj p.compile q.compile
  | .implies p q => .disj (.neg p.compile) q.compile
  | .all xs p => .every xs (fun x => (p x).compile)
  | .someOf xs p => .anyOf xs (fun x => (p x).compile)

theorem Gate.every_iff (v : α → Bool) (p : β → Gate α) (xs : List β) :
    (every xs p).eval v = true ↔ ∀ x ∈ xs, (p x).eval v = true := by
  induction xs with
  | nil => simp [every,eval]
  | cons a xs ih =>
    change (conj (p a) (every xs p)).eval v = true ↔ _
    simp [eval,ih]

theorem Gate.anyOf_iff (v : α → Bool) (p : β → Gate α) (xs : List β) :
    (anyOf xs p).eval v = true ↔ ∃ x ∈ xs, (p x).eval v = true := by
  induction xs with
  | nil => simp [anyOf,eval]
  | cons a xs ih =>
    change (disj (p a) (anyOf xs p)).eval v = true ↔ _
    simp [eval,ih]

def reflectVal (v : α → Bool) (a : α) := v a = true

theorem Formula.compile_iff (v : α → Bool) (p : Formula α) :
    p.compile.eval v = true ↔ p.Holds (reflectVal v) := by
  induction p with
  | atom a => rfl
  | neg p ih => simp only [compile,Gate.eval,Bool.not_eq_true',Holds,← ih,Bool.not_eq_true]
  | conj p q hp hq => simp [compile,Gate.eval,Holds,hp,hq]
  | disj p q hp hq => simp [compile,Gate.eval,Holds,hp,hq]
  | implies p q hp hq =>
    simp only [compile,Gate.eval,Bool.or_eq_true,Bool.not_eq_true',Holds,← hp,← hq]
    cases p.compile.eval v <;> simp
  | all xs p ih => simp [compile,Gate.every_iff,Holds,ih]
  | someOf xs p ih => simp [compile,Gate.anyOf_iff,Holds,ih]

/-- 每个命题解释都可扩展为求值赋值，且每个通过的赋值都投影为命题模型。 -/
theorem Formula.exact_projection (p : Formula α) :
    ExactProjection (fun w => p.Holds w) (fun v => p.compile.eval v = true) reflectVal := by
  classical
  intro w
  constructor
  · intro h
    let v := fun a => decide (w a)
    have eq : reflectVal v = w := by funext a; simp [reflectVal,v]
    exact ⟨v,(compile_iff v p).mpr (eq.symm ▸ h),eq⟩
  · rintro ⟨v,h,rfl⟩
    exact (compile_iff v p).mp h

end MedicalHarness.Global
