import Std

namespace MedicalHarness.Global

/-- 有限展开后的布尔表达式。重复的原子共用一个解释。 -/
inductive Gate (α : Type) where
  | atom (a : α)
  | top
  | bot
  | neg (p : Gate α)
  | conj (p q : Gate α)
  | disj (p q : Gate α)
  deriving Repr, DecidableEq

def Gate.eval {α : Type} (v : α → Bool) : Gate α → Bool
  | .atom a => v a
  | .top => true
  | .bot => false
  | .neg p => !p.eval v
  | .conj p q => p.eval v && q.eval v
  | .disj p q => p.eval v || q.eval v

end MedicalHarness.Global
