import MedicalHarness.Export.Json

/-! 跨分书共用的研究记录。原词逐字核对，读法、问题和结果用简体。 -/
namespace MedicalHarness.Research
open MedicalHarness.Export

structure Quote where
  batch : String
  line : Nat
  fragment : String
  deriving Repr, DecidableEq

inductive Outcome where
  | proved | refuted | insufficient | conflict | pending
  deriving Repr, DecidableEq

def Outcome.label : Outcome → String
  | .proved => "已证明"
  | .refuted => "已反驳"
  | .insufficient => "前提不足"
  | .conflict => "前提矛盾"
  | .pending => "验证未完成"

structure Finding where
  id : String
  question : String
  evidence : List Quote
  premises : List String
  result : String
  status : Outcome
  proofs : List Lean.Name
  data : Json

end MedicalHarness.Research
