import MedicalHarness.Export.Yangming
import MedicalHarness.Export.Temporal
import MedicalHarness.Export.Prevention
import MedicalHarness.Export.Exceptions
import MedicalHarness.Export.MateriaMedica
import MedicalHarness.Studies

/-! 统一的数据入口。原文段落和模型分开，药文随条目给出。 -/
namespace MedicalHarness.Export
open Json

def document (corpus : Sources.Corpus) (review : Json) : Json :=
  obj [("schema_version", num 3), ("research",review),
    ("passages", rows (corpus.excerpts.map fun p =>
      obj [("source", source p.cite), ("text", str p.text)])),
    ("topics", obj [
      ("yangming", Yangming.data),
      ("temporal", Temporal.data),
      ("prevention", Prevention.data),
      ("exceptions", Exceptions.data),
      ("materia_medica", MateriaMedica.data corpus.drugs)])]

def renderV3 : IO String := do
  let corpus ← Sources.load
  let idx ← Inventory.load
  IO.ofExcept (idx.checkLegacy corpus)
  let review ← IO.ofExcept (Review.encode idx Studies.groups (← SemanticRecords.readFiles idx))
  return (document corpus review).encoded ++ "\n"

/-- 原四个字段按版本 3 的生成过程逐字保留。候选组织器只读本次结果和源码，
    不读已有的正式 JSON；候选模型另由独立读回程序与 Lean 检查。 -/
def render : IO String := do
  let base ← renderV3
  let extra ← IO.Process.run { cmd := "python3", args := #["-B","tools/global_export.py"] } (some base)
  unless base.endsWith "}\n" && extra.startsWith "{" && extra.endsWith "}" do
    throw (IO.userError "全局数学层没有返回完整对象")
  return (base.dropEnd 2).toString ++ ",\n\"global\":" ++ extra ++ "}\n"

end MedicalHarness.Export
