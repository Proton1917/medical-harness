import Std

/-! 只使用 Init、Std。这个小型写入器仅生成本项目用到的 JSON 值。 -/
namespace MedicalHarness.Export

structure Json where
  private mk ::
  encoded : String
  /-- 结构表内引用的实际行号，传给每道题的原文核查。 -/
  sourceLines : List Nat

namespace Json

private def escape (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    if c == '"' then out := out ++ "\\\""
    else if c == '\\' then out := out ++ "\\\\"
    else if c == '\n' then out := out ++ "\\n"
    else if c == '\r' then out := out ++ "\\r"
    else if c == '\t' then out := out ++ "\\t"
    else if c.toNat < 32 then
      let digits := Nat.toDigits 16 c.toNat
      out := out ++ "\\u" ++ String.ofList (List.replicate (4 - digits.length) '0' ++ digits)
    else out := out.push c
  return out.push '"'

def str (s : String) : Json := ⟨escape s, []⟩
def num (n : Nat) : Json := ⟨toString n, []⟩
/-- 纯行号数组中的数字不带字段名，构造时直接记录其来源。 -/
def lineNumber (n : Nat) : Json := ⟨toString n, [n]⟩
def flag (b : Bool) : Json := ⟨toString b, []⟩
def null : Json := ⟨"null", []⟩

def optional (f : α → Json) (x : Option α) : Json := (x.map f).getD null

private def fieldLines (entry : String × Json) : List Nat :=
  let (key, v) := entry
  if ["行","line","clause_line","formula_line","base_line","volume_line","heading_line",
      "earlier_line","later_line","listLine","postLine","contextLine","titleLine","气次原行"].contains key then
    v.encoded.toNat?.toList ++ v.sourceLines
  else v.sourceLines

def obj (fields : List (String × Json)) : Json :=
  ⟨"{" ++ String.intercalate "," (fields.map fun (key, v) => escape key ++ ":" ++ v.encoded) ++ "}",
    fields.flatMap fieldLines⟩

def array (xs : List Json) : Json :=
  ⟨"[" ++ String.intercalate "," (xs.map encoded) ++ "]", xs.flatMap sourceLines⟩

/-- 大表按行排列，便于比较两次导出的差异。 -/
def rows (xs : List Json) : Json :=
  ⟨"[\n" ++ String.intercalate ",\n" (xs.map encoded) ++ "\n]", xs.flatMap sourceLines⟩

def strings (xs : List String) : Json := array (xs.map str)
def proofs (xs : List Lean.Name) : Json := strings (xs.map toString)

/-- 记录中使用原始来源编号，模型和额外解释分别存放。 -/
def assumption (id : String) (sources : List String) (reading : String) : Json :=
  obj [("id", str id), ("sources", strings sources), ("reading", str reading)]

end Json
end MedicalHarness.Export
