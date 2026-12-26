import MedicalHarness.Evidence

/-!
《灵枢》补编。每张表是一段问答中的局部读法。行内列条件和判断角色，
右列对照替换一个条件，其余固定。对照项是研究设例，绝不回填经文。
实例在同表的全部规则下验算，允许其他行同时触发，未记不作否定。
-/
namespace MedicalHarness.Studies.LSMore
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Evidence

/-- 同名文本在不同判断角色下不替换，尤其区分所宜、所禁与实际观察。 -/
abbrev Judgment := String × String

structure Case where
  line : Nat
  given : List String
  focus : String
  contrast : String
  result : Judgment

def Case.full (c : Case) := c.focus :: c.given
def Case.changed (c : Case) := c.contrast :: c.given
def Case.rule (c : Case) : Rule String Judgment := ⟨c.full,c.result⟩
def answers (rows : List Case) (facts : List String) := derive (rows.map Case.rule) facts

def audited (rows : List Case) := rows.all fun c =>
  decide (c.result ∈ answers rows c.full) && decide (c.result ∉ answers rows c.changed)

/-- 本组每一种输入有相容见证，不把“有此规则”误作有人实际照做。 -/
theorem consistent (rows : List Case) (facts : List String) :
    Valid (rows.map Case.rule) facts (· ∈ answers rows facts) := witness _ _

theorem checked {rows : List Case} (ok : audited rows = true)
    {c : Case} (mem : c ∈ rows) :
    (∀ m, Valid (rows.map Case.rule) c.full m → m c.result) ∧
    (∃ m n, Valid (rows.map Case.rule) c.changed m ∧ Valid (rows.map Case.rule) c.changed n ∧
      m c.result ∧ ¬n c.result ∧ ∀ x, x ≠ c.result → (m x ↔ n x)) := by
  obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok c mem)
  exact ⟨(derives_iff _ _ _).mp (of_decide_eq_true yes),
    no_derivation_open (of_decide_eq_true no)⟩

/-- 如果另一行可在对照条件下独立给出同一判断，局部依赖检验必须拒绝。 -/
theorem competing_rule {rows : List Case} {c other : Case} (left : c ∈ rows)
    (right : other ∈ rows) (same : other.result = c.result)
    (enough : Supported other.rule c.changed) : audited rows ≠ true := by
  intro ok
  obtain ⟨_,n,_,hn,_,bad,_⟩ := (checked ok left).2
  apply bad
  rw [← same]
  exact hn _ (List.mem_map.mpr ⟨_,right,rfl⟩) enough

def encodeJudgment (x : Judgment) : Json := .obj [("role",.str x.1),("statement",.str x.2)]

def encode (rows : List Case) : Json :=
  .rows (rows.zipIdx.map fun (c,i) => .obj [
    ("index",.num (i+1)), ("line",.num c.line), ("fixed",.strings c.given),
    ("condition",.str c.focus), ("contrast",.str c.contrast),
    ("conclusion",encodeJudgment c.result),
    ("supported",.array ((answers rows c.full).map encodeJudgment)),
    ("afterChange",.array ((answers rows c.changed).map encodeJudgment))])

end MedicalHarness.Studies.LSMore
