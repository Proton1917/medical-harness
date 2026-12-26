import MedicalHarness.Research

/-! 《难经》本题内的明文条件表。一个词组只在本表约定的语境中匹配。
未触发只表示本表没有给出这一判断。每次查表只用输入，不把所得再当作输入。 -/
namespace MedicalHarness.Studies.NJCore
open MedicalHarness.Export

abbrev Terms := List String
abbrev Rule := Terms × Terms
abbrev Table := List Rule

def applyTable (rows : Table) (given : Terms) : Terms :=
  rows.flatMap fun r => if r.1 ⊆ given then r.2 else []

def Supported (rows : Table) (given : Terms) (y : String) :=
  ∃ r ∈ rows, r.1 ⊆ given ∧ y ∈ r.2

theorem exact_inputs (rows : Table) (given : Terms) (y : String) :
    y ∈ applyTable rows given ↔ Supported rows given y := by
  simp only [applyTable, List.mem_flatMap, Supported]
  apply exists_congr
  intro r
  by_cases h : r.1 ⊆ given <;> simp [h]

/-- 用有依据的结论集合同时满足所有正向要求，不另加互斥或唯一性。 -/
theorem compatible_table (rows : Table) :
    ∃ rules : Terms → String → Prop, ∀ x y, rules x y ↔ Supported rows x y :=
  ⟨fun x y => y ∈ applyTable rows x, exact_inputs rows⟩

theorem forward {rows : Table} {req out given : Terms} (row : (req, out) ∈ rows)
    (h : req ⊆ given) : out ⊆ applyTable rows given :=
  fun _ hy => (exact_inputs _ _ _).2 ⟨(req, out), row, h, hy⟩

theorem retain {rows : Table} {a b : Terms} (larger : a ⊆ b) :
    applyTable rows a ⊆ applyTable rows b := by
  intro y hy
  obtain ⟨r, hr, sub, hit⟩ := (exact_inputs _ _ _).1 hy
  exact forward hr (List.Subset.trans sub larger) hit

def tableData (rows : Table) (cases : List Terms := []) : Json :=
  Json.obj [("条件表", .array (rows.map fun r =>
    .obj [("条件", .strings r.1), ("判断", .strings r.2)])),
    ("逐例", .array (cases.map fun x =>
    .obj [("输入", .strings x), ("本表可得", .strings (applyTable rows x))]))]

def records (columns : Terms) (rows : List Terms) : Json :=
  Json.obj [("各列", .strings columns), ("逐项", .array (rows.map Json.strings))]

end MedicalHarness.Studies.NJCore
