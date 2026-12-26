import MedicalHarness.Studies.SHFormulaCore
import MedicalHarness.Studies.WBCore
import MedicalHarness.Display

/-! 分开实列的药味、后续增删、方后操作和复引。药名照录，以原位置区别同名方。 -/
namespace MedicalHarness.Studies.WBMoreCore
open MedicalHarness.Display MedicalHarness.Export MedicalHarness.Research MedicalHarness.Studies.SHFormula

/-- 一项原量可包含多个不同量纲。分子、分母均保留，不折算古今单位。 -/
structure Part where
  unit : String
  numerator : Nat
  denominator : Nat

structure Entry where
  line : Nat
  drug : Drug
  amount : Option String
  parts : List Part
  removed : Bool

def item (n : Nat) (term wording : String) (amount : Option String)
    (parts : List Part) (removed := false) : Entry :=
  ⟨n,⟨term,simplified term,wording⟩,amount,parts,removed⟩

structure Recipe where
  heading : Nat
  title : String
  entries : List Entry
  directions : List (Nat × String)

def names (r : Recipe) := r.entries.map (·.drug.raw)
def unquantified (r : Recipe) := r.entries.filter (·.amount.isNone)
def retained (r : Recipe) := (r.entries.filter (!·.removed)).map (·.drug.raw)

def coherent (x : Entry) := x.amount.isNone == x.parts.isEmpty &&
  x.parts.all (fun p => p.numerator > 0 && p.denominator > 0)

def wellFormed (r : Recipe) :=
  !r.entries.isEmpty && decide (names r).Nodup && r.entries.all coherent

def rosterCheck (rs : List Recipe) :=
  decide (rs.map (·.heading)).Nodup && rs.all wellFormed

theorem each_recipe {rs : List Recipe} (good : rosterCheck rs = true) {r : Recipe} (mem : r ∈ rs) :
    r.entries ≠ [] ∧ (names r).Nodup ∧ ∀ x ∈ r.entries, coherent x = true := by
  simp only [rosterCheck, Bool.and_eq_true] at good
  have one := List.all_eq_true.mp good.2 r mem
  simpa [wellFormed, and_assoc] using one

theorem no_invented_amount {r : Recipe} {x : Entry} (ok : wellFormed r = true)
    (h : x ∈ unquantified r) : x.parts = [] := by
  obtain ⟨member,missing⟩ := List.mem_filter.mp h
  simp only [wellFormed, Bool.and_eq_true] at ok
  have test := List.all_eq_true.mp ok.2 x member
  simp only [coherent, Bool.and_eq_true] at test
  simpa [missing] using test.1

theorem kept_iff (r : Recipe) (term : String) :
    term ∈ retained r ↔ ∃ e ∈ r.entries, e.removed = false ∧ e.drug.raw = term := by
  simp [retained, and_assoc]

/-- 删除一味即破坏给定数目。只有明确的经文总数才作为明文计数。 -/
theorem missing_one (r : Recipe) (n : Nat) (count : r.entries.length = n)
    (pos : 0 < n) : r.entries.tail.length ≠ n := by
  simp only [List.length_tail, count]
  omega

def entryJson (x : Entry) := Json.obj [
  ("line",.num x.line), ("raw",.str x.drug.raw), ("display",.str x.drug.display),
  ("wording",.str x.drug.wording), ("amount",.optional .str x.amount),
  ("removed",.flag x.removed), ("parts",.array (x.parts.map fun p =>
    .obj [("unit",.str p.unit),("numerator",.num p.numerator), ("denominator",.num p.denominator)]))]

def recipeJson (r : Recipe) := Json.obj [
  ("heading_line",.num r.heading), ("title",.str r.title), ("display",.str (simplified r.title)),
  ("listed_count",.num r.entries.length), ("unknown_count",.num (unquantified r).length),
  ("entries",.array (r.entries.map entryJson)), ("retained",.strings (retained r)),
  ("directions",.array (r.directions.map fun (n,t) => .obj [("line",.num n),("wording",.str t)]))]

def validDirections (r : Recipe) :=
  r.directions.all fun p => decide (r.heading < p.1)

def tables (rs : List Recipe) := Json.rows (rs.map recipeJson)

end MedicalHarness.Studies.WBMoreCore
