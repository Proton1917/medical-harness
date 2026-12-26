import MedicalHarness.Research

namespace MedicalHarness.Studies.SHFormula
open MedicalHarness.Export Json

structure Drug where
  raw : String
  display : String
  wording : String

structure Formula where
  headingLine : Nat
  title : String
  display : String
  count : Nat
  drugs : List Drug
  directions : String

def counts (f : Formula) := f.drugs.length == f.count

theorem countRule (f : Formula) : counts f ↔ f.drugs.length = f.count := by simp [counts]

theorem shortList (f : Formula) (h : counts f) (p : 0 < f.count) :
    ¬counts {f with drugs := f.drugs.tail} := by
  rw [countRule] at h ⊢
  simp [h]; omega

def formulaData (fs : List Formula) := rows <| fs.map fun f =>
  obj [("line",num f.headingLine),("title",str f.title),("display",str f.display),
    ("stated",num f.count),("observed",num f.drugs.length),("matches",flag (counts f)),
    ("ingredients",array (f.drugs.map fun d =>
      obj [("raw",str d.raw),("display",str d.display),("wording",str d.wording)])),
    ("directions",str f.directions)]

end MedicalHarness.Studies.SHFormula
