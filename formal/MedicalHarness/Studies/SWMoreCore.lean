import MedicalHarness.Studies.SWCore

/-! 补读时每表只在一个解释范围内应用。问答、设喻、校语与未裁读法只列出处及角色。 -/
namespace MedicalHarness.Studies.SWMoreCore
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.SWCore

/-- 逐条核对时使用原表的同一行及其实际条件；新增观察不得削弱原先的正推。 -/
def Supports (table : List Rule) :=
  ∀ r ∈ table, ∀ obs, r.needs ⊆ obs → ∀ m, Valid table obs m → m r.gives

theorem everyRow (t : List Rule) : Supports t :=
  fun r hr _ h _ hm => hm r hr (fun _ hx => h hx)

def Test (t : List Rule) (full contrast : List Fact) (goal : Fact) :=
  (∀ m, Valid t full m → m goal) ∧ OpenAt t contrast goal

theorem test {t : List Rule} {full contrast : List Fact} {goal : Fact}
    (pos : goal ∈ run t full) (neg : goal ∉ run t contrast) : Test t full contrast goal :=
  ⟨entails.mpr pos, undecided neg⟩

def describe (t : List Rule) (cases : List (List Fact)) (notes : List (Nat × String)) :=
  Json.obj [("条件与对照",records t cases), ("问答与存疑",Json.array (notes.map fun x =>
    Json.obj [("行",Json.num x.1),("用途或保留意见",Json.str x.2)]))]

end MedicalHarness.Studies.SWMoreCore
