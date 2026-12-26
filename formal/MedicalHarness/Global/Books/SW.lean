import MedicalHarness.Global.Books.SW.Correspondence
import MedicalHarness.Global.Books.SW.Tables
import MedicalHarness.Global.Books.SW.Seasons
import MedicalHarness.Studies.X19

/-! 《素问》分书模型。证据行只用于回查，赋值按经名、病程、时点或所论之事共享。 -/
namespace MedicalHarness.Global.Books.SW
open MedicalHarness.Studies

/-- 血气形志的“多”记真，“少”记假。只解析旧表已经规范化的两分量。 -/
def amount (channel : String) : Option (Bool × Bool) :=
  match X19.value X19.suwen channel with
  | some "多血少气" => some (true, false)
  | some "少血多气" => some (false, true)
  | some "多血多气" => some (true, true)
  | _ => none

def wording (x : Bool × Bool) : String :=
  (if x.1 then "多血" else "少血") ++ (if x.2 then "多气" else "少气")

theorem components_iff (x y : Bool × Bool) : wording x = wording y ↔ x = y := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem amount_source (alt : Bool) :
    ∀ r ∈ X19.compare alt, (amount r.1).map wording = some r.2.1 := by
  rw [(X19.from_tables alt).2.2.2.2.2]
  cases alt <;> decide

/-- 选择同值范围时，沿用同一个素问赋值，连未要求对齐的经也仍满足本表。 -/
def Aligned (alt : Bool) (keep : String → Prop) :=
  ∀ r ∈ X19.compare alt, keep r.1 →
    (amount r.1).map wording = some r.2.2.1 ∧ (amount r.1).map wording = some r.2.2.2

theorem alignment_projection (alt : Bool) (keep : String → Prop) :
    Aligned alt keep ↔ X19.common (X19.compare alt) keep := by
  constructor
  · intro h
    refine ⟨fun s => ((amount s).map wording).getD "", ?_⟩
    intro r hr selected
    obtain ⟨b,c⟩ := h r hr selected
    exact ⟨congrArg (·.getD "") (amount_source alt r hr),
           congrArg (·.getD "") b, congrArg (·.getD "") c⟩
  · rintro ⟨_,h⟩ r hr selected
    obtain ⟨a,b,c⟩ := h r hr selected
    rw [amount_source alt r hr, ← a, ← b, ← c]
    exact ⟨rfl,rfl⟩

theorem alignment_iff (alt : Bool) (keep : String → Prop) :
    Aligned alt keep ↔ ¬keep "厥阴" ∧ ¬keep "太阴" ∧ (alt = true → ¬keep "少阴") :=
  (alignment_projection alt keep).trans (X19.subset_iff alt keep)

theorem changing_scope :
    Aligned false (· = "少阴") ∧ ¬Aligned true (· = "少阴") ∧
    (∀ alt, Aligned alt (· = "太阳") ∧ ¬Aligned alt (fun _ => True)) := by
  simp [alignment_iff]

end MedicalHarness.Global.Books.SW
