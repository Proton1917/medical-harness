import MedicalHarness.Studies.NJ53
import MedicalHarness.Global.Semantics.Theory

/-! 五十三难设例与传法称名分开。十四难的脉数不由未知单位或语气字推定。 -/
namespace MedicalHarness.Global.Books.NJ.Original
open MedicalHarness.Studies

def explicit := NJ53.walk NJ53.overcomes "心" 5
def seventh := NJ53.walk NJ53.overcomes "心" 6
def sevenSteps := NJ53.walk NJ53.overcomes "心" 7

theorem example_path :
    explicit = ["心","肺","肝","脾","肾","心"] ∧
    explicit.length = 6 ∧ NJ53.overcomes.length = 5 ∧
    seventh = explicit ++ ["肺"] ∧ seventh.length = 7 ∧
    sevenSteps = seventh ++ ["肝"] ∧ sevenSteps.length = 8 := by decide

/-- 同一明列前缀既能在返心时停止，也能继续；称名中的七不规定选择哪一种。 -/
def continuation (path : List String) :=
  ∃ n, 5 ≤ n ∧ path = NJ53.walk NJ53.overcomes "心" n ∧ path.take 6 = explicit

theorem open_end :
    Underdetermined continuation (fun path => path.length = 7) ∧
    continuation sevenSteps := by
  refine ⟨⟨⟨seventh,⟨6,by decide,rfl,by decide⟩,by decide⟩,
      ⟨explicit,⟨5,by decide,rfl,by decide⟩,by decide⟩⟩,⟨7,by decide,rfl,by decide⟩⟩

theorem count_iff (n : Nat) : n+1 = 7 ↔ n = 6 := by omega

/-- 「四乎一至」读作四呼一至时单位才是呼。未知计数对象不作肯定，也不作反证。 -/
def decodes {α : Type} (unit : Option α) (breath : α) : Prop := unit = some breath

theorem unit_needed {α : Type} (breath : α) :
    decodes (some breath) breath ∧ ¬decodes none breath :=
  ⟨rfl,by simp [decodes]⟩

end MedicalHarness.Global.Books.NJ.Original
