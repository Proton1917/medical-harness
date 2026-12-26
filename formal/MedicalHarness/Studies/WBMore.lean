import MedicalHarness.Studies.WBMoreRecipes1
import MedicalHarness.Studies.WBMoreRecipes2
import MedicalHarness.Studies.WBMoreRecipes3
import MedicalHarness.Studies.WBMoreChanges
import MedicalHarness.Studies.WBMoreLinks
import MedicalHarness.Studies.WBMoreNotes1
import MedicalHarness.Studies.WBMoreNotes2
import MedicalHarness.Studies.WBMoreNotes3
import MedicalHarness.Studies.WBMoreNotes4
import MedicalHarness.Studies.WBMoreCases
import MedicalHarness.Studies.WBMoreReadings
import MedicalHarness.Studies.WBMoreMechanisms

/-! 按原批号汇总方药、复引、方论和治验。局部条件的证明不推及整段其余判断。 -/
namespace MedicalHarness.Studies.WBMore
open MedicalHarness.Research

def findings : List Finding :=
  WBMoreRecipes1.findings ++
  WBMoreRecipes2.findings ++
  WBMoreRecipes3.findings ++
  WBMoreChanges.findings ++
  WBMoreLinks.findings ++
  WBMoreNotes1.findings ++
  WBMoreNotes2.findings ++
  WBMoreNotes3.findings ++
  WBMoreNotes4.findings ++
  WBMoreCases.findings ++
  WBMoreReadings.findings ++
  WBMoreMechanisms.findings

end MedicalHarness.Studies.WBMore
