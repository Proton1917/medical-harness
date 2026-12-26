import MedicalHarness.Studies.WBPassagesOrigin
import MedicalHarness.Studies.WBPassagesUpper
import MedicalHarness.Studies.WBPassagesAutumn
import MedicalHarness.Studies.WBPassagesMiddle
import MedicalHarness.Studies.WBPassagesLower
import MedicalHarness.Studies.WBPassagesRecovery
import MedicalHarness.Studies.WBPassagesClosing

/-! 原有批次中短引未含的按语、方论和个案。原文整段可回读，证明只覆盖明列读法。 -/
namespace MedicalHarness.Studies.WBPassages
open MedicalHarness.Research

def findings : List Finding :=
  WBPassagesOrigin.findings ++
  WBPassagesUpper.findings ++
  WBPassagesAutumn.findings ++
  WBPassagesMiddle.findings ++
  WBPassagesLower.findings ++
  WBPassagesRecovery.findings ++
  WBPassagesClosing.findings

end MedicalHarness.Studies.WBPassages
