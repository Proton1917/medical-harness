import MedicalHarness.Unified.LayerCosts.Cases.TrioData
import MedicalHarness.Unified.LayerCosts.Cases.LinkBase

namespace MedicalHarness.Unified.LayerCosts.Trio

/-- 末项 127195 是已另计的双列位置，和 409 个试验中的 27195 分开。 -/
def quota : List Nat := [25235,25236,25318,25320,25382,26499,27194,27195,27196,27197,28066,127195]
def menu : List (List Nat) := [quota,quota,quota,[28065,28066],[25235,25382]]

end MedicalHarness.Unified.LayerCosts.Trio
