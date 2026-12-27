import MedicalHarness.Unified.LayerCosts.ScopeCases

/-! 在同一份有号余表上选取实际律。各组都以五组证书中的范围为准。 -/
namespace MedicalHarness.Unified.LayerCosts.Link
open Global Global.Joint Irredundance Irredundance.Factor Scope Scope.Finite

abbrev Rule (B : Type) := Clause Int B

def top : Terms :=
  [-36156,-33834,-33833,-24082,-2971,721,2503,6434,6917,17898,31900,33774,33825,
   33826,33827,33828,33829,33830,33831,33832,33837,33966,34927,34973,35028,
   35219,35220,35221,35505,35523,35600,35745,35979,36062,36155,36175,36475,
   36476,36486,36488,36489,36490,36492,36518,36519,36523,36524,36526,36612,
   37001,38031,38032,38033,38034,38416,38417,38418,38419,38719,38720,38721,
   38722,38808,38857,39199,39200,56727,56795,56796,56797,56800,56802,58183,58215,58217]

set_option maxHeartbeats 1500000 in
theorem top_valid : source (val top) :=
  model_ok (by decide +kernel : model laws top = true)

def ranges (i : Nat) := (areas[i]?.getD []).map Arm.range

variable {B : Type}

def Entry (rs kept : List (Rule B)) (i n : Nat) :=
  ∃ g : Group Int B, Certified source rs kept g ∧ g.ranges = ranges i ∧ g.price = n

def Limited (rs kept : List (Rule B)) (pick : Nat → Rule B)
    (arms : List (Range Int)) (menu : List (List Nat)) :=
  ∀ j : Nat, ∀ r ∈ kept, ∀ s, arms[j]? = some s → Pays source rs s r →
    ∃ k ∈ (menu[j]?.getD []), pick k = r

def Only (rs kept : List (Rule B)) (pick : Nat → Rule B) (i : Nat)
    (menu : List (List Nat)) :=
  Limited rs kept pick (ranges i) menu

end MedicalHarness.Unified.LayerCosts.Link
