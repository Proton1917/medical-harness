import MedicalHarness.Unified.LayerCosts.Tight
import MedicalHarness.Unified.LayerCosts.ScopeCases

/-! 乙的两套背景只换 36486 与 36490。两套共用各列反模型。 -/
namespace MedicalHarness.Unified.LayerCosts.Beta
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope.Finite

/-- 两套乙行的并。 -/
def betaTop : Terms :=
  [-24082,-2971,721,6434,6917,17898,35505,35745,36062,36475,36476,36486,36488,
   36489,36490,36492,36518,36519,36523,36524,36526,38808,38857,39199,39200,
   56727,56795,56796,56797,56800,56802,58183,58215,58217]

/-- 甲的各行、额外条件的补回模型、丙的首末两行及 27514 的补回模型。 -/
def alphaTop : Terms :=
  [-36156,-33834,-33833,1628,2503,31900,33774,33825,33826,33827,33828,33829,
   33830,33831,33832,33837,33966,34927,34973,35028,35219,35220,35221,35523,
   35600,35651,35979,36155,36175,36612,37001,38031,38032,38033,38034,38278,
   38416,38417,38418,38419,38489,38498,38719,38720,38721,38722,38808,38970,38971]

def threeTop : Terms :=
  [721,2503,3515,7507,23173,33836,34927,34973,35215,35506,36008,36032,36033,
   36034,36130,36131,36132,36133,36135,36136,36365,38032,38034,38278,38602]

def ghTop : Terms :=
  [721,17898,35505,36062,36475,36476,36486,36488,36490,36492,38808,38857,39199,
   39200,56727,56802,58183,58215,58217]

def keys : Terms := [6434,-2971,6917,36489,36524,-24082,39200,35505,56795,56800]
def cols : Terms := [35745,36518,36519,36523,36526,39199,56796,56797,58215,58217]
def guard (b : Bool) : Int := if b then 36490 else 36486
def top (b : Bool) := betaTop.erase (guard (!b))

def row (b : Bool) (i : Int) : Terms :=
  if i ∈ keys then
    [i,guard b,36475,36476,36492,36488,36062,38808,38857,58183,17898,56727,56802] ++
    (if i = 35505 then [721] else []) ++
    (PairBudget.ten.flatMap fun c => if i ∈ c.rows then c.cols else [])
  else []

/-- 反模型去掉本列及其邻行的标志。58215 缺时还须去掉 721。 -/
def reject (y : Int) : Terms :=
  let near := PairBudget.ten.flatMap fun c => if y ∈ c.cols then c.rows else []
  let other := [3515,7507,23173,33836,35215,35506,36008,36032,36033,36034,36130,
    36131,36132,36133,36135,36136,36365,38602]
  alphaTop ++ [36206] ++ (if y = 58215 then [] else other) ++
    (betaTop.filter fun x => x != y && !near.contains x && !(y == 58215 && x == 721))

def data (b : Bool) : Block Int Int where
  row i := val (row b i)
  col := val cols
  reject y := val (reject y)

variable {B : Type} {rs : List (Clause Int B)} {r : Clause Int B}

def Direct (rs : List (Clause Int B)) (r : Clause Int B) :=
  Sum.inl 36486 ∈ r.needs ∧ (∃ i, (data false).start rs r i) ∧
    (r.gives = some (.inl 35745) ∨ ∃ z, r.gives = some (.inr z))

def Paid (rs : List (Clause Int B)) (r : Clause Int B) :=
  (∃ b, TwoContexts.Price (data b) rs r) ∨ Direct rs r

end MedicalHarness.Unified.LayerCosts.Beta
