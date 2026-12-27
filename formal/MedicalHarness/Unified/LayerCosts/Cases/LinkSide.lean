import MedicalHarness.Unified.LayerCosts.Cases.LinkGroups
import MedicalHarness.Unified.LayerCosts.Cases.FastSource

namespace MedicalHarness.Unified.LayerCosts.Link
open Global Global.Joint Irredundance Irredundance.Factor Scope Scope.Finite SupportPath

variable {B : Type} {rs xs : List (Rule B)} {hidden : Val B → Prop} {r : Rule B}

private def witnesses : List Terms := [
  [-38446,-36156,-35099,-33834,-33833,-24082,-2971,721,2437,2503,3289,3515,5316,6434,6917,7507,16562,17067,17898,23173,26891,28660,31900,33774,33825,33826,33827,33828,33829,33830,33831,33832,33836,33837,33966,34667,34927,34973,35028,35215,35219,35220,35221,35505,35506,35523,35524,35600,35651,35713,35745,35863,35979,36008,36032,36033,36034,36062,36130,36131,36132,36133,36135,36136,36155,36175,36206,36365,36475,36476,36486,36488,36489,36490,36492,36518,36519,36523,36524,36526,36612,37001,37738,38031,38032,38033,38034,38162,38164,38278,38416,38417,38418,38419,38489,38498,38602,38719,38720,38721,38722,38808,38857,38868,39199,39200,55110,56727,56795,56796,56797,56800,56802,58183,58215,58217],
  [-38446,-35099,-2436,721,2437,2438,2503,7507,16561,17067,28660,31900,33836,33957,33966,34973,35215,35651,36032,36130,36132,36133,36629,37738,37739,37764,38031,38162,38164,38389,38489,39483,39484,40295,40307,40696,43505,43506,45640,48727,49494,55110,55777,55778,55791],
  [-36156,-33834,-33833,-24082,-2971,721,2503,6434,6917,16561,17898,31900,33774,33825,33826,33827,33828,33829,33830,33831,33832,33837,33957,33966,34927,34973,35028,35219,35220,35221,35505,35523,35600,35745,35979,36062,36155,36175,36475,36476,36486,36488,36489,36490,36492,36518,36519,36523,36524,36526,36612,37001,37764,38031,38032,38033,38034,38416,38417,38418,38419,38719,38720,38721,38722,38808,38857,39199,39200,45640,48727,49494,55777,55778,55791,56727,56795,56796,56797,56800,56802,58183,58215,58217]]

set_option maxHeartbeats 12000000 in
private theorem verified : witnesses.all fast = true := by decide +kernel

def plate : Arm := ⟨top,top,none :: top.map some,[],[],[]⟩

def individual (cfg : List Arm × List (List Nat)) (a : Arm) (allowed : List Nat) :=
  Seven.entries.all (fun u => (u.id == 27195 && allowed.contains 127195) ||
    u.arms.all (check witnesses a)) &&
  (cfg.2 == Trio.menu || check witnesses a plate) && Private20.far a.model

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
theorem sides : configs.all (fun q => forAll (individual q) q.1 q.2) = true := by decide +kernel

end MedicalHarness.Unified.LayerCosts.Link

namespace MedicalHarness.Unified.LayerCosts.Link
open Global Global.Joint Irredundance Irredundance.Factor Scope Scope.Finite SupportPath

variable {B : Type} {rs : List (Rule B)} {hidden : Val B → Prop}
variable {r : Rule B} {cfg : List Arm × List (List Nat)} {a : Arm} {j : Nat}

theorem test_sides (hc : cfg ∈ configs) (m : (a,j) ∈ cfg.1.zipIdx) :
    (∀ u ∈ Seven.entries, (u.id = 27195 ∧ 127195 ∈ cfg.2[j]?.getD []) ∨
      ∀ b ∈ u.arms, Excludes source a.range b.range) ∧
    (cfg.2 = Trio.menu ∨ Excludes source a.range plate.range) := by
  have k := List.all_eq_true.mp (List.all_eq_true.mp sides cfg hc) (a,j) m
  change individual cfg a (cfg.2[j]?.getD []) = true at k
  simp only [individual,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_iff_mem,beq_iff_eq] at k
  refine ⟨fun u hu => (k.1.1 u hu).imp_right ?_,k.1.2.imp_right (check_ok (fast_all verified))⟩
  exact fun checked b hb => check_ok (fast_all verified) (checked b hb)

theorem plate_paid (e : Exact rs source Replay.consistent hidden) (mem : r ∈ rs)
    (on : contains (ext rs (val top)) r.needs) : Pays source rs plate.range r := by
  obtain ⟨x,g,hx⟩ := e.model top_valid r mem on
  refine ⟨mem,top_valid,on,(body.mp on).1,⟨x,g,?_,by simp [plate,Arm.range]⟩,
    by simp [plate,Arm.range],by simp [plate,Arm.range]⟩
  cases x with
  | inl y => exact .tail _ (List.mem_map.mpr ⟨y,hx,rfl⟩)
  | inr y => exact List.mem_cons_self

end MedicalHarness.Unified.LayerCosts.Link
