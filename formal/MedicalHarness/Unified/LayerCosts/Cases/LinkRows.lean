import MedicalHarness.Unified.LayerCosts.Cases.LinkMain
import MedicalHarness.Unified.LayerCosts.Cases.RowSlots

namespace MedicalHarness.Unified.LayerCosts.Link
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope Scope.Finite
open Eleven

variable {B : Type} {rs xs : List (Rule B)} {hidden : Val B → Prop} {r : Rule B}

private def rowsWitness : List Terms := [
  [-36156,-33834,-33833,-24082,-2971,-2436,721,1469,2437,2438,2444,2445,2503,3515,3848,6434,6917,7507,16561,16562,17067,17898,23173,23639,27664,28660,31898,31900,33774,33785,33825,33826,33827,33828,33829,33830,33831,33832,33836,33837,33957,33966,34810,34927,34973,35028,35114,35215,35219,35220,35221,35505,35506,35523,35524,35600,35651,35745,35863,35864,35865,35971,35979,36008,36032,36033,36034,36062,36130,36131,36132,36133,36135,36136,36155,36175,36206,36207,36365,36475,36476,36486,36488,36489,36490,36492,36518,36519,36523,36524,36526,36612,36629,37001,37184,37639,37738,37739,38031,38032,38033,38034,38278,38318,38389,38416,38417,38418,38419,38489,38492,38493,38494,38498,38503,38602,38619,38719,38720,38721,38722,38808,38857,39199,39200,39483,39484,40295,40307,40696,43505,43506,45640,46108,48727,49491,49492,49494,49496,53140,53211,55110,55126,55777,55778,55780,55784,55791,56727,56795,56796,56797,56800,56802,57599,57604,57606,57607,57608,58183,58215,58217,62136,62139],
  [-24082,-2436,-721,1469,2437,2438,2503,3289,3515,5316,7507,16562,17067,26891,27664,28660,33785,33806,33836,33854,34120,34667,34810,34927,34973,35215,35221,35523,35524,35651,35713,35714,35863,35906,35971,36032,36130,36132,36133,36207,36629,37738,37739,38031,38032,38034,38278,38389,38489,38492,38493,38494,38498,38503,38619,38808,38868,39483,39484,40295,40307,40696,43505,43506,53140,55110,55126],
  [-38446,-35099,-24082,721,1469,2503,3965,5533,24128,27664,31900,33715,33785,33836,33966,34667,34810,35114,35508,35651,35971,36207,37037,38031,38162,38164,38489,38492,38493,38494,38503,38619,38626,38633,40696],
  [-38446,-35099,-6434,1469,2445,3289,3848,16561,16562,23639,26891,27664,33836,33957,34927,35114,35523,35651,35863,35864,35865,35971,36207,37184,37777,38031,38492,38493,38494,38619,45640,48727,49219,49490,49491,49492,49494,49496,49685,53140,53211,55777,55778,55780,55784,55791,57599,57604,57606,57607,57608,62136,62139,62141],
  [-36156,-33834,-33833,-24082,-2971,721,2503,3289,6434,6917,16562,17898,26891,31900,33774,33825,33826,33827,33828,33829,33830,33831,33832,33837,33966,34667,34927,34973,35028,35219,35220,35221,35505,35523,35600,35651,35713,35745,35863,35979,36062,36155,36175,36475,36476,36486,36488,36489,36490,36492,36518,36519,36523,36524,36526,36612,37001,38031,38032,38033,38034,38162,38278,38285,38416,38417,38418,38419,38489,38498,38719,38720,38721,38722,38808,38857,39199,39200,53140,53420,56727,56795,56796,56797,56800,56802,58183,58215,58217],
  [-38446,-35099,721,1469,3289,16562,31900,33966,34667,35114,35508,35523,35651,35863,38031,38066,38162,38164,53140],
  [-24082,-6434,2445,2503,3848,12779,16561,23639,28660,33785,33957,34810,35651,37184,37777,38489,38503,48727,49219,49490,49685,53211,57599,57604,57606,57607,57608,62136,62139,62141],
  [1469,2503,24128,33715,37037,38162,38626,38633],
  [1469,38162,38623,38624,40696]]

set_option maxHeartbeats 20000000 in
private theorem verified : rowsWitness.all fast = true := by decide +kernel

private def misses (v : Data) (w : Terms) :=
  rowsWitness.any fun u =>
    subset v.d u && subset w u && !(u.contains v.h && u.contains v.k)

private def avoid (p : M409.Point) (v : Data) : Bool :=
  if p.head = 0 then p.key != 0 && subset p.w (p.key::p.off) && misses v p.off && misses v [p.key]
  else misses v p.top

private def rowScan (j : Nat) :=
  (List.finRange 10).all fun i =>
    let p := M409.row j
    let v := row i
    !(plausible p v.arm) || ((menu i).contains j && j != 31405) || avoid p v

private def sideScan (i : Fin 10) :=
  let v := (row i).arm
  Private20.far v.model && check rowsWitness v plate &&
  (Seven.entries.all fun u => (u.id == 31405 && (menu i).contains 31405) ||
     u.arms.all (check rowsWitness v)) &&
  (configs.all fun cfg => forAll (fun arm ids =>
     (i == 2 && ids.contains 27331) || check rowsWitness v arm) cfg.1 cfg.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem rowsChecked : M409.ids.all rowScan = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem sideChecked : (List.finRange 10).all sideScan = true := by decide +kernel


private theorem avoid_ok {p : M409.Point} {v : Data}
    (paid : p.Paid rs r) (fits : Fits rs v r) (no : avoid p v) : False := by
  obtain ⟨z,hz,strong⟩ := fits.2
  have stop (xs : Terms) (miss : misses v xs) (used : ∀ u, sub (val xs) u → ext rs u z) :
      False := by
    obtain ⟨u,hu,test⟩ := List.any_eq_true.mp miss
    simp only [Bool.and_eq_true,subset,List.all_eq_true,List.contains_iff_mem,
      Bool.not_eq_true',Bool.eq_false_iff] at test
    have pair := strong _ (fast_all verified _ hu) test.1.1 (used _ test.1.2)
    exact test.2 (Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr pair.1,
      List.contains_iff_mem.mpr pair.2⟩)
  unfold avoid at no
  split at no
  · simp only [Bool.and_eq_true,bne_iff_ne,subset,List.all_eq_true,List.contains_iff_mem] at no
    cases z with
    | inl x =>
      rcases List.mem_cons.mp (no.1.1.2 x (paid.pays.1.1 x hz)) with eq|mem
      · exact stop _ no.2 fun u le => le x (List.mem_singleton.mpr eq)
      · exact stop _ no.1.2 fun u le => le x mem
    | inr y => exact stop _ no.1.2 fun u le => h_mono _ le y (paid.off_on no.1.1.1 y hz)
  · rename_i h
    have insert : p.probe.insert = some p.head := by simp [M409.Point.probe,h]
    apply stop _ no
    intro u le
    cases z with
    | inl x => exact le x (.tail _ (paid.pays.1.1 x hz))
    | inr y =>
      have inc : sub (put p.probe.point p.head) u := by
        rintro x (hx|rfl)
        · exact le x (.tail _ hx)
        · exact le _ (.head _)
      exact h_mono _ inc y (paid.pays.2 _ insert y hz)

theorem old_rows (e : Exact rs source Replay.consistent hidden)
    (m : M409.Assignment rs) (r0 : Rule B) : Eleven.Limited m r0 m.list := by
  intro i t mem fit
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
  have test := List.all_eq_true.mp (List.all_eq_true.mp rowsChecked j hj) i
    (List.mem_finRange i)
  have yes := overlap_possible e (m.paid j hj) fit.1
  simp only [yes,Bool.not_true,Bool.false_or,Bool.or_eq_true,Bool.and_eq_true,
    List.contains_iff_mem,bne_iff_ne] at test
  rcases test with ⟨inMenu,ne⟩|bad
  · exact ⟨j,inMenu,if_neg ne⟩
  · exact (avoid_ok (m.paid j hj) fit bad).elim

theorem row_side (i : Fin 10) :
    Private20.Far (row i).arm.range.model ∧
    Excludes source (row i).arm.range plate.range ∧
    (∀ u ∈ Seven.entries, (u.id=31405 ∧ 31405 ∈ menu i) ∨
      ∀ a ∈ u.arms, Excludes source (row i).arm.range a.range) ∧
    ∀ cfg ∈ configs, ∀ a j, (a,j) ∈ cfg.1.zipIdx →
      (i=2 ∧ 27331 ∈ cfg.2[j]?.getD []) ∨ Excludes source (row i).arm.range a.range := by
  have test := List.all_eq_true.mp sideChecked i (List.mem_finRange i)
  simp only [sideScan,forAll,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    beq_iff_eq,List.contains_iff_mem] at test
  refine ⟨Private20.far_ok test.1.1.1,check_ok (fast_all verified) test.1.1.2,?_,?_⟩
  · intro u hu
    exact (test.1.2 u hu).imp_right (fun k a ha => check_ok (fast_all verified) (k a ha))
  intro cfg hc a j m
  exact (test.2 cfg hc (a,j) m).imp_right (check_ok (fast_all verified))

end MedicalHarness.Unified.LayerCosts.Link
