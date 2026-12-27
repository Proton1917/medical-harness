import MedicalHarness.Unified.LayerCosts.Cases.RowSelection
import MedicalHarness.Unified.LayerCosts.Cases.SingleCross

namespace MedicalHarness.Unified.LayerCosts.Eleven
open Global Global.Joint Irredundance Irredundance.Factor Scope Scope.Finite

def pairArms (i j : Fin 10) : List Arm := [(row i).arm,(row j).arm]
def oneArm (i : Fin 10) : List Arm := [(row i).arm]
def lineGroups : List (List Arm) := [
  pairArms 0 1,oneArm 2,oneArm 3,oneArm 4,oneArm 5,pairArms 6 7,oneArm 8,oneArm 9]

private def witnesses : List Terms := [
  [-6434,1469,3289,3530,16562,23872,27664,33836,33854,35114,35523,35651,35863,35971,36207,38031,38492,38493,38494,38497,38619,38743,51399,53140,54772,54773,54777,59979,59980,59981,59985],
  [-24082,-6434,1469,2503,3289,3530,16562,23872,26891,27664,33785,33836,33854,34667,34810,35114,35523,35651,35713,35863,35971,36207,38031,38066,38278,38489,38492,38493,38494,38497,38498,38503,38619,38742,38743,38745,51399,53140,54772,54773,54777,59979,59980,59981,59985],
  [-24082,-6434,1469,2503,3530,27664,33785,33836,34810,35523,35651,35971,36207,38031,38066,38278,38285,38489,38492,38493,38494,38498,38503,38619,38742,38743,38745,51399,53140,53420,54772,54773,54777,59979,59980,59981,59985],
  [-24082,1469,2503,12779,26887,33785,33836,34810,35651,36207,38162,38489,38503,38619],
  [-24082,1469,2503,6933,33836,34810,35651,36207,38162,38489,38503,38619,38622],
  [-24082,1469,2503,34810,35651,37037,38162,38489,38503,38623,38624,40696],
  [-24082,2503,34810,35651,38162,38489,38498,38503,38504]]

set_option maxHeartbeats 4000000 in
private theorem valid : witnesses.all (model laws) = true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem apart : ((crossArms :: lineGroups).map (List.map Arm.range)).Pairwise
    (ApartLists source) :=
  verify_ok (fun v hv => model_ok (List.all_eq_true.mp valid v hv)) (by decide +kernel)

variable {B : Type} {rs : List (Clause Int B)} {hidden : Val B → Prop}

/-- 旧位置对十行的限制。编号与对应的撤项或出口逐一给出，末对共用 31405。 -/
structure Room (rs kept : List (Clause Int B)) (pick : Nat → Clause Int B)
    (gate : Clause Int B) : Prop where
  a : ∀ t ∈ kept, Fits rs (row 0) t → t=pick 25186
  b : ∀ t ∈ kept, Fits rs (row 1) t → t=pick 27114
  c : ∀ t ∈ kept, Fits rs (row 2) t → t=pick 27332
  d : ∀ t ∈ kept, Fits rs (row 3) t → t=pick 38586 ∨ t=pick 38589
  e : ∀ t ∈ kept, Fits rs (row 4) t → t=pick 28615 ∨ t=pick 27762
  f : ∀ t ∈ kept, Fits rs (row 5) t → t=pick 27213 ∨ t=pick 33503
  g : ∀ t ∈ kept, Fits rs (row 6) t → t=pick 31437 ∨ t=gate
  h : ∀ t ∈ kept, Fits rs (row 7) t → t=pick 31438 ∨ t=gate
  i : ∀ t ∈ kept, Fits rs (row 8) t → t=pick 27120 ∨ t=pick 27117
  j : ∀ t ∈ kept, Fits rs (row 9) t → t=pick 28605 ∨ t=pick 26970
  short : ∀ z ∈ ([(3,38589),(4,27762),(5,33503),(8,27117),(9,26970)] :
    List (Fin 10 × Nat)), Sum.inl (row z.1).a ∉ (pick z.2).needs

def chosen (opts : List Arm) (ls : List (Clause Int B)) :
    Group Int B := ⟨opts.map Arm.range,ls,[],ls.length⟩

private theorem one {r : Clause Int B} {kept : List (Clause Int B)} {opts : List Arm}
    (new : r ∉ kept) (fit : ∃ a ∈ opts, Pays source rs a.range r) :
    Certified source rs kept (chosen opts [r]) := by
  refine ⟨by simp [chosen],?_,?_,by simp [chosen]⟩
  · intro t ht
    obtain rfl := List.mem_singleton.mp ht
    obtain ⟨a,ha,w⟩ := fit
    exact ⟨_,List.mem_map.mpr ⟨a,ha,rfl⟩,w⟩
  · intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact fun h => (new h).elim

private theorem duo {u v : Fin 10} {r : Clause Int B}
    (fit : PairFits rs (row u) (row v) r) :
    ∃ a ∈ pairArms u v, Pays source rs a.range r := by
  rcases fit with h|h
  · exact ⟨_,List.mem_cons_self,h.1⟩
  exact ⟨_,.tail _ List.mem_cons_self,h.1⟩

private theorem two {r s : Clause Int B} {kept : List (Clause Int B)}
    (hr : r ∉ kept) (hs : s ∉ kept) (diff : r≠s)
    (m : PairFits rs (row 0) (row 1) r) (n : PairFits rs (row 0) (row 1) s) :
    Certified source rs kept (chosen (pairArms 0 1) [r,s]) := by
  refine ⟨by simp [chosen,diff],?_,?_,by simp [chosen]⟩
  · intro t ht
    have h : PairFits rs (row 0) (row 1) t := by
      rcases List.mem_cons.mp ht with rfl|h
      · exact m
      exact (List.mem_singleton.mp h).symm ▸ n
    obtain ⟨a,ha,w⟩ := duo h
    exact ⟨_,List.mem_map.mpr ⟨a,ha,rfl⟩,w⟩
  · intro t ht old
    rcases List.mem_cons.mp ht with rfl|h
    · exact (hr old).elim
    exact (hs ((List.mem_singleton.mp h) ▸ old)).elim

private theorem oneFit {kept : List (Clause Int B)} {i : Fin 10} {r : Clause Int B}
    (new : r ∉ kept) (fit : Fits rs (row i) r) :
    Certified source rs kept (chosen (oneArm i) [r]) :=
  one new ⟨_,List.mem_cons_self,fit.1⟩

/-- 原表的十行按两行取二、六行各一和末对取一，同一候选导出九个新增位置。 -/
theorem nine (e : Exact rs source Replay.consistent hidden)
    {kept : List (Clause Int B)} {pick : Nat → Clause Int B} {gate : Clause Int B}
    (pool : Room rs kept pick gate) :
    ∃ gs : List (Group Int B), gs.map Group.ranges = lineGroups.map (List.map Arm.range) ∧
      gs.map Group.price = [2,1,1,1,1,1,1,1] ∧
      (∀ g ∈ gs, Certified source rs kept g) ∧ (gs.flatMap Group.actual).length=9 := by
  obtain ⟨r,nr,s,ns,ne,m,n⟩ := double e (row_ok 0) (row_ok 1) (by decide) _ _ pool.a pool.b
  obtain ⟨a,na,ma⟩ := single e (row_ok 2) (pick 27332) (pick 27332)
    (fun t h u => .inl (pool.c t h u)) (.inl rfl)
  obtain ⟨b,nb,mb⟩ := single e (row_ok 3) _ _ pool.d (.inr (pool.short (3,38589) (by decide)))
  obtain ⟨c,nc,mc⟩ := single e (row_ok 4) _ _ pool.e (.inr (pool.short (4,27762) (by decide)))
  obtain ⟨d,nd,md⟩ := single e (row_ok 5) _ _ pool.f (.inr (pool.short (5,33503) (by decide)))
  obtain ⟨u,nu,mu⟩ := shared e (row_ok 6) (row_ok 7) (by decide) _ _ _ pool.g pool.h
  obtain ⟨w,nw,mw⟩ := single e (row_ok 8) _ _ pool.i (.inr (pool.short (8,27117) (by decide)))
  obtain ⟨z,nz,mz⟩ := single e (row_ok 9) _ _ pool.j (.inr (pool.short (9,26970) (by decide)))
  refine ⟨[chosen (pairArms 0 1) [r,s],chosen (oneArm 2) [a],chosen (oneArm 3) [b],
    chosen (oneArm 4) [c],chosen (oneArm 5) [d],chosen (pairArms 6 7) [u],
    chosen (oneArm 8) [w],chosen (oneArm 9) [z]],rfl,rfl,?_,rfl⟩
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact two nr ns ne m n
  · exact oneFit na ma
  · exact oneFit nb mb
  · exact oneFit nc mc
  · exact oneFit nd md
  · exact one nu (duo mu)
  · exact oneFit nw mw
  · exact oneFit nz mz

theorem nine_gain (e : Exact rs source Replay.consistent hidden)
    {kept : List (Clause Int B)} {pick : Nat → Clause Int B} {gate : Clause Int B}
    (pool : Room rs kept pick gate) (nd : kept.Nodup) (before : ∀ r ∈ kept, r ∈ rs) :
    kept.length + 9 ≤ rs.length := by
  obtain ⟨gs,ranges,prices,cert,_⟩ := nine e pool
  have dis : gs.Pairwise (Apart source) := by
    change gs.Pairwise (fun g h => ApartLists source g.ranges h.ranges)
    rw [←List.pairwise_map]
    rw [ranges]
    exact (List.pairwise_cons.mp apart).2
  have lower := Scope.joint e nd before cert dis
  rw [prices] at lower
  exact lower

/-- 同一候选、同一已计名单上，合入 39531、39532、43491 的共同入口。 -/
theorem ten (e : Exact rs source Replay.consistent hidden)
    {kept : List (Clause Int B)} {pick : Nat → Clause Int B} {gate : Clause Int B}
    (pool : Room rs kept pick gate) (cross : CrossBudget rs kept) :
    ∃ gs : List (Group Int B), gs.map Group.ranges =
      (crossArms::lineGroups).map (List.map Arm.range) ∧
      gs.map Group.price = [1,2,1,1,1,1,1,1,1] ∧
      (∀ g ∈ gs, Certified source rs kept g) ∧ (gs.flatMap Group.actual).length=10 := by
  obtain ⟨gs,ranges,prices,cert,len⟩ := nine e pool
  obtain ⟨r,nr,arm⟩ := singleCross e kept cross
  refine ⟨chosen crossArms [r] :: gs,?_,?_,?_,?_⟩
  · rw [List.map_cons,ranges]
    rfl
  · rw [List.map_cons,prices]
    rfl
  · intro g h
    rcases List.mem_cons.mp h with rfl|m
    · exact one nr arm
    exact cert g m
  rw [List.flatMap_cons,List.length_append,len]
  rfl

theorem ten_gain (e : Exact rs source Replay.consistent hidden)
    {kept : List (Clause Int B)} {pick : Nat → Clause Int B} {gate : Clause Int B}
    (pool : Room rs kept pick gate) (cross : CrossBudget rs kept)
    (nd : kept.Nodup) (before : ∀ r ∈ kept, r ∈ rs) :
    kept.length + 10 ≤ rs.length := by
  obtain ⟨gs,ranges,prices,cert,_⟩ := ten e pool cross
  have dis : gs.Pairwise (Apart source) := by
    change gs.Pairwise (fun g h => ApartLists source g.ranges h.ranges)
    rw [←List.pairwise_map,ranges]
    exact apart
  have lower := Scope.joint e nd before cert dis
  rw [prices] at lower
  exact lower

end MedicalHarness.Unified.LayerCosts.Eleven
