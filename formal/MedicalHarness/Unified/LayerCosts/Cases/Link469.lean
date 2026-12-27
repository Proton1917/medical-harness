import MedicalHarness.Unified.LayerCosts.Cases.AlphaRoute
import MedicalHarness.Unified.LayerCosts.Cases.CrossBudget
import MedicalHarness.Unified.LayerCosts.Cases.TripleRange

/-! 对同一份实现依次选取真实律，各组共享同一批普通点和双列位置。 -/
namespace MedicalHarness.Unified.LayerCosts.Link
open Global Irredundance Irredundance.Factor Scope Scope.Finite

/-- 逐份保留 551 条余表的有号可见赋值，任意等价隐扩充至少有 469 条律。
    只使用精确投影的条件，不要求候选的隐项或层次与现成构造相同。 -/
theorem lower469 {B : Type} {rs : List (Rule B)} {hidden : Val B → Prop}
    (e : Exact rs source Replay.consistent hidden) : 469 ≤ rs.length := by
  obtain ⟨m⟩ := M409.build e
  obtain ⟨ac,nd,mem,old,size,used⟩ := Alpha.eight_actual e m
  -- 409 个普通点，甲丙 8、乙 6、双列 7、私有入口 20。只收取不同的实际律。
  obtain ⟨kept,take,base,pair,all,tracks⟩ :=
    assemble e m (show Taken rs ac 8 from ⟨nd,mem,size⟩) old used
  have choice : ∃ t ∉ kept, Cross rs t ∧
      ∀ gate peer, Tracks rs [t] (label m gate peer) := by
    rcases cross_bridge e pair all with budget|⟨t,fresh,pay,gives⟩
    · exact cross_fresh e m budget
    exact ⟨t,fresh,⟨Eleven.crossR,by simp [Eleven.crossArms],pay⟩,cross_out gives m⟩
  -- 共同入口与双结论的九个位置一并保留，供三路核对。
  obtain ⟨t,fresh,pay,extra⟩ := choice
  obtain ⟨next,peer,ten,no,prior,limits⟩ :=
    add_ten e base pair all tracks fresh pay extra
  obtain ⟨u,inside,new,charge⟩ := Triple.gain e pair prior
  have before := ten.more inside new
  have share := limits.add (three_tracks e m (take pairGate) peer charge)
  -- 末五组在同一份 461 条以上的已计名单上，分别另取 2、1、2、2、1 条。
  have final := phases e m (take pairGate) peer no share before.unique before.member
  exact Nat.le_trans (Nat.add_le_add_right before.size 8) final

end MedicalHarness.Unified.LayerCosts.Link
