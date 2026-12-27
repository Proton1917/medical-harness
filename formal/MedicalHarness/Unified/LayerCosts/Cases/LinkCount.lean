import MedicalHarness.Unified.LayerCosts.Cases.LinkBase

/-! 五组在同一份已计名单上各自给出凭证，跨组互斥由 551 条表上的实际比较提供。 -/
namespace MedicalHarness.Unified.LayerCosts.Link
open Global Global.Joint Irredundance Irredundance.Factor Scope Scope.Finite

variable {B : Type} {rs kept : List (Rule B)} {hidden : Val B → Prop}

/-- 已确定的实际律名单，不把相同规则在表中的重复出现算作多个位置。 -/
structure Taken (rs : List (Rule B)) (xs : List (Rule B)) (n : Nat) : Prop where
  unique : xs.Nodup
  member : xs ⊆ rs
  size : n ≤ xs.length

def Separate {X : Type} (a b : List X) := ∀ x ∈ a, x ∉ b

theorem Taken.append {x y : List (Rule B)} {m n : Nat}
    (a : Taken rs x m) (b : Taken rs y n) (apart : Separate x y) :
    Taken rs (x ++ y) (m+n) := by
  refine ⟨List.nodup_append.mpr ⟨a.unique,b.unique,?_⟩,?_,?_⟩
  · rintro r hr _ hs rfl
    exact apart _ hr hs
  · intro _ h
    exact (List.mem_append.mp h).elim (fun h => a.member h) (fun h => b.member h)
  · rw [List.length_append]
    exact Nat.add_le_add a.size b.size

/-- 这里不另扣 28608、35792。被替换的两个双列位置从开始就不在保留名单。 -/
theorem five (e : Exact rs source Replay.consistent hidden)
    (nd : kept.Nodup) (mem : kept ⊆ rs)
    (trio : Entry rs kept 0 2) (replay : Entry rs kept 1 1)
    (six : Entry rs kept 2 2) (routes : Entry rs kept 3 2) (inputs : Entry rs kept 4 1) :
    kept.length + 8 ≤ rs.length := by
  obtain ⟨a,ha,ra,pa⟩ := trio
  obtain ⟨b,hb,rb,pb⟩ := replay
  obtain ⟨c,hc,rc,pc⟩ := six
  obtain ⟨d,hd,rd,pd⟩ := routes
  obtain ⟨f,hf,rf,pf⟩ := inputs
  let gs := [a,b,c,d,f]
  have shape : gs.map Group.ranges = areas.map (List.map Arm.range) := by
    simp only [gs,List.map_cons,List.map_nil,ra,rb,rc,rd,rf]
    rfl
  have good : ∀ g ∈ gs, Certified source rs kept g := by
    intro g h
    simp only [gs,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> assumption
  have fee := Scope.joint e nd (fun _ h => mem h) good (Finite.apart shape)
  simpa only [gs,List.map_cons,List.map_nil,pa,pb,pc,pd,pf,List.sum_cons,List.sum_nil] using fee

/-- 先选普通点、两个面板组、七组双列与其后各项。私有部分只需与这些选律分开。 -/
def retained (ordinary ac beta seven later own : List (Rule B)) :=
  ordinary ++ ac ++ beta ++ seven ++ later ++ own

structure Pool (rs ordinary ac beta seven later own : List (Rule B)) : Prop where
  probes : Taken rs ordinary 409
  panels : Taken rs ac 8
  side : Taken rs beta 6
  columns : Taken rs seven 7
  rest : Taken rs later 11
  localPart : Taken rs own 20
  first : Separate ordinary ac
  second : Separate (ordinary ++ ac) beta
  third : Separate (ordinary ++ ac ++ beta) seven
  fourth : Separate (ordinary ++ ac ++ beta ++ seven) later
  fifth : Separate (ordinary ++ ac ++ beta ++ seven ++ later) own

variable {o u v w z x : List (Rule B)}

theorem Pool.taken (p : Pool rs o u v w z x) :
    Taken rs (retained o u v w z x) 461 :=
  (((((p.probes.append p.panels p.first).append p.side p.second).append
    p.columns p.third).append p.rest p.fourth).append p.localPart p.fifth)

theorem account (e : Exact rs source Replay.consistent hidden)
    (pool : Pool rs o u v w z x)
    (trio : Entry rs (retained o u v w z x) 0 2)
    (replay : Entry rs (retained o u v w z x) 1 1)
    (six : Entry rs (retained o u v w z x) 2 2)
    (routes : Entry rs (retained o u v w z x) 3 2)
    (inputs : Entry rs (retained o u v w z x) 4 1) :
    469 ≤ rs.length :=
  Nat.le_trans (Nat.add_le_add_right pool.taken.size 8)
    (five e pool.taken.unique pool.taken.member trio replay six routes inputs)

theorem Limited.append {a b : List (Rule B)} {pick : Nat → Rule B}
    {arms : List (Range Int)} {menu : List (List Nat)}
    (l : Limited rs a pick arms menu) (r : Limited rs b pick arms menu) :
    Limited rs (a++b) pick arms menu := by
  intro j x hx s get pay
  exact (List.mem_append.mp hx).elim
    (fun h => l j x h s get pay) (fun h => r j x h s get pay)

end MedicalHarness.Unified.LayerCosts.Link
