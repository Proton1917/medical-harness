import MedicalHarness.Unified.LayerCosts.Cases.LinkOld
import MedicalHarness.Unified.LayerCosts.Cases.PrivateFar
import MedicalHarness.Unified.LayerCosts.Cases.TrioPanels
import MedicalHarness.Unified.LayerCosts.Cases.M409
import MedicalHarness.Unified.LayerCosts.Cases.Seven

/-! 旧位置与五组间的可重用范围。409 个位置对五组共 42 个范围的逐格比较，
    以及甲、乙与私有位置的排除都用原来的有号律表。 -/
namespace MedicalHarness.Unified.LayerCosts.Link
open Global Global.Joint Irredundance Irredundance.Factor Scope Scope.Finite SupportPath

variable {B : Type} {rs xs ys kept : List (Rule B)} {hidden : Val B → Prop}
  {label : Nat → Rule B}

def Tracks (rs kept : List (Rule B)) (label : Nat → Rule B) :=
  ∀ config ∈ configs, Limited rs kept label (config.1.map Arm.range) config.2

theorem Tracks.add (x : Tracks rs xs label) (y : Tracks rs ys label) :
    Tracks rs (xs++ys) label :=
  fun q h => Limited.append (x q h) (y q h)

theorem by_index {arms : List Arm} {a : Range Int} {j : Nat}
    (h : (arms.map Arm.range)[j]? = some a) :
    ∃ p, (p,j) ∈ arms.zipIdx ∧ p.range = a := by
  rw [List.getElem?_map] at h
  obtain ⟨p,m,rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨p,List.mem_of_getElem? (i:=j) (by rw [List.getElem?_zipIdx,m]; simp),rfl⟩

theorem probes (e : Exact rs source Replay.consistent hidden) (a : M409.Assignment rs)
    (same : ∀ i ∈ M409.ids, label i = a.pick i) : Tracks rs a.list label := by
  intro cfg hc j r hr s hs pay
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  obtain ⟨u,m,rfl⟩ := by_index hs
  have all := List.all_eq_true.mp scanned i hi
  have ok := List.all_eq_true.mp (List.all_eq_true.mp all cfg hc) (u,j) m
  have valid := overlap_possible e (a.paid i hi) pay
  change (!plausible (M409.row i) u || (cfg.2[j]?.getD []).contains i) = true at ok
  rw [valid] at ok
  exact ⟨i, List.contains_iff_mem.mp (by simpa only [Bool.not_true,Bool.false_or] using ok),
         same i hi⟩

private theorem everyFar : configs.all (fun cfg => cfg.1.all (fun a => Private20.far a.model)) :=
  by decide +kernel

theorem independent_private (own : ∀ r ∈ xs, Private20.Own rs r) :
    Tracks rs xs label := by
  intro cfg hc j r hr s hs pay
  obtain ⟨u,h,rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hs)
  have ok := List.all_eq_true.mp (List.all_eq_true.mp everyFar cfg hc) u h
  exact ((own r hr).exclude_range pay (Private20.far_ok ok)).elim

theorem phases (e : Exact rs source Replay.consistent hidden)
    (m : M409.Assignment rs) (gate peer : Rule B)
    (notRead : Sum.inl 35508 ∉ peer.needs)
    (bound : Tracks rs kept (fun k => if k=127195 then gate else if k=27331 then peer else m.pick k))
    (chosen : kept.Nodup) (inc : kept ⊆ rs) : kept.length + 8 ≤ rs.length := by
  let tag := fun k => if k=127195 then gate else if k=27331 then peer else m.pick k
  have main : Limited rs kept tag (Trio.refined.map Arm.range) Trio.menu :=
    bound (Trio.refined,Trio.menu) (.head _)
  have second : Only rs kept tag 1 Replay27070.menu :=
    bound (areas[1]?.getD [],Replay27070.menu) (.tail _ (.head _))
  have convert : Only rs kept (fun k => if k=27331 then peer else m.pick k) 1 Replay27070.menu := by
    intro i r hr s hs pay
    obtain ⟨k,hk,eq⟩ := second i r hr s hs pay
    have ne : k ≠ 127195 := by
      intro bad
      subst k
      have all : Replay27070.menu.all (fun x => !x.contains 127195) := by decide +kernel
      cases g : Replay27070.menu[i]? with
      | none => simp [g] at hk
      | some q =>
        have no := List.all_eq_true.mp all q (List.mem_of_getElem? g)
        simp [g] at hk
        simp [hk] at no
    exact ⟨k,hk,by simpa [tag,ne] using eq⟩
  have third : Only rs kept tag 2 Six.menu :=
    bound (areas[2]?.getD [],Six.menu) (.tail _ (.tail _ (.head _)))
  have fourth : Only rs kept tag 3 Dual.menu :=
    bound (areas[3]?.getD [],Dual.menu) (.tail _ (.tail _ (.tail _ (.head _))))
  have fifth : Only rs kept tag 4 twoInputsMenu :=
    bound (areas[4]?.getD [],twoInputsMenu) (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
  exact five e chosen inc (Trio.entry e tag main) (Replay27070.build e m peer notRead convert)
    (Six.certified e third) (Dual.entry e tag fourth) (twoInputsEntry e tag fifth)

end MedicalHarness.Unified.LayerCosts.Link
