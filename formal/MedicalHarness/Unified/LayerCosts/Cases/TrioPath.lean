import MedicalHarness.Unified.LayerCosts.Cases.TrioMenu
import MedicalHarness.Unified.LayerCosts.Cases.AlphaBlock

/-! 三行的全部有效路径。每条计入的弧来自一个不同的候选律。 -/
namespace MedicalHarness.Unified.LayerCosts.Trio
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope Scope.Finite

def sheet : Alpha.Sheet := ⟨inputs,targets,terms,counter⟩

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 4096 in
theorem checked : sheet.Good := by decide +kernel

theorem valid : sheet.block.Valid source Replay.consistent := Alpha.Sheet.valid checked

def bands : List (PairBudget.Group Int Int) :=
  [⟨[36130],[36131,35215],[]⟩, ⟨[36135],[36131,35215],[]⟩,
   ⟨[36032],[35215,36008],[]⟩, ⟨[36033],[35215,36008],[]⟩,
   ⟨[38278,38602],[36131,35215,36008],[36131,35215,36008]⟩]

theorem twelve {g : List (Edge Int Int)} (paths : sheet.block.Covers g) : 12 ≤ g.length := by
  have ok : ∀ c ∈ bands, ∀ y ∈ c.cols, sheet.Shape y c.rows := by decide +kernel
  exact PairBudget.certified (p := (bands,12)) (by decide +kernel) paths
    fun c hc y hy => Alpha.Sheet.shape (ok c hc y hy)

variable {T : Type} {rs : List (Clause Int T)} {r : Clause Int T}
  {hidden : Val T → Prop}

def route (rs : List (Clause Int T)) (r : Clause Int T) :=
  r ∈ rs ∧ ∃ edge, sheet.block.Uses rs r edge

theorem paths (e : Exact rs source Replay.consistent hidden) :
    ∃ actual : List (Clause Int T), actual.Nodup ∧ 12 ≤ actual.length ∧ ∀ r ∈ actual, route rs r := by
  obtain ⟨g,net,_⟩ := network e valid
  have choose (u : Edge Int Int) : ∃ r, u ∈ g → r ∈ rs ∧ sheet.block.Uses rs r u := by
    by_cases h : u ∈ g
    · obtain ⟨r,mem,a⟩ := net.actual u h
      exact ⟨r,fun _ => ⟨mem,a⟩⟩
    · exact ⟨⟨[],none⟩,fun m => (h m).elim⟩
  let pick (u) := Classical.choose (choose u)
  have paid (u) (h : u ∈ g) : pick u ∈ rs ∧ sheet.block.Uses rs (pick u) u :=
    Classical.choose_spec (choose u) h
  refine ⟨g.map pick,?_,by simpa only [List.length_map] using twelve net.covers,?_⟩
  · apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ net.distinct
    intro x y hx hy ne same
    exact ne ((paid x hx).2.unique (same.symm ▸ (paid y hy).2))
  · intro r h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    exact ⟨(paid u hu).1,u,(paid u hu).2⟩

theorem routed (used : route rs r) :
    Pays source rs a.range r ∨ Pays source rs b.range r ∨ Pays source rs c.range r := by
  obtain ⟨m,_,use⟩ := used
  obtain ⟨i,y,col,cell,p⟩ := of_path valid m use
  have within : sub (val common) (sheet.block.reject y) := by
    intro t h
    exact List.mem_append.mpr (.inr h)
  have same : sheet.block.row i = val (terms i) := Alpha.Sheet.row cell.1
  have pay (ys : Terms) (has : y ∈ ys) : Pays source rs (arm (terms i) ys).range r := by
    have on : contains (ext rs (sheet.block.row i)) r.needs := p.on
    rw [same] at on
    refine ⟨m,show source (val (terms i)) from same ▸ valid.rows i,on,(body.mp on).1,?_,by simp [arm,Arm.range],
      by simp [arm,Arm.range]⟩
    obtain ⟨z,h,k,off⟩ := p.output
    refine ⟨z,h,?_,?_⟩
    · change kind z ∈ none :: ys.map some
      exact List.mem_cons.mpr (k.imp_right fun eq => List.mem_map.mpr ⟨y,has,eq.symm⟩)
    · intro u hu
      have eq : u = val common := List.mem_singleton.mp hu
      rw [eq]
      exact fun h => off _ List.mem_cons_self (ext_mono rs within z h)
  have possible : ∀ i ∈ inputs, ∀ y ∈ targets, y ∈ terms i →
      y ∈ (if i = 36131 then [36130,36135,38278,38602]
         else if i = 35215 then [36032,36033,36130,36135,38278,38602]
         else [36032,36033,38278,38602] : Terms) := by decide +kernel
  have h := pay _ (possible i cell.1 y col cell.2)
  have cases : i = 36131 ∨ i = 35215 ∨ i = 36008 := by
    simpa [inputs] using (show i ∈ inputs from cell.1)
  rcases cases with rfl | rfl | rfl
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)

end MedicalHarness.Unified.LayerCosts.Trio
