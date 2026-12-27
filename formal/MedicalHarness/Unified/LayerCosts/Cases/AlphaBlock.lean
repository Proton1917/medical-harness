import MedicalHarness.Unified.LayerCosts.Outlets
import MedicalHarness.Unified.LayerCosts.ScopeCases

/-! 从有号余表逐行核实支持路径及反模型。未列出的行按空赋值处理。 -/
namespace MedicalHarness.Unified.LayerCosts.Alpha
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope.Finite

theorem sub_iff {x y : Terms} : subset x y = true ↔ sub (val x) (val y) := by
  simp only [subset,List.all_eq_true,List.contains_iff_mem]
  rfl

def witness (v : Terms) (y : Int) :=
  laws.any fun r => r.gives == some y && !r.needs.contains y && subset r.needs v

theorem broken {v : Terms} {y : Int} (h : witness v y) : ¬source (erase (val v) y) := by
  obtain ⟨r,m,ok⟩ := List.any_eq_true.mp h
  simp at ok
  intro full
  obtain ⟨z,eq,a⟩ := full.2 r m fun x hx =>
    ⟨sub_iff.mp ok.2 x hx,fun e => ok.1.2 (e ▸ hx)⟩
  exact a.2 (Option.some.inj (eq.symm.trans ok.1.1))

structure Sheet where
  inputs : Terms
  targets : Terms
  values : Int → Terms
  counters : Int → Terms

namespace Sheet
def block (s : Sheet) : Block Int Int where
  row := fun i x => i ∈ s.inputs ∧ x ∈ s.values i
  col := val s.targets
  reject := fun y => val (s.counters y)

def Good (s : Sheet) :=
  (∀ i ∈ s.inputs, model laws (s.values i) = true) ∧
  ∀ y ∈ s.targets, model laws (s.counters y) = true ∧ y ∉ s.counters y ∧
    ∀ i ∈ s.inputs, (y ∈ s.values i → witness (s.values i) y = true) ∧
      (y ∉ s.values i → subset (s.values i) (s.counters y) = true) ∧
      ∀ x ∈ s.values i, x ≠ y → x ∉ s.counters y → ∀ j ∈ s.inputs, x ∈ s.values j → i = j

instance (s : Sheet) : Decidable s.Good := by unfold Good; infer_instance

variable {s : Sheet}

theorem row {i : Int} (mem : i ∈ s.inputs) : s.block.row i = val (s.values i) :=
  funext fun _ => propext ⟨And.right,fun h => ⟨mem,h⟩⟩

theorem valid (a : s.Good) : s.block.Valid source Replay.consistent := by
  have yes (i) : source (s.block.row i) := by
    by_cases hi : i ∈ s.inputs
    · rw [row hi]
      exact model_ok (a.1 i hi)
    have empty : s.block.row i = val [] := by
      funext x
      simp [block,val,hi]
    rw [empty]
    exact model_ok (by decide +kernel)
  refine ⟨yes,?_,fun y hy => ⟨model_ok (a.2 y hy).1,(a.2 y hy).2.1⟩,?_,?_⟩
  · intro y hy i cell
    refine ⟨fun x hx hn => (yes i).1 x hx.1 hn.1,?_⟩
    rw [row cell.1]
    exact broken (((a.2 y hy).2.2 i cell.1).1 cell.2)
  · intro y hy i hi x hx
    exact sub_iff.mp (((a.2 y hy).2.2 i hx.1).2.1 fun z => hi ⟨hx.1,z⟩) x hx.2
  · intro y hy i j ne x hx
    exact Classical.byContradiction fun no =>
      ne (((a.2 y hy).2.2 i hx.1.1.1).2.2 x hx.1.1.2 hx.1.2 no j hx.2.1 hx.2.2)

def Shape (s : Sheet) (y : Int) (xs : Terms) :=
  y ∈ s.targets ∧ (∀ i ∈ s.inputs, y ∈ s.values i → i ∈ xs) ∧
    ∀ i ∈ xs, i ∈ s.inputs ∧ y ∈ s.values i

instance (s : Sheet) (y : Int) (xs : Terms) : Decidable (s.Shape y xs) := by
  unfold Shape
  infer_instance

theorem shape {y : Int} {xs : Terms} (h : s.Shape y xs) :
    s.block.col y ∧ s.block.near y = val xs :=
  ⟨h.1,funext fun i => propext ⟨fun m => h.2.1 i m.1 m.2,h.2.2 i⟩⟩
end Sheet
end MedicalHarness.Unified.LayerCosts.Alpha
