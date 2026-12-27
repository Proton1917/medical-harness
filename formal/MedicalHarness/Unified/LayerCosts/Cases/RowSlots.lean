import MedicalHarness.Unified.LayerCosts.Cases.RowPayment
import MedicalHarness.Unified.LayerCosts.Cases.MData

/-! 十行的两个旧位置都算作可能先占，直接读取的限制从实际 409 点的可见前件导出。 -/
namespace MedicalHarness.Unified.LayerCosts.Eleven
open Global Global.Joint Irredundance Irredundance.Factor Scope Scope.Finite
variable {B : Type} {rs : List (Clause Int B)} {hidden : Val B → Prop}

/-- 号码 31405 代表双列组另付的共同位置，其余号码均为原 409 个试验点。 -/
def menu : Fin 10 → List Nat
  | 0 => [25186]
  | 1 => [27114]
  | 2 => [27332]
  | 3 => [38586,38589]
  | 4 => [28615,27762]
  | 5 => [27213,33503]
  | 6 => [31437,31405]
  | 7 => [31438,31405]
  | 8 => [27120,27117]
  | 9 => [28605,26970]

def Limited (m : M409.Assignment rs) (gate : Clause Int B) (kept : List (Clause Int B)) :=
  ∀ i : Fin 10, ∀ t ∈ kept, Fits rs (row i) t →
    ∃ n ∈ menu i, (if n = 31405 then gate else m.pick n) = t

theorem room_of_limited (m : M409.Assignment rs) (gate : Clause Int B)
    {kept : List (Clause Int B)} (ok : Limited m gate kept) :
    Room rs kept m.pick gate := by
  have c (i : Fin 10) (t) (h : t ∈ kept) (x : Fits rs (row i) t) := ok i t h x
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t h x; simpa [menu,eq_comm] using c 0 t h x
  · intro t h x; simpa [menu,eq_comm] using c 1 t h x
  · intro t h x; simpa [menu,eq_comm] using c 2 t h x
  · intro t h x; simpa [menu,eq_comm] using c 3 t h x
  · intro t h x; simpa [menu,eq_comm] using c 4 t h x
  · intro t h x; simpa [menu,eq_comm] using c 5 t h x
  · intro t h x; simpa [menu,eq_comm] using c 6 t h x
  · intro t h x; simpa [menu,eq_comm] using c 7 t h x
  · intro t h x; simpa [menu,eq_comm] using c 8 t h x
  · intro t h x; simpa [menu,eq_comm] using c 9 t h x
  intro z hz read
  have lookup : ∀ z ∈ ([(3,38589),(4,27762),(5,33503),(8,27117),(9,26970)] :
      List (Fin 10 × Nat)), z.2 ∈ M409.ids ∧ (row z.1).a ∉ (M409.row z.2).w := by decide +kernel
  obtain ⟨key,no⟩ := lookup z hz
  exact no ((m.paid z.2 key).pays.1.1 _ read)

end MedicalHarness.Unified.LayerCosts.Eleven
