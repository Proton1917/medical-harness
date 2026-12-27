import MedicalHarness.Unified.LayerCosts.ScopeCases

/-! 六行四列。行模型、挖列和拒绝模型直接读取联合证书的第三区。 -/
namespace MedicalHarness.Unified.LayerCosts.Six
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope Scope.Finite

def credits : List Nat := [35792,35793,35794,35795,35797,35799,41669,41674,45130]
def menu := List.replicate 18 credits

def arms := areas[2]?.getD []
def cells := arms.map Arm.range
def keys : Terms := [49219,49490,49491,49492,49496,49494]
def early : Terms := [57604,57606,62141]
def targets : Terms := 48727 :: early
def get (i : Nat) := arms.getD i ⟨[],[],[],[],[],[]⟩
def row (i : Int) := if i ∈ keys then (get (12 + keys.idxOf i)).model else []
def deny (y : Int) :=
  (get (if y = 57604 then 0 else if y = 57606 then 5 else if y = 62141 then 10 else 12)).absent.headD []
def block (ys : Terms) : Block Int Int :=
  ⟨fun i => val (row i), val ys, fun y => val (deny y)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem models : model laws [] ∧ (∀ i ∈ keys, model laws (row i)) ∧
    ∀ y ∈ targets, model laws (deny y) ∧ y ∉ deny y := by decide +kernel

private def gaps (y i : Int) : Bool :=
  laws.any (fun r => r.gives == some y && r.needs.all (fun x => (row i).contains x && x != y))

private def fit (i y : Int) (a : Arm) : Bool :=
  a.model == row i && a.allowed == (row i).erase y && a.gives.contains (some y) &&
    (y == 48727 && i != 49219 || a.gives.contains none) && a.absent == [deny y] &&
    a.reads.isEmpty && a.forces.isEmpty

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem checked : ∀ y ∈ targets, ∀ i ∈ keys,
    (y ∈ row i → gaps y i ∧ arms.any (fit i y)) ∧
    (y ∉ row i → ∀ x ∈ row i, x ∈ deny y) ∧
    ∀ j ∈ keys, i ≠ j → ∀ x ∈ row i, x ≠ y → x ∈ row j → x ∈ deny y := by
  decide +kernel

theorem index {x i : Int} (h : x ∈ row i) : i ∈ keys := by
  by_cases e : i ∈ keys
  · exact e
  simp [row,e] at h

theorem valid (ys : Terms) (subcols : ys ⊆ targets) :
    (block ys).Valid source Replay.consistent := by
  have ok (i : Int) : source (val (row i)) := by
    by_cases h : i ∈ keys
    · exact model_ok (models.2.1 i h)
    simp only [row,if_neg h]
    exact model_ok models.1
  refine ⟨ok,?_,fun y hy => ⟨model_ok (models.2.2 y (subcols hy)).1,
    (models.2.2 y (subcols hy)).2⟩,?_,?_⟩
  · intro y hy i hi
    refine ⟨fun x h k => (ok i).1 x h.1 k.1,?_⟩
    intro old
    have test := ((checked y (subcols hy) i (index hi)).1 hi).1
    obtain ⟨r,m,proof⟩ := List.any_eq_true.mp test
    simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem,bne_iff_ne] at proof
    obtain ⟨x,e,mem⟩ := old.2 r m proof.2
    exact mem.2 (Option.some.inj (e.symm.trans proof.1))
  · intro y hy i no x hx
    exact (checked y (subcols hy) i (index hx)).2.1 no x hx
  intro y hy i j ne x h
  exact (checked y (subcols hy) i (index h.1.1)).2.2 j (index h.2) ne x h.1.1 h.1.2 h.2

def panel : List (PairBudget.Group Int Int) × Nat := PairBudget.panels.getD 3 ([],0)

set_option maxRecDepth 4096 in
private theorem incidence : panel ∈ PairBudget.panels ∧ panel.2 = 9 ∧
    ∀ c ∈ panel.1, ∀ y ∈ c.cols, y ∈ early ∧
      (∀ i ∈ keys, y ∈ row i ↔ i ∈ c.rows) ∧ ∀ i ∈ c.rows, i ∈ keys := by decide +kernel

theorem nine {g : List (Edge Int Int)} (cover : (block early).Covers g) : 9 ≤ g.length := by
  rw [←incidence.2.1]
  apply PairBudget.certified incidence.1 cover
  intro c hc y hy
  obtain ⟨m,e,all⟩ := incidence.2.2 c hc y hy
  refine ⟨m,funext fun i => propext ?_⟩
  exact ⟨fun h => (e i (index h)).mp h,fun h => (e i (all i h)).mpr h⟩

variable {B : Type} {rs : List (Clause Int B)} {r : Clause Int B} {i y : Int}

/-- 按后件限制和缺项模型，把一次真实启动放入已经逐对核过的十八个范围。 -/
theorem placed (hy : y ∈ targets) (hi : y ∈ row i)
    (pay : Pays source rs (pathRange (block targets) i y) r)
    (last : y = 48727 → i ≠ 49219 → r.gives = some (.inl y)) :
    ∃ s ∈ cells, Pays source rs s r := by
  obtain ⟨a,mem,h⟩ := List.any_eq_true.mp (((checked y hy i (index hi)).1 hi).2)
  simp only [fit,Bool.and_eq_true,Bool.or_eq_true,List.isEmpty_iff,
    beq_iff_eq,bne_iff_ne,List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨m,w⟩,out⟩,hid⟩,off⟩,read⟩,force⟩ := h
  obtain ⟨z,head,give,miss⟩ := pay.output
  refine ⟨_,List.mem_map.mpr ⟨a,mem,rfl⟩,pay.mem,?_,?_,?_,⟨z,head,?_,?_⟩,?_,?_⟩
  · change source (val a.model)
    rw [m]
    exact pay.valid
  · change contains (ext rs (val a.model)) r.needs
    rw [m]
    exact pay.on
  · intro x hx
    have ok := pay.inputs _ hx
    change x ∈ a.allowed
    rw [w]
    exact (List.mem_erase_of_ne ok.2).mpr ok.1
  · change kind z ∈ a.gives
    rcases hid with ⟨eq,ne⟩|yes
    · have same := Option.some.inj (head.symm.trans (last eq ne))
      rw [same]
      exact out
    rcases give with e|e
    · exact e.symm ▸ yes
    exact e.symm ▸ out
  · simp only [Arm.range,off,List.map_cons,List.map_nil,List.mem_singleton]
    rintro _ rfl
    exact miss _ List.mem_cons_self
  · simp [Arm.range,read]
  · simp [Arm.range,force]

end MedicalHarness.Unified.LayerCosts.Six
