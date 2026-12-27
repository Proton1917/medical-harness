import MedicalHarness.Unified.LayerCosts.Cases.MSelect

namespace MedicalHarness.Unified.LayerCosts.M409
open Global Global.Joint Irredundance Irredundance.Factor Scope.Finite
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

variable {B : Type} {rs : List (Clause Int B)} {hidden : Val B → Prop}
  {p q : Point} {r : Clause Int B}

theorem reads_key (a : p.Paid rs r) (k : p.key ≠ 0) : Sum.inl p.key ∈ r.needs := by
  have shape := a.pays.1.2
  cases e : r.gives with
  | none =>
    rw [e] at shape
    obtain ⟨_,eq,m⟩ := shape
    exact eq.2 ▸ m
  | some z =>
    rw [e] at shape
    cases z with
    | inl y => exact shape.2.2 _ ⟨k,rfl⟩
    | inr y =>
      obtain ⟨_,eq,m⟩ := shape
      exact eq.2 ▸ m

theorem gives_head (a : p.Paid rs r) (k : p.key = 0) : r.gives = some (.inl p.head) := by
  have shape := a.pays.1.2
  have impossible (h : ∃ x, p.probe.remove x ∧ Sum.inl x ∈ r.needs) : False :=
    h.elim fun _ g => g.1.1 k
  cases e : r.gives with
  | none => rw [e] at shape; exact (impossible shape).elim
  | some z =>
    rw [e] at shape
    cases z with
    | inr y => exact (impossible shape).elim
    | inl y =>
      obtain ⟨_,near⟩ := a.good.2.2.1
      obtain ⟨x,h,_⟩ := near.resolve_right fun ⟨_,u,_⟩ => u.1 k
      rw [(Point.insert.mp h).2,shape.2.1 x h]

private theorem fixed_vs_free (a : p.Paid rs r) (b : q.Paid rs r)
    (k : p.key=0) (n : q.key≠0)
    (fail : (!p.w.contains q.key || (if q.head == 0 then q.w.contains p.head else p.head != q.head)) = true) :
    False := by
  have used : q.key ∈ p.w := a.pays.1.1 _ (reads_key b n)
  have shape := b.pays.1.2
  rw [gives_head a k] at shape
  by_cases d : q.head=0
  · have hit : p.head ∈ q.w := by simpa [used,d] using fail
    exact shape.1 hit
  · have eq : q.head = p.head := shape.2.1 _ (Point.insert.mpr ⟨d,rfl⟩)
    simp [used,d,eq.symm] at fail

theorem exclusive (f : p.blocks q = true) (a : p.Paid rs r) (b : q.Paid rs r) : False := by
  by_cases i : p.key=0
  · by_cases j : q.key=0
    · have eq : p.head = q.head := Sum.inl.inj (Option.some.inj
        ((gives_head a i).symm.trans (gives_head b j)))
      simp [Point.blocks,i,j,eq] at f
    · exact fixed_vs_free a b i j (by simpa [Point.blocks,i,j] using f)
  · by_cases j : q.key=0
    · exact fixed_vs_free b a j i (by simpa [Point.blocks,i,j] using f)
    · have x : q.key ∈ p.w := a.pays.1.1 _ (reads_key b j)
      have y : p.key ∈ q.w := b.pays.1.1 _ (reads_key a i)
      simp [Point.blocks,i,j,x,y] at f

private theorem unique_row {l : List Point} (cert : distinctRows l = true)
    (hp : p ∈ l) (hq : q ∈ l) (a : p.Paid rs r) (b : q.Paid rs r) : p=q := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨f,g⟩ := Bool.and_eq_true_iff.mp cert
    rcases List.mem_cons.mp hp with rfl|u <;> rcases List.mem_cons.mp hq with rfl|v
    · rfl
    · exact (exclusive (List.all_eq_true.mp f _ v) a b).elim
    · exact (exclusive (List.all_eq_true.mp f _ u) b a).elim
    · exact ih g u v

/-- 在同一个任意实现中一次选齐全部 409 条，不依赖各面板的后续收费方式。 -/
theorem build (e : Exact rs source Replay.consistent hidden) : Nonempty (Assignment rs) := by
  classical
  have selected (i : Nat) (hi : i ∈ ids) := payment e (checked_id i hi).2
  let pick (i : Nat) := if h : i ∈ ids then Classical.choose (selected i h) else ⟨[],none⟩
  have charge (i) (hi : i ∈ ids) : (row i).Paid rs (pick i) := by
    simp only [pick,dif_pos hi]
    exact Classical.choose_spec (selected i hi)
  refine ⟨pick,fun i hi => (charge i hi).mem,?_,charge⟩
  intro i hi j hj eq
  have a := charge i hi
  rw [eq] at a
  have same : row i = row j := unique_row distinct_rows
    (List.mem_map_of_mem hi) (List.mem_map_of_mem hj) a (charge j hj)
  exact (checked_id i hi).1.symm.trans ((congrArg Point.id same).trans (checked_id j hj).1)

end MedicalHarness.Unified.LayerCosts.M409
