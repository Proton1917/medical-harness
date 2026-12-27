import MedicalHarness.Unified.LayerCosts.Cases.MChecked

namespace MedicalHarness.Unified.LayerCosts.M409
open Global Global.Joint Irredundance Irredundance.Factor Scope.Finite
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

variable {p q : Point} {B : Type} {rs : List (Clause Int B)} {r : Clause Int B}

theorem Point.insert {a : Int} : p.probe.insert = some a ↔ p.head ≠ 0 ∧ p.head = a := by
  simp [Point.probe]

theorem Point.top_eq (p : Point) : val p.top = put p.probe.point p.head := by
  funext x
  simp [val,Point.probe,Point.top,put,or_comm]

theorem Point.drop_eq (p : Point) : val p.dropped = erase p.probe.point p.key := by
  funext x
  simp [val,Point.probe,Point.dropped,erase]

structure Ready (p : Point) : Prop where
  good : p.probe.good source Replay.consistent
  off : p.key ≠ 0 → source (val p.off)
  rest : p.key ≠ 0 → sub (erase p.probe.point p.key) (val p.off)
  gone : p.key ≠ 0 → p.head ≠ 0 → ¬val p.off p.head
  ordinary : p.key ≠ 0 → (p.enlarged = false ∨ p.head = 0) →
    val p.off = erase p.probe.point p.key

theorem checked_ready (h : p.checked = true) : Ready p := by
  unfold Point.checked at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨sgn,bad⟩,add⟩,out⟩ := h
  have signed : Replay.consistent p.probe.point := by
    intro x hx n
    have miss := List.all_eq_true.mp sgn x hx
    simp at miss
    exact miss n
  have no : ¬source p.probe.point := by
    intro possible
    generalize ht : laws[(_ : Nat)]? = test at bad
    cases test with
    | none => contradiction
    | some law =>
      have m : law ∈ laws := List.mem_of_getElem? ht
      have ok : checkLaw p.w law = true := by
        by_cases ready : subset law.needs p.w = true
        · obtain ⟨x,hx,yes⟩ := possible.2 law m (by
            simpa only [subset,List.all_eq_true,List.contains_iff_mem] using ready)
          simp [checkLaw,hx,show x ∈ p.w from yes]
        · simp [checkLaw,ready]
      simp [ok] at bad
  have more (k : p.head ≠ 0) : source (put p.probe.point p.head) := by
    rw [← p.top_eq]
    apply fast_ok
    simpa [k] using add
  have del (k : p.key ≠ 0) :
      source (erase p.probe.point p.key) ∧ source (val p.off) ∧
      sub (erase p.probe.point p.key) (val p.off) ∧
      (p.enlarged = false ∨ p.head = 0 → val p.off = erase p.probe.point p.key) ∧
      (p.head ≠ 0 → ¬val p.off p.head) := by
    rw [←p.drop_eq]
    simp only [k,beq_iff_eq,if_false,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,
      Bool.not_eq_true'] at out
    obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := out
    refine ⟨fast_ok a,fast_ok b,?_,?_,fun n => by simpa [val] using f.resolve_left n⟩
    · simpa only [subset,List.all_eq_true,List.contains_iff_mem] using c
    · rintro (un|zero)
      · rw [d.resolve_left (by simp [un])]
      · rw [e.resolve_left (by simp [zero])]
  have good : p.probe.good source Replay.consistent := by
    refine ⟨signed,no,?_,?_⟩
    · by_cases k : p.key = 0
      · have x : p.head ≠ 0 := by simpa [k] using out
        exact ⟨_,.inl ⟨_,Point.insert.mpr ⟨x,rfl⟩,rfl⟩⟩
      · exact ⟨_,.inr ⟨_,⟨k,rfl⟩,rfl⟩⟩
    · rintro u (⟨x,hx,rfl⟩|⟨x,⟨n,eq⟩,rfl⟩)
      · obtain ⟨n,e⟩ := Point.insert.mp hx
        rw [←e]
        exact more n
      · rw [eq]
        exact (del n).1
  exact ⟨good,fun k => (del k).2.1,fun k => (del k).2.2.1,
     fun k => (del k).2.2.2.2, fun k => (del k).2.2.2.1⟩

theorem checked_id (i) (hi : i ∈ ids) : (row i).id=i ∧ Ready (row i) := by
  have t := List.all_eq_true.mp valid_rows i hi
  exact ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp t).1,checked_ready (Bool.and_eq_true_iff.mp t).2⟩

end MedicalHarness.Unified.LayerCosts.M409
