import Std

/-! 《素问》分支以同次给定的条件为依据。证明合取、择一和撤去证据的影响，
    不把不能触发原条说成临床结论的否定。 -/
namespace MedicalHarness.Global.Books.SW.Limits

abbrev Clause := List String
abbrev Family := List Clause

def Applies (ps : Family) (facts : String → Prop) :=
  ∃ p ∈ ps, ∀ t ∈ p, facts t

def Reduced (ps : Family) := ∀ p ∈ ps, ∀ q ∈ ps, q ⊆ p → p ⊆ q

theorem expansion (ps : Family) (xs : Clause) :
    (ps.any fun p => p.all xs.contains) = true ↔ Applies ps (· ∈ xs) := by
  simp [Applies]

theorem alternatives (ps qs : Family) (facts : String → Prop) :
    Applies (ps ++ qs) facts ↔ Applies ps facts ∨ Applies qs facts := by
  simp only [Applies,List.mem_append]
  constructor
  · rintro ⟨p,h|h,k⟩
    · exact .inl ⟨p,h,k⟩
    · exact .inr ⟨p,h,k⟩
  · rintro (⟨p,h,k⟩|⟨p,h,k⟩)
    · exact ⟨p,.inl h,k⟩
    · exact ⟨p,.inr h,k⟩

theorem common (ps : Family) (cs : Clause) (facts : String → Prop) :
    Applies (ps.map (cs ++ ·)) facts ↔ (∀ t ∈ cs, facts t) ∧ Applies ps facts := by
  constructor
  · rintro ⟨p,h,k⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    exact ⟨fun t ht => k t (List.mem_append_left _ ht),
           q,hq,fun t ht => k t (List.mem_append_right _ ht)⟩
  · rintro ⟨a,p,h,k⟩
    refine ⟨cs ++ p,List.mem_map.mpr ⟨p,h,rfl⟩,?_⟩
    intro t ht
    exact (List.mem_append.mp ht).elim (a t) (k t)

theorem branch_witness {ps : Family} {p : Clause} (branch : p ∈ ps) :
    Applies ps (· ∈ p) :=
  ⟨p,branch,fun _ h => h⟩

theorem indispensable {ps : Family} (r : Reduced ps) {p : Clause} (branch : p ∈ ps)
    {a : String} (given : a ∈ p) :
    ¬Applies ps (fun t => t ∈ p ∧ t ≠ a) := by
  rintro ⟨q,hq,h⟩
  exact (h a (r _ branch _ hq (fun {t} ht => (h t ht).1) given)).2 rfl

/-- 误将所有项并作合取，对任一缺少别支条件的独立见证都失效。 -/
theorem pooled_fails {ps : Family} {p q : Clause} (hp : p ∈ ps) (hq : q ∈ ps)
    (diff : ¬q ⊆ p) : Applies ps (· ∈ p) ∧ ¬Applies [ps.flatten] (· ∈ p) := by
  refine ⟨branch_witness hp,?_⟩
  rintro ⟨r,hr,h⟩
  obtain rfl := List.mem_singleton.mp hr
  exact diff (fun {t} ht => h t (List.mem_flatten.mpr ⟨q,hq,ht⟩))

/-- 不把分支内各项拆成孤立的充分条件。 -/
theorem not_singletons :
    let ps := [["气实","形实"],["气虚","形虚"]]
    Applies ps (· ∈ ["气实","形实"]) ∧ ¬Applies ps (· ∈ ["气实","形虚"]) := by
  simp [Applies]

/-- 同法等分的两个半步，其余刻之和为一步余刻。以四十分刻为一格，
    只在此注所给口径计算，不用起刻六分另作余刻。 -/
theorem half_ticks (p q : Nat) :
    p = q ∧ p + q = 87*40 + 20 ↔ p = 43*40 + 30 ∧ q = 43*40 + 30 := by omega

/-- 只知道两个量之比不能定绝对量。此处 x 是同一单位中取的正整数份数。 -/
theorem relative_only (x : Nat) (h : 0 < x) :
    0 < 4*x ∧ 4*x + x = 5*x ∧ 10*x + 10*x + 5*x = 25*x ∧
    4*x ≠ 4*(x+1) ∧ 10*x ≠ 10*(x+1) := by omega

theorem no_exact_half : ¬∃ n : Nat, ∀ k : Nat, 5 < k → k < 10 → k = n := by
  rintro ⟨n,h⟩
  have a := h 6 (by decide) (by decide)
  have b := h 8 (by decide) (by decide)
  omega

theorem omitted_count :
    360 + 4 = 364 ∧ 360 + 4 + 2 = 366 ∧
    (∀ n : Nat, 360 + 4 + n = 365 → n = 1) ∧
    390 - 25 = 365 ∧ 386 - 21 = 365 ∧ 390 - 21 ≠ 365 ∧ 386 - 25 ≠ 365 := by
  simp; omega

end MedicalHarness.Global.Books.SW.Limits
