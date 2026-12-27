import MedicalHarness.Unified.Core
import MedicalHarness.Studies.SH06C

/-! 《伤寒论》〔96〕方后的条件改方。先在同一份服前资料上判定各支，
    再问这些支对最终药位的要求能否共存。这里的置值包括置为缺位。
    增量运算另证，不套用置值结论。 -/
namespace MedicalHarness.Application.Modification

open MedicalHarness.Unified

variable {K V : Type}

/-- 外层 none 表示这一支未涉及此位。V 本身可以包含缺位。 -/
abbrev Edit (K V : Type) := K → Option V

def demand (xs : List (Edit K V)) (kv : K × V) : Prop :=
  ∃ f ∈ xs, f kv.1 = some kv.2

def Compatible (xs : List (Edit K V)) : Prop :=
  ∃ out : K → V, ∀ kv, demand xs kv → out kv.1 = kv.2

/-- 把各支提到的药位和值投给药位，能复原全部要求恰为有共同终值。 -/
theorem compatible_iff [Nonempty V] (xs : List (Edit K V)) :
    Compatible xs ↔ ∀ k u v, demand xs (k,u) → demand xs (k,v) → u = v := by
  rw [Compatible, Core.recover_iff]
  constructor
  · exact fun h k u v hu hv => h (k,u) (k,v) hu hv rfl
  · rintro h ⟨k,u⟩ ⟨j,v⟩ hu hv e
    change k = j at e
    subst j
    exact h k u v hu hv

/-- 尾部先做，表头最后做。保留完全未涉及的原位。 -/
def run (base : K → V) : List (Edit K V) → K → V
  | [], k => base k
  | f :: fs, k => (f k).getD (run base fs k)

private theorem read_slot (base out : K → V) (xs : List (Edit K V))
    (ok : ∀ kv, demand xs kv → out kv.1 = kv.2) (k : K) :
    (∀ v, demand xs (k,v) → run base xs k = out k) ∧
    ((∀ f ∈ xs, f k = none) → run base xs k = base k) := by
  induction xs with
  | nil => simp [run, demand]
  | cons f fs ih =>
    have tail := ih (fun kv ⟨g,h,e⟩ => ok kv ⟨g,List.mem_cons_of_mem _ h,e⟩)
    cases e : f k with
    | some v =>
      have hv : out k = v := ok (k,v) ⟨f,List.mem_cons_self,e⟩
      simp [run,e,hv]
    | none =>
      simp only [run,e,Option.getD_none]
      constructor
      · rintro v ⟨g,h,hg⟩
        rcases List.mem_cons.mp h with rfl | h
        · change g k = some v at hg
          simp [e] at hg
        · exact tail.1 v ⟨g,h,hg⟩
      · exact fun h => tail.2 fun g hg => h g (List.mem_cons_of_mem _ hg)

/-- 固定各支的触发条件后，相容等价于任意重排在给定原方上同答。
    逆向把每一支移到最后，即读出它对终值的约束。 -/
theorem order_iff (base : K → V) (xs : List (Edit K V)) :
    Compatible xs ↔ ∀ ys, xs.Perm ys → run base xs = run base ys := by
  constructor
  · rintro ⟨out,h⟩ ys perm
    have hy : ∀ kv, demand ys kv → out kv.1 = kv.2 :=
      fun kv ⟨g,hg,e⟩ => h kv ⟨g,perm.mem_iff.mpr hg,e⟩
    funext k
    have a := read_slot base out xs h k
    have b := read_slot base out ys hy k
    by_cases d : ∃ v, demand xs (k,v)
    · obtain ⟨v,g,hg,e⟩ := d
      exact (a.1 v ⟨g,hg,e⟩).trans (b.1 v ⟨g,perm.mem_iff.mp hg,e⟩).symm
    · have untouched : ∀ g ∈ xs, g k = none := by
        intro g hg
        cases e : g k with
        | none => rfl
        | some v => exact False.elim (d ⟨v,g,hg,e⟩)
      exact (a.2 untouched).trans (b.2 fun g hg => untouched g (perm.mem_iff.mpr hg)).symm
  · intro h
    refine ⟨run base xs, ?_⟩
    rintro ⟨k,v⟩ ⟨g,hg,e⟩
    obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp hg
    change g k = some v at e
    rw [h _ List.perm_middle]
    simp [run,e]

/-- 在同一药、制法与单位内用自然数个最小刻度。倍率 0 为置值，1 为另加。
    这条判据适用于任一初始量，不限于原方的三两。 -/
theorem amount_commutes (m b n c x : Nat) :
    m * (n * x + c) + b = n * (m * x + b) + c ↔ m * c + b = n * b + c := by
  rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm m n]
  omega

/-- 人参以半两计数。去与合前成四两半不能同为终值，两种次序确实异答。
    原量来自同一制本，达成目标只须另加三个刻度。 -/
theorem ginseng_conflict :
    (MedicalHarness.Studies.SH06C.formulas[3].drugs[2].wording = "人參（三兩）") ∧
    6 + 3 = (9 : Nat) ∧
    let a : Edit Unit Nat := fun _ => some 0
    let b : Edit Unit Nat := fun _ => some 9
    Compatible [a,a] ∧ Compatible [b] ∧ ¬ Compatible [a,b] := by
  refine ⟨by decide, rfl, ?_⟩
  dsimp
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨fun _ => 0,fun kv ⟨_,h,e⟩ => by simp at h; subst_vars; exact Option.some.inj e⟩
  · exact ⟨fun _ => 9,fun kv ⟨_,h,e⟩ => by simp at h; subst_vars; exact Option.some.inj e⟩
  · intro h
    have bad := (order_iff (fun _ => 6) _).mp h _ (List.Perm.swap _ _ [])
    exact absurd (congrFun bad ()) (by decide)

/-- 将某一候当作充分条件，恰好多收原判断不成立却满足该候的记录。
    是否预先限定为柴胡证、是否拆开复合候，分别由 T 与 sign 决定。 -/
theorem one_sign_excess {X : Type} (T sign target : X → Prop) :
    (∀ x, T x → sign x → target x) ↔ ¬∃ x, T x ∧ sign x ∧ ¬target x := by
  simp

end MedicalHarness.Application.Modification
