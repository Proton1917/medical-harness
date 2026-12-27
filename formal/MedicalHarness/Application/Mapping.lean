import MedicalHarness.Application.Decision
import MedicalHarness.Unified.Supplement

/-! 由成批记录反求可复用的作用与药位关系。
    U 是已核定的上界。记录不全时，未列项继续留在上界内。
    每一个来源只能使用同一份映射，不能在每一诊另选。 -/
namespace MedicalHarness.Application.Mapping
open MedicalHarness.Global MedicalHarness.Global.Joint MedicalHarness.Unified

variable {X F D : Type}
abbrev Relation (A B : Type) := A → B → Prop
def incl {A B : Type} (r s : Relation A B) := ∀ i, Within (r i) (s i)

variable (basis : Relation X F) (L U : Relation X D)

/-- 先选方义，后读合成的药列。相同定义也可用于治法与药组。 -/
def applyTo (z : F → Prop) (m : Relation F D) (d : D) := ∃ f, z f ∧ m f d
def expand (m : Relation F D) (x : X) := applyTo (basis x) m
def permitted (f : F) (d : D) := ∀ x, basis x f → U x d
def fits (m : Relation F D) := incl L (expand basis m) ∧ incl (expand basis m) U

/-- 固定左侧关系，正向合成与反向取共同界成伴随。 -/
theorem adjoint (m : Relation F D) :
    incl (expand basis m) U ↔ incl m (permitted basis U) := by
  constructor
  · exact fun h f d v x e => h x d ⟨f,e,v⟩
  · rintro h x d ⟨f,e,v⟩
    exact h f d v x e

/-- 有任一全表解，必有最大解。故判定无解只需一个不能由任何方义承担的必有项。 -/
theorem exists_iff :
    Possible (fits basis L U) ↔ incl L (expand basis (permitted basis U)) := by
  constructor
  · rintro ⟨m,lower,upper⟩ x d hd
    obtain ⟨f,b,h⟩ := lower x d hd
    exact ⟨f,b,(adjoint basis U m).mp upper f d h⟩
  · exact fun h => ⟨_,h,(adjoint basis U _).mpr (fun _ _ => id)⟩

/-- 保持原有上界时，不得不另给的药位。这里的最小性指集合包含，不依赖加权计数。 -/
def extra (x : X) (d : D) := L x d ∧ ¬expand basis (permitted basis U) x d
def repair (e : Relation X D) :=
  ∃ m, incl (expand basis m) U ∧ incl L (fun x d => expand basis m x d ∨ e x d) ∧ incl e U

theorem least_extra (compatible : incl L U) :
    repair basis L U (extra basis L U) ∧
    ∀ e, repair basis L U e → incl (extra basis L U) e := by
  constructor
  · refine ⟨permitted basis U,(adjoint basis U _).mpr (fun _ _ => id),?_,
      fun x d h => compatible x d h.1⟩
    exact fun x d h => (Classical.em _).imp_right (fun n => ⟨h,n⟩)
  · rintro e ⟨m,bound,lower,_⟩ x d ⟨h,n⟩
    exact (lower x d h).resolve_left fun ⟨f,b,hf⟩ =>
      n ⟨f,b,(adjoint basis U m).mp bound f d hf⟩

variable (z : F → Prop) (d : D)

/-- 对一项新组合，可能取到的恰是最大解中的项。 -/
theorem possible_iff (live : Possible (fits basis L U)) :
    (∃ m, fits basis L U m ∧ applyTo z m d) ↔ applyTo z (permitted basis U) d := by
  refine ⟨?_,fun h => ⟨_,⟨(exists_iff basis L U).mp live,
    (adjoint basis U _).mpr (fun _ _ => id)⟩,h⟩⟩
  rintro ⟨m,⟨_,upper⟩,f,e,h⟩
  exact ⟨f,e,(adjoint basis U m).mp upper f d h⟩

/-- 见于所有复原方案，恰有一条必有记录把该药位的全部可用来路限在新组合内。
    不必先认清由组合中的哪一方提供。反向构造把新组合中这一个药位全撤。 -/
theorem forced_iff (live : Possible (fits basis L U)) :
    Decision.shared (fits basis L U) (applyTo z) d ↔
    ∃ x, L x d ∧ ∀ f, basis x f → permitted basis U f d → z f := by
  constructor
  · rintro ⟨_,all⟩
    apply Classical.byContradiction
    intro absent
    let m : Relation F D := fun f a => permitted basis U f a ∧ (a = d → ¬z f)
    have good : fits basis L U m := by
      refine ⟨?_,(adjoint basis U m).mpr (fun _ _ h => h.1)⟩
      intro x a ha
      by_cases e : a = d
      · subst a
        apply Classical.byContradiction
        intro missing
        exact absent ⟨x,ha,fun f b p => Classical.byContradiction
          fun n => missing ⟨f,b,p,fun _ => n⟩⟩
      · obtain ⟨f,b,p⟩ := (exists_iff basis L U).mp live x a ha
        exact ⟨f,b,p,fun h => False.elim (e h)⟩
    obtain ⟨f,h,_,n⟩ := all m good
    exact n rfl h
  · rintro ⟨x,h,inside⟩
    refine ⟨live,fun m hm => ?_⟩
    obtain ⟨f,b,p⟩ := hm.1 x d h
    exact ⟨f,inside f b ((adjoint basis U m).mp hm.2 f d p),p⟩

/-- 上下界有缺口时，全部共同项仍可由同一映射同时达到。 -/
theorem attain_lower (live : Possible (fits basis L U)) :
    ∃ m, fits basis L U m ∧ applyTo z m = Decision.shared (fits basis L U) (applyTo z) := by
  let all := Decision.shared (fits basis L U) (applyTo z)
  let m : Relation F D := fun f a => permitted basis U f a ∧ (z f → all a)
  have h : fits basis L U m := by
    refine ⟨?_,(adjoint basis U m).mpr (fun _ _ v => v.1)⟩
    intro x a ha
    by_cases e : all a
    · obtain ⟨f,b,p⟩ := (exists_iff basis L U).mp live x a ha
      exact ⟨f,b,p,fun _ => e⟩
    · apply Classical.byContradiction
      intro missing
      exact e ((forced_iff basis L U z a live).mpr ⟨x,ha,fun f b p =>
        Classical.byContradiction fun n => missing ⟨f,b,p,fun zf => False.elim (n zf)⟩⟩)
  refine ⟨m,h,?_⟩
  funext a
  apply propext
  exact ⟨fun ⟨_,zj,_,w⟩ => w zj,fun e => e.2 m h⟩

/-- 在此合成假设下没有隐藏的药位联动。新组合的全部可行药列正好是一个区间。
    若另限量比、制法或配伍，须对整张投影再求交，不能分位保留。 -/
theorem interval (live : Possible (fits basis L U)) (y : D → Prop) :
    Core.image (fits basis L U) (applyTo z) y ↔
      Within (Decision.shared (fits basis L U) (applyTo z)) y ∧
      Within y (applyTo z (permitted basis U)) := by
  constructor
  · rintro ⟨m,h,rfl⟩
    exact ⟨fun _ e => e.2 m h,fun d e => (possible_iff basis L U z d live).mp ⟨m,h,e⟩⟩
  · rintro ⟨lo,hi⟩
    obtain ⟨m,h,eq⟩ := attain_lower basis L U z live
    let v : Relation F D := fun f a => m f a ∨ (y a ∧ permitted basis U f a)
    refine ⟨v,⟨?_,(adjoint basis U v).mpr ?_⟩,?_⟩
    · intro x a ha
      obtain ⟨f,b,p⟩ := h.1 x a ha
      exact ⟨f,b,.inl p⟩
    · exact fun f a p => p.elim ((adjoint basis U m).mp h.2 f a) And.right
    · funext a
      apply propext
      constructor
      · rintro ⟨f,b,p|p⟩
        · rw [← eq] at lo
          exact lo a ⟨f,b,p⟩
        · exact p.1
      · intro ha
        obtain ⟨f,b,p⟩ := hi a ha
        exact ⟨f,b,.inr ⟨ha,p⟩⟩
end MedicalHarness.Application.Mapping
