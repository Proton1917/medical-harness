import MedicalHarness.Global.Interpretation.Regions
import MedicalHarness.Global.Joint

/-! 同一行动的肯否只有在完整实参和适用条件上比较。动作对象与病人归属分开。
    允许某种做法、建议、禁止、实际发生以及观察到的结果各有自己的证据。 -/
namespace MedicalHarness.Global.Interpretation.ActionDomains
open MedicalHarness.Global.Interpretation.Regions

/-- event 含人、病程、发作与观察编号。这里的其他实参须由同指条件另给，
    两处都没有写明某项不构成同一性证明。 -/
structure Action (Operation Target Method : Type) where
  event : Event
  decision : Nat
  instant : Nat
  operation : Operation
  target : Target
  method : Method
  deriving DecidableEq

variable {Operation Target Method X : Type}

theorem key_iff (a b : Action Operation Target Method) :
    a = b ↔ a.event = b.event ∧ a.decision = b.decision ∧ a.instant = b.instant ∧
    a.operation = b.operation ∧ a.target = b.target ∧ a.method = b.method := by
  cases a; cases b; simp

structure Norms (X : Type) where
  advice : Region X
  permit : Region X
  ban : Region X
  done : Region X

def Excludes (m : Norms X) (advice permission : Prop) :=
  (advice → Disjoint m.advice m.ban) ∧ (permission → Disjoint m.permit m.ban)

def Valid (adv pos neg : Region X) (exclusiveA exclusiveP : Prop) (m : Norms X) :=
  Included adv m.advice ∧ Included pos m.permit ∧ Included neg m.ban ∧
    Excludes m exclusiveA exclusiveP

theorem valid_iff (adv pos neg : Region X) (exclusiveA exclusiveP : Prop) :
    Possible (Valid adv pos neg exclusiveA exclusiveP) ↔
    (exclusiveA → Disjoint adv neg) ∧ (exclusiveP → Disjoint pos neg) := by
  constructor
  · rintro ⟨m,a,p,n,x,y⟩
    exact ⟨fun h i v w => x h i (a i v) (n i w),fun h i v w => y h i (p i v) (n i w)⟩
  · intro h
    exact ⟨⟨adv,pos,neg,fun _ => False⟩,fun _ => id,fun _ => id,fun _ => id,h⟩

/-- 只有另加实施假设，规范才会限制实际发生。不使用未见来表示已禁止。 -/
theorem actual_open (adv pos neg : Region X) (e f : Prop) (x : X)
    (ok : Possible (Valid adv pos neg e f)) :
    Underdetermined (Valid adv pos neg e f) (fun m => m.done x) := by
  obtain ⟨m,h⟩ := ok
  exact ⟨⟨{m with done := (· = x)},h,rfl⟩,⟨{m with done := fun _ => False},h,id⟩⟩

def Requires (act : X) (guard : Prop) : Region X := fun x => guard ∧ x = act

/-- 单次比较。正面可以是建议或许可，须给出相应的互斥开关。
    附加的现象、假说及其他约束不在这个二项判据内。 -/
theorem pair_iff (a b : X) (guardA guardB exclusive : Prop) :
    Possible (Valid (fun _ => False) (Requires a guardA) (Requires b guardB) False exclusive) ↔
    ¬(exclusive ∧ guardA ∧ guardB ∧ a = b) := by
  rw [valid_iff]
  constructor
  · rintro ⟨_,h⟩ ⟨e,p,n,eq⟩
    exact h e a ⟨p,rfl⟩ ⟨n,eq⟩
  · intro h
    exact ⟨False.elim,fun e _ p n => h ⟨e,p.1,n.1,p.2.symm.trans n.2⟩⟩

/-- 前件另有允许域。若两边不能在同一证据里触发，强行统一动作也不会产生这组冲突。 -/
theorem activation_iff {S : Type} (inputs left right : Region S) (a b : X) (exclusive : Prop) :
    (∃ s, inputs s ∧ ¬Possible
      (Valid (fun _ => False) (Requires a (left s)) (Requires b (right s)) False exclusive)) ↔
    exclusive ∧ a = b ∧ Reachable inputs (Intersect left right) := by
  constructor
  · rintro ⟨s,g,n⟩
    obtain ⟨e,p,q,h⟩ := Classical.byContradiction fun k => n ((pair_iff _ _ _ _ _).mpr k)
    exact ⟨e,h,s,g,p,q⟩
  · rintro ⟨e,h,s,g,p,q⟩
    exact ⟨s,g,fun k => (pair_iff _ _ _ _ _).mp k ⟨e,p,q,h⟩⟩

/-- 对整个范围有效的判断可向子范围传递，范围内存在一种许可做法只能向上作存在推理。 -/
theorem universal_transfer (small large : Region X) :
    (∀ verdict, Included large verdict → Included small verdict) ↔ Included small large :=
  ⟨fun h => h _ (fun _ => id),fun i _ p => included_trans i p⟩

theorem existential_transfer (small large : Region X) :
    (∀ allowed, Overlap small allowed → Overlap large allowed) ↔ Included small large := by
  constructor
  · intro h a k
    obtain ⟨x,p,e⟩ := h (· = a) ⟨a,k,rfl⟩
    exact e ▸ p
  · exact fun sub _ ⟨a,p,q⟩ => ⟨a,sub a p,q⟩

theorem wrong_directions {small large : Region X} (proper : Strict small large) :
    (∃ allowed, Overlap large allowed ∧ ¬Overlap small allowed) ∧
    (∃ banned, Included small banned ∧ ¬Included large banned) := by
  obtain ⟨_,x,p,n⟩ := proper
  exact ⟨⟨(· = x),⟨x,p,rfl⟩,fun ⟨_,h,e⟩ => n (e ▸ h)⟩,
    ⟨small,fun _ => id,fun h => n (h x p)⟩⟩

/-- 存在许可和整类禁止的冲突精确依赖允许域是否全部落入禁域。
    允许域非空另验。只知两域有交点不足以作此推断。 -/
theorem scoped_iff (offered banned : Region X) :
    (∃ m : Norms X, Overlap offered m.permit ∧ Included banned m.ban ∧
      Disjoint m.permit m.ban) ↔ Outside offered banned := by
  constructor
  · rintro ⟨m,⟨x,v,p⟩,h,s⟩
    exact ⟨x,v,fun k => s x p (h x k)⟩
  · rintro ⟨x,px,n⟩
    exact ⟨⟨fun _ => False,(· = x),banned,fun _ => False⟩,⟨x,px,rfl⟩,
      fun _ => id,fun _ e k => n (e ▸ k)⟩

/-- 观察到汗出、原文期待汗解、施行发汗的记录不能互代。
    以下只给定前两项，明确实施与否没有额外规则。 -/
theorem result_not_action (observed expected : Prop) (h : observed) (e : expected) :
    Underdetermined (fun _ : Prop => observed ∧ expected) id :=
  ⟨⟨True,⟨h,e⟩,trivial⟩,⟨False,⟨h,e⟩,id⟩⟩

/-- 强合试验只增加这两个规范头的同次拒绝条件。删去该条件后，原有约束全部保留。 -/
def Stronger (rules : Joint.Law X → Prop) (p n : X) (q : Joint.Law X) :=
  rules q ∨ q = ⟨[p,n],none⟩

theorem strengthened_iff (rules : Joint.Law X → Prop) (given m : X → Prop) (p n : X) :
    Joint.fits (Stronger rules p n) given m ↔ Joint.fits rules given m ∧ ¬(m p ∧ m n) := by
  constructor
  · rintro ⟨g,h⟩
    refine ⟨⟨g,fun q k => h q (.inl k)⟩,?_⟩
    rintro ⟨a,b⟩
    obtain ⟨_,e,_⟩ := h _ (.inr rfl) (by simp [Joint.contains,a,b])
    contradiction
  · rintro ⟨⟨g,h⟩,apart⟩
    refine ⟨g,?_⟩
    rintro r (k|rfl)
    · exact h r k
    · intro k
      exact False.elim (apart ⟨k _ (by simp),k _ (by simp)⟩)

theorem joint_refutation {rules : Joint.Law X → Prop} {given : X → Prop} {p n : X}
    (pos : Joint.Derived rules given p) (neg : Joint.Derived rules given n) :
    ¬Possible (Joint.fits (Stronger rules p n) given) := by
  rintro ⟨m,ok⟩
  obtain ⟨base,no⟩ := (strengthened_iff _ _ _ _ _).mp ok
  exact no ⟨Joint.least base pos,Joint.least base neg⟩

end MedicalHarness.Global.Interpretation.ActionDomains
