import MedicalHarness.Application.Decision
import MedicalHarness.Unified.Supplement

/-! 药物方案固定后，每一状态的后继是一个关系值。上下界只记录既有依据。
    是否须有至少一个后继另给。对动作表，对齐当次实服与复察；对病情表，另核结局。 -/
namespace MedicalHarness.Application.Transition
open MedicalHarness.Global MedicalHarness.Global.Joint MedicalHarness.Unified

variable {Y V X F : Type}
abbrev Row (Y : Type) := Y → Prop

structure Cell (Y : Type) where
  lower : Row Y
  upper : Row Y
  require : Prop
  compatible : Within lower upper
  has : require → Possible upper

variable (c : Cell Y)

def ok (r : Row Y) := Within c.lower r ∧ Within r c.upper ∧ (c.require → Possible r)
def hits (g r : Row Y) := ∃ y, r y ∧ g y
def ensures (g r : Row Y) := Possible r ∧ Within r g

theorem upper_valid : ok c c.upper := ⟨c.compatible,fun _ => id,c.has⟩

private theorem add (y : Y) (h : c.upper y) : ok c (fun z => c.lower z ∨ z = y) :=
  ⟨fun _ x => .inl x,fun z x => x.elim (c.compatible z) (fun e => e ▸ h),
   fun _ => ⟨y,.inr rfl⟩⟩

/-- 在全部合规补值中可以命中目标，或所有补值都能命中。 -/
theorem hit_bounds (g : Row Y) :
    (Reachable (ok c) (hits g) ↔ hits g c.upper) ∧
    (Forced (ok c) (hits g) ↔ hits g c.lower ∨ (c.require ∧ Within c.upper g)) := by
  refine ⟨⟨?_,fun h => ⟨_,upper_valid c,h⟩⟩,?_⟩
  · rintro ⟨_,hr,y,u,h⟩
    exact ⟨y,hr.2.1 y u,h⟩
  constructor
  · rintro ⟨_,all⟩
    by_cases low : hits g c.lower
    · exact .inl low
    refine .inr ⟨?_,?_⟩
    · exact Classical.byContradiction fun n =>
        low (all _ ⟨fun _ => id,c.compatible,fun h => (n h).elim⟩)
    intro y hy
    obtain ⟨z,(h|e),p⟩ := all _ (add c y hy)
    · exact (low ⟨z,h,p⟩).elim
    exact e ▸ p
  · refine fun h => ⟨⟨_,upper_valid c⟩,fun r hr => ?_⟩
    rcases h with ⟨y,p,q⟩|⟨a,b⟩
    · exact ⟨y,hr.1 _ p,q⟩
    obtain ⟨y,p⟩ := hr.2.2 a
    exact ⟨y,p,b y (hr.2.1 y p)⟩

/-- 所有后继都须满足的目标不能靠空集取得。 -/
theorem ensure_bounds (g : Row Y) :
    (Reachable (ok c) (ensures g) ↔ Within c.lower g ∧ hits g c.upper) ∧
    (Forced (ok c) (ensures g) ↔ Within c.upper g ∧ (c.require ∨ Possible c.lower)) := by
  constructor <;> constructor
  · rintro ⟨r,h,⟨y,hy⟩,k⟩
    exact ⟨fun z p => k z (h.1 z p),y,h.2.1 _ hy,k _ hy⟩
  · rintro ⟨base,y,h,k⟩
    exact ⟨_,add c y h,⟨y,.inr rfl⟩,fun z p => p.elim (base z) (fun e => e ▸ k)⟩
  · rintro ⟨_,all⟩
    refine ⟨(all _ (upper_valid c)).2,?_⟩
    by_cases n : c.require
    · exact .inl n
    · exact .inr (all _ ⟨fun _ => id,c.compatible,fun p => (n p).elim⟩).1
  · rintro ⟨sub,live⟩
    refine ⟨⟨_,upper_valid c⟩,fun r hr => ⟨?_,fun i h => sub _ (hr.2.1 i h)⟩⟩
    rcases live with a | ⟨i,h⟩
    · exact hr.2.2 a
    · exact ⟨i,hr.1 _ h⟩

/-- 观察后继时，先取整组后继的像。保留非空要求就没有投影损失。 -/
def observe (p : Y → V) : Cell V where
  lower := Core.image c.lower p
  upper := Core.image c.upper p
  require := c.require
  compatible := by rintro _ ⟨i,h,rfl⟩; exact ⟨i,c.compatible i h,rfl⟩
  has := by intro n; obtain ⟨i,h⟩ := c.has n; exact ⟨p i,i,h,rfl⟩

theorem projected (p : Y → V) :
    ExactProjection (ok (observe c p)) (ok c) (fun r => Core.image r p) := by
  apply Core.projection
  · intro r hr
    refine ⟨?_,?_,?_⟩
    · rintro _ ⟨i,h,rfl⟩
      exact ⟨i,hr.1 i h,rfl⟩
    · rintro _ ⟨i,h,rfl⟩
      exact ⟨i,hr.2.1 i h,rfl⟩
    · intro n
      obtain ⟨i,h⟩ := hr.2.2 n
      exact ⟨p i,i,h,rfl⟩
  · intro b hb
    let r := fun y => c.upper y ∧ b (p y)
    refine ⟨r,⟨fun i h => ⟨c.compatible _ h,hb.1 _ ⟨i,h,rfl⟩⟩,fun _ u => u.1,?_⟩,?_⟩
    · intro n
      obtain ⟨j,h⟩ := hb.2.2 n
      obtain ⟨i,k,rfl⟩ := hb.2.1 _ h
      exact ⟨i,k,h⟩
    · funext i
      apply propext
      constructor
      · rintro ⟨_,⟨_,h⟩,rfl⟩
        exact h
      · intro h
        obtain ⟨j,hj,rfl⟩ := hb.2.1 i h
        exact ⟨j,⟨hj,h⟩,rfl⟩

def fixed (i : Y) := ∀ r, ok c r → r i
def empty := ok c (fun _ => False)

/-- 三项合用给出方义商的完整读数。非空且上界只有一个点会强制该点出现。 -/
theorem classes (d : Cell Y) :
    ok c = ok d ↔ c.upper = d.upper ∧ fixed c = fixed d ∧ (empty c ↔ empty d) := by
  have transfer (a b : Cell Y) (hi : a.upper = b.upper)
      (lo : fixed a = fixed b) (e : empty a → empty b) (r : Row Y) (h : ok a r) : ok b r := by
    refine ⟨?_,hi ▸ h.2.1,?_⟩
    · intro i v
      have u : fixed b i := fun _ u => u.1 i v
      rw [← lo] at u
      exact u _ h
    · intro n
      by_cases live : Possible r
      · exact live
      have z : r = fun _ => False := funext fun i =>
        propext ⟨fun x => live ⟨i,x⟩,False.elim⟩
      rw [z] at h
      obtain ⟨_,hn⟩ := (e h).2.2 n
      exact hn.elim
  constructor
  · intro eq
    have a := upper_valid c
    have b := upper_valid d
    rw [eq] at a
    rw [← eq] at b
    refine ⟨funext fun i => propext ⟨a.2.1 i,b.2.1 i⟩,?_,?_⟩
    · unfold fixed
      rw [eq]
    · unfold empty
      rw [eq]
  · rintro ⟨hi,lo,e⟩
    exact funext fun r => propext ⟨transfer c d hi lo e.mp r,transfer d c hi.symm lo.symm e.mpr r⟩

/-- 各格相互独立时，同一张方满足各状态目标等价于一份同时实现所有目标的算子。
    跨诊共用的剂量或读法须先纳入 F。 -/
theorem joint (cells : X → F → Cell Y) (goal : X → Row Y → Prop) (a : F) :
    (∀ x, Reachable (ok (cells x a)) (goal x)) ↔
    ∃ φ : X → Row Y, ∀ x, ok (cells x a) (φ x) ∧ goal x (φ x) :=
  (Core.fixed (fun x r => ok (cells x a) r ∧ goal x r)).symm

section Meaning
variable {A G K : Type} (T : X → Prop) (valid : X → F → A → Prop)
  (effect : X → A → G → Prop) (later : X → A → V)

/-- A 是同一制本、量比、处理条件与后续的一份完整实现。
    整组作用及后继读数须出自这一份实现。 -/
def answer (x : X) (goals : Row G) (test : V → Prop) (f : F) :=
  ∃ a, valid x f a ∧ Within goals (effect x a) ∧ test (later x a)

/-- 对每个候选均有保持后继读数、承担不少于原有要求的替代。 -/
def replaces (f k : F) := ∀ x, T x → ∀ a, valid x f a →
  ∃ b, valid x k b ∧ Within (effect x a) (effect x b) ∧ later x a = later x b

/-- 在任意补证后仍保留原方能答的全部目标和后续检验，恰为逐份实现能被替代。
    必要方向取单状态、全部所能承担的作用和指定的后继读数。 -/
theorem survives_iff (f k : F) :
    (∀ D, Within D T → ∀ goals test,
      Decision.shared D (fun x => answer valid effect later x goals test) f →
      Decision.shared D (fun x => answer valid effect later x goals test) k) ↔
    replaces T valid effect later f k := by
  constructor
  · intro h x hx a ha
    have r := h (fun y => y = x) (by rintro _ rfl; exact hx) (effect x a)
      (fun v => later x a = v)
    exact (r ⟨⟨x,rfl⟩,by rintro _ rfl; exact ⟨a,ha,fun _ => id,rfl⟩⟩).2 x rfl
  · rintro rep D sub goals test ⟨live,all⟩
    refine ⟨live,fun x hx => ?_⟩
    obtain ⟨a,ha,g,t⟩ := all x hx
    obtain ⟨b,hb,m,e⟩ := rep x (sub _ hx) a ha
    exact ⟨b,hb,fun i h => m i (g i h),e ▸ t⟩

def signature (f : F) (x : X) (goals : Row G) (test : V → Prop) :=
  T x ∧ answer valid effect later x goals test f

/-- 读方名、向量或任意其他标签时，能完整恢复上述方义的充要条件。 -/
theorem label_iff (label : F → K) :
    Core.Determines (fun _ => True) label (signature T valid effect later) ↔
    ∀ f k, label f = label k → replaces T valid effect later f k := by
  constructor
  · intro same f k e x hx a h
    have eq := same f k trivial trivial e
    have pass : signature T valid effect later f x (effect x a) (fun v => later x a = v) :=
      ⟨hx,a,h,fun _ => id,rfl⟩
    rw [eq] at pass
    exact pass.2
  · intro rep f k _ _ e
    funext x g test
    have step (u v : F) (eq : label u = label v) :
        signature T valid effect later u x g test → signature T valid effect later v x g test := by
      rintro ⟨hx,a,h,m,t⟩
      obtain ⟨b,r,n,w⟩ := rep u v eq x hx a h
      exact ⟨hx,b,r,fun i hi => n i (m i hi),w ▸ t⟩
    exact propext ⟨step f k e,step k f e.symm⟩
end Meaning

end MedicalHarness.Application.Transition
