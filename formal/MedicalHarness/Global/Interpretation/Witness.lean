import MedicalHarness.Global.Interpretation.Scope

/-! 实例与类属的存在要求独立于全称规则。同一组事实共享绑定，各组在同一个
    关系解释中共存。允许域可非有限，证明不预设任何按求解结果缩小的域。 -/
namespace MedicalHarness.Global.Interpretation
open MedicalHarness.Global.Joint MedicalHarness.Global.Binding

variable {A B R P I S : Type}

structure Witness (A : Type) where
  frame : Frame
  domain : frame.Arg → Prop
  facts : List (frame.Arg → A)

def Witness.Realized (w : Witness A) (m : A → Prop) :=
  ∃ x, w.domain x ∧ ∀ f ∈ w.facts, m (f x)

def Witness.named (frame : Frame) (x : frame.Arg) (facts : List (frame.Arg → A)) : Witness A :=
  ⟨frame,(· = x),facts⟩

theorem named_iff (frame : Frame) (x : frame.Arg) (facts : List (frame.Arg → A)) (v : A → Prop) :
    (Witness.named frame x facts).Realized v ↔ contains v (facts.map fun f => f x) := by
  simp [Witness.Realized,Witness.named,contains]

/-- 只有在全局实体中确有该类实例，才满足这项非空要求。 -/
def Witness.inhabitedClass (domain : Event → Prop) (kind : Concept .kind) : Witness Judgment :=
  ⟨.episode,domain,[fun e => ⟨.actual,.member e kind⟩]⟩

theorem inhabited_iff (events : List Event) (k : Concept .kind) (v : Judgment → Bool) :
    (Witness.inhabitedClass (· ∈ events) k).Realized (reflectVal v) ↔
    (inhabitedClass events k).compile.eval v = true := by
  rw [Formula.compile_iff]
  simp [Witness.inhabitedClass,Witness.Realized,inhabitedClass,Formula.Holds,Frame.Arg]

/-- 任意两类间的有向包含。两项都作用于同一观察，不能只给各自独立的病例。 -/
def subclass (a b : Concept .kind) (e : Event) : Law Judgment :=
  ⟨[⟨.actual,.member e a⟩],some ⟨.actual,.member e b⟩⟩

theorem subclass_iff (events : List Event) (a b : Concept .kind) (v : Judgment → Prop) :
    (inclusion events a b).Holds v ↔ ∀ e ∈ events, obey v (subclass a b e) := by
  simp [inclusion,Formula.Holds,obey,contains,subclass]

abbrev Choice (w : I → Witness A) := (i : I) → (w i).frame.Arg

def Allowed (w : I → Witness A) (x : Choice w) :=
  ∀ i, (w i).domain (x i)

def initial (w : I → Witness A) (x : Choice w) (given : A → Prop) (a : A) :=
  given a ∨ ∃ i, ∃ f ∈ (w i).facts, f (x i) = a

def Coexists (laws : Law A → Prop) (w : I → Witness A) (given m : A → Prop) :=
  fits laws given m ∧ ∀ i, (w i).Realized m

theorem coexists_iff (laws : Law A → Prop) (w : I → Witness A) (given m : A → Prop) :
    Coexists laws w given m ↔ ∃ x, Allowed w x ∧ fits laws (initial w x given) m := by
  constructor
  · rintro ⟨⟨g,h⟩,all⟩
    let x : Choice w := fun i => Classical.choose (all i)
    have hx (i : I) := Classical.choose_spec (all i)
    refine ⟨x,fun i => (hx i).1,?_,h⟩
    rintro a (ha|⟨i,f,k,rfl⟩)
    · exact g a ha
    · exact (hx i).2 f k
  · rintro ⟨x,on,g,h⟩
    exact ⟨⟨fun a k => g a (.inl k),h⟩,fun i =>
      ⟨x i,on i,fun f k => g _ (.inr ⟨i,f,k,rfl⟩)⟩⟩

/-- 选择每个存在量的见证后，忘去选择变量恰好恢复原模型集合。 -/
theorem witness_projection (laws : Law A → Prop) (w : I → Witness A) (given : A → Prop) :
    ExactProjection (Coexists laws w given)
      (fun z : (A → Prop) × Choice w => Allowed w z.2 ∧ fits laws (initial w z.2 given) z.1)
      Prod.fst := by
  intro m
  rw [coexists_iff]
  constructor
  · rintro ⟨x,h,g⟩
    exact ⟨(m,x),⟨h,g⟩,rfl⟩
  · rintro ⟨⟨_,x⟩,h,rfl⟩
    exact ⟨x,h⟩

theorem combined_iff (laws : Law A → Prop) (w : I → Witness A) (given : A → Prop) :
    Possible (Coexists laws w given) ↔ ∃ x, Allowed w x ∧ Safe laws (initial w x given) := by
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨x,on,k⟩ := (coexists_iff _ _ _ _).mp h
    exact ⟨x,on,(joint_iff _ _).mp ⟨m,k⟩⟩
  · rintro ⟨x,on,k⟩
    exact ⟨_,(coexists_iff _ _ _ _).mpr ⟨x,on,canonical k⟩⟩

theorem reachable_iff (laws : Law A → Prop) (w : I → Witness A) (given : A → Prop)
    (branch : List A) :
    Reachable (Coexists laws w given) (fun m => contains m branch) ↔
      ∃ x, Allowed w x ∧ Safe laws (fun a => initial w x given a ∨ a ∈ branch) := by
  constructor
  · rintro ⟨m,h,g⟩
    obtain ⟨x,on,k⟩ := (coexists_iff _ _ _ _).mp h
    exact ⟨x,on,(Joint.reachable_iff _ _ _).mp ⟨m,k,g⟩⟩
  · rintro ⟨x,on,k⟩
    obtain ⟨m,h,g⟩ := (Joint.reachable_iff _ _ _).mpr k
    exact ⟨m,(coexists_iff _ _ _ _).mpr ⟨x,on,h⟩,g⟩

/-- 共享解释及规定共存的实例在所有输入之前固定。个别病例的补全才可随输入而变。 -/
theorem uniform_iff (domain : S → Prop) (laws : P → Law A → Prop) (w : I → Witness A)
    (given : S → A → Prop) :
    Uniform domain (fun px : P × {x : Choice w // Allowed w x} =>
      fun s => fits (laws px.1) (initial w px.2.val (given s))) ↔
      ∃ p x, Allowed w x ∧ ∀ s, domain s → Safe (laws p) (initial w x (given s)) := by
  constructor
  · rintro ⟨⟨p,⟨x,on⟩⟩,h⟩
    exact ⟨p,x,on,fun s hs => (joint_iff _ _).mp (h s hs)⟩
  · rintro ⟨p,x,on,h⟩
    exact ⟨⟨p,⟨x,on⟩⟩,fun s hs => (joint_iff _ _).mpr (h s hs)⟩

theorem registry_combined (d : Registry B R P) (bind : Allocation P R B A) (p : P)
    (sent : Law A → Prop) (receipt : ∀ q, sent q ↔ issued d bind p q)
    (w : I → Witness A) (given : A → Prop) :
    (∃ m, (theory d bind).Models p m ∧ (∀ a, given a → m a) ∧ ∀ i, (w i).Realized m) ↔
    ∃ x, Allowed w x ∧ Safe sent (initial w x given) := by
  rw [← combined_iff]
  simp only [registry_exact d bind p sent receipt,Possible,Coexists,fits]
  exact exists_congr fun m => ⟨fun h => ⟨⟨h.2.1,h.1⟩,h.2.2⟩,fun h => ⟨h.1.2,h.1.1,h.2⟩⟩

/-- 只能随着病例改变的取值留给补全。对明确指定的共享部分，正项加入输入，
    负项禁止激活。这里的假只表示证据赋值未取真，不生成否定证据。 -/
def fixedLaws (laws : Law A → Prop) (shared value : A → Prop) (q : Law A) :=
  laws q ∨ ∃ a, shared a ∧ ¬value a ∧ q = ⟨[a],none⟩

def fixedInput (given shared value : A → Prop) (a : A) :=
  given a ∨ (shared a ∧ value a)

theorem fixed_iff (laws : Law A → Prop) (given shared value m : A → Prop) :
    fits (fixedLaws laws shared value) (fixedInput given shared value) m ↔
    fits laws given m ∧ ∀ a, shared a → (m a ↔ value a) := by
  constructor
  · rintro ⟨g,h⟩
    refine ⟨⟨fun a t => g a (.inl t),fun r hr => h r (.inl hr)⟩,?_⟩
    intro a k
    refine ⟨fun x => Classical.byContradiction ?_,fun y => g a (.inr ⟨k,y⟩)⟩
    intro n
    obtain ⟨_,e,_⟩ := h _ (.inr ⟨a,k,n,rfl⟩) (by simp [contains,x])
    contradiction
  · rintro ⟨⟨g,h⟩,fixed⟩
    refine ⟨fun a t => t.elim (g a) (fun k => (fixed a k.1).mpr k.2),?_⟩
    rintro q (k|⟨a,x,n,rfl⟩)
    · exact h q k
    · intro k
      exact False.elim (n ((fixed a x).mp (k a (by simp))))

theorem fixed_uniform_iff (domain : S → Prop) (laws : P → Law A → Prop)
    (given : S → A → Prop) (shared : A → Prop) :
    Uniform domain (fun t : P × (A → Prop) => fun s m =>
      fits (laws t.1) (given s) m ∧ ∀ a, shared a → (m a ↔ t.2 a)) ↔
    ∃ p value, ∀ s, domain s →
      Safe (fixedLaws (laws p) shared value) (fixedInput (given s) shared value) := by
  constructor
  · rintro ⟨⟨p,v⟩,h⟩
    refine ⟨p,v,?_⟩
    intro s hs
    obtain ⟨m,k⟩ := h s hs
    exact (joint_iff _ _).mp ⟨m,(fixed_iff _ _ _ _ _).mpr k⟩
  · rintro ⟨p,v,h⟩
    exact ⟨⟨p,v⟩,fun s hs => ⟨_,(fixed_iff _ _ _ _ _).mp (canonical (h s hs))⟩⟩

end MedicalHarness.Global.Interpretation
