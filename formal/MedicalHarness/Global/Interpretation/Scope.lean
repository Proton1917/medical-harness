import MedicalHarness.Global.Interpretation.Columns

/-! 固定参数的解释与规则实例化。不同来源可对齐同一对象，作用域不得由出处号决定。 -/
namespace MedicalHarness.Global.Interpretation
open MedicalHarness.Global.Joint MedicalHarness.Global.Binding

/-- 事件标识在同次发作内取值。编号顺序与真实先后无关。 -/
structure Pair where
  episode : Episode
  first : Nat
  second : Nat

def Pair.left (p : Pair) : Event := ⟨p.episode,p.first⟩
def Pair.right (p : Pair) : Event := ⟨p.episode,p.second⟩

theorem pair_before (t : Event → Nat) (p : Pair) :
    Event.Before t p.left p.right ↔ t p.left < t p.right :=
  ⟨And.right,fun h => ⟨rfl,h⟩⟩

/-- 与全表变量表对应，观察、决定及发作继承同一病程和患者。 -/
inductive Frame where
  | episode | course | decision | recipe | material | calendar | entity | text | eventPair
  deriving DecidableEq, Repr

structure Recipe where
  prescription : Concept .prescription
  preparation : Concept .preparation

structure Material where
  substance : Concept .material
  part : Option (Concept .site)
  process : Option (Concept .preparation)

structure TextClaim where
  work : String
  speaker : String
  claim : Semantics.Claim

def Frame.Arg : Frame → Type
  | .episode => Event
  | .course => Course × Nat
  | .decision => Episode × Nat × Nat
  | .recipe => Recipe
  | .material => Material
  | .calendar => Nat × Nat
  | .entity => (d : Domain) × Concept d
  | .text => TextClaim
  | .eventPair => Pair

/-- 明示肯否先于编译确定。被否定的子条件只使用反向证据。 -/
inductive Condition (B : Type) where
  | literal (b : B)
  | neg (x : Condition B)
  | both (x y : Condition B)
  | oneOf (x y : Condition B)

variable {A B R P : Type}

def Condition.support (m : Bool → B → Prop) (polarity : Bool) : Condition B → Prop
  | .literal b => m polarity b
  | .neg x => x.support m (!polarity)
  | .both x y =>
    if polarity then x.support m true ∧ y.support m true
    else x.support m false ∨ y.support m false
  | .oneOf x y =>
    if polarity then x.support m true ∨ y.support m true
    else x.support m false ∧ y.support m false

def Condition.test (code : Bool → B → A) (positive : Bool) : Condition B → Test A
  | .literal b => .given (code positive b)
  | .neg x => x.test code (!positive)
  | .both x y =>
    if positive then .together (x.test code true) (y.test code true)
    else .either (x.test code false) (y.test code false)
  | .oneOf x y =>
    if positive then .either (x.test code true) (y.test code true)
    else .together (x.test code false) (y.test code false)

theorem polarity_iff (c : Condition B) (code : Bool → B → A) (v : A → Prop) (pos : Bool) :
    (c.test code pos).Holds v ↔ c.support (fun p b => v (code p b)) pos := by
  induction c generalizing pos with
  | literal b => rfl
  | neg x ih => exact ih _
  | both x y hx hy | oneOf x y hx hy =>
    cases pos <;> simp [Condition.test,Condition.support,Test.Holds,hx,hy]

theorem guard_iff (code : Bool → B → A) (v : A → Prop)
    (when exclusion : Condition B) :
    (∃ terms ∈ (Test.together (when.test code true) (exclusion.test code false)).expand,
      contains v terms) ↔
      when.support (fun p b => v (code p b)) true ∧
      exclusion.support (fun p b => v (code p b)) false := by
  rw [← activation,Test.Holds,polarity_iff,polarity_iff]

/-- B 为模板的原子，A 为解释后带完整参数的原子。同一条规则的每个位置
    始终使用同一个 e。allows 界定可绑定对象，不以推理成功作为筛选条件。 -/
structure Scope (B A : Type) where
  frame : Frame
  allows : frame.Arg → Prop
  decode : frame.Arg → B → A

def Scope.specialize (s : Scope B A) (e : s.frame.Arg) (r : Rule B) (v : A → Prop) :=
  r.Satisfied (v ∘ s.decode e)

def Scope.all (s : Scope B A) (r : Rule B) (v : A → Prop) :=
  ∀ e, s.allows e → s.specialize e r v

def Scope.emits (s : Scope B A) (r : Rule B) (q : Law A) :=
  ∃ e, s.allows e ∧ ∃ b, r.emits b ∧ ground (s.decode e) b = q

theorem specialization (s : Scope B A) (r : Rule B) (v : A → Prop) :
    s.all r v ↔ ∀ q, s.emits r q → obey v q := by
  constructor
  · rintro h _ ⟨e,on,b,t,rfl⟩
    exact (ground_iff _ _ _).mpr ((projection _ _).mp (h e on) b t)
  · intro h e on
    exact (projection _ _).mpr fun b t => (ground_iff _ _ _).mp (h _ ⟨e,on,b,t,rfl⟩)

def Scope.atOne (s : Scope B A) (x : s.frame.Arg) : Scope B A :=
  {s with allows := fun e => e = x ∧ s.allows e}

theorem instance_iff (s : Scope B A) (x : s.frame.Arg) (on : s.allows x)
    (r : Rule B) (v : A → Prop) :
    (s.atOne x).all r v ↔ s.specialize x r v := by
  exact ⟨fun h => h x ⟨rfl,on⟩,fun h e he => he.1.symm ▸ h⟩

abbrev Allocation (P R B A : Type) := P → R → Scope B A

def theory (d : Registry B R P) (bind : Allocation P R B A) : CorpusTheory R P (A → Prop) :=
  ⟨d.index,d.records,d.references,d.valid,d.hypothesis,d.use,d.warranted,
    fun p r => (bind p r).all (d.interpretation p r)⟩

def issued (d : Registry B R P) (bind : Allocation P R B A) (p : P) (q : Law A) :=
  ∃ r, d.use p r ∧ (bind p r).emits (d.interpretation p r) q

/-- 逐条含义分开绑定之后才合并相同的已绑定规则。 -/
theorem registry_exact (d : Registry B R P) (bind : Allocation P R B A) (p : P)
    (sent : Law A → Prop) (receipt : ∀ q, sent q ↔ issued d bind p q) (v : A → Prop) :
    (theory d bind).Models p v ↔ ∀ q, sent q → obey v q :=
  corpus_exact (theory d bind) p (fun r => (bind p r).emits (d.interpretation p r))
    sent receipt (fun _ _ _ => specialization _ _ _) v

end MedicalHarness.Global.Interpretation
