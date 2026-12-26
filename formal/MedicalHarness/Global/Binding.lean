import MedicalHarness.Global.Coverage

/-! 规则保留书证与选择条件，正文、署名主张、试设分别进入采纳表。
否定证据是另一个输入，不依赖“没有看到肯定”。 -/
namespace MedicalHarness.Global.Binding
open MedicalHarness.Global.Joint

variable {A R P : Type}

inductive Test (A : Type) where
  | given (a : A)
  | top
  | bottom
  | together (x y : Test A)
  | either (x y : Test A)

def Test.Holds (v : A → Prop) : Test A → Prop
  | .given a => v a
  | .top => True
  | .bottom => False
  | .together x y => x.Holds v ∧ y.Holds v
  | .either x y => x.Holds v ∨ y.Holds v

def Test.expand : Test A → List (List A)
  | .given a => [[a]]
  | .top => [[]]
  | .bottom => []
  | .together x y => x.expand.flatMap fun u => y.expand.map fun v => u ++ v
  | .either x y => x.expand ++ y.expand

theorem split_needs (v : A → Prop) (u w : List A) :
    contains v (u ++ w) ↔ contains v u ∧ contains v w := by
  simp [contains]
  grind

theorem activation (v : A → Prop) (body : Test A) :
    body.Holds v ↔ ∃ terms ∈ body.expand, contains v terms := by
  induction body with
  | given a => simp [Test.Holds,Test.expand,contains]
  | top => simp [Test.Holds,Test.expand,contains]
  | bottom => simp [Test.Holds,Test.expand]
  | either x y hx hy =>
    simp only [Test.Holds,hx,hy,Test.expand,List.mem_append]
    grind
  | together x y hx hy =>
    simp only [Test.Holds,hx,hy,Test.expand,List.mem_flatMap,List.mem_map]
    constructor
    · rintro ⟨⟨xs,p,h⟩,⟨ys,q,k⟩⟩
      exact ⟨_,⟨xs,p,ys,q,rfl⟩,(split_needs v xs ys).mpr ⟨h,k⟩⟩
    · rintro ⟨_,⟨xs,p,ys,q,rfl⟩,h⟩
      exact ⟨⟨xs,p,((split_needs v xs ys).mp h).1⟩,⟨ys,q,((split_needs v xs ys).mp h).2⟩⟩

structure Rule (A : Type) where
  guard : Test A
  head : Option A

def Rule.Satisfied (r : Rule A) (v : A → Prop) :=
  r.guard.Holds v → ∃ a, r.head = some a ∧ v a

def Rule.emits (r : Rule A) (q : Law A) :=
  q.needs ∈ r.guard.expand ∧ q.gives = r.head

theorem projection (r : Rule A) (v : A → Prop) :
    r.Satisfied v ↔ ∀ q, r.emits q → obey v q := by
  constructor
  · intro h q hq ready
    rw [hq.2]
    exact h ((activation _ _).mpr ⟨_,hq.1,ready⟩)
  · intro h ready
    obtain ⟨x,hx,m⟩ := (activation _ _).mp ready
    exact h ⟨x,r.head⟩ ⟨hx,rfl⟩ m

/-- 引证表先满足原句、位置、分项及读法的检查。引用一个观点不要求启用该观点。 -/
structure Registry (A R P : Type) where
  index : Inventory.Index
  records : SemanticRecords.Tables
  references : R → Citation → Prop
  valid : ∀ r c, references r c → c.Valid index records
  hypothesis : R → Prop
  use : P → R → Prop
  warranted : ∀ p r, use p r → hypothesis r ∨ ∃ c, references r c
  interpretation : P → R → Rule A

def Registry.theory (d : Registry A R P) : CorpusTheory R P (A → Prop) :=
  ⟨d.index,d.records,d.references,d.valid,d.hypothesis,d.use,d.warranted,
    fun p r => (d.interpretation p r).Satisfied⟩

def Registry.selected (d : Registry A R P) (p : P) (q : Law A) :=
  ∃ r, d.use p r ∧ (d.interpretation p r).emits q

theorem exact_registry (d : Registry A R P) (p : P) (sent : Law A → Prop)
    (receipt : ∀ q, sent q ↔ d.selected p q) (v : A → Prop) :
    d.theory.Models p v ↔ ∀ q, sent q → obey v q :=
  corpus_exact d.theory p (fun r => (d.interpretation p r).emits) sent receipt
    (fun r _ v => projection (d.interpretation p r) v) v

theorem common_registry {S : Type} (d : Registry A R P) (p : P) (sent : Law A → Prop)
    (receipt : ∀ q, sent q ↔ d.selected p q) (observed : S → A → Prop) :
    (∃ m : S → A → Prop, ∀ s, d.theory.Models p (m s) ∧ ∀ a, observed s a → m s a) ↔
     ∀ s, Safe sent (observed s) := by
  constructor
  · rintro ⟨m,all⟩ s
    exact (joint_iff _ _).mp ⟨m s,(all s).2,(exact_registry d p sent receipt _).mp (all s).1⟩
  · intro h
    exact ⟨fun s => Derived sent (observed s),
      fun s => ⟨(exact_registry d p sent receipt _).mpr (canonical (h s)).2,(canonical (h s)).1⟩⟩

/-- 编译后可复用同一条约束，但有两处分项映射到它时，只去掉一处仍须保留它。 -/
theorem still_required (d : Registry A R P) (p : P) (q : Law A) (r : R)
    (on : d.use p r) (emitted : (d.interpretation p r).emits q)
    (sent : Law A → Prop) (receipt : ∀ x, sent x ↔ d.selected p x) : sent q :=
  (receipt q).mpr ⟨r,on,emitted⟩

end MedicalHarness.Global.Binding
