import MedicalHarness.Global.Books.BC.Regions

/-! 本草主治与功效的明载关系。对象包含承受者、部位和条件，属性包含陈述角色。
形式概念的外延与内涵只依给定关系确定，不给未见之处赋否定。 -/
namespace MedicalHarness.Global.Books.BC.Limits

variable {O A : Type} (inc : O → A → Prop)

def extent (p : A → Prop) (o : O) := ∀ a, p a → inc o a
def intent (x : O → Prop) (a : A) := ∀ o, x o → inc o a
def close (p : A → Prop) := intent inc (extent inc p)

theorem extensive (p : A → Prop) (a : A) (h : p a) : close inc p a :=
  fun _ hx => hx a h

theorem monotone (p q : A → Prop) (h : ∀ a, p a → q a) (a : A) (ha : close inc p a) :
    close inc q a :=
  fun o hx => ha o (fun t ht => hx t (h t ht))

theorem same_extent (p : A → Prop) (o : O) :
    extent inc (close inc p) o ↔ extent inc p o :=
  ⟨fun h a ha => h a (extensive inc p a ha),fun h _ ha => ha o h⟩

theorem idempotent (p : A → Prop) (a : A) :
    close inc (close inc p) a ↔ close inc p a :=
  ⟨fun h o ho => h o ((same_extent inc p o).mpr ho),extensive inc _ a⟩

/-- 恰好所有对象行的任意交都是闭集，每个闭集均由自身外延的所有行相交而得。 -/
theorem fixed_iff (p : A → Prop) :
    (∀ a, close inc p a ↔ p a) ↔ ∃ x, ∀ a, intent inc x a ↔ p a := by
  constructor
  · exact fun h => ⟨extent inc p,h⟩
  · rintro ⟨x,h⟩ a
    refine ⟨fun ha => (h a).mp ?_,extensive inc p a⟩
    exact fun o ho => ha o (fun t ht => (h t).mpr ht o ho)

/-- 报告一条表内包含还须给出满足前件的对象。 -/
def supported (p : A → Prop) (a : A) := (∃ o, extent inc p o) ∧ close inc p a

theorem no_empty_evidence (p : A → Prop) (none : ¬∃ o, extent inc p o) (a : A) :
    close inc p a ∧ ¬supported inc p a :=
  ⟨fun o ho => (none ⟨o,ho⟩).elim, fun h => none h.1⟩

/-- 在完整原表上只补一个格，保留其他所有项。等外延可变成任一方向的真包含。 -/
def addCell (w : O) (a : A) (o : O) (b : A) := inc o b ∨ (o = w ∧ b = a)

theorem open_pair (a b : A) (ab : a ≠ b) (same : ∀ o, inc o a ↔ inc o b)
    (w : O) (absent : ¬inc w a) :
    (∀ o c, inc o c → addCell inc w a o c) ∧
    (∀ o, addCell inc w a o b → addCell inc w a o a) ∧
    (addCell inc w a w a ∧ ¬addCell inc w a w b) := by
  refine ⟨fun _ _ h => .inl h,?_,.inr ⟨rfl,rfl⟩,?_⟩
  · rintro o (h | ⟨_,eq⟩)
    · exact .inl ((same o).mpr h)
    · exact (ab eq.symm).elim
  · rintro (h | ⟨_,eq⟩)
    · exact absent ((same w).mpr h)
    · exact ab eq.symm

theorem overlap_only (a b : A) (x y z : O) (_both : inc x a ∧ inc x b)
    (left : inc y a ∧ ¬inc y b) (right : inc z b ∧ ¬inc z a) :
    ¬supported inc (· = a) b ∧ ¬supported inc (· = b) a :=
  ⟨fun h => left.2 (h.2 y (by rintro _ rfl; exact left.1)),
   fun h => right.2 (h.2 z (by rintro _ rfl; exact right.1))⟩

end MedicalHarness.Global.Books.BC.Limits
