import MedicalHarness.Global.Interpretation.Witness

/-! 赋值范围与非空要求。判断取值以完整实参为自变量。没有肯定证据与有否定
    证据仍为两项。下列反模型只检验量词本身，不断言能扩张为全书模型。 -/
namespace MedicalHarness.Global.Interpretation.Quantifiers
open MedicalHarness.Global.Joint

variable {X A : Type}

/-- 以某一实参为例，要求此前件与后件同时成立。 -/
def realized (m : X → A → Prop) (r : Law A) (x : X) :=
  contains (m x) r.needs ∧ ∃ a, r.gives = some a ∧ m x a

def someAt (d : X → Prop) (m : X → A → Prop) (r : Law A) :=
  ∃ x, d x ∧ realized m r x

def each (d : X → Prop) (m : X → A → Prop) (r : Law A) :=
  ∀ x, d x → obey (m x) r

/-- 指定的一项只有另有同次观察要求时才承担前件。给定的实参不自由换人。 -/
def fixed (recorded : Bool) (x : X) (m : X → A → Prop) (r : Law A) :=
  obey (m x) r ∧ (recorded = true → contains (m x) r.needs)

theorem fixed_iff (x : X) (m : X → A → Prop) (r : Law A) :
    fixed true x m r ↔ realized m r x := by
  exact ⟨fun h => ⟨h.2 rfl,h.1 (h.2 rfl)⟩,fun h => ⟨fun _ => h.2,fun _ => h.1⟩⟩

/-- 选择变量只投影一次，不能分别给每项观察挑选有利的病例。 -/
theorem as_witness (f : Frame) (d : f.Arg → Prop) (m : f.Arg → A → Prop)
    (body : List A) (a : A) :
    someAt d m ⟨body,some a⟩ ↔
      (Witness.mk f d ((a :: body).map fun b x => (x,b))).Realized
        (fun p => m p.1 p.2) := by
  simp [someAt,realized,contains,Witness.Realized,and_comm]

theorem guarded_existence (d : X → Prop) (m : X → A → Prop) (r : Law A)
    (h : each d m r) :
    someAt d m r ↔ ∃ x, d x ∧ contains (m x) r.needs := by
  exact ⟨fun ⟨x,on,k⟩ => ⟨x,on,k.1⟩,fun ⟨x,on,k⟩ => ⟨x,on,k,h x on k⟩⟩

/-- 空域上的方向规则不要求见证。 -/
theorem empty_scope (m : X → A → Prop) (r : Law A) :
    each (fun _ => False) m r ∧ ¬someAt (fun _ => False) m r :=
  ⟨fun _ h => h.elim,fun ⟨_,h,_⟩ => h⟩

/-- 域内有对象而前件不成立时，存在一条成立的蕴含仍不能作存在见证。 -/
theorem inactive (x : X) (body : List A) (b : A) (hb : b ∈ body) (a : A) :
    let m := fun (_ : X) (_ : A) => False
    let r : Law A := ⟨body,some a⟩
    fixed false x m r ∧ each (fun _ => True) m r ∧ ¬someAt (fun _ => True) m r := by
  refine ⟨⟨fun h => (h b hb).elim,by simp⟩,fun _ _ h => (h b hb).elim,?_⟩
  exact fun ⟨_,_,h⟩ => h.1 b hb

/-- 两人都具备完整前件。只给指定一人的后件即可满足特指及存在，但不满足全称。
    若后件已在前件内，则该构造不适用。 -/
theorem fixed_not_each (x y : X) (ne : x ≠ y) (body : List A) (a : A) (fresh : a ∉ body) :
    ∃ m : X → A → Prop, (∀ z, contains (m z) body) ∧
      fixed true x m ⟨body,some a⟩ ∧ someAt (fun _ => True) m ⟨body,some a⟩ ∧
      ¬fixed true y m ⟨body,some a⟩ ∧ ¬each (fun _ => True) m ⟨body,some a⟩ := by
  let m := fun z b => b ∈ body ∨ (z = x ∧ b = a)
  have all (z : X) : contains (m z) body := fun _ h => .inl h
  have first : realized m ⟨body,some a⟩ x := ⟨all x,a,rfl,.inr ⟨rfl,rfl⟩⟩
  have other : ¬obey (m y) ⟨body,some a⟩ := by
    intro h
    obtain ⟨b,e,hb⟩ := h (all y)
    have eq : a = b := Option.some.inj e
    exact ne ((hb.resolve_left (eq ▸ fresh)).1.symm)
  exact ⟨m,all,(fixed_iff _ _ _).mpr first,⟨x,trivial,first⟩,
    fun h => other h.1,fun h => other (h y trivial)⟩

/-- 由成员推所属不蕴含逆向。 -/
theorem directed_only (x : X) (a b : A) (ne : a ≠ b) :
    ∃ m : X → A → Prop, each (fun _ => True) m ⟨[a],some b⟩ ∧
      ¬obey (m x) ⟨[b],some a⟩ := by
  refine ⟨fun _ z => z = b,fun _ _ _ => ⟨b,rfl,rfl⟩,?_⟩
  intro h
  obtain ⟨z,e,hz⟩ := h (by simp [contains])
  exact ne ((Option.some.inj e).trans hz)

/-- 显式列出的域可逐项验算，推广到原域须另证覆盖。 -/
theorem finite_scope (xs : List X) (d : X → Prop) (exactly : ∀ x, x ∈ xs ↔ d x)
    (m : X → A → Prop) (r : Law A) :
    (each d m r ↔ ∀ x ∈ xs, obey (m x) r) ∧
    (someAt d m r ↔ ∃ x ∈ xs, realized m r x) := by
  simp only [each,someAt,exactly,and_self,iff_self]

/-- 正的名录项数只保证名录非空。即使所有成员都已列出，也可没有任何病例。 -/
theorem count_scope (xs : List X) (n : Nat) (count : xs.length = n) (pos : 0 < n) :
    (∃ x, x ∈ xs) ∧ (∃ belongs : A → X → Prop, ¬∃ z x, x ∈ xs ∧ belongs z x) := by
  refine ⟨?_,fun _ _ => False,fun ⟨_,_,_,h⟩ => h⟩
  cases xs with
  | nil => simp [← count] at pos
  | cons x _ => exact ⟨x,by simp⟩

end MedicalHarness.Global.Interpretation.Quantifiers
