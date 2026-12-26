import MedicalHarness.Global.Books.BC
import MedicalHarness.Global.Semantics.Theory

/-! 同一条件、部位和主体上的外延。分投影与合成依各自的释义前提控制。
表里同见只给已记录部分的关系，不决定未记处的取值。 -/
namespace MedicalHarness.Global.Books.BC.Regions
open MedicalHarness.Studies MedicalHarness.Studies.BCCore

/-- c 表示复合项成立，a、b 分别表示同一对象在同一条件下具备两项。 -/
def Model (left right assemble c a b : Bool) :=
  (left = true → c = true → a = true) ∧
  (right = true → c = true → b = true) ∧
  (assemble = true → a = true → b = true → c = true)

theorem projection_iff (l r j : Bool) :
    ((∀ c a b, Model l r j c a b → c = true → a = true) ↔ l = true) ∧
    ((∀ c a b, Model l r j c a b → c = true → b = true) ↔ r = true) := by
  have witness : Model l r j true l r := ⟨fun h _ => h,fun h _ => h,fun _ _ _ => rfl⟩
  exact ⟨⟨fun h => h _ _ _ witness rfl,fun h _ _ _ m => m.1 h⟩,
         ⟨fun h => h _ _ _ witness rfl,fun h _ _ _ m => m.2.1 h⟩⟩

theorem assembly_iff (l r j : Bool) :
    (∀ c a b, Model l r j c a b → a = true → b = true → c = true) ↔ j = true := by
  have witness : Model l r j j true true := ⟨fun _ _ => rfl,fun _ _ => rfl,fun h _ _ => h⟩
  exact ⟨fun h => h _ _ _ witness rfl rfl,fun h _ _ _ m => m.2.2 h⟩

theorem singles_insufficient (l r j : Bool) :
    Model l r j false true false ∧ Model l r j false false true := by simp [Model]

/-- 两边都有资料且所记完全相同，也存在分别只向左或只向右补一例的模型。 -/
theorem overlap_open {α : Type} (recorded : α → Prop) (w : α) (miss : ¬recorded w) :
    ∃ a b : α → Prop, (∀ x, recorded x → a x ∧ b x) ∧ a w ∧ ¬b w :=
  ⟨fun t => recorded t ∨ t = w,recorded,fun _ h => ⟨.inl h,h⟩,.inr rfl,miss⟩

/- 第25条实有两项，整词在满足全书首轮记录的模型中仍可有、可无。 -/
set_option maxRecDepth 6000 in
set_option maxHeartbeats 3000000 in
theorem together_not_whole :
    let q := BCMore.bothTerms BCMore.together
    ∀ holds : Prop, ∃ m, Fits BC346.allRows m ∧ m (BCMore.middle q) ∧
      m (BCMore.qi q) ∧ (m q ↔ holds) := by
  intro q holds
  have x : has BC346.allRows (BCMore.middle q) = true := by unfold q; decide
  have y : has BC346.allRows (BCMore.qi q) = true := by unfold q; decide
  have z : has BC346.allRows q = false := by unfold q; decide
  let m := fun t => Records BC346.allRows t ∨ (t = q ∧ holds)
  have fits : Fits BC346.allRows m := fun _ h => .inl h
  refine ⟨m,fits,entails _ _ x m fits,entails _ _ y m fits,?_,fun h => .inr ⟨rfl,h⟩⟩
  rintro (h | h)
  · exact False.elim (Bool.false_ne_true (z.symm.trans ((has_iff _ _).mpr h)))
  · exact h.2

/-- 合取前件按给定对象、时段和制法求值。所有满足前件的证据集都使查询可援，
恰当且仅当查询要求的每一项都已由前件覆盖。未明示的条件不反读为否。 -/
theorem conditional_iff {α : Type} (p q : List α) :
    (∀ e : α → Prop, (∀ x ∈ p, e x) → ∀ x ∈ q, e x) ↔ ∀ x ∈ q, x ∈ p :=
  ⟨fun h => h (· ∈ p) (fun _ h => h),fun h _ ok _ member => ok _ (h _ member)⟩

theorem pairing_intersection (x y : Option Bool) :
    (ReadingConsequences.permits x y = true ↔ x = some true ∧ y = some true) ∧
    (ReadingConsequences.refuses x y = true ↔ x = some false ∨ y = some false) :=
  ReadingConsequences.explicit_iff x y

theorem paired_contrasts :
    (ReadingConsequences.permits (some true) none = false ∧
      ReadingConsequences.refuses (some true) none = false) ∧
    (ReadingConsequences.permits none (some true) = false ∧
      ReadingConsequences.refuses none (some true) = false) ∧
    has BC001.rows ⟨7,.main,"朮",.effect,"作煎餌，久服","","輕身"⟩ = true ∧
    has BC001.rows ⟨7,.main,"朮",.effect,"久服","","輕身"⟩ = false ∧
    has BC001.rows ⟨7,.main,"朮",.effect,"作煎餌","","輕身"⟩ = false := by decide

/-- 若两个词序在同一条件下共用甲乙两项，两个投影和逆合成都成立时，
两种词序在这个解释内同外延。把其中一项放开，即可令正序成立而反序不成立。 -/
theorem order_iff (l r j : Bool) :
    (∀ a b c d, Model l r j c a b → Model l r j d b a → c = d) ↔
    l = true ∧ r = true ∧ j = true := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro missing
    have yes : Model l r j true l r :=
      ⟨fun x _ => x,fun x _ => x,fun _ _ _ => rfl⟩
    have no : Model l r j false r l :=
      ⟨fun _ x => False.elim (Bool.false_ne_true x),
       fun _ x => False.elim (Bool.false_ne_true x),
       fun a b c => False.elim (missing ⟨c,b,a⟩)⟩
    exact Bool.false_ne_true (h _ _ _ _ yes no).symm
  · rintro ⟨rfl,rfl,rfl⟩ a b c d x y
    have f : c = true → d = true := fun h => y.2.2 rfl (x.2.1 rfl h) (x.1 rfl h)
    have g : d = true → c = true := fun h => x.2.2 rfl (y.2.1 rfl h) (y.1 rfl h)
    cases c <;> cases d <;> simp_all

/-- 两处通利句确实各有一组并列对象；同一引文切出两项不等于两种对象同义。
云实条另有只写杀虫的句子。 -/
theorem same_recording :
    has BC121.rows ⟨129,.main,"通草",.effect,"","通利","九竅、血脈、關節"⟩ = true ∧
    has BC346.rows ⟨361,.main,"蜚䖟",.effect,"","通利","血脈及九竅"⟩ = true ∧
    has BC161.rows ⟨167,.main,"雲實",.effect,"","殺","蟲"⟩ = true ∧
    has BC161.rows ⟨167,.main,"雲實",.effect,"","殺","魚"⟩ = false := by decide

end MedicalHarness.Global.Books.BC.Regions
