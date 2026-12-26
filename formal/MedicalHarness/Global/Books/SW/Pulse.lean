import MedicalHarness.Global.Semantics.Scope
import MedicalHarness.Studies.SWMore17
import MedicalHarness.Studies.SW46

/-! 《素问》脉候。观测事件包括人、病程、发作和本次诊察。位另列，
    “肾肝并浮”和左右对举在一个事件中要求多个部位，不消去各自的部位。 -/
namespace MedicalHarness.Global.Books.SW.Pulse
open MedicalHarness.Studies

structure Site where
  side : String
  location : String
  method : String
  deriving DecidableEq

abbrev Evidence := Event → Site → String → Prop

def Seen (v : Evidence) (e : Event) (p : Site) (signs : List String) :=
  ∀ s ∈ signs, v e p s

theorem conjunction (v : Evidence) (e : Event) (p : Site) (xs ys : List String) :
    Seen v e p (xs ++ ys) ↔ Seen v e p xs ∧ Seen v e p ys := by
  simp [Seen,or_imp,forall_and]

theorem component {v : Evidence} {e p xs ys} (h : Seen v e p xs) (sub : ys ⊆ xs) :
    Seen v e p ys := fun _ hy => h _ (sub hy)

/-- 相同定位的两候可析出或合读。仅为该次脉候的交集，不是把带此词的
    古籍诊断全部换成两条独立判断。 -/
theorem same_site (v : Evidence) (e : Event) (p : Site) (q : String) :
    Seen v e p ["浮",q] ↔ v e p "浮" ∧ v e p q := by
  simp [Seen]

/-- 不同事件或部位上的分见，不保证任何一处复合脉。 -/
theorem cannot_pool (e f : Event) (p q : Site) (s : String) (other : s ≠ "浮")
    (separate : e ≠ f ∨ p ≠ q) :
    ∃ v : Evidence, v e p "浮" ∧ v f q s ∧ ¬∃ g r, Seen v g r ["浮",s] := by
  refine ⟨fun g r a => (g = e ∧ r = p ∧ a = "浮") ∨ (g = f ∧ r = q ∧ a = s),
          .inl ⟨rfl,rfl,rfl⟩,.inr ⟨rfl,rfl,rfl⟩,?_⟩
  rintro ⟨g,r,h⟩
  rcases h "浮" (by simp) with ⟨rfl,rfl,_⟩|⟨_,_,eq⟩
  · rcases h s (by simp) with ⟨_,_,eq⟩|⟨rfl,rfl,_⟩
    · exact other eq
    · simp at separate
  · exact other eq.symm

/-- 沉细数散中，散是第四项。三项齐全不能补第四项，四项齐全可以投影前三项。 -/
theorem three_four (e : Event) (p : Site) :
    (∀ v, Seen v e p ["沉","细","数","散"] → Seen v e p ["沉","细","数"]) ∧
    (∃ v, Seen v e p ["沉","细","数"] ∧ ¬Seen v e p ["沉","细","数","散"]) := by
  refine ⟨fun _ h => component h (by simp),fun _ _ a => a ∈ ["沉","细","数"],?_,?_⟩
  · exact fun _ h => h
  · exact fun h => (by decide : "散" ∉ ["沉","细","数"]) (h "散" (by simp))

/-- 两个联合脉的共同分量不能把紧与数互换。额外第三候并不取消前两候。 -/
theorem floating_pairs (e : Event) (p : Site) :
    (∀ v, Seen v e p ["浮","紧","数"] ↔ Seen v e p ["浮","紧"] ∧ Seen v e p ["浮","数"]) ∧
    (∃ v, Seen v e p ["浮","紧"] ∧ ¬Seen v e p ["浮","数"]) ∧
    (∃ v, Seen v e p ["浮","数"] ∧ ¬Seen v e p ["浮","紧"]) := by
  refine ⟨fun v => ?_,⟨fun _ _ a => a ∈ ["浮","紧"],?_⟩,⟨fun _ _ a => a ∈ ["浮","数"],?_⟩⟩
  · simp [Seen,and_assoc]
    exact fun h _ _ => h
  · simp [Seen]
  · simp [Seen]

/-- 《平人气象论》的条件是滑、浮、疾。疾不凭速率相似换成数。 -/
theorem recent (e : Event) (p : Site) :
    (∀ m, SWCore.Valid SWMore17.combinationRules
      [⟨.sign,"滑"⟩,⟨.sign,"浮"⟩,⟨.sign,"疾"⟩] m → m ⟨.kind,"新病"⟩) ∧
    SWCore.OpenAt SWMore17.combinationRules
      [⟨.sign,"滑"⟩,⟨.sign,"浮"⟩,⟨.sign,"数"⟩] ⟨.kind,"新病"⟩ ∧
    (∃ v, Seen v e p ["滑","浮","数"] ∧ ¬Seen v e p ["滑","浮","疾"]) :=
  ⟨SWMore17.combinationTest1.1,SWCore.undecided (by decide),
    fun _ _ a => a ∈ ["滑","浮","数"],by simp [Seen]⟩

def left : Site := ⟨"左","脉",""⟩
def right : Site := ⟨"右","脉",""⟩

def bilateral : Evidence :=
  fun _ p q => (p = right ∧ q ∈ ["沉","紧"]) ∨ (p = left ∧ q ∈ ["浮","迟"])

theorem winter_exam (e : Event) :
    Seen bilateral e right ["沉","紧"] ∧ Seen bilateral e left ["浮","迟"] ∧
    ¬(∃ p, Seen bilateral e p ["浮","紧"]) ∧
    (∀ m, SWCore.Valid SW46.rules
      [⟨.context,"厥"⟩,⟨.time,"冬"⟩,⟨.sign,"右沉紧"⟩,⟨.sign,"左浮迟"⟩] m →
      m ⟨.site,"主病在肾"⟩) ∧
    SWCore.OpenAt SW46.rules
      [⟨.context,"厥"⟩,⟨.sign,"右沉紧"⟩,⟨.sign,"左浮迟"⟩] ⟨.site,"主病在肾"⟩ := by
  refine ⟨fun _ h => .inl ⟨rfl,h⟩,fun _ h => .inr ⟨rfl,h⟩,?_,SW46.winter⟩
  rintro ⟨p,h⟩
  have a : p = left := by simpa [bilateral] using h "浮" (by simp)
  have b : p = right := by simpa [bilateral] using h "紧" (by simp)
  exact (by decide : left ≠ right) (a.symm.trans b)

/-- 但某无胃中的但限本次本位所取的脉，另须明言无胃。未记胃气时不能触发。 -/
structure Seasonal where
  season : String
  solePulse : Option String
  stomachQi : Option Bool

def Only (x : Seasonal) (t quality : String) :=
  x.season = t ∧ x.solePulse = some quality ∧ x.stomachQi = some false

theorem only_scoped (t q : String) :
    Only ⟨t,some q,some false⟩ t q ∧
    ¬Only ⟨t,some q,none⟩ t q ∧ ¬Only ⟨t,none,some false⟩ t q ∧
    (∀ x t' q', Only x t q → Only x t' q' → t = t' ∧ q = q') := by
  refine ⟨⟨rfl,rfl,rfl⟩,by simp [Only],by simp [Only],?_⟩
  exact fun _ _ _ a b => ⟨a.1.symm.trans b.1,Option.some.inj (a.2.1.symm.trans b.2.1)⟩

theorem summer_exception :
    Only ⟨"长夏",some "代",some false⟩ "长夏" "代" ∧
    ¬Only ⟨"长夏",some "弱",some false⟩ "长夏" "代" ∧
    ¬Only ⟨"夏",some "代",some false⟩ "长夏" "代" := by simp [Only]

/-- 《素问》和《甲乙经》要不躁，《太素》要躁。此处判断同为热，
    改变前件并不构成对热与不热的相反断言。未记躁与否时两边均不满足。 -/
def heatTrigger (taisu : Bool) (floating : Prop) (agitation : Option Bool) :=
  floating ∧ agitation = some taisu

theorem agitation_readings (f : Prop) (a : Option Bool) :
    ¬(heatTrigger false f a ∧ heatTrigger true f a) ∧
    ((heatTrigger false f a ∨ heatTrigger true f a) ↔ f ∧ a ≠ none) ∧
    (∃ heat : Prop, (heatTrigger false f a → heat) ∧ (heatTrigger true f a → heat)) := by
  refine ⟨fun h => Bool.noConfusion (Option.some.inj (h.1.2.symm.trans h.2.2)),?_,
          ⟨_,Or.inl,Or.inr⟩⟩
  cases a with
  | none => simp [heatTrigger]
  | some b => cases b <;> simp [heatTrigger]

/-- 《甲乙经》新病例与《素问》的充分条件可以相交，也各有对方缺证的一例。 -/
theorem new_illness (e : Event) (p : Site) :
    (∃ v, Seen v e p ["滑","浮","疾"] ∧ Seen v e p ["浮","滑","实","大"]) ∧
    (∃ v, Seen v e p ["滑","浮","疾"] ∧ ¬Seen v e p ["浮","滑","实","大"]) ∧
    (∃ v, Seen v e p ["浮","滑","实","大"] ∧ ¬Seen v e p ["滑","浮","疾"]) :=
  ⟨⟨fun _ _ a => a ∈ ["滑","浮","疾","实","大"],by simp [Seen]⟩,
   ⟨fun _ _ a => a ∈ ["滑","浮","疾"],by simp [Seen]⟩,
   ⟨fun _ _ a => a ∈ ["浮","滑","实","大"],by simp [Seen]⟩⟩

/-- 两篇都保留未见脏形的证据。秋冬支可直接对读，春夏支各守原词。 -/
def reversed (springSigns : List String) (v : Evidence) (e : Event) (p : Site)
    (season : String) (noVisceralAppearance : Prop) :=
  noVisceralAppearance ∧
  ((season ∈ ["春","夏"] ∧ Seen v e p springSigns) ∨
   (season ∈ ["秋","冬"] ∧ Seen v e p ["浮","大"]))

theorem same_autumn (early : List String) (v : Evidence) (e : Event) (p : Site)
    (s : String) (fall : s ∈ ["秋","冬"]) (h : Prop) :
    reversed early v e p s h ↔ h ∧ Seen v e p ["浮","大"] := by
  simp at fall
  rcases fall with rfl|rfl <;> simp [reversed]

theorem distinct_spring (e : Event) (p : Site) :
    (∃ v, reversed ["瘦"] v e p "春" True ∧ ¬reversed ["沉","涩"] v e p "春" True) ∧
    (∃ v, reversed ["沉","涩"] v e p "春" True ∧ ¬reversed ["沉","细"] v e p "春" True) :=
  ⟨⟨fun _ _ a => a = "瘦",by simp [reversed,Seen]⟩,
   ⟨fun _ _ a => a ∈ ["沉","涩"],by simp [reversed,Seen]⟩⟩

end MedicalHarness.Global.Books.SW.Pulse
