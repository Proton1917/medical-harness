import MedicalHarness.Global.Semantics.Scope

/-! 合脉中的分量和整项判断。出处只记录依据，不决定是否为同一观察。
    条文指明的同次、同位和按诊层次均须保留。 -/
namespace MedicalHarness.Global.Books.SH.Pulse

structure Reading where
  event : Event
  site : String
  palpation : String
  deriving DecidableEq

abbrev Evidence := Reading → String → Prop

/-- 原词及其解释分开。某处可析出分量是待检前提。 -/
def Projects (phrase : Reading → Prop) (qualities : List String) (p : Evidence) :=
  ∀ r, phrase r → ∀ x ∈ qualities, p r x

def Seen (p : Evidence) (r : Reading) (qualities : List String) :=
  ∀ x ∈ qualities, p r x

/-- 给出满足任意一组分量要求的最小扩展；不必先规定任何两种脉象互斥。 -/
def incorporate (p : Evidence) (phrase : Reading → Prop) (qs : List String) : Evidence :=
  fun r x => p r x ∨ (phrase r ∧ x ∈ qs)

theorem minimal_extension (p : Evidence) (phrase : Reading → Prop) (qs : List String) :
    Projects phrase qs (incorporate p phrase qs) ∧
    (∀ r x, p r x → incorporate p phrase qs r x) ∧
    (∀ q, Projects phrase qs q → (∀ r x, p r x → q r x) →
       ∀ r x, incorporate p phrase qs r x → q r x) :=
  ⟨fun _ h _ member => .inr ⟨h,member⟩, fun _ _ h => .inl h,
    fun _ proj keep r x h => h.elim (keep r x) fun k => proj r k.1 x k.2⟩

theorem pair (p : Evidence) (r : Reading) (a b : String) :
    Seen p r [a,b] ↔ p r a ∧ p r b := by simp [Seen]

/-- 换序只在同一次观察的分量合取上成立。 -/
theorem reorder (p : Evidence) (r : Reading) (a b : String) :
    Seen p r [a,b] ↔ Seen p r [b,a] := by rw [pair,pair,and_comm]

theorem three {phrase : Reading → Prop} {p : Evidence} {r : Reading} {a b c : String}
    (decode : Projects phrase [a,b,c] p) (h : phrase r) :
    Seen p r [a,b] ∧ p r c :=
  ⟨fun x m => decode r h x (by simp at m; simp; grind),decode r h c (by simp)⟩

/-- 第三项可以同见也可以不见；在两个模型中复合项均有指定的非空实例。 -/
theorem third_open (r : Reading) (a b c : String) (ca : c ≠ a) (cb : c ≠ b) :
    ∃ p q : Evidence, Projects (· = r) [a,b] p ∧ Projects (· = r) [a,b] q ∧
      p r c ∧ ¬q r c ∧ Seen p r [a,b] ∧ Seen q r [a,b] := by
  let q := incorporate (fun _ _ => False) (· = r) [a,b]
  let p := incorporate q (· = r) [c]
  have h : Projects (· = r) [a,b] q := (minimal_extension _ _ _).1
  have k : Projects (· = r) [a,b] p := fun i t x hx => Or.inl (h i t x hx)
  exact ⟨p,q,k,h,.inr ⟨rfl,by simp⟩,by simp [q,incorporate,ca,cb],k r rfl,h r rfl⟩

/-- 同次具两分量，仍不能仅凭正向释义恢复原复合称呼。两个模型均有称呼实例。 -/
theorem converse_open (r s : Reading) (diff : r ≠ s) (a b : String) :
    ∃ p : Evidence, ∃ u v : Reading → Prop,
      Projects u [a,b] p ∧ Projects v [a,b] p ∧ u s ∧ v s ∧
      Seen p r [a,b] ∧ u r ∧ ¬v r := by
  let p : Evidence := fun i x => (i = r ∨ i = s) ∧ x ∈ [a,b]
  exact ⟨p,fun i => i = r ∨ i = s,(· = s),fun _ h _ m => ⟨h,m⟩,
    fun _ h _ m => ⟨.inr h,m⟩,.inr rfl,rfl,fun _ h => ⟨.inl rfl,h⟩,.inl rfl,diff⟩

/-- 同次同部位同层才能直接使用两个已给的观察；反例不假定两个特征互斥。 -/
theorem no_splice (r s : Reading) (diff : r ≠ s) (a b : String) (ab : a ≠ b) :
    ∃ p : Evidence, p r a ∧ p s b ∧ ¬∃ i, Seen p i [a,b] := by
  refine ⟨fun i x => (i = r ∧ x = a) ∨ (i = s ∧ x = b),.inl ⟨rfl,rfl⟩,
          .inr ⟨rfl,rfl⟩,?_⟩
  rintro ⟨i,m⟩
  obtain ⟨x,y⟩ := (pair _ _ _ _).mp m
  grind

/-- “但浮”的局部对举。显式排除对举项，还不能推出其他任意脉象不存在。 -/
def Contrast (p : Evidence) (r : Reading) (other : String) := p r "浮" ∧ ¬p r other

theorem contrast_local (r : Reading) (other third : String) (ne : other ≠ "浮")
    (different : other ≠ third) :
    ∃ p : Evidence, Contrast p r other ∧ p r third := by
  exact ⟨fun i x => i = r ∧ (x = "浮" ∨ x = third),
    ⟨⟨rfl,.inl rfl⟩,fun h => h.2.elim ne different⟩,rfl,.inr rfl⟩

theorem specific_contrasts (r : Reading) :
    (∃ p, Contrast p r "細" ∧ p r "緊") ∧ (∃ p, Contrast p r "緊" ∧ p r "數") :=
  ⟨contrast_local r _ _ (by decide) (by decide),contrast_local r _ _ (by decide) (by decide)⟩

/-- 第232条“而不弦大”的两种作用域。不能由否定合取径直推出两个分别否定。 -/
theorem negative_scope :
    (∀ a b : Prop, (¬a ∧ ¬b) → ¬(a ∧ b)) ∧
    (∃ a b : Prop, ¬(a ∧ b) ∧ ¬(¬a ∧ ¬b)) :=
  ⟨fun _ _ h k => h.1 k.1,⟨True,False,fun h => h.2,fun h => h.1 trivial⟩⟩

/-- 第49条即使误下后仍见浮数，能否转用第52条还取决于处置范围。
    初诊和误下后的可汗判断不预设同一。保留禁令，许可按有无转用比较。 -/
def admissible (transfer : Prop) :=
  ∃ initial later blocked : Prop, initial ∧ blocked ∧
    (transfer → initial → later) ∧ (blocked → ¬later)

theorem after_purge (transfer : Prop) : admissible transfer ↔ ¬transfer := by
  constructor
  · exact fun ⟨_,_,_,h,k,tr,n⟩ t => n k (tr t h)
  · exact fun n => ⟨True,False,True,trivial,trivial,fun h => (n h).elim,fun _ => id⟩

/-- 只登记一个复合读数而未给释义，不足以推出分量。另一诊次确有该分量。
    只有采用局部投影解释时，才可从复合读数取得相应分量。 -/
theorem without_decoding (r s : Reading) (diff : r ≠ s) :
    ∃ p q : Evidence, p s "浮" ∧ q s "浮" ∧ ¬p r "浮" ∧
      Projects (· = r) ["浮","緊"] q ∧ ¬Projects (· = r) ["浮","緊"] p := by
  let p : Evidence := fun i x => i = s ∧ x = "浮"
  have missed : ¬p r "浮" := fun h => diff h.1
  exact ⟨p,incorporate p (· = r) ["浮","緊"],⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩,missed,
    (minimal_extension _ _ _).1,fun h => missed (h r rfl _ (by simp))⟩

/-- 第129条的关部判断另含小、细、沉。本例保留全部四项与寸浮，
    同一诊次却可没有同一部位的浮紧。 -/
theorem separate_sites (event : Event) :
    ∃ p : Evidence, p ⟨event,"寸","原诊"⟩ "浮" ∧
      Seen p ⟨event,"關","原诊"⟩ ["小","細","沈","緊"] ∧
      ¬∃ r, Seen p r ["浮","緊"] := by
  let p : Evidence := fun r x => r.event = event ∧
    ((r.site = "寸" ∧ x = "浮") ∨ (r.site = "關" ∧ x ∈ ["小","細","沈","緊"]))
  refine ⟨p,⟨rfl,.inl ⟨rfl,rfl⟩⟩,fun _ h => ⟨rfl,.inr ⟨rfl,h⟩⟩,?_⟩
  rintro ⟨r,seen⟩
  obtain ⟨x,y⟩ := (pair _ _ _ _).mp seen
  have a : r.site = "寸" := x.2.elim And.left fun bad => False.elim ((by decide : "浮" ∉ ["小","細","沈","緊"]) bad.2)
  have b : r.site = "關" := y.2.elim (fun bad => False.elim ((by decide : "緊" ≠ "浮") bad.2)) And.left
  exact (by decide : "寸" ≠ "關") (a.symm.trans b)

/-- 金匮第14.4条。保留同一观察的预期痛与明确反不痛、身重酸、不渴。
    加上“预期必兑现”才排除所列输入。 -/
def windWater (realize : Prop) :=
  ∃ expected pain heavySore thirsty classified : Prop,
    expected ∧ ¬pain ∧ heavySore ∧ ¬thirsty ∧
    ((¬pain ∧ heavySore ∧ ¬thirsty) → classified) ∧ (realize → expected → pain)

theorem wind_water_iff (realize : Prop) : windWater realize ↔ ¬realize := by
  constructor
  · rintro ⟨_,_,_,_,_,pred,no,_,_,_,force⟩ k
    exact no (force k pred)
  · exact fun n => ⟨True,False,True,False,True,trivial,id,trivial,id,fun _ => trivial,fun h => (n h).elim⟩

/-- 固定第49条已下、身重心悸，并保留第52条的一般可汗判断。
    retain 为复诊有浮数证据，matchRule 为满足第52条的解释和适用域，
    settle 为一般可汗必须成为本次最终许可。关掉开关只是撤销要求。
    仅比较这一条转用路径，不假设第51条或其他条文都没有作用。 -/
def reviewed (retain matchRule settle : Prop) :=
  ∃ observed matched indicated permitted forbidden : Prop,
    (retain → observed) ∧ (matchRule → matched) ∧ (observed → matched → indicated) ∧
    (settle → indicated → permitted) ∧ forbidden ∧ (forbidden → ¬permitted)

theorem reviewed_iff (retain matchRule settle : Prop) :
    reviewed retain matchRule settle ↔ ¬(retain ∧ matchRule ∧ settle) := by
  constructor
  · rintro ⟨_,_,_,_,_,o,m,i,p,f,h⟩ ⟨a,b,c⟩
    exact h f (p c (i (o a) (m b)))
  · intro safe
    exact ⟨retain,matchRule,retain ∧ matchRule,False,True,id,id,And.intro,
      fun c k => safe ⟨k.1,k.2,c⟩,trivial,fun _ => id⟩

/-- 仍浮数、一般可汗有依据、此时禁汗同在，只有最终许可为假。 -/
theorem layered_same_visit :
    reviewed True True False ∧ ¬reviewed True True True := by
  simp [reviewed_iff]

/-- 预期痛与反不痛均在原病程。若以脉象足以唯一决定病类，则多出的病类
    排他前提会挡住风水例；仅给共有脉象，不会排除这个实例。 -/
theorem shared_sign_open (p w : Prop) (pulse : p) (windWaterClass : w) :
    (∃ c : Prop, (p → c) ∧ c ∧ w) ∧
    (∃ c : Prop, (c → ¬w) ∧ ¬c ∧ p) ∧
    (∀ c : Prop, (p → c) → (c → ¬w) → False) :=
  ⟨⟨True, fun _ => trivial, trivial,windWaterClass⟩,⟨False,False.elim,id,pulse⟩,
    fun _ transfer exclude => exclude (transfer pulse) windWaterClass⟩

end MedicalHarness.Global.Books.SH.Pulse
