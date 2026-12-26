import MedicalHarness.Global.Books.SH.Limits

/-! 同一次观察可有多种归属。这里仅检验明确给出的有向规则和候选解释；
    部位、时点的对应不由病类名决定，也不把互斥性预设进类别定义。 -/
namespace MedicalHarness.Global.Books.JG.Classes

/-- 已给证据与尚未给证据按正反两栏表示。命名要求全部前件齐备。 -/
structure Criterion where
  required : List String
  absent : List String
  name : String

def applies (r : Criterion) (yes no : String → Prop) :=
  (∀ x ∈ r.required, yes x) ∧ (∀ x ∈ r.absent, no x)

def supported (rules : List Criterion) (yes no : String → Prop) (name : String) :=
  ∃ r ∈ rules, applies r yes no ∧ r.name = name

def respects (rules : List Criterion) (yes no label : String → Prop) :=
  ∀ r ∈ rules, applies r yes no → label r.name

theorem canonical (rules : List Criterion) (yes no : String → Prop) :
    respects rules yes no (supported rules yes no) :=
  fun r h a => ⟨r,h,a,rfl⟩

theorem exact (rules : List Criterion) (yes no : String → Prop) (name : String) :
    (∀ label, respects rules yes no label → label name) ↔ supported rules yes no name := by
  constructor
  · exact fun h => h _ (canonical _ _ _)
  · rintro ⟨r,h,a,rfl⟩ label m
    exact m r h a

theorem missing_negative {r : Criterion} {yes no : String → Prop} {x : String}
    (n : x ∈ r.absent) (unknown : ¬no x) : ¬applies r yes no :=
  fun h => unknown (h.2 x n)

/-- 第2.14条在本组继承太阳病语境。沉细与沉缓的相交分支不反推脉细、缓同义。 -/
def damp (quality : String) : Criterion :=
  ⟨["太阳病","关节疼痛","烦","脉沉",quality],[],"湿痹"⟩

theorem alternate_pulse :
    let y := fun s => s ∈ (damp "脉细").required
    applies (damp "脉细") y (fun _ => False) ∧ ¬applies (damp "脉缓") y (fun _ => False) := by
  exact ⟨⟨fun _ => id,by simp [damp]⟩,
    fun h => (by decide : "脉缓" ∉ (damp "脉细").required) (h.1 _ (by decide))⟩

/-- 14.4 的明否和14.1 的外证能否同立，须查是否把该外证要求扩及本例。
    14.4 的法当与实况分列。14.1 的脉位解释与此处骨节痛的问题分开。 -/
def wind (extend realize : Prop) :=
  ∃ expected pain name : Prop, expected ∧ ¬pain ∧ name ∧
    (extend → name → pain) ∧ (realize → expected → pain)

theorem wind_iff (extend realize : Prop) :
    wind extend realize ↔ ¬extend ∧ ¬realize := by
  constructor
  · rintro ⟨_,_,_,e,n,w,force,actual⟩
    exact ⟨fun h => n (force h w),fun h => n (actual h e)⟩
  · rintro ⟨n,m⟩
    exact ⟨True,False,True,trivial,id,trivial,fun h => (n h).elim,fun h => (m h).elim⟩

/-- 同一诊次保留渴及不恶寒的皮水例，撤去“所有皮水无条件不渴”后仍有不渴的另例。
    第二例不是用变化的时间回避首次的矛盾。 -/
def skin (universal : Prop) :=
  ∃ skinWater thirst aversion : Bool → Prop,
    thirst true ∧ ¬aversion true ∧ skinWater false ∧ ¬thirst false ∧
    (∀ i, thirst i → ¬aversion i → skinWater i) ∧
    (universal → ∀ i, skinWater i → ¬thirst i)

theorem skin_iff (universal : Prop) : skin universal ↔ ¬universal := by
  constructor
  · rintro ⟨_,_,_,t,n,_,_,rule,all⟩ h
    exact all h true (rule true t n) t
  · exact fun h => ⟨fun _ => True,(· = true),fun _ => False,
      rfl,id,trivial,by decide,fun _ _ _ => trivial,fun k => (h k).elim⟩

/-- 第14.1和14.3的脉象读法。仅在要求同次同位、强制风水例必浮并且浮沉相斥时冲突。 -/
def pulse (same requireFloat exclusive : Prop) :=
  ∃ floating deep : Bool → Prop, deep false ∧ (requireFloat → floating true) ∧
    (same → (floating true ↔ floating false)) ∧ (exclusive → ∀ i, deep i → ¬floating i)

theorem pulse_iff (same requireFloat exclusive : Prop) :
    pulse same requireFloat exclusive ↔ ¬(same ∧ requireFloat ∧ exclusive) := by
  constructor
  · rintro ⟨_,_,d,f,a,e⟩ ⟨x,y,z⟩
    exact e z _ d ((a x).mp (f y))
  · intro h
    refine ⟨fun i => requireFloat ∧ (i = true ∨ same),(· = false),rfl,
      fun f => ⟨f,.inl rfl⟩,fun s => ?_,?_⟩
    · simp [s]
    · rintro e _ rfl ⟨f,choice⟩
      exact h ⟨choice.resolve_left (by decide),f,e⟩

/-- 四饮即使有两套证据并存，也不能据两个名称反推各自病因，更不能自动排他。 -/
theorem overlap {a b : Criterion} {yes no : String → Prop}
    (u : applies a yes no) (v : applies b yes no) :
    ∃ assigned, respects [a,b] yes no assigned ∧ assigned a.name ∧ assigned b.name := by
  refine ⟨_,canonical _ _ _,⟨a,by simp,u,rfl⟩,⟨b,by simp,v,rfl⟩⟩

end MedicalHarness.Global.Books.JG.Classes
