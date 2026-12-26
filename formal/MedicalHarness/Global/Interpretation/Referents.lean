import MedicalHarness.Global.Interpretation.ActionDomains
import MedicalHarness.Global.StateSpace
import MedicalHarness.Global.OpenReadings

/-! 同指与省略参数。查同一字面能否替换时，先给确定的对象、方法和时间。
如果使用省略这些信息的键，必须检查它合并的所有赋值。 -/
namespace MedicalHarness.Global.Interpretation.Referents
open MedicalHarness.Global.Joint
open MedicalHarness.Global.Interpretation ActionDomains

variable {Op Object Method Recipient Meaning Site Focus X K : Type}

/-- 处置所用的对象、受事和所评价的内容分别给出。两方同名时，
    具体制本、加减及剂量可作为 Object 的参数。 -/
structure Matter (Op Object Method Recipient Meaning : Type) where
  action : Action Op Object Method
  recipient : Recipient
  meaning : Meaning

theorem matter_iff (a b : Matter Op Object Method Recipient Meaning) :
    a = b ↔ a.action.event.episode.course.person = b.action.event.episode.course.person ∧
      a.action.event.episode.course.course = b.action.event.episode.course.course ∧
      a.action.event.episode.episode = b.action.event.episode.episode ∧
      a.action.event.occurrence = b.action.event.occurrence ∧
      a.action.decision = b.action.decision ∧ a.action.instant = b.action.instant ∧
      a.action.operation = b.action.operation ∧ a.action.target = b.action.target ∧
      a.action.method = b.action.method ∧ a.recipient = b.recipient ∧ a.meaning = b.meaning := by
  rcases a with ⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_,_,_,_,_⟩,_,_⟩
  rcases b with ⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_,_,_,_,_⟩,_,_⟩
  simp [and_assoc]

theorem same_judgment (a b : Modal X) :
    a = b ↔ a.aspect = b.aspect ∧ a.content = b.content := by
  cases a; cases b; simp

/-- 规范正面与禁令是不同语气。是否排斥宜禁、可禁分别指定。
    这里只投影待比较的两条规范，不删除预见、实际实施等其他层。 -/
def Opposes (advice permission : Prop) (a b : Aspect) :=
  b = .forbidden ∧ (a = .advised ∧ advice ∨ a = .permitted ∧ permission)

def Pair (a b : Modal X) (p n advice permission : Prop) :=
  Valid (Requires a.content (p ∧ a.aspect = .advised))
    (Requires a.content (p ∧ a.aspect = .permitted))
    (Requires b.content (n ∧ b.aspect = .forbidden)) advice permission

theorem pair_models (a b : Modal X) (p n advice permission : Prop) :
    Possible (Pair a b p n advice permission) ↔
    ¬(p ∧ n ∧ a.content = b.content ∧ Opposes advice permission a.aspect b.aspect) := by
  unfold Pair
  rw [valid_iff]
  constructor
  · rintro ⟨x,y⟩ ⟨u,v,e,h,(⟨m,s⟩ | ⟨m,s⟩)⟩
    · exact x s _ ⟨⟨u,m⟩,rfl⟩ ⟨⟨v,h⟩,e⟩
    · exact y s _ ⟨⟨u,m⟩,rfl⟩ ⟨⟨v,h⟩,e⟩
  · intro bad
    exact ⟨fun s _ ⟨⟨u,m⟩,e⟩ ⟨⟨v,h⟩,d⟩ =>
      bad ⟨u,v,e.symm.trans d,h,.inl ⟨m,s⟩⟩,
      fun s _ ⟨⟨u,m⟩,e⟩ ⟨⟨v,h⟩,d⟩ =>
      bad ⟨u,v,e.symm.trans d,h,.inr ⟨m,s⟩⟩⟩

/-- 给定解释族 T。用简略键取代完整键时，若每个模型都在每一组同键对象上
    取值一致，才保留所有模型。只在一份记录中恰好同值不够。 -/
def Reduced (key : X → K) (T : Theory (X → Prop)) (v : K → Prop) :=
  T (v ∘ key)

theorem reduction_iff (key : X → K) (T : Theory (X → Prop)) :
    ExactProjection T (Reduced key T) (fun v => v ∘ key) ↔
    ∀ m, T m → ∀ x y, key x = key y → (m x ↔ m y) := by
  constructor
  · intro h m hm x y eq
    obtain ⟨v,_,rfl⟩ := (h m).mp hm
    simp [eq]
  · intro uniform m
    constructor
    · intro hm
      obtain ⟨v,k⟩ := (StateSpace.descends key m).mpr (uniform m hm)
      have eq : v ∘ key = m := funext fun x => propext (k x)
      exact ⟨v,show T (v ∘ key) by rw [eq]; exact hm,eq⟩
    · rintro ⟨v,h,rfl⟩
      exact h

theorem lost_distinction {key : X → K} {T : Theory (X → Prop)} {m : X → Prop}
    (valid : T m) {x y : X} (same : key x = key y) (yes : m x) (no : ¬m y) :
    ¬ExactProjection T (Reduced key T) (fun v => v ∘ key) :=
  fun h => no (((reduction_iff _ _).mp h m valid x y same).mp yes)

/-- 只在正反证据层，不假定还有其他约束。强合后不相容的充要条件
    是某对肯否有相同简略键。该条件不要求两处证据原先就指同一完整对象。 -/
def Image (key : X → K) (e : Regions.Evidence X) : Regions.Evidence K :=
  ⟨fun k => ∃ x, e.positive x ∧ key x = k,fun k => ∃ x, e.negative x ∧ key x = k⟩

theorem merged_iff (key : X → K) (e : Regions.Evidence X) :
    Possible (Image key e).Fits ↔
    ¬∃ x y, e.positive x ∧ e.negative y ∧ key x = key y := by
  rw [Regions.evidence_possible]
  constructor
  · rintro h ⟨x,y,a,b,eq⟩
    exact h _ ⟨y,b,rfl⟩ ⟨x,a,eq⟩
  · rintro h _ ⟨y,b,rfl⟩ ⟨x,a,eq⟩
    exact h ⟨x,y,a,b,eq⟩

theorem false_merge {key : X → K} {x y : X} (diff : x ≠ y) (same : key x = key y) :
    ∃ e : Regions.Evidence X, Possible e.Fits ∧ ¬Possible (Image key e).Fits := by
  let e : Regions.Evidence X := ⟨(· = x),(· = y)⟩
  exact ⟨e,(Regions.evidence_possible e).mpr (fun _ p q => diff (q.symm.trans p)),
    fun h => (merged_iff key e).mp h ⟨x,y,rfl,rfl,same⟩⟩

/-- 固定其他任意约束后，只禁止两个判断同时成立。原背景相容时，
    新增拒绝条件使其无解恰好要求两个判断都在原背景中必然。 -/
theorem add_denial_iff {M : Type} (base p n : Theory M) (live : Possible base) :
    ¬Possible (fun m => base m ∧ ¬(p m ∧ n m)) ↔ Forced base p ∧ Forced base n := by
  constructor
  · intro h
    have both (m : M) (ok : base m) : p m ∧ n m :=
      Classical.byContradiction fun k => h ⟨m,ok,k⟩
    exact ⟨⟨live,fun m hm => (both m hm).1⟩,⟨live,fun m hm => (both m hm).2⟩⟩
  · exact fun ⟨a,b⟩ ⟨m,h,k⟩ => k ⟨a.2 m h,b.2 m h⟩

/-- 对有向闭包，双方必然等价于分别有从独立输入开始的有限推导。
    另有未化为有向约束的析取时，只能使用上面的全模型判据。 -/
theorem strengthened_conflict_iff {rules : Law X → Prop} {given : X → Prop}
    (live : Safe rules given) (p n : X) :
    ¬Possible (fits (Stronger rules p n) given) ↔ Derived rules given p ∧ Derived rules given n := by
  have h := add_denial_iff (fits rules given) (fun m => m p) (fun m => m n)
    ((joint_iff _ _).mpr live)
  simp only [Possible,strengthened_iff,forced_iff_derived live] at h ⊢
  exact h

/-- 只抹去部分参数时，给出精确的“原来可并存，投影后不相容”判据。
    两个模态仍各自保留，不把许可改作实施或把禁令改作事实的反面。 -/
theorem projected_pair_iff (key : X → K) (a b : Modal X) (p n advice permission : Prop) :
    (Possible (Pair a b p n advice permission) ∧
      ¬Possible (Pair ⟨a.aspect,key a.content⟩ ⟨b.aspect,key b.content⟩ p n advice permission)) ↔
    p ∧ n ∧ Opposes advice permission a.aspect b.aspect ∧
      a.content ≠ b.content ∧ key a.content = key b.content := by
  simp only [pair_models]
  constructor
  · rintro ⟨ok,bad⟩
    obtain ⟨h,k,same,e⟩ := Classical.byContradiction bad
    exact ⟨h,k,e,fun eq => ok ⟨h,k,eq,e⟩,same⟩
  · rintro ⟨h,k,e,ne,same⟩
    exact ⟨fun f => ne f.2.2.1,fun no => no ⟨h,k,same,e⟩⟩

/-- 观察位、取法与病灶身份分别给出。同次同处仍可能有两个病灶。
    特征由外部谓词解释，未写脉位不自动给两个位置赋同一值。 -/
structure Reading (Site Focus Method : Type) where
  binding : Regions.Binding Site
  instant : Nat
  focus : Focus
  method : Method

theorem substitution_iff (x y : X) :
    (∀ feature : X → Prop, feature x → feature y) ↔ x = y :=
  ⟨fun h => (h (· = x) rfl).symm,fun eq _ k => eq ▸ k⟩

/-- 固定第一处有该特征，两份模型只改第二处的取值。 -/
theorem second_open {x y : X} (ne : x ≠ y) :
    Underdetermined (fun feature : X → Prop => feature x) (fun feature => feature y) ∧
    ¬(∀ feature : X → Prop, feature x → feature y) :=
  ⟨⟨⟨fun z => z = x ∨ z = y,.inl rfl,.inr rfl⟩,
    ⟨(· = x),rfl,Ne.symm ne⟩⟩,fun h => ne ((substitution_iff _ _).mp h)⟩

theorem distinct_sites (event : Event) (t : Nat) (f : Focus) (m : Method)
    {u v : Site} (ne : u ≠ v) :
    let x : Reading Site Focus Method := ⟨⟨event,u⟩,t,f,m⟩
    let y : Reading Site Focus Method := ⟨⟨event,v⟩,t,f,m⟩
    Underdetermined (fun p : Reading Site Focus Method → Prop => p x) (fun p => p y) ∧
      ∃ e : Regions.Evidence (Reading Site Focus Method),
        Possible e.Fits ∧ ¬Possible (Image (fun r => (r.binding.event,r.instant,r.focus,r.method)) e).Fits := by
  intro x y
  have diff : x ≠ y := fun h => ne (congrArg (fun r => r.binding.site) h)
  exact ⟨(second_open diff).1,false_merge diff rfl⟩

theorem distinct_foci (place : Regions.Binding Site) (t : Nat) (m : Method)
    {u v : Focus} (ne : u ≠ v) :
    let x : Reading Site Focus Method := ⟨place,t,u,m⟩
    let y : Reading Site Focus Method := ⟨place,t,v,m⟩
    Underdetermined (fun p : Reading Site Focus Method → Prop => p x) (fun p => p y) ∧
      ∃ e : Regions.Evidence (Reading Site Focus Method),
        Possible e.Fits ∧ ¬Possible (Image (fun r => (r.binding,r.instant,r.method)) e).Fits := by
  intro x y
  have diff : x ≠ y := fun h => ne (congrArg Reading.focus h)
  exact ⟨(second_open diff).1,false_merge diff rfl⟩

/-- 表内缺记只是部分函数的空位。即便第一条的对象已知，第二条缺记仍可
    同指或异指，并保留所有其他已见的值。 -/
theorem reference_open {I : Type} (known : I → Option X) {a b : X} (ne : a ≠ b)
    {i j : I} (first : known i = some a) (blank : known j = none) :
    Underdetermined (OpenReadings.Extends known) (fun completion => completion i = completion j) := by
  obtain ⟨f,g,h,k,p,q,_⟩ := OpenReadings.open_cell known j blank a b ne
  exact ⟨⟨f,h,(h i a first).trans p.symm⟩,g,k,
    fun e => ne ((k i a first).symm.trans (e.trans q))⟩

end MedicalHarness.Global.Interpretation.Referents
