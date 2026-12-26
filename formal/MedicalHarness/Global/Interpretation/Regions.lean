import MedicalHarness.Global.Semantics.Scope
import MedicalHarness.Global.Semantics.Theory

/-! Ω 是任意观察域。证据、术语外延、解释前提、规则适用域和处置许可分层。
    未经解释的复合词有自己的外延。只在额外给出包含方向时使用相应推理。 -/
namespace MedicalHarness.Global.Interpretation.Regions

abbrev Region (Ω : Type u) := Ω → Prop
abbrev Entails {M : Type u} (T p : Theory M) := Forced T p
abbrev Undecided {M : Type u} (T p : Theory M) := Underdetermined T p

variable {Ω : Type u} {M : Type v} {Site : Type w}
variable {A B C D P : Region Ω} {x : Ω}

def Included (A B : Region Ω) := ∀ x, A x → B x
def Intersect (A B : Region Ω) : Region Ω := fun x => A x ∧ B x
def Overlap (A B : Region Ω) := ∃ x, A x ∧ B x
def Outside (A B : Region Ω) := ∃ x, A x ∧ ¬B x
def Strict (A B : Region Ω) := Included A B ∧ Outside B A
def ProperOverlap (A B : Region Ω) := Overlap A B ∧ Outside A B ∧ Outside B A
def Disjoint (A B : Region Ω) := ∀ x, A x → ¬B x

/-- 对举的否定范围由该条另给。列表中没有提到的词不自动作否定。 -/
def Only (base : Region Ω) (opposed : List (Region Ω)) : Region Ω :=
  fun x => base x ∧ ∀ other ∈ opposed, ¬other x

def Forward (scope premise conclusion : Region Ω) :=
  ∀ x, scope x → premise x → conclusion x

structure Binding (Site : Type w) where
  event : Event
  site : Site
  deriving DecidableEq, Repr

/-- 每个词项分别记录明确的肯定和否定。证据所指可以是状态，也可以是完整的观察绑定。 -/
structure Evidence (Ω : Type u) where
  positive : Region Ω
  negative : Region Ω

def Evidence.Fits (e : Evidence Ω) (meaning : Region Ω) :=
  Included e.positive meaning ∧ Disjoint e.negative meaning

theorem evidence_possible (e : Evidence Ω) :
    Possible e.Fits ↔ Disjoint e.negative e.positive := by
  constructor
  · rintro ⟨_,p,n⟩ y hy k
    exact n y hy (p y k)
  · intro h
    exact ⟨e.positive,fun _ => id,h⟩

theorem evidence_forced (e : Evidence Ω) (ok : Disjoint e.negative e.positive) (x : Ω) :
    (Entails e.Fits (fun m => m x) ↔ e.positive x) ∧
    (Entails e.Fits (fun m => ¬m x) ↔ e.negative x) := by
  have low : e.Fits e.positive := ⟨fun _ => id,ok⟩
  have high : e.Fits (fun y => ¬e.negative y) :=
    ⟨fun y p n => ok y n p,fun _ y k => k y⟩
  exact ⟨⟨fun h => h.2 _ low,fun p => ⟨⟨_,low⟩,fun _ m => m.1 x p⟩⟩,
    ⟨fun h => Classical.byContradiction (h.2 _ high),
     fun n => ⟨⟨_,low⟩,fun _ m => m.2 x n⟩⟩⟩

theorem silence (e : Evidence Ω) (ok : Disjoint e.negative e.positive)
    (yes : ¬e.positive x) (no : ¬e.negative x) :
    Undecided e.Fits (fun m => m x) :=
  ⟨⟨fun y => ¬e.negative y,⟨fun y p n => ok y n p,fun _ y k => k y⟩,no⟩,
    ⟨e.positive,⟨fun _ => id,ok⟩,yes⟩⟩

theorem included_trans (ab : Included A B) (bc : Included B C) : Included A C :=
  fun y p => bc y (ab y p)

theorem included_intersection :
    Included C (Intersect A B) ↔ Included C A ∧ Included C B :=
  ⟨fun h => ⟨fun y p => (h y p).1,fun y p => (h y p).2⟩,
    fun ⟨a,b⟩ y p => ⟨a y p,b y p⟩⟩

theorem disjoint_iff : Disjoint A B ↔ ¬Overlap A B :=
  ⟨fun h ⟨y,p,q⟩ => h y p q,fun h y p q => h ⟨y,p,q⟩⟩

theorem outside_iff : Outside A B ↔ ¬Included A B := by
  constructor
  · exact fun ⟨y,p,n⟩ h => n (h y p)
  · intro h
    exact Classical.byContradiction fun k => h fun y p =>
      Classical.byContradiction fun n => k ⟨y,p,n⟩

theorem strict_iff : Strict A B ↔ Included A B ∧ ¬Included B A :=
  and_congr_right fun _ => outside_iff

theorem proper_overlap_iff :
    ProperOverlap A B ↔ Overlap A B ∧ ¬Included A B ∧ ¬Included B A := by
  simp only [ProperOverlap,outside_iff]

/-- 复合只向组分投影时只能得到包含。逆命题正是尚需补充的合取充分性。 -/
theorem compound_eq_iff (toA : Included C A) (toB : Included C B) :
    C = Intersect A B ↔ Included (Intersect A B) C := by
  constructor
  · rintro rfl
    exact fun _ => id
  · intro h
    exact funext fun y => propext ⟨fun p => ⟨toA y p,toB y p⟩,h y⟩

theorem compound_strict (toA : Included C A) (toB : Included C B)
    (residual : Outside (Intersect A B) C) : Strict C (Intersect A B) :=
  ⟨included_intersection.mpr ⟨toA,toB⟩,residual⟩

/-- 适用域与包含方向分别核对。许可或其他结论须由独立规则给出。 -/
theorem inherit_forward (rule : Forward D A P) (meaning : Forward D B A) :
    Forward D B P :=
  fun y d b => rule y d (meaning y d b)

theorem restrict_forward (rule : Forward D A P) (on : Included C D)
    (meaning : Included B A) : Forward C B P :=
  fun y h b => rule y (on y h) (meaning y b)

theorem inherit_disjoint (ab : Included A B) (ban : Disjoint B C) : Disjoint A C :=
  fun y p => ban y (ab y p)

theorem only_base (excluded : List (Region Ω)) : Included (Only A excluded) A :=
  fun _ h => h.1

theorem only_excludes {excluded : List (Region Ω)} (context : B ∈ excluded) :
    Disjoint (Only A excluded) B :=
  fun _ h => h.2 B context

theorem only_one : Only A [B] x ↔ A x ∧ ¬B x := by
  simp [Only]


/-- 第201条以“脈浮而緊”整体为对举，或以“緊”为对举，须分开检验。
    设 A 为浮，B 为紧，C 为该复合。下式只用复合必具紧这个方向。 -/
theorem contrast_forward (component : Included C B) :
    Included (Only A [B]) (Only A [C]) := by
  intro y h
  obtain ⟨p,n⟩ := only_one.mp h
  exact only_one.mpr ⟨p,fun c => n (component y c)⟩

theorem contrast_reverse_iff :
    Included (Only A [C]) (Only A [B]) ↔ Included (Intersect A B) C := by
  constructor
  · intro h y p
    exact Classical.byContradiction fun n =>
      (only_one.mp (h y (only_one.mpr ⟨p.1,n⟩))).2 p.2
  · intro h y p
    obtain ⟨a,n⟩ := only_one.mp p
    exact only_one.mpr ⟨a,fun b => n (h y ⟨a,b⟩)⟩

def OnlyNamed {F : Type w} (base : F) (opposed : List F) (x : Ω) (v : F → Region Ω) :=
  Only (v base) (opposed.map v) x

theorem named_iff {F : Type w} (base : F) (opposed : List F) (x : Ω) (v : F → Region Ω) :
    OnlyNamed base opposed x v ↔ v base x ∧ ∀ k ∈ opposed, ¬v k x := by
  simp [OnlyNamed,Only]

/-- 无额外关系时，只改未参与对举的一项即可得到两种相容解释。
    第232条另列“無餘證”，若要用它限制别的特征须另加前提。 -/
theorem other_open {F : Type w} (base other : F) (opposed : List F) (x : Ω)
    (consistent : base ∉ opposed) (fresh : other ∉ opposed) (ne : base ≠ other) :
    ∃ v w, OnlyNamed base opposed x v ∧ OnlyNamed base opposed x w ∧
      v other x ∧ ¬w other x ∧ ∀ k, k ≠ other → v k = w k := by
  let v := fun k y => (k = base ∨ k = other) ∧ y = x
  let w := fun k y => k = base ∧ y = x
  refine ⟨v,w,(named_iff _ _ _ _).mpr ⟨⟨.inl rfl,rfl⟩,?_⟩,
    (named_iff _ _ _ _).mpr ⟨⟨rfl,rfl⟩,?_⟩,⟨.inr rfl,rfl⟩,
    fun h => ne h.1.symm,fun k n => ?_⟩
  · rintro k h ⟨e|e,_⟩
    · exact consistent (e ▸ h)
    · exact fresh (e ▸ h)
  · exact fun k h p => consistent (p.1 ▸ h)
  · simp [v,w,n]

/-- 同一观察包含同人、同病程、同次发作、同次诊察、同一脉位。 -/
theorem binding_iff (a b : Binding Site) :
    a = b ↔
      a.event.episode.course.person = b.event.episode.course.person ∧
      a.event.episode.course.course = b.event.episode.course.course ∧
      a.event.episode.episode = b.event.episode.episode ∧
      a.event.occurrence = b.event.occurrence ∧ a.site = b.site := by
  rcases a with ⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩
  rcases b with ⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩
  simp [and_assoc]

theorem same_binding {a b : Binding Site} {F G : Region (Binding Site)}
    (same : a = b) (f : F a) (g : G b) : Intersect F G a :=
  ⟨f,same.symm ▸ g⟩

/-- 任意一处身份不同，已有两项分别成立仍可没有任何合取实例。
    这仅反驳跨绑定拼接，不能据此断言两个特征本身互斥。 -/
theorem different_binding {a b : Binding Site} (ne : a ≠ b) :
    ∃ F G : Region (Binding Site), F a ∧ G b ∧ Disjoint F G :=
  ⟨(· = a),(· = b),rfl,rfl,fun _ p q => ne (p.symm.trans q)⟩

/-- 判定在一份基础理论的全部解释上进行。没有相容解释时，两边均不能报告为已证。 -/
theorem disjoint_decision (T : Theory M) (f g : M → Region Ω) :
    Entails T (fun m => Disjoint (f m) (g m)) ↔
    Possible T ∧ ¬Reachable T (fun m => Overlap (f m) (g m)) := by
  simp only [Entails,Forced,Reachable,disjoint_iff,not_exists,not_and]

theorem inclusion_decision (T : Theory M) (f g : M → Region Ω) :
    Entails T (fun m => Included (f m) (g m)) ↔
    Possible T ∧ ¬Reachable T (fun m => Outside (f m) (g m)) := by
  simp only [Entails,Forced,Reachable,outside_iff,not_exists,not_and]
  exact and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    ⟨fun p n => n p,Classical.byContradiction⟩

theorem overlap_undecided (T : Theory M) (f g : M → Region Ω) :
    Undecided T (fun m => Overlap (f m) (g m)) ↔
      Reachable T (fun m => Overlap (f m) (g m)) ∧
      Reachable T (fun m => Disjoint (f m) (g m)) := by
  simp only [Undecided,Underdetermined,disjoint_iff]

/-- 许可是独立谓词。没有许可规则时，即使已知脉候仍有许可与未许可两种补全。
    未许可只指这个补全的取值，并不等于另有禁令。 -/
theorem permission_open (x : Ω) (A : Region Ω) (h : A x) :
    ∃ yes no : Region Ω, A x ∧ yes x ∧ ¬no x :=
  ⟨(· = x),fun _ => False,h,rfl,id⟩

/-- 此处许可规则只在 D 内适用。即使脉候已知，D 外的处置仍不能由本条确定。 -/
theorem outside_scope (x : Ω) (D A : Region Ω) (outside : ¬D x) (seen : A x) :
    A x ∧ Undecided (fun permit => Forward D A permit) (fun permit => permit x) :=
  ⟨seen,⟨fun _ => True,fun _ _ _ => trivial,trivial⟩,⟨D,fun _ d _ => d,outside⟩⟩


/-- 有限检查只能判定给定表上的交集。要把阴性结果提升到 Ω，必须覆盖整个域。 -/
def disjointOn (xs : List Ω) (p q : Ω → Bool) :=
  xs.all (fun y => !(p y && q y))

theorem disjoint_on_iff (xs : List Ω) (p q : Ω → Bool) :
    disjointOn xs p q = true ↔ ∀ y ∈ xs, p y = true → q y ≠ true := by
  simp [disjointOn]
  exact forall_congr' fun y => forall_congr' fun _ => by cases p y <;> simp

theorem complete_disjoint (xs : List Ω) (cover : ∀ y, y ∈ xs) (p q : Ω → Bool) :
    disjointOn xs p q = true ↔ Disjoint (fun y => p y = true) (fun y => q y = true) := by
  rw [disjoint_on_iff]
  exact ⟨fun h y => h y (cover y),fun h y _ => h y⟩

/-- 两个有实例的特征可以重叠也可以互斥。仅有非空要求不能决定其中一种。 -/
theorem nonempty_undecided (a b : Ω) (ne : a ≠ b) :
    Undecided (fun v : Region Ω × Region Ω => Possible v.1 ∧ Possible v.2)
      (fun v => Overlap v.1 v.2) :=
  ⟨⟨((· = a),(· = a)),⟨⟨a,rfl⟩,⟨a,rfl⟩⟩,a,rfl,rfl⟩,
   ⟨((· = a),(· = b)),⟨⟨a,rfl⟩,⟨b,rfl⟩⟩,fun ⟨_,p,q⟩ => ne (p.symm.trans q)⟩⟩

/-- 若复合读法还要求 E，满足两个组分而缺少 E 的对象使合取过宽。
    同时给出符合完整复合的见证，排除空复合制造的严格包含。 -/
theorem extra_requirement {E : Region Ω}
    (exampleOf : Overlap (Intersect A B) E) (missing : Outside (Intersect A B) E) :
    Possible (Intersect (Intersect A B) E) ∧
      Strict (Intersect (Intersect A B) E) (Intersect A B) := by
  obtain ⟨y,p,n⟩ := missing
  exact ⟨exampleOf,fun _ h => h.1,y,p,fun h => n h.2⟩

/-- 复合蕴含两项本身也是有内容的假设。只知它有使用实例，不能由字符拼接推出该假设。 -/
theorem unsupported_projection (a b : Ω) (ne : a ≠ b) :
    ∃ f g compound : Region Ω, Overlap f g ∧ Overlap compound (Intersect f g) ∧
      Outside compound (Intersect f g) :=
  ⟨(· = a),(· = a),fun z => z = a ∨ z = b,⟨a,rfl,rfl⟩,
    ⟨a,.inl rfl,rfl,rfl⟩,b,.inr rfl,fun h => ne h.1.symm⟩

/-- 两次观察都有两个组分，第一次明确有复合。即使把两条投影规则都给齐，
    第二次是否满足复合仍可能未定。正反模型都保持第一次的非空见证。 -/
theorem converse_open {y : Ω} (ne : x ≠ y) (hx : Intersect A B x) (hy : Intersect A B y) :
    Undecided (fun c : Region Ω => Included c A ∧ Included c B ∧ c x) (fun c => c y) := by
  refine ⟨⟨Intersect A B,⟨fun _ h => h.1,fun _ h => h.2,hx⟩,hy⟩,
    ⟨(· = x),⟨?_,?_,rfl⟩,Ne.symm ne⟩⟩
  · rintro _ rfl
    exact hx.1
  · rintro _ rfl
    exact hx.2

/-- 只有在同一可满足的解释族内，才可从明示证据、已证含义和规则合推结论。
    规则及对应均可另加范围限制，不能由术语的包含独自生成处置许可。 -/
theorem licensed (T : Theory M) (scope compound term permit : M → Region Ω) (x : Ω)
    (scopeAt : Entails T (fun m => scope m x))
    (observed : Entails T (fun m => compound m x))
    (meaning : ∀ m, T m → Forward (scope m) (compound m) (term m))
    (rule : ∀ m, T m → Forward (scope m) (term m) (permit m)) :
    Entails T (fun m => permit m x) :=
  ⟨observed.1,fun m h => inherit_forward (rule m h) (meaning m h) x
    (scopeAt.2 m h) (observed.2 m h)⟩

/-- 全部已考察位置的取值相同也可有外延严格包含。缺失的对象另作两种补全。 -/
theorem sample_gap (examined : Region Ω) (x : Ω) (miss : ¬examined x) :
    ∃ a b : Region Ω, (∀ y, examined y → (a y ↔ b y)) ∧ Strict a b :=
  ⟨examined,fun y => examined y ∨ y = x,
    fun _ h => ⟨Or.inl,fun _ => h⟩,fun _ => Or.inl,x,Or.inr rfl,miss⟩

namespace Examples

/-- 四个匿名观察只为反驳逆向推断。两特征各有独见例，也有两次同见，
    其中只有第一次满足额外限定。 -/
def left : Region (Fin 4) := fun i => i ≠ 3
def right : Region (Fin 4) := fun i => i ≠ 2
def compound : Region (Fin 4) := fun i => i = 0

theorem distinct_readings :
    Possible compound ∧ ProperOverlap left right ∧
    Strict compound (Intersect left right) ∧ Only left [compound] 1 ∧ ¬Only left [right] 1 := by
  refine ⟨⟨0,rfl⟩,⟨⟨0,?_,?_⟩,⟨2,?_,?_⟩,⟨3,?_,?_⟩⟩,
    ⟨fun i h => ?_,1,⟨?_,?_⟩,?_⟩,only_one.mpr ⟨?_,?_⟩,fun h => (only_one.mp h).2 ?_⟩
  all_goals simp [compound,Intersect,left,right] at * <;> omega

theorem limited_table :
    disjointOn [false] id id = true ∧ ¬Disjoint (fun b => b = true) (fun b => b = true) :=
  ⟨rfl,fun h => h true rfl rfl⟩

theorem location_or_time (e : Event) :
    let a : Binding Bool := ⟨e,true⟩
    let b : Binding Bool := ⟨e,false⟩
    let c : Binding Bool := ⟨⟨e.episode,e.occurrence + 1⟩,true⟩
    (∃ F G, F a ∧ G b ∧ Disjoint F G) ∧ (∃ F G, F a ∧ G c ∧ Disjoint F G) := by
  exact ⟨different_binding (by simp),different_binding (by simp [binding_iff])⟩

end Examples

end MedicalHarness.Global.Interpretation.Regions
