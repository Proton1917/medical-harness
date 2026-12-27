import MedicalHarness.Global.PulseRegions
import MedicalHarness.Unified.Core

/-! 兼脉的两个独立来源及举按分层。沿用十一列和八项假设。
    每个点限定于同人、同诊、同位和同一套举按程序。不存在跨点取并的规则。 -/
namespace MedicalHarness.Unified.PulseTradition
open Global.PulseRegions Global.Interpretation.Regions

variable {Ω : Type} {m : Reading Ω}

def Split (r : Reading Ω) :=
  Included r.b (Intersect r.floating r.rapid) ∧ Included r.c (Intersect r.floating r.tight)

/-- 仅指定各自的非空要求，不预设两例是同一患者。不开启时仍保留原称的非空。 -/
def Requests (r : Reading Ω) (bt cn : Prop) :=
  (∃ x, r.b x ∧ (bt → r.tight x)) ∧ (∃ x, r.c x ∧ (cn → r.rapid x))

theorem necessary {bt cn : Prop} (q : Split m) (h : Requests m bt cn) (sep : H3 m) :
    (cn → ¬H4 m) ∧ (bt → ¬H5 m) := by
  obtain ⟨⟨x,b,t⟩,⟨y,c,n⟩⟩ := h
  exact ⟨fun v back => sep y
      ((congrFun (show m.b = _ from back) y).mpr ⟨(q.2 y c).1,n v⟩) c,
    fun v back => sep x b
      ((congrFun (show m.c = _ from back) x).mpr ⟨(q.1 x b).1,t v⟩)⟩

/-- 可把两个原称放在相同的见证点上，也可按要求分开。
    第三个点独立决定逆向是否另有反例。 -/
def exampleReading (bt cn sep rb rc : Prop) : Reading (Option Bool) :=
  let b := fun x => x = some true ∨ (¬sep ∧ x = some false)
  let c := fun x => x = some false ∨ (¬sep ∧ x = some true)
  let n := fun x => b x ∨ (cn ∧ c x) ∨ (¬rb ∧ x = none)
  let t := fun x => c x ∨ (bt ∧ b x) ∨ (¬rc ∧ x = none)
  ⟨fun _ => True, b, c, fun _ => True, n, t, fun _ => True, n,
    fun _ => True, fun _ => True, fun _ => False⟩

/-- 对任意观察域给必要条件，三个点足以实现全部允许组合。
    本定理不包括额外处置和病例，另用程序接回联合表。 -/
theorem spectrum (bt cn sep rb rc : Prop) :
    (∃ (X : Type) (r : Reading X), Rules r ∧ Included r.a r.floating ∧
      Included r.d r.floating ∧ (∃ x, r.d x) ∧ (∃ x, r.e x) ∧ Split r ∧ Requests r bt cn ∧
      (H3 r ↔ sep) ∧ (H4 r ↔ rb) ∧ (H5 r ↔ rc)) ↔
    (sep → (cn → ¬rb) ∧ (bt → ¬rc)) := by
  constructor
  · rintro ⟨_,r,_,_,_,_,_,split,req,h3,h4,h5⟩ s
    simpa only [h4,h5] using necessary split req (h3.mpr s)
  intro ok
  let r := exampleReading bt cn sep rb rc
  refine ⟨_,r,⟨fun _ _ => trivial,fun _ _ => trivial,fun _ h => h.elim⟩,
    fun _ _ => trivial,fun _ _ => trivial,⟨none,trivial⟩,⟨some true,.inl (.inl rfl)⟩,
    ⟨fun _ b => ⟨trivial,.inl b⟩,fun _ c => ⟨trivial,.inl c⟩⟩,
    ⟨⟨some true,.inl rfl,fun p => .inr (.inl ⟨p,.inl rfl⟩)⟩,
      ⟨some false,.inl rfl,fun p => .inr (.inl ⟨p,.inl rfl⟩)⟩⟩,?_,?_,?_⟩
  · constructor
    · exact fun apart => Classical.byContradiction fun n =>
        apart (some true) (.inl rfl) (.inr ⟨n,rfl⟩)
    · simp only [H3,Disjoint,r,exampleReading]
      grind
  · constructor
    · intro h
      have d := congrFun (show r.b = _ from h) none
      simp [r,exampleReading,Intersect] at d
      exact d
    · simp only [H4,funext_iff,r,exampleReading,Intersect]
      grind
  · constructor
    · intro h
      have d := congrFun (show r.c = _ from h) none
      simp [r,exampleReading,Intersect] at d
      exact d
    · simp only [H5,funext_iff,r,exampleReading,Intersect]
      grind

/-- 两条证据各自对齐时，若坚持互斥，任意模型都含同特征、异原称的两点。 -/
theorem separated_witnesses (q : Split m) (h : Requests m True True) (sep : H3 m) :
    ∃ x y, x ≠ y ∧ m.floating x ∧ m.rapid x ∧ m.tight x ∧ m.b x ∧ ¬m.c x ∧
      m.floating y ∧ m.rapid y ∧ m.tight y ∧ ¬m.b y ∧ m.c y := by
  obtain ⟨⟨x,b,t⟩,⟨y,c,n⟩⟩ := h
  exact ⟨x,y,fun e => sep y (e ▸ b) c,(q.1 x b).1,(q.1 x b).2,t trivial,b,sep x b,
    (q.2 y c).1,n trivial,(q.2 y c).2,fun by' => sep y by' c,c⟩

/-- 不要求 H4 或 H5。只要同特征必有同一个浮数判定或同一个浮紧判定，
    两来源的例子就迫使二名有交。 -/
def FromThree (r : Reading Ω) (name : Region Ω) :=
  Core.Determines (fun _ => True) (fun x => (r.floating x,r.rapid x,r.tight x)) name

theorem any_decoder (q : Split m) (h : Requests m True True)
    (readable : FromThree m m.b ∨ FromThree m m.c) : Overlap m.b m.c := by
  apply Classical.byContradiction
  intro no
  obtain ⟨x,y,_,f,n,t,b,nc,g,u,v,nb,c⟩ :=
    separated_witnesses q h (disjoint_iff.mpr no)
  have same : (m.floating x,m.rapid x,m.tight x) = (m.floating y,m.rapid y,m.tight y) :=
    by simp [f,n,t,g,u,v]
  exact readable.elim (fun r => nb ((r x y trivial trivial same).mp b))
    (fun r => nc ((r x y trivial trivial same).mpr c))

/-- 若允许重选浮的判据，保持独立给定的必取和可取范围。 -/
def lower (r : Reading Ω) (must : Region Ω) : Region Ω :=
  fun x => must x ∨ r.b x ∨ r.c x

def upper (r : Reading Ω) (may : Region Ω) : Region Ω :=
  fun x => may x ∧ (r.rapid x → r.b x) ∧ (r.tight x → r.c x)

/-- 所有能恢复两名的共同浮判据构成按包含排序的区间，允许上下界相抵。
    此处保留数、紧的解释，无须假定原先的浮读法正确。 -/
theorem common_interval (r : Reading Ω) (must may g : Region Ω) :
    (Included must g ∧ Included g may ∧ r.b = Intersect g r.rapid ∧
      r.c = Intersect g r.tight) ↔
    (Included (lower r must) g ∧ Included g (upper r may) ∧
      Included r.b r.rapid ∧ Included r.c r.tight) := by
  simp only [Included,lower,upper,Intersect,funext_iff]
  grind

theorem common_possible (r : Reading Ω) (must may : Region Ω) :
    (∃ g, Included must g ∧ Included g may ∧ r.b = Intersect g r.rapid ∧
      r.c = Intersect g r.tight) ↔
    Included r.b r.rapid ∧ Included r.c r.tight ∧
      Included (lower r must) (upper r may) := by
  constructor
  · rintro ⟨g,h⟩
    obtain ⟨l,u,b,c⟩ := (common_interval r must may g).mp h
    exact ⟨b,c,fun x k => u x (l x k)⟩
  · rintro ⟨b,c,s⟩
    exact ⟨_,(common_interval r must may (lower r must)).mpr ⟨fun _ => id,s,b,c⟩⟩

/- 一处交叉兼见就能在两条合取定义之间给出有向的差集见证。 -/
private theorem crossing {a b g k n t : Region Ω} (sep : Disjoint a b)
    (left : a = Intersect g n) (right : b = Intersect k t)
    (joint : Overlap a t) : Outside g k := by
  obtain ⟨x,ax,tx⟩ := joint
  exact ⟨x,((congrFun left x).mp ax).1,fun h =>
    sep x ax ((congrFun right x).mpr ⟨h,tx⟩)⟩

/-- 若两例都取且原称互斥，分别为两名选择判据也必须彼此不可包含。
    此证不依赖两名先投到旧浮特征，更不要求两例可合为同一点。 -/
theorem incomparable (h : Requests m True True) (sep : H3 m)
    {g k : Region Ω} (b : m.b = Intersect g m.rapid) (c : m.c = Intersect k m.tight) :
    Outside g k ∧ Outside k g := by
  obtain ⟨⟨x,bx,tx⟩,⟨y,cy,ny⟩⟩ := h
  exact ⟨crossing sep b c ⟨x,bx,tx trivial⟩,
    crossing (fun i p q => sep i q p) c b ⟨y,cy,ny trivial⟩⟩

/-- 单单一条反向交叉证据就足以排除任何共同判据。 -/
theorem one_crossing (h : Overlap m.b m.tight ∨ Overlap m.c m.rapid) (sep : H3 m) :
    ¬∃ g, m.b = Intersect g m.rapid ∧ m.c = Intersect g m.tight := by
  rintro ⟨g,b,c⟩
  have out : Outside g g :=
    h.elim (crossing sep b c) (crossing (fun i p q => sep i q p) c b)
  exact outside_iff.mp out (fun _ => id)

/-- 第 51 条按原称或另加限制时，D 包含于 A。若又要求 D = F，
    在 A 必取或 A 等于任一兼名时，重选浮判据也不能放松任何一项逆向。 -/
theorem full_extent (q : Split m) (d : Included m.d m.a) (allF : H6 m)
    {g : Region Ω} (b : m.b = Intersect g m.rapid) (c : m.c = Intersect g m.tight)
    (cover : Included m.a g ∨ m.a = m.b ∨ m.a = m.c) : H4 m ∧ H5 m := by
  have fg : Included m.floating g := by
    intro x f
    have a := d x ((congrFun (show m.d = _ from allF) x).mpr f)
    rcases cover with s | s | s
    · exact s x a
    · exact ((congrFun b x).mp ((congrFun s x).mp a)).1
    · exact ((congrFun c x).mp ((congrFun s x).mp a)).1
  exact ⟨funext fun x => propext ⟨q.1 x,fun h => (congrFun b x).mpr ⟨fg x h.1,h.2⟩⟩,
    funext fun x => propext ⟨q.2 x,fun h => (congrFun c x).mpr ⟨fg x h.1,h.2⟩⟩⟩

/-- 《说浮沉》以指力初到脉皮和重按到脉底区别两个位置俱沉的例子。
    把这里的浮紧送到原称、把浮特征限于部位浅时，连正向也不能共用。 -/
theorem position_failure (shallow : Included m.a m.floating)
    (deep : Outside m.c m.floating) :
    ¬H2 m ∧ ¬H5 m ∧ ¬Split m ∧ ¬(∃ g, Included g m.floating ∧ m.c = Intersect g m.tight) := by
  obtain ⟨x,c,f⟩ := deep
  exact ⟨fun h => f (shallow x (h x c)),
    fun h => f (((congrFun (show m.c = _ from h) x).mp c).1),
    fun h => f (h.2 x c).1,
    fun ⟨_,sub,e⟩ => f (sub x ((congrFun e x).mp c).1)⟩

/-- 用举、按分别记录数、紧。浮保留原列，不能把轻手接触本身当作浮。 -/
structure Layers (X : Type) where
  lightN : Region X
  deepN : Region X
  lightT : Region X
  deepT : Region X

def Layered (r : Reading Ω) (p : Layers Ω) :=
  (∀ x, r.rapid x ↔ p.lightN x ∨ p.deepN x) ∧
  (∀ x, r.tight x ↔ p.lightT x ∨ p.deepT x) ∧
  (∀ x, r.b x ↔ r.floating x ∧ p.lightN x) ∧
  (∀ x, r.c x ↔ r.floating x ∧ p.lightT x)

/-- 未取得任一层的独立证据时，此细化投回十一列恰为两条正向分解。
    反向只作数学扩充，不把由名称补造的层次当作诊察记录。 -/
theorem layers_exact : (∃ p, Layered m p) ↔ Split m := by
  constructor
  · rintro ⟨p,n,t,b,c⟩
    exact ⟨fun x h => ⟨((b x).mp h).1,(n x).mpr (.inl ((b x).mp h).2)⟩,
      fun x h => ⟨((c x).mp h).1,(t x).mpr (.inl ((c x).mp h).2)⟩⟩
  · rintro ⟨b,c⟩
    exact ⟨⟨m.b,m.rapid,m.c,m.tight⟩,
      fun x => ⟨Or.inr,fun h => h.elim (fun k => (b x k).2) id⟩,
      fun x => ⟨Or.inr,fun h => h.elim (fun k => (c x k).2) id⟩,
      fun x => ⟨fun k => ⟨(b x k).1,k⟩,And.right⟩,
      fun x => ⟨fun k => ⟨(c x k).1,k⟩,And.right⟩⟩

theorem depth_laws {p : Layers Ω} (h : Layered m p) :
    (H3 m ↔ ∀ x, m.floating x → p.lightN x → ¬p.lightT x) ∧
    (H4 m ↔ ∀ x, m.floating x → p.deepN x → p.lightN x) ∧
    (H5 m ↔ ∀ x, m.floating x → p.deepT x → p.lightT x) := by
  obtain ⟨n,t,b,c⟩ := h
  simp only [H3,H4,H5,Disjoint,funext_iff,Intersect,n,t,b,c]
  grind

/-- 对固定三特征，给定哪些轻取观察就能在所有两层补全中唯一确定双名？
    轻取有数或有紧分别须蕴涵总记录有数或有紧。反向任意满足者都可取按层为总记录。 -/
theorem least_observation (f n t askN askT : Prop) :
    (∀ a b c d : Prop, (a → n) → (b → t) → (c → n) → (d → t) →
      (askN → (a ↔ c)) → (askT → (b ↔ d)) →
      ((f ∧ a ↔ f ∧ c) ∧ (f ∧ b ↔ f ∧ d))) ↔
    (f → n → askN) ∧ (f → t → askT) := by
  let T (x : Prop × Prop) := (x.1 → n) ∧ (x.2 → t)
  let q (x : Prop × Prop) := (f ∧ x.1,f ∧ x.2)
  let o (i : Bool) (x : Prop × Prop) := if i then x.2 else x.1
  let need (i : Bool) := f ∧ (if i then t else n)
  let keep (i : Bool) := if i then askT else askN
  have criterion := Core.least T (fun _ => ()) q (Y := fun _ => Prop) o need keep
    (by
      intro x y hx hy _ h
      have a := h false
      have b := h true
      simp [T,need,o,q] at hx hy a b ⊢
      grind)
    (by
      intro i h
      refine ⟨(!i = true,i = true),(False,False),?_⟩
      cases i <;> simp [need,T,q,o] at h ⊢ <;> grind)
  simpa [T,q,o,need,keep,Prod.forall,Bool.forall_bool,and_imp] using criterion

/-- 若两家分别把紧束、紧束且左右弹定为紧，统一判定在浮候上
    成立的充要条件。是否同义和有无区分实例均由独立证据决定。 -/
theorem tight_agreement (f bound lateral : Region Ω) :
    Intersect f bound = Intersect f (Intersect bound lateral) ↔
    Included (Intersect f bound) lateral := by
  simp only [Included,Intersect,funext_iff]
  grind

/-- 仅检验取一息五至至六至和取六至以上两个数量范围。
    呼吸与应指证据须先校准；不把这两组数直接当作古人的完整脉名。 -/
theorem rate_agreement (eligible : Region Ω) (beats : Ω → Nat) :
    Intersect eligible (fun x => 5 ≤ beats x ∧ beats x ≤ 6) =
      Intersect eligible (fun x => 6 ≤ beats x) ↔
    ∀ x, eligible x → beats x < 5 ∨ beats x = 6 := by
  have ranges (k : Nat) : ((5 ≤ k ∧ k ≤ 6) ↔ 6 ≤ k) ↔ (k < 5 ∨ k = 6) := by
    omega
  simp only [Intersect,funext_iff,← ranges]
  grind

/-- 只有把浮兼洪紧纳作 C，且把“非浮脉”理解为排除同一个 A，才作 H2 反例。 -/
theorem simple_name (x : Ω) (compound : m.c x) (excluded : ¬m.a x) :
    ¬H2 m := fun h => excluded (h x compound)

end MedicalHarness.Unified.PulseTradition
