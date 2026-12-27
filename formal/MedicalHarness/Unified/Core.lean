import MedicalHarness.Global.Semantics.Theory

/-! 同一组可行解释从不同侧面看。只需指定允许的对象 T 和从中能读出的量。
    参数、病史或整张药位表都可以是一个对象。答案保留所有相容取值。 -/
namespace MedicalHarness.Unified.Core

open MedicalHarness.Global

universe u v w s t
variable {X : Type u} {A : Type v} {B : Type w} {I : Type s}

def image (T : X → Prop) (p : X → A) (a : A) := ∃ x, T x ∧ p x = a
def answers (T : X → Prop) (p : X → A) (q : X → B) (a : A) (b : B) :=
  ∃ x, T x ∧ p x = a ∧ q x = b

def Determines (T : X → Prop) (p : X → A) (q : X → B) :=
  ∀ x y, T x → T y → p x = p y → q x = q y

/-! 一　给定共同值后才能分别构造。在同一病程有多个条件时先把它们合成一列。 -/

theorem fixed {Y : I → Type u} (R : (i : I) → Y i → Prop) :
    (∃ x : ∀ i, Y i, ∀ i, R i (x i)) ↔ ∀ i, ∃ x, R i x :=
  ⟨fun ⟨x,h⟩ i => ⟨x i,h i⟩,
    fun h => ⟨fun i => Classical.choose (h i),fun i => Classical.choose_spec (h i)⟩⟩

theorem fibres {Y : I → Type u} (θ : A → Prop) (piece : (i : I) → A → Y i → Prop) :
    image (fun z : A × ((i : I) → Y i) => θ z.1 ∧ ∀ i, piece i z.1 (z.2 i)) Prod.fst =
    fun a => θ a ∧ ∀ i, ∃ x, piece i a x := by
  funext a
  apply propext
  rw [←fixed (fun i => piece i a)]
  constructor
  · rintro ⟨⟨z,x⟩,⟨valid,h⟩,rfl⟩
    exact ⟨valid,x,h⟩
  · rintro ⟨valid,x,h⟩
    exact ⟨⟨a,x⟩,⟨valid,h⟩,rfl⟩

theorem signed (yes no : X → Prop) (p : X → A) :
    (∃ f : A → Prop, (∀ x, yes x → f (p x)) ∧ (∀ x, no x → ¬f (p x))) ↔
    ∀ x y, p x = p y → yes x → ¬no y := by
  constructor
  · rintro ⟨f,h,k⟩ x y e a b
    exact k y b (e ▸ h x a)
  · exact fun h => ⟨image yes p,fun x a => ⟨x,a,rfl⟩,fun y b ⟨x,a,e⟩ => h x y e a b⟩

/-! 二　投影能否完整返回。相同的读数可以继续合取新资料，再取更粗的读数。 -/

theorem projection (T : A → Prop) (U : X → Prop) (p : X → A)
    (sound : ∀ x, U x → T (p x)) (lift : ∀ a, T a → ∃ x, U x ∧ p x = a) :
    ExactProjection T U p :=
  fun a => ⟨lift a, fun ⟨x,h,e⟩ => e ▸ sound x h⟩

/-- 联合像相同当且仅当每一种只利用可见资料的追加检验都有相同的可满足性。
    逆向只用点名一份完整可见记录的检验，限制问题语言时未必能做这一步。 -/
theorem all_tests (T : A → Prop) (U : X → Prop) (p : X → A) :
    ExactProjection T U p ↔ ∀ e : A → Prop, Reachable T e ↔ Reachable U (e ∘ p) := by
  refine ⟨fun h => projection_reachable h,fun h a => ?_⟩
  simpa only [Reachable,Function.comp_apply,exists_eq_right] using h (fun b => b = a)

section
variable {T : A → Prop} {U : X → Prop} {V : B → Prop} {p : X → A} {r : B → X}

theorem compose (h : ExactProjection T U p) (k : ExactProjection U V r) :
    ExactProjection T V (p ∘ r) := by
  intro a
  rw [h a]
  constructor
  · rintro ⟨x,hx,e⟩
    obtain ⟨b,hb,rfl⟩ := (k x).mp hx
    exact ⟨b,hb,e⟩
  · rintro ⟨b,hb,e⟩
    exact ⟨r b,(k _).mpr ⟨b,hb,rfl⟩,e⟩

theorem restrict (h : ExactProjection T U p) (q : A → Prop) :
    ExactProjection (fun a => T a ∧ q a) (fun x => U x ∧ q (p x)) p := by
  apply projection
  · exact fun x hx => ⟨(h _).mpr ⟨x,hx.1,rfl⟩,hx.2⟩
  · rintro a ⟨ha,v⟩
    obtain ⟨x,hx,rfl⟩ := (h a).mp ha
    exact ⟨x,⟨hx,v⟩,rfl⟩

theorem image_eq (h : ExactProjection T U p) (q : A → B) :
    image U (q ∘ p) = image T q := by
  funext b
  exact propext (projection_reachable h (fun a => q a = b)).symm

theorem forall_iff (h : ExactProjection T U p) (q : A → Prop) :
    (∀ a, T a → q a) ↔ ∀ x, U x → q (p x) := by
  constructor
  · exact fun all x a => all _ ((h _).mpr ⟨x,a,rfl⟩)
  · intro all a ha
    obtain ⟨x,w,rfl⟩ := (h a).mp ha
    exact all x w
end

/-! 三　何时可以丢掉信息。先取整组所问的联合值，再判定同一侧面会否对应不同值。 -/

theorem unique_iff (T : X → Prop) (p : X → A) (q : X → B) :
    Determines T p q ↔ ∀ a b c, answers T p q a b → answers T p q a c → b = c := by
  constructor
  · rintro h a b c ⟨x,hx,e,rfl⟩ ⟨y,hy,f,rfl⟩
    exact h x y hx hy (e.trans f.symm)
  · intro h x y hx hy e
    exact h _ _ _ ⟨x,hx,e,rfl⟩ ⟨y,hy,rfl,rfl⟩

/-- 每份后来追加的可见资料，都先在原记录上给证。只把寻找续答的一步交给编码。 -/
abbrev Keeps {C : Type s} (T : X → Prop) (p : X → A) (q : X → B) (k : A → C) :=
  ∀ e : A → Prop, ∀ b,
    (∃ x, T x ∧ e (p x) ∧ q x = b) ↔
    ∃ a, image T p a ∧ e a ∧ answers T (k ∘ p) q (k a) b

/-- 左侧先按可见值 a 取证，右侧只凭压缩值找后续可能答案。
    压缩在任意给证下保真，恰当它不把可区分的两份答案集并成一份。 -/
theorem context_iff {C : Type s} (T : X → Prop) (p : X → A) (q : X → B) (k : A → C) :
    Keeps T p q k ↔
    Determines (image T p) k (answers T p q) := by
  constructor
  · intro h a c ha hc same
    have sub (u v : A) (hu : image T p u) (eq : k v = k u) (b : B)
        (row : answers T p q v b) : answers T p q u b := by
      obtain ⟨x,tx,px,qx⟩ := row
      exact (h (· = u) b).mpr ⟨u,hu,rfl,x,tx,(congrArg k px).trans eq,qx⟩
    exact funext fun b => propext ⟨sub c a hc same b,sub a c ha same.symm b⟩
  · intro h e b
    constructor
    · rintro ⟨x,t,u,rfl⟩
      exact ⟨_,⟨x,t,rfl⟩,u,x,t,rfl,rfl⟩
    · rintro ⟨a,ha,ea,x,t,same,hq⟩
      have ok : answers T p q a b := by
        rw [←h (p x) a ⟨x,t,rfl⟩ ha same]
        exact ⟨x,t,rfl,hq⟩
      obtain ⟨y,ty,py,qy⟩ := ok
      exact ⟨y,ty,py.symm ▸ ea,qy⟩

theorem on_image (T : X → Prop) (p : X → A) (q : X → B) :
    (∃ f : {a // image T p a} → B, ∀ x (h : T x), f ⟨p x,x,h,rfl⟩ = q x) ↔
    Determines T p q := by
  constructor
  · rintro ⟨f,h⟩ x y hx hy e
    rw [←h x hx,←h y hy]
    exact congrArg f (Subtype.ext e)
  · intro ok
    exact ⟨fun a => q (Classical.choose a.2), fun x h => by
      let w : image T p (p x) := ⟨x,h,rfl⟩
      exact ok _ x (Classical.choose_spec w).1 h (Classical.choose_spec w).2⟩

theorem recover_iff (T : X → Prop) (p : X → A) (q : X → B) [Nonempty B] :
    (∃ f : A → B, ∀ x, T x → f (p x) = q x) ↔ Determines T p q := by
  classical
  rw [←on_image]
  constructor
  · exact fun ⟨f,h⟩ => ⟨fun a => f a.val,h⟩
  · rintro ⟨f,h⟩
    refine ⟨fun a => if ha : image T p a then f ⟨a,ha⟩ else Classical.choice inferInstance,?_⟩
    intro x hx
    simpa only [dif_pos (show image T p (p x) from ⟨x,hx,rfl⟩)] using h x hx

theorem predicate (T : X → Prop) (p : X → A) (q : X → Prop) :
    (∃ f : A → Prop, ∀ x, T x → (f (p x) ↔ q x)) ↔
    ∀ x y, T x → T y → p x = p y → (q x ↔ q y) := by
  simp only [←eq_iff_iff]
  exact propext (recover_iff T p q)

theorem separates {Y : I → Type t} (T : X → Prop) (p : X → A) (q : X → B)
    (o : (i : I) → X → Y i) (s : I → Prop) :
    Determines T (fun x => (p x,fun i : {i // s i} => o i.val x)) q ↔
      ∀ x y, T x → T y → p x = p y → q x ≠ q y → ∃ i, s i ∧ o i x ≠ o i y := by
  constructor
  · intro d x y hx hy e n
    apply Classical.byContradiction
    intro miss
    exact n (d x y hx hy (Prod.ext e (funext fun i =>
      Classical.byContradiction fun h => miss ⟨i.val,i.property,h⟩)))
  · intro h x y hx hy e
    have t := Prod.mk.inj e
    apply Classical.byContradiction
    intro n
    obtain ⟨i,hi,miss⟩ := h x y hx hy t.1 n
    exact miss (congrFun t.2 ⟨i,hi⟩)

theorem least {Y : I → Type t} (T : X → Prop) (p : X → A) (q : X → B)
    (o : (i : I) → X → Y i) (need keep : I → Prop)
    (upper : ∀ x y, T x → T y → p x = p y → (∀ i, need i → o i x = o i y) → q x = q y)
    (lower : ∀ i, need i → ∃ x y, T x ∧ T y ∧ p x = p y ∧ q x ≠ q y ∧
      ∀ j, j ≠ i → o j x = o j y) :
    (∀ x y, T x → T y → p x = p y → (∀ i, keep i → o i x = o i y) → q x = q y) ↔
    ∀ i, need i → keep i := by
  constructor
  · intro h i required
    obtain ⟨x,y,hx,hy,e,n,rest⟩ := lower i required
    exact Classical.byContradiction fun lost =>
      n (h x y hx hy e (fun j hj => rest j fun eq => lost (eq ▸ hj)))
  · exact fun h x y hx hy e r => upper x y hx hy e (fun i hi => r i (h i hi))

theorem matching (R : X → A → Prop) (live : ∀ j, ∃ h, R j h)
    (distinct : ∀ j k h, R j h → R k h → j = k) :
    ∃ f : X → A, Function.Injective f ∧ ∀ j, R j (f j) := by
  obtain ⟨f,h⟩ := (fixed R).mpr live
  exact ⟨f,fun {j k} e => distinct j k _ (e ▸ h j) (h k),h⟩

/-- 只有能沿子集保持的性质，才可用每次仅增一项来判定极大性。 -/
theorem maximal_iff (P : (X → Prop) → Prop)
    (down : ∀ s t : X → Prop, (∀ x, s x → t x) → P t → P s) (s : X → Prop) :
    (P s ∧ ∀ t : X → Prop, (∀ x, s x → t x) → P t → ∀ x, t x → s x) ↔
    (P s ∧ ∀ x, ¬s x → ¬P (fun y => s y ∨ y=x)) := by
  constructor
  · exact fun ⟨ok,bound⟩ => ⟨ok,fun x no more =>
      no (bound _ (fun _ => Or.inl) more x (.inr rfl))⟩
  · rintro ⟨ok,step⟩
    refine ⟨ok,fun t sub h x hx => Classical.byContradiction fun n => step _ n ?_⟩
    exact down _ t (fun y w => w.elim (sub y) (fun e => e.symm ▸ hx)) h

/-! 一端由资料要求的同值关系产生，另一端由要保留的续答产生。
    两端都从输入决定。关系 R 无须传递，Quot 为它生成最小的等价关系。 -/
section
variable {C : Type t}

/-- 从任一家独自可读，等价于能经由“有一家分不出”的共同商读取。
    只连接实际可行的两份解释。书名和共同结论均不预作分类标签。 -/
def linked {Y : I → Type v} (T : X → Prop) (p : (i : I) → X → Y i) (x y : X) :=
  T x ∧ T y ∧ ∃ i, p i x = p i y

theorem common_iff {Y : I → Type v} (T : X → Prop) (p : (i : I) → X → Y i) (q : X → B) :
    (∀ i, Determines T (p i) q) ↔
    ∃ g : Quot (linked T p) → B, ∀ x, T x → g (Quot.mk _ x) = q x := by
  constructor
  · intro h
    have respects : ∀ x y, linked T p x y → q x = q y := by
      rintro x y ⟨hx,hy,i,e⟩
      exact h i x y hx hy e
    exact ⟨Quot.lift q respects, fun _ _ => rfl⟩
  · rintro ⟨g,h⟩ i x y hx hy e
    rw [←h x hx,←h y hy]
    exact congrArg g (Quot.sound (show linked T p x y from ⟨hx,hy,i,e⟩))

/-- 所有合法分类恰好夹在两端。先从规定同值的商落到编码，
    再由编码恢复每个可见值的续答集。中间的分类和类别数都任意。 -/
theorem interval (T : X → Prop) (p : X → A) (q : X → B) (R : A → A → Prop) (k : A → C) :
    ((∀ a b, R a b → k a = k b) ∧ Keeps T p q k) ↔
    (∃ f : Quot R → C, ∀ a, f (Quot.mk R a) = k a) ∧
    (∃ g : C → B → Prop, ∀ a, image T p a → g (k a) = answers T p q a) := by
  rw [context_iff, recover_iff]
  refine and_congr ?_ Iff.rfl
  constructor
  · exact fun h => ⟨Quot.lift k h, fun _ => rfl⟩
  · rintro ⟨f,h⟩ a b r
    rw [←h a,←h b]
    exact congrArg f (Quot.sound r)

/-- 有据的同值要求都在实见域内时，可行性只需逐对比较续答。
    一处不等就排除任何大小和任何命名的中间分类。 -/
theorem feasible (T : X → Prop) (p : X → A) (q : X → B) (R : A → A → Prop)
    (live : ∀ a b, R a b → image T p a ∧ image T p b) :
    Keeps T p q (Quot.mk R) ↔ ∀ a b, R a b → answers T p q a = answers T p q b := by
  rw [context_iff]
  constructor
  · intro h a b r
    exact h a b (live a b r).1 (live a b r).2 (Quot.sound r)
  · intro h
    exact (recover_iff (image T p) (Quot.mk R) (answers T p q)).mp
      ⟨Quot.lift (answers T p q) h, fun _ _ => rfl⟩

/-- 各家只看本家时，能否使用同一个编码又保住所有续答？
    共同商可用恰当每一家单独都不抹去续答集的任何差别。 -/
theorem simultaneous {Y : I → Type v} (T : X → Prop) (p : X → A) (q : X → B)
    (view : (i : I) → A → Y i) :
    Keeps T p q (Quot.mk (linked (image T p) view)) ↔
      ∀ i, Keeps T p q (view i) := by
  simp only [context_iff]
  rw [← recover_iff, common_iff]

/-- 可见记录已成两列表时，无须另造一套完整状态。 -/
theorem rows_iff (r : A × B → Prop) (k : A → C) (live : ∀ a, ∃ b, r (a,b)) :
    Keeps r Prod.fst Prod.snd k ↔ ∀ a c, k a = k c → ∀ b, r (a,b) ↔ r (c,b) := by
  rw [context_iff]
  have present (a : A) : image r Prod.fst a := by
    obtain ⟨b,h⟩ := live a
    exact ⟨(a,b),h,rfl⟩
  have cell (a : A) (b : B) : answers r Prod.fst Prod.snd a b ↔ r (a,b) := by
    constructor
    · rintro ⟨⟨_,_⟩,h,rfl,rfl⟩; exact h
    · exact fun h => ⟨(a,b),h,rfl,rfl⟩
  simp only [Determines, present, true_implies, funext_iff, eq_iff_iff, cell]

end

/-- 一项给证能否出现可被完整恢复，同时与另一项的联合回答却不行。
    x 是本家具体反模型。候选可有任意隐结构，只要求尊重本家并承接这条推论。 -/
theorem gap {K : A → Prop} {U : X → Prop} {p : X → A} (a b : A → Prop)
    (sound : ∀ y, U y → K (p y))
    (present : ∃ y, U y ∧ a (p y)) (absent : ∃ y, U y ∧ ¬a (p y))
    (force : ∀ y, U y → a (p y) → b (p y))
    (counter : ∃ x, K x ∧ a x ∧ ¬b x) :
    ExactProjection (image K a) U (a ∘ p) ∧
    ¬ExactProjection (image K (fun x => (a x,b x))) U (fun y => (a (p y),b (p y))) ∧
    ¬ExactProjection K U p := by
  have loss : ¬ExactProjection (image K (fun x => (a x,b x))) U
      (fun y => (a (p y),b (p y))) := by
    intro h
    obtain ⟨x,k,yes,no⟩ := counter
    obtain ⟨y,u,e⟩ := (h (a x,b x)).mp ⟨x,k,rfl⟩
    obtain ⟨left,right⟩ := Prod.mk.inj e
    exact no (right ▸ force y u (left.symm ▸ yes))
  refine ⟨projection _ _ _ (fun y u => ⟨_,sound y u,rfl⟩) ?_,loss,?_⟩
  · intro v _
    by_cases h : v
    · obtain ⟨y,u,t⟩ := present
      exact ⟨y,u,propext ⟨fun _ => h,fun _ => t⟩⟩
    · obtain ⟨y,u,t⟩ := absent
      exact ⟨y,u,propext ⟨fun s => (t s).elim,fun s => (h s).elim⟩⟩
  · intro h
    exact loss (compose (p := fun x => (a x,b x)) (fun _ => Iff.rfl) h)

end MedicalHarness.Unified.Core

namespace MedicalHarness.Unified.Core

/-! 阅读同一类资料时，读法可由解码者获知。先分别排除在本读法下无解的资料。
    一对资料可否共用编码，只比较它们在同一读法下都能出现的那些场合。 -/
section
universe u v w s t d
variable {X : Type u} {A : Type v} {B : Type w} {I : Type s} {C : Type t}

/-- 先合并必须同值的两点，再作进一步的分类。联合分类保留全部续答，
    当且仅当两步各自都保留全部续答。即使第一步还经过未见资料也适用。 -/
theorem keeps_comp_iff {D : Type d} (T : X → Prop) (p : X → A) (q : X → B)
    (c : A → D) (k : D → C) :
    Keeps T p q (k ∘ c) ↔ Keeps T p q c ∧ Keeps T (c ∘ p) q k := by
  simp only [context_iff]
  have back (h : Determines (image T p) c (answers T p q)) (a : A) (ha : image T p a) :
      answers T (c ∘ p) q (c a) = answers T p q a := by
    funext b
    apply propext
    constructor
    · rintro ⟨x,u,e,v⟩
      rw [←h (p x) a ⟨x,u,rfl⟩ ha e]
      exact ⟨x,u,rfl,v⟩
    · rintro ⟨x,u,e,v⟩
      exact ⟨x,u,congrArg c e,v⟩
  constructor
  · intro h
    have first : Determines (image T p) c (answers T p q) :=
      fun a b ha hb e => h a b ha hb (congrArg k e)
    refine ⟨first, ?_⟩
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ e
    simp only [Function.comp_apply]
    rw [back first _ ⟨x,hx,rfl⟩,back first _ ⟨y,hy,rfl⟩]
    exact h _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ e
  · rintro ⟨first,second⟩ a b ha hb e
    rw [←back first a ha,←back first b hb]
    obtain ⟨x,hx,rfl⟩ := ha
    obtain ⟨y,hy,rfl⟩ := hb
    exact second _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ e

def compatible (T : I → X → Prop) (p : X → A) (q : X → B) (a b : A) :=
  ∀ i, image (T i) p a → image (T i) p b → answers (T i) p q a = answers (T i) p q b

theorem family_iff (T : I → X → Prop) (p : X → A) (q : X → B) (k : A → C) :
    (∀ i, Keeps (T i) p q k) ↔ ∀ a b, k a = k b → compatible T p q a b := by
  simp only [context_iff, Determines, compatible]
  exact ⟨fun h a b e i ha hb => h i a b ha hb e, fun h i a b ha hb e => h a b e i ha hb⟩

/-- 无其他同值要求时，每一对相容的资料都可以单独合并。 -/
theorem merge_iff (T : I → X → Prop) (p : X → A) (q : X → B) (a b : A) :
    (∃ k : A → A, (∀ i, Keeps (T i) p q k) ∧ k a = k b) ↔ compatible T p q a b := by
  classical
  constructor
  · rintro ⟨k,ok,e⟩
    exact (family_iff T p q k).mp ok a b e
  · intro same
    let k : A → A := fun x => if x = b then a else x
    refine ⟨k, (family_iff T p q k).mpr ?_, by simp [k]⟩
    intro x y e i hx hy
    by_cases xb : x = b
    · subst x
      by_cases yb : y = b
      · rw [yb]
      · have ay : a = y := by simpa [k,yb] using e
        subst y
        exact (same i hy hx).symm
    · by_cases yb : y = b
      · subst y
        have xa : x = a := by simpa [k,xb] using e
        subst x
        exact same i hx hy
      · have eq : x = y := by simpa [k,xb,yb] using e
        rw [eq]

/-- 最粗分类能同时合并所有可合并的对。它存在恰当相容关系可传递。
    即使两边的资料没有任何共同可行读法，仍须检查经过它们的传递。 -/
theorem coarsest_iff (T : I → X → Prop) (p : X → A) (q : X → B) :
    (∃ k : A → A → Prop, (∀ i, Keeps (T i) p q k) ∧
      ∀ a b, compatible T p q a b → k a = k b) ↔
    ∀ a b c, compatible T p q a b → compatible T p q b c → compatible T p q a c := by
  constructor
  · rintro ⟨k,h,g⟩ a b c ab bc
    exact (family_iff T p q k).mp h a c ((g a b ab).trans (g b c bc))
  · intro tr
    refine ⟨compatible T p q, (family_iff T p q _).mpr ?_, ?_⟩
    · intro a b eq
      rw [eq]
      exact fun _ _ _ => rfl
    · intro a b ab
      have ba : compatible T p q b a := fun i x y => (ab i y x).symm
      exact funext fun c => propext ⟨tr b a c ba, tr a b c ab⟩

/-! 给定一组同诊资料，只允许撤去其中几项或补回这些项。
    一种读法下恰有整组受阻，其余读法只须满足可补资料对撤项封闭。 -/
namespace Evidence

abbrev join (s t : A → Prop) : A → Prop := fun x => s x ∨ t x
abbrev proper (s : A → Prop) := ¬∀ a, s a
def rows (f : (A → Prop) → Prop) (x : (A → Prop) × (A → Prop)) := f (join x.1 x.2)

variable (F : I → (A → Prop) → Prop) (i : I)
  (minimal : ∀ s, F i s ↔ proper s)

private theorem distinguish (s t : A → Prop)
    (e : (fun d => proper (join s d)) = fun d => proper (join t d)) : s = t := by
  classical
  have sub (x y : A → Prop)
      (eq : (fun d => proper (join x d)) = fun d => proper (join y d)) (a : A) (xa : x a) : y a := by
    have yes : ¬proper (join x (fun j => j ≠ a)) := by
      intro bad
      exact bad (fun j => if h : j = a then .inl (h.symm ▸ xa) else .inr h)
    have ny : ¬proper (join y (fun j => j ≠ a)) := (congrFun eq _ ▸ yes)
    exact (Classical.byContradiction ny a).resolve_right (fun n => n rfl)
  exact funext fun a => propext ⟨sub s t e a, sub t s e.symm a⟩

include minimal in
theorem complete (k : (A → Prop) → C) :
    (∀ j, Determines (fun _ => True) k (fun s d => F j (join s d))) ↔ Function.Injective k := by
  constructor
  · intro keep s t eq
    apply distinguish
    have h := keep i s t trivial trivial eq
    simp only [minimal] at h
    exact h
  · intro inj j s t _ _ e
    rw [inj e]

include minimal in
theorem after_screen (down : ∀ j s t, (∀ a, s a → t a) → F j t → F j s)
    (k : (A → Prop) → C) :
    (∀ j, Keeps (rows (F j)) Prod.fst Prod.snd k) ↔ Determines proper k id := by
  have seen (j : I) (s : A → Prop) : image (rows (F j)) Prod.fst s ↔ F j s := by
    constructor
    · rintro ⟨⟨x,y⟩,h,rfl⟩
      exact down j x (join x y) (fun _ hx => .inl hx) h
    · intro h
      exact ⟨(s,s), down j _ s (fun _ e => e.elim id id) h, rfl⟩
  have answer (j : I) (s : A → Prop) :
      answers (rows (F j)) Prod.fst Prod.snd s = fun d => F j (join s d) := by
    funext d
    apply propext
    constructor
    · rintro ⟨⟨x,y⟩,h,rfl,rfl⟩
      exact h
    · exact fun h => ⟨(s,d),h,rfl,rfl⟩
  simp only [context_iff, Determines, seen, answer, id_eq]
  constructor
  · intro ok s t hs ht e
    apply distinguish
    simpa only [minimal] using ok i s t ((minimal s).mpr hs) ((minimal t).mpr ht) e
  · intro ok j s t hs ht e
    by_cases all : ∀ a, F j a
    · exact funext fun d => propext ⟨fun _ => all _, fun _ => all _⟩
    · have less (u : A → Prop) (h : F j u) : proper u :=
        fun full => all (fun x => down j x u (fun a _ => full a) h)
      rw [ok s t (less s hs) (less t ht) e]

end Evidence
end
end MedicalHarness.Unified.Core

namespace MedicalHarness.Unified.Core
universe u v w s
variable {A : Type u} {B : Type v} {C : Type w} {I : Type s}

/-! 只要求若干原有判断同答时取它们生成的商。若指定的运算也要在分类上定义，
    就要让每一项同答要求同时经历任意相同的运算序列。 -/
def forward (step : I → A → A) : List I → A → A
  | [], a => a
  | i :: is, a => step i (forward step is a)

def along (R : A → A → Prop) (step : I → A → A) (a b : A) :=
  ∃ x y w, R x y ∧ forward step w x = a ∧ forward step w y = b

def stable (step : I → A → A) (k : A → C) :=
  ∀ i a b, k a = k b → k (step i a) = k (step i b)

/-- 在所有规定运算下稳定的最细同答分类。运算次序由内到外，首项最后执行。 -/
theorem stable_quotient (R : A → A → Prop) (step : I → A → A) :
    (∀ a b, R a b → Quot.mk (along R step) a = Quot.mk _ b) ∧
    (∃ move : I → Quot (along R step) → Quot (along R step),
      ∀ i a, move i (Quot.mk _ a) = Quot.mk _ (step i a)) ∧
    ∀ k : A → C, (∀ a b, R a b → k a = k b) → stable step k →
      ∃ f : Quot (along R step) → C, ∀ a, f (Quot.mk _ a) = k a := by
  refine ⟨fun a b e => Quot.sound ⟨a,b,[],e,rfl,rfl⟩, ?_, ?_⟩
  · have descends (i : I) : ∀ a b, along R step a b →
        Quot.mk (along R step) (step i a) = Quot.mk _ (step i b) := by
      rintro _ _ ⟨x,y,w,h,rfl,rfl⟩
      exact Quot.sound ⟨x,y,i :: w,h,rfl,rfl⟩
    exact ⟨fun i => Quot.lift (fun a => Quot.mk _ (step i a)) (descends i),fun _ _ => rfl⟩
  · intro k same comm
    have pass : ∀ a b, along R step a b → k a = k b := by
      rintro _ _ ⟨x,y,w,h,rfl,rfl⟩
      induction w with
      | nil => exact same x y h
      | cons i w ih => exact comm i _ _ ih
    exact ⟨Quot.lift k pass,fun _ => rfl⟩

/-- 只要分类能逐步更新，保持当前问题等价于保持该问题的全部后继回答。 -/
theorem preserves_steps (step : I → A → A) (q : A → B) (k : A → C) (move : stable step k) :
    Determines (fun _ => True) k q ↔
    Determines (fun _ => True) k (fun a w => q (forward step w a)) := by
  constructor
  · intro h a b _ _ e
    funext w
    apply h _ _ trivial trivial
    induction w with
    | nil => exact e
    | cons i w ih => exact move i _ _ ih
  · intro h a b u v e
    exact congrFun (h a b u v e) []

/-- 给定的同答约束能否与指定运算同用而保住问题 q，恰看每对经任意运算后能否同答。
    q 也可取全部许可的续答集。逆向构造在所有状态上直接读取 q 的全部后续值。 -/
theorem stable_iff (R : A → A → Prop) (step : I → A → A) (q : A → B) :
    (∃ k : A → List I → B, (∀ a b, R a b → k a = k b) ∧ stable step k ∧
      Determines (fun _ => True) k q) ↔
    ∀ a b, R a b → ∀ w, q (forward step w a) = q (forward step w b) := by
  constructor
  · rintro ⟨k,same,comm,recover⟩ a b h w
    obtain ⟨f,hf⟩ := (stable_quotient (C := List I → B) R step).2.2 k same comm
    apply recover _ _ trivial trivial
    rw [←hf,←hf]
    exact congrArg f (Quot.sound ⟨a,b,w,h,rfl,rfl⟩)
  · intro pass
    let k := fun a w => q (forward step w a)
    have act (i : I) (a : A) (w : List I) :
        forward step w (step i a) = forward step (w ++ [i]) a := by
      induction w with
      | nil => rfl
      | cons j w ih => exact congrArg (step j) ih
    refine ⟨k,fun a b h => funext (pass a b h),?_,fun _ _ _ _ e => congrFun e []⟩
    intro i a b e
    funext w
    change q (forward step w (step i a)) = q (forward step w (step i b))
    rw [act,act]
    exact congrFun e (w ++ [i])

end MedicalHarness.Unified.Core
