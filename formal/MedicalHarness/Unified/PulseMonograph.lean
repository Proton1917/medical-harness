import MedicalHarness.Unified.Pulse
import MedicalHarness.Unified.Core

/-! 《濒湖脉学》二十七题。观察是已有的正面资料。删去一项表示不再拿它作依据。
    由脉形取得候选条目，不把候选直接提升为诊断、治疗许可或疗效。 -/
namespace MedicalHarness.Unified.PulseMonograph

variable {A Q : Type}
abbrev Facts (A : Type) := A → Prop
abbrev Book (A Q : Type) := Q → Facts A → Prop

def Sub (x y : Facts A) : Prop := ∀ a, x a → y a

def Down (D : Facts A → Prop) : Prop := ∀ {x y}, D y → Sub x y → D x

def Hit (R : Book A Q) (x : Facts A) (q : Q) : Prop :=
  ∃ g, R q g ∧ Sub g x

def Core (D : Facts A → Prop) (R : Book A Q) : Book A Q :=
  fun q g => D g ∧ R q g ∧ ∀ h, R q h → Sub h g → Sub g h

def Agree (D : Facts A → Prop) (R S : Book A Q) : Prop :=
  ∀ x, D x → ∀ q, Hit R x q ↔ Hit S x q

variable {D : Facts A → Prop} {R S : Book A Q}

theorem hit_mono {x y : Facts A} {q : Q} (xy : Sub x y) (h : Hit R x q) : Hit R y q := by
  obtain ⟨g,m,sub⟩ := h
  exact ⟨g,m,fun a ha => xy a (sub a ha)⟩

/-- 比较两本目录只需逐项把可行的前件送给另一边。此式甚至不要求表有限。 -/
theorem compare_iff (down : Down D) :
    (∀ x, D x → ∀ q, Hit R x q → Hit S x q) ↔
    ∀ q g, R q g → D g → Hit S g q := by
  constructor
  · exact fun h q g m d => h g d q ⟨g,m,fun _ => id⟩
  · rintro h x d q ⟨g,m,sub⟩
    exact hit_mono sub (h q g m (down d sub))

/-- 归并后每个最小证据都能从问题本身恢复。 -/
theorem core_intrinsic (down : Down D) (q : Q) (g : Facts A) :
    Core D R q g ↔ D g ∧ Hit R g q ∧
      ∀ x, D x → Sub x g → Hit R x q → Sub g x := by
  constructor
  · rintro ⟨d,m,k⟩
    refine ⟨d,⟨g,m,fun _ => id⟩,?_⟩
    rintro x _ sub ⟨h,hR,hx⟩ a ha
    exact hx a (k h hR (fun b hb => sub b (hx b hb)) a ha)
  · rintro ⟨d,⟨h,m,hg⟩,k⟩
    have gh := k h (down d hg) hg ⟨h,m,fun _ => id⟩
    have e : h = g := funext fun a => propext ⟨hg a,gh a⟩
    exact ⟨d,e ▸ m,fun x hx xg => k x (down d xg) xg ⟨x,hx,fun _ => id⟩⟩

/-- 无须整个观察域有限。只要求同一题中严格缩小前件会降秩。
    有限特征表可取前件中不重复的项数。 -/
def Ranked (R : Book A Q) : Prop :=
  ∃ n : Facts A → Nat, ∀ q x y, R q x → R q y → Sub x y → ¬Sub y x → n x < n y

noncomputable def count (xs : List A) (x : Facts A) : Nat := by
  classical
  exact (xs.filter fun a => decide (x a)).length

theorem count_monotone (x y : Facts A) (xy : Sub x y) (xs : List A) :
    count xs x ≤ count xs y ∧
    (count xs x = count xs y → ∀ a, a ∈ xs → y a → x a) := by
  classical
  induction xs with
  | nil => simp [count]
  | cons a xs ih =>
    have hx := xy a
    unfold count at *
    by_cases ha : x a
    · simp [ha,hx ha] at *
      grind
    · by_cases hb : y a
      · simp [ha,hb] at *
        omega
      · simp [ha,hb] at *
        grind

/-- 有限的分项表可取所有前件的串接，资料本身不限长。 -/
theorem ranked_from_columns (xs : List A)
    (covers : ∀ q g, R q g → ∀ a, g a → a ∈ xs) : Ranked R := by
  refine ⟨count xs,?_⟩
  intro q x y _ m xy n
  obtain ⟨le,eq⟩ := count_monotone x y xy xs
  exact Nat.lt_of_le_of_ne le (fun e => n (fun a p => eq e a (covers q y m a p) p))

theorem normalize (down : Down D) (rank : Ranked R) :
    Agree D R (Core D R) := by
  obtain ⟨n,lt⟩ := rank
  intro x d q
  constructor
  · rintro ⟨g,m,sub⟩
    suffices ∀ k : Nat, ∀ h, n h = k → R q h → Sub h x → Hit (Core D R) x q from
      this (n g) g rfl m sub
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro h e r hx
      by_cases minimal : ∀ y, R q y → Sub y h → Sub h y
      · exact ⟨h,⟨down d hx,r,minimal⟩,hx⟩
      · obtain ⟨y,bad⟩ := Classical.not_forall.mp minimal
        obtain ⟨ry,bad⟩ := Classical.not_imp.mp bad
        obtain ⟨yh,hy⟩ := Classical.not_imp.mp bad
        exact ih (n y) (e ▸ lt q y h ry r yh hy) y rfl ry (fun a ha => hx a (yh a ha))
  · rintro ⟨g,⟨_,m,_⟩,sub⟩
    exact ⟨g,m,sub⟩

/-- 对允许域中所有问题、所有补全保真，当且仅当最小证据表逐题相同。 -/
theorem same_answers_iff (down : Down D) (r : Ranked R) (s : Ranked S) :
    Agree D R S ↔ Core D R = Core D S := by
  constructor
  · intro e
    funext q g
    apply propext
    rw [core_intrinsic down,core_intrinsic down]
    refine and_congr_right fun dg => and_congr (e g dg q) ?_
    exact ⟨fun k x d sub h => k x d sub ((e x d q).mpr h),
      fun k x d sub h => k x d sub ((e x d q).mp h)⟩
  · intro e x d q
    have a := normalize down r x d q
    rw [e] at a
    exact a.trans (normalize down s x d q).symm

def Recovers (D : Facts A → Prop) (R : Book A Q) (visible : Facts A) : Prop :=
  ∀ x y, D x → D y → (∀ a, visible a → (x a ↔ y a)) → ∀ q, Hit R x q ↔ Hit R y q

/-- 每个最小证据删掉一项就给出不能区分的一对记录。 -/
theorem least_visible (down : Down D) (rank : Ranked R) (v : Facts A) :
    Recovers D R v ↔ ∀ q g, Core D R q g → Sub g v := by
  let need a := ∃ q g, Core D R q g ∧ g a
  have upper : Recovers D R need := by
    intro x y dx dy same q
    rw [normalize down rank x dx q,normalize down rank y dy q]
    exact exists_congr fun g => and_congr_right fun m =>
      forall_congr' fun a => imp_congr_right fun p => same a ⟨q,g,m,p⟩
  have test := Unified.Core.least (Y := fun _ => Prop) D (fun _ => ()) (Hit R)
    (fun a x => x a) need v
  simp only [true_implies, true_and] at test
  refine Iff.trans ?_ ((test ?_ ?_).trans ?_)
  · simp only [Recovers,funext_iff,eq_iff_iff]
  · simpa only [Recovers,funext_iff,eq_iff_iff] using upper
  · rintro a ⟨q,g,m,p⟩
    let y : Facts A := fun b => g b ∧ b ≠ a
    have yg : Sub y g := fun _ t => t.1
    have d := down m.1 yg
    refine ⟨g,y,m.1,d,?_,fun b ne => by simp [y,ne]⟩
    intro eq
    have k := (core_intrinsic down q g).mp m
    exact (k.2.2 y d yg (eq ▸ k.2.1) a p).2 rfl
  · exact ⟨fun h q g m a p => h a ⟨q,g,m,p⟩,fun h a ⟨q,g,m,p⟩ => h q g m a p⟩

/-- 下游每条以候选 q 和附加条件 h 为前件，产生新问题 b 的一个答项。 -/
def compose {B : Type} (R : Book A Q) (T : Q → Book A B) : Book A B :=
  fun b x => ∃ q g h, R q g ∧ T q b h ∧ x = (fun a => g a ∨ h a)

/-- 消去中间候选必须在同一观察上同时满足两个前件。 -/
theorem cut {B : Type} (T : Q → Book A B) (x : Facts A) (b : B) :
    Hit (compose R T) x b ↔ ∃ q, Hit R x q ∧ Hit (T q) x b := by
  constructor
  · rintro ⟨_,⟨q,g,h,m,t,rfl⟩,s⟩
    exact ⟨q,⟨g,m,fun a p => s a (.inl p)⟩,⟨h,t,fun a p => s a (.inr p)⟩⟩
  · rintro ⟨q,⟨g,m,sg⟩,⟨h,t,sh⟩⟩
    exact ⟨_,⟨q,g,h,m,t,rfl⟩,fun a u => u.elim (sg a) (sh a)⟩

/-- 不预选下游问题。任意后续条目都能用同一张最小表。 -/
theorem all_consequences {B : Type} (T : Q → Book A B)
    (e : Agree D R S) : Agree D (compose R T) (compose S T) := by
  intro x d b
  rw [cut,cut]
  exact exists_congr fun q => and_congr (e x d q) Iff.rfl

/-- 旧模型可以带任意轨迹和共同参数。一个模型一次交出所有诊次的联合回答。 -/
theorem old_projection {M E : Type} (old : M → Prop) (read : M → E → Facts A)
    (R : Book A Q) (ask : M → Prop) :
    (∃ m, old m ∧ ask m) ↔
    ∃ (m : M) (report : E → Q → Prop), old m ∧ ask m ∧
      ∀ e q, report e q ↔ Hit R (read m e) q := by
  exact ⟨fun ⟨m,p,a⟩ => ⟨m,fun e => Hit R (read m e),p,a,fun _ _ => Iff.rfl⟩,
    fun ⟨m,_,p,a,_⟩ => ⟨m,p,a⟩⟩

/-- 旧的十一列仍用 Pulse.Fits。新加的读法如要求候选取得旧判断，
    反向扩张恰好要求每一条已满足的证据都能在原诊次取得该判断。 -/
theorem pulse_transfer {Ω : Type} (m : Global.PulseRegions.Reading Ω)
    (k : Pulse.Context) (s : Pulse.Signs) (read : Ω → Facts A)
    (R : Book A Q) (old : Ω → Q → Prop) :
    (∃ report : Ω → Q → Prop, Pulse.Fits k s m ∧
      (∀ e q, report e q ↔ Hit R (read e) q) ∧
      (∀ e q, report e q → old e q)) ↔
    Pulse.Fits k s m ∧ ∀ e q g, R q g → Sub g (read e) → old e q := by
  constructor
  · rintro ⟨_,p,d,t⟩
    exact ⟨p,fun e q g a b => t e q ((d e q).mpr ⟨g,a,b⟩)⟩
  · rintro ⟨p,t⟩
    exact ⟨fun e => Hit R (read e),p,fun _ _ => Iff.rfl,
      fun e q ⟨g,a,b⟩ => t e q g a b⟩

/-- 太阳中暍的细、芤合称。细和芤是否共用一项粗细测度另设开关。
    同列必须可出现；两处得数可不同。不借删掉旧例解决冲突。 -/
def Width (fine hollow readFine readHollow same exclude : Prop) :=
  ∃ a b c : Prop, (fine → readFine → a) ∧ (hollow → readHollow → b) ∧
    (same → b → c) ∧ (exclude → a → ¬c)

theorem width_exact (f k u v s e : Prop) :
    Width f k u v s e ↔ ¬(f ∧ k ∧ u ∧ v ∧ s ∧ e) := by
  constructor
  · rintro ⟨_,_,_,hf,hk,hs,he⟩ ⟨i,j,a,b,d,c⟩
    exact he c (hf i a) (hs d (hk j b))
  · intro no
    exact ⟨f ∧ u,k ∧ v,s ∧ k ∧ v,And.intro,And.intro,And.intro,
      fun he ⟨hf,hu⟩ ⟨hs,hk,hv⟩ => no ⟨hf,hk,hu,hv,hs,he⟩⟩

/-- 任意旧模型中若强制有细与芤同载的一例，四个附加要求至多取三项。
    反向对所有诊次同时给出扩充。 -/
theorem whole_width {E : Type} (f k : E → Prop) (required : ∃ i, f i ∧ k i)
    (u v s e : Prop) :
    (∃ a b c : E → Prop, ∀ i,
      (f i → u → a i) ∧ (k i → v → b i) ∧
      (s → b i → c i) ∧ (e → a i → ¬ c i)) ↔ ¬(u ∧ v ∧ s ∧ e) := by
  let cell (i : E) (z : Prop × Prop × Prop) :=
    (f i → u → z.1) ∧ (k i → v → z.2.1) ∧
    (s → z.2.1 → z.2.2) ∧ (e → z.1 → ¬z.2.2)
  refine Iff.trans ?_ ((Unified.Core.fixed cell).trans ?_)
  · exact ⟨fun ⟨a,b,c,h⟩ => ⟨fun i => (a i,b i,c i),h⟩,
      fun ⟨z,h⟩ => ⟨fun i => (z i).1,fun i => (z i).2.1,fun i => (z i).2.2,h⟩⟩
  · simp only [Prod.exists,cell]
    change (∀ i, Width (f i) (k i) u v s e) ↔ _
    simp only [width_exact]
    obtain ⟨i,x,y⟩ := required
    exact ⟨fun h t => h i ⟨x,y,t⟩,fun h _ t => h t.2.2⟩

theorem contradictory_order {X : Type} (smaller : X → X → Prop)
    (asym : ∀ x y, smaller x y → ¬ smaller y x) (fine faint : X)
    (verse : smaller faint fine) (citation : smaller fine faint) : False :=
  asym _ _ verse citation

/-- 比较相邻两止间的动数。次数编码为实际动数减一，零也有对应。 -/
abbrev Series := Nat → Nat
def Regular (x : Series) := ∀ i, x i = x 0
def Prefix (n : Nat) (x y : Series) := ∀ i, i < n → x i = y i

/-- 若观测域对按首距取常列封闭，在 n+1 个间距后能判定常数，
    等价于每一条非常列在此窗内已出现异值。 -/
theorem horizon_iff (H : Series → Prop) (close : ∀ x, H x → H (fun _ => x 0)) (n : Nat) :
    (∀ x y, H x → H y → Prefix (n+1) x y → (Regular x ↔ Regular y)) ↔
    ∀ x, H x → ¬Regular x → ∃ i, i < n+1 ∧ x i ≠ x 0 := by
  constructor
  · intro see x d bad
    apply Classical.byContradiction
    intro none
    have p : Prefix (n+1) x (fun _ => x 0) :=
      fun i hi => Classical.byContradiction fun h => none ⟨i,hi,h⟩
    exact bad ((see x _ d (close x d) p).mpr (fun _ => rfl))
  · intro bound x y dx dy p
    have within {a b : Series} (hb : H b) (pre : Prefix (n+1) a b)
        (r : Regular a) : Regular b := by
      apply Classical.byContradiction
      intro bad
      obtain ⟨i,h,ne⟩ := bound b hb bad
      exact ne ((pre i h).symm.trans ((r i).trans (pre 0 (Nat.zero_lt_succ n))))
    exact ⟨within dy p,within dx (fun i h => (p i h).symm)⟩

/-- 允许任意长的前缀后才改变，则连依首段自选停读位置也不能保证判准。 -/
theorem no_finite_stop (k : Nat) :
    ∀ n, ∃ y, Prefix n (fun _ => k) y ∧ Regular (fun _ => k) ∧ ¬Regular y := by
  intro n
  refine ⟨fun i => if i ≤ n then k else k+1,fun i hi => ?_,fun _ => rfl,?_⟩
  · simp [Nat.le_of_lt hi]
  · intro r
    have a := r (n+1)
    simp at a

end MedicalHarness.Unified.PulseMonograph
