import MedicalHarness.Unified.Pulse
import MedicalHarness.Unified.PulseTradition
import MedicalHarness.Unified.PulseTensor
import MedicalHarness.Unified.ExternalCases

/-! 诊位与诊次留作有身份的槽位。人、发作、时间及取法在槽位合并前给定。
    脉名和处置取同一套解释，不把不同位置的三项阳性拼作一点。 -/
namespace MedicalHarness.Unified.PulseSynthesis
open Global Global.PulseRegions Global.Interpretation.Regions

variable {W J R Ω K : Type}

/-- 固定全表公共参数后，W 是逐列合法的完整赋值，J 是其规定实例。
    R 索引先合并了同一证据的观察槽。link 可以同时检查各槽身份、时序、
    诊位和处置。任意两个不同的槽可以取到同型，但不强迫是同一个点。 -/
theorem joint_frames (k : Pulse.Context) (s : Pulse.Signs) (read : W → Pulse.Cell)
    (need : J → W → Prop) (link : (R → W) → Prop)
    (answer : Pulse.Zone → (R → W) → Prop) :
    (∃ (X : Type) (f : X → W) (a : R → X),
      Pulse.Fits k s (Pulse.restore (read ∘ f)) ∧ (∀ j, ∃ x, need j (f x)) ∧
      (∀ i j, a i = a j → i = j) ∧ link (f ∘ a) ∧
      answer (Pulse.support (Pulse.restore (read ∘ f))) (f ∘ a)) ↔
    ∃ t g, Pulse.feasible (Pulse.project k read need) s t ∧
      (∀ i, t (read (g i))) ∧ link g ∧ answer t g := by
  constructor
  · rintro ⟨X,f,a,h,n,_,l,q⟩
    let t := Pulse.support (Pulse.restore (read ∘ f))
    obtain ⟨_,p,rfl'⟩ := (Pulse.joint_lift k s read need (· = t)).mp ⟨X,f,h,n,rfl⟩
    exact ⟨t,f ∘ a,rfl' ▸ p,fun i => ⟨a i,Pulse.point_restore _ _⟩,l,q⟩
  · rintro ⟨t,g,p,base,l,q⟩
    obtain ⟨X,f,h,n,e⟩ := (Pulse.joint_lift k s read need (· = t)).mpr ⟨t,p,rfl⟩
    let f' : X ⊕ R → W := Sum.elim f g
    have image : Pulse.support (Pulse.restore (read ∘ f')) = t := by
      funext z
      apply propext
      constructor
      · rintro ⟨x,rfl⟩
        rw [Pulse.point_restore]
        cases x with
        | inl y => rw [← e]; exact ⟨y,Pulse.point_restore _ _⟩
        | inr i => exact base i
      · rw [← e]
        rintro ⟨y,rfl⟩
        exact ⟨Sum.inl y,by rw [Pulse.point_restore,Pulse.point_restore]; rfl⟩
    refine ⟨X ⊕ R,f',Sum.inr,Pulse.exact_support.mpr ?_,?_,fun _ _ h => Sum.inr.inj h,l,?_⟩
    · rw [image,← e]
      exact Pulse.exact_support.mp h
    · intro j
      obtain ⟨x,hx⟩ := n j
      exact ⟨Sum.inl x,hx⟩
    · rw [image]
      exact q

/-- 固定同一个判断键。各点可把许可与禁令投向不同的键。
    键至少区分受诊者、发作、诊次与方法。 -/
def ConstantOn (key : Ω → K) (p : Region Ω) :=
  ∀ x y, key x = key y → (p x ↔ p y)

def spread (key : Ω → K) (r : Region Ω) : Region Ω :=
  fun y => ∃ x, key x = key y ∧ r x

/-- 所有可行许可构成同键饱和集合中的区间。s 可合并第 51、52 条
    按读法转成的最终许可与第 276 条等其它来源，x 包含所有同法禁令。 -/
theorem interval (key : Ω → K) (s x p : Region Ω) (h : ConstantOn key p) :
    (Included s p ∧ Disjoint x p) ↔
    Included (spread key s) p ∧ Disjoint (spread key x) p := by
  constructor
  · rintro ⟨a,b⟩
    exact ⟨fun y ⟨i,e,k⟩ => (h i y e).mp (a i k),
      fun y ⟨i,e,k⟩ w => b i k ((h i y e).mpr w)⟩
  · rintro ⟨a,b⟩
    exact ⟨fun y k => a y ⟨y,rfl,k⟩,fun y k => b y ⟨y,rfl,k⟩⟩

theorem decision_iff (key : Ω → K) (s x : Region Ω) :
    (∃ p, ConstantOn key p ∧ Included s p ∧ Disjoint x p) ↔
    ¬∃ i j, key i = key j ∧ s i ∧ x j := by
  constructor
  · rintro ⟨p,h,a,b⟩ ⟨i,j,e,k,m⟩
    exact b j m ((h i j e).mp (a i k))
  · intro ok
    exact ⟨spread key s,fun _ _ e =>
      ⟨fun ⟨i,l,k⟩ => ⟨i,l.trans e,k⟩, fun ⟨i,l,k⟩ => ⟨i,l.trans e.symm,k⟩⟩,
      fun i h => ⟨i,rfl,h⟩,fun j h ⟨i,e,k⟩ => ok ⟨i,j,e,k,h⟩⟩

/-- 任一额外同指选择的代价。各诊位都有自己的完整局部行，许可
    必须来自同一个允许列，不得分别找三个标签再拼。 -/
theorem simultaneous (m : PulseTensor.Mode) (key : Ω → K)
    (names features : Ω → PulseTensor.Triple)
    (out : Ω → PulseTensor.Outcome) (scope : K → Prop) :
    ((∀ i, PulseTensor.pulse m (names i) (features i) (out i)) ∧
      (∀ i, ((out i).2.2.2.1 = true ↔ scope (key i)))) ↔
    ∃ h : Ω → PulseTensor.Tag m,
      (∀ i, (PulseTensor.decoder m).left (h i) (names i)) ∧
      (∀ i, (PulseTensor.decoder m).middle (h i) (features i)) ∧
      (∀ i, (PulseTensor.decoder m).right (h i) (out i) ∧
        ((out i).2.2.2.1 = true ↔ scope (key i))) := by
  constructor
  · rintro ⟨a,b⟩
    have v i := (PulseTensor.decode m _ _ _).mp (a i)
    exact ⟨fun i => Classical.choose (v i),fun i => (Classical.choose_spec (v i)).1,
      fun i => (Classical.choose_spec (v i)).2.1,
      fun i => ⟨(Classical.choose_spec (v i)).2.2,b i⟩⟩
  · rintro ⟨h,a,b,c⟩
    exact ⟨fun i => (PulseTensor.decode m _ _ _).mpr ⟨h i,a i,b i,(c i).1⟩,
      fun i => (c i).2⟩

/-- 冻结一个任意支持集。正面材料只指明各项在何槽应见，
    没有精确次数、互异读数或相邻槽相关性等附加要求时，判断全组的充要条件。
    mark 允许一起报告同次指征、许可、禁令以及范围标志。 -/
theorem site_assignments (t : Pulse.Zone) (slot : J → R)
    (tests : J → Pulse.Zone) (mark : Pulse.Cell → K → Prop) :
    (∃ (d : K) (f : R → Pulse.Cell), (∀ i : R, t (f i) ∧ mark (f i) d) ∧ (∀ j, tests j (f (slot j)))) ↔
    ∃ d, ∀ i : R, ∃ z, t z ∧ mark z d ∧ ∀ j, slot j = i → tests j z := by
  constructor
  · rintro ⟨d,f,h,q⟩
    exact ⟨d,fun i => ⟨f i,(h i).1,(h i).2,fun j e => e ▸ q j⟩⟩
  · rintro ⟨d,h⟩
    exact ⟨d,fun i => Classical.choose (h i),
      fun i => ⟨(Classical.choose_spec (h i)).1,(Classical.choose_spec (h i)).2.1⟩,
      fun j => (Classical.choose_spec (h (slot j))).2.2 j rfl⟩

/-- 固定一个解释而非按各组重选。若七种非三见型都能在这个模型
    中实现，那么增加任意多组计数记录只需另查三见型是否可用。 -/
def Reproduces (m : Reading Ω) (v : ExternalCases.Row) :=
  ∃ x, (v.1 = true ↔ m.floating x) ∧ (v.2.1 = true ↔ m.rapid x) ∧
    (v.2.2 = true ↔ m.tight x)

theorem counted_groups (m : Reading Ω) (l a b c k : J → Nat)
    (rich : ∀ v, ExternalCases.joint v = false → Reproduces m v) :
    (∃ xs : J → List ExternalCases.Row, ∀ j,
      ExternalCases.Counts (xs j) (l j) (a j) (b j) (c j) (k j) ∧
      ExternalCases.Represents m (xs j)) ↔
    (∀ j, ExternalCases.Bounds (l j) (a j) (b j) (c j) (k j)) ∧
      ((∃ j, 0 < k j) → Reproduces m (true,true,true)) := by
  constructor
  · rintro ⟨xs,h⟩
    refine ⟨fun j => (ExternalCases.exact_counts _ _ _ _ _).mp ⟨_,(h j).1⟩,?_⟩
    rintro ⟨j,p⟩
    apply Classical.byContradiction
    intro no
    have z := (ExternalCases.zero_iff (xs j)).mpr (by
      intro v hv bits
      obtain ⟨x,f,n,t⟩ := (h j).2 v hv
      exact no ⟨x,iff_of_true rfl (f.mp bits.1),iff_of_true rfl (n.mp bits.2.1),
        iff_of_true rfl (t.mp bits.2.2)⟩)
    exact Nat.ne_of_gt p ((h j).1.2.2.2.2.symm.trans z)
  · rintro ⟨bounds,all⟩
    have w j := (ExternalCases.exact_counts _ _ _ _ _).mpr (bounds j)
    let xs j := Classical.choose (w j)
    have good j : ExternalCases.Counts (xs j) _ _ _ _ _ := Classical.choose_spec (w j)
    refine ⟨xs,fun j => ⟨good j,?_⟩⟩
    intro v hv
    cases e : ExternalCases.joint v with
    | false => exact rich v e
    | true =>
      rcases v with ⟨f,n,t⟩
      simp [ExternalCases.joint] at e
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := e
      apply all
      refine ⟨j,Nat.pos_of_ne_zero ?_⟩
      intro z
      exact (ExternalCases.zero_iff _).mp ((good j).2.2.2.2.trans z) _ hv ⟨rfl,rfl,rfl⟩

/-- 位置与指法不强行取同一个浮。g 是独立给定的指法标准。
    何时举按补全能同时保留数、紧和两个原称。 -/
theorem two_senses (m : Reading Ω) (g : Region Ω) :
    (∃ p, PulseTradition.Layered {m with floating := g} p) ↔
    Included m.b g ∧ Included m.b m.rapid ∧ Included m.c g ∧ Included m.c m.tight := by
  rw [PulseTradition.layers_exact]
  simp only [PulseTradition.Split,Included,Intersect]
  grind

/-- 若所有浮且数都给浮数原称且二名互斥，同一点浮紧兼数一律不在
    这个浮域内。逆向在只固定 C、F、N 的层次也充分。 -/
theorem forced_location (c f n : Region Ω) :
    (∃ b, b = Intersect f n ∧ Disjoint b c) ↔
    ∀ y, c y → n y → ¬f y := by
  constructor
  · rintro ⟨_,rfl,h⟩ y cy ny fy
    exact h y ⟨fy,ny⟩ cy
  · exact fun h => ⟨_,rfl,fun y fn cy => h y cy fn.2 fn.1⟩

/-- 保留位置义的沉位例、同点三见兼浮紧原称、许氏初诊、合名互斥。
    此处 H4 失败不要求 H5 正向，H8 失败也不要求 B 包含于 A。 -/
theorem simultaneous_cost (m : Reading Ω) (ok : Rules m) (a : Included m.a m.floating)
    (deep : Outside m.c m.floating)
    (tight : ∃ y, m.c y ∧ m.floating y ∧ m.rapid y)
    (xu : ∃ x, m.b x ∧ m.floating x ∧ m.rapid x ∧ m.ban x)
    (scope : m.e = m.b ∨ m.e = Intersect m.floating m.rapid)
    (sep : H3 m) :
    ¬H2 m ∧ ¬H4 m ∧ ¬H5 m ∧ ¬H8 m ∧
    ¬∃ g, m.b = Intersect g m.rapid ∧ m.c = Intersect g m.tight := by
  obtain ⟨y,c,f,n⟩ := tight
  obtain ⟨x,b,l,r,ban⟩ := xu
  obtain ⟨noA,noC,_⟩ := PulseTradition.position_failure a deep
  have e : m.e x := scope.elim (fun h => h.symm ▸ b)
    (fun h => h.symm ▸ (show Intersect m.floating m.rapid x from ⟨l,r⟩))
  refine ⟨noA,?_,noC,(fifty_two m ok x e ban).2.2,
    PulseTradition.one_crossing (.inr ⟨y,c,n⟩) sep⟩
  intro h
  exact ExternalCases.named_tight m y c f n sep
    (fun i => (congrFun (show m.b = _ from h) i).mpr)

/-- 把初诊同点数读数与另记的尺迟合并，当且仅当没有要求
    同一息数、迟相斥。只管两项正面资料，不把迟弱倒推成至数。 -/
theorem chi_alignment (x y : Ω) (exclusive : Prop) :
    (∃ n slow : Region Ω, n x ∧ slow y ∧ (exclusive → Disjoint n slow)) ↔
    (exclusive → x ≠ y) := by
  constructor
  · exact fun ⟨_,_,nx,sy,d⟩ p e => d p y (e ▸ nx) sy
  · exact fun h => ⟨(· = x),(· = y),rfl,rfl,fun k _ a b => h k (a.symm.trans b)⟩

/-- 两段不同病程分别有初诊、下法、身重心悸复诊和初诊、后诊。
    末两诊有先后，未从“六七日”推算确切历时。 -/
theorem ordered_visits (a b : Episode) (separate : a ≠ b) :
    ∃ (i j x y : Event) (time : Event → Nat),
      Pulse.Post time (· = i) (fun v => v = ⟨a,1⟩) (· = j) (· = j) j ∧
      i.Before time j ∧ x.Before time y ∧ i ≠ j ∧ x ≠ y ∧ i.episode ≠ x.episode := by
  let i : Event := ⟨a,0⟩
  let j : Event := ⟨a,2⟩
  let x : Event := ⟨b,0⟩
  let y : Event := ⟨b,1⟩
  have post : Pulse.Post Event.occurrence (· = i) (fun v => v = ⟨a,1⟩) (· = j) (· = j) j :=
    ⟨rfl,rfl,i,⟨a,1⟩,rfl,rfl,⟨rfl,Nat.lt_succ_self _⟩,⟨rfl,Nat.lt_succ_self _⟩⟩
  obtain ⟨_,rfl,h,ne⟩ := Pulse.post_order post
  exact ⟨i,j,x,y,Event.occurrence,post,h,⟨rfl,Nat.lt_succ_self _⟩,ne,
    fun e => (show 0 ≠ 1 by decide) (congrArg Event.occurrence e),separate⟩


/-- 强给证的局部问题。第 51 条读原称，第 52 条读同点两特征。
    位置义另给沉位浮紧，指法义要求浮紧总可投至本义的浮。
    每项只指定所需角色，可以在 joint_frames 中另取相同型的不同槽位。 -/
def Strong (m : Reading Ω) (pos : Bool) :=
  Rules m ∧ m.d = m.a ∧ m.e = Intersect m.floating m.rapid ∧
  Included m.a m.floating ∧ Included m.b (Intersect m.floating m.rapid) ∧
  Included m.c m.tight ∧ (pos → Outside m.c m.floating) ∧
  (pos = false → Included m.c m.floating) ∧
  (∃ x, m.b x ∧ m.floating x ∧ m.rapid x ∧ m.ban x) ∧
  (∃ x, m.c x ∧ m.floating x ∧ m.tight x ∧ m.ban x) ∧
  (∃ x, m.c x ∧ m.floating x ∧ m.tight x ∧ ¬m.a x) ∧
  (∃ x, m.a x ∧ ¬m.tight x ∧ m.permission x) ∧
  (∃ x, ¬m.floating x ∧ m.tight x) ∧
  (∃ x, m.b x ∧ m.tight x) ∧
  (∃ x, m.c x ∧ m.floating x ∧ m.rapid x ∧ m.tight x)

/-- 只生成观察和规范的一个见证，不由槽号推导任何结论。
    第 4、5 点固定三特征，改变名称有无交集。 -/
def sample (pos sep : Bool) (x : Fin 7) : Pulse.Cell :=
  let a := x == 0 || x == 2 || x == 4 || (x == 5 && !sep)
  let b := x == 0 || x == 4 || (x == 5 && !sep)
  let c := x == 1 || x == 5 || (x == 4 && !sep) || (x == 6 && pos)
  let f := x != 3 && x != 6
  let n := x == 0 || x == 4 || x == 5
  let t := x != 0 && x != 2
  ⟨a,b,c,f,n,t,a,f && n,a || (f && n),x == 2,x == 0 || x == 1⟩

def Best (m : Reading Ω) (pos sep : Bool) :=
  H1 m ∧ ¬H2 m ∧ (H3 m ↔ sep = true) ∧ (H4 m ↔ sep = false) ∧
  (H5 m ↔ sep = false ∧ pos = false) ∧ ¬H6 m ∧ H7 m ∧ ¬H8 m

set_option maxRecDepth 4000 in
theorem sample_ok (pos sep : Bool) :
    Strong (Pulse.restore (sample pos sep)) pos ∧
    Best (Pulse.restore (sample pos sep)) pos sep := by
  simp only [Strong, Best, Rules, H1, H2, H3, H4, H5, H6, H7, H8, Strict,
    Included, Intersect, Disjoint, Outside, funext_iff, eq_iff_iff, Pulse.restore]
  repeat' apply And.intro
  all_goals cases pos <;> cases sep <;> decide

/-- 给每个模型一个保留其所有已真 H 的模型。两个候选在 H3 和 H4
    上反向取值，因此恰为两个按包含极大的真项集。 -/
theorem two_maxima (m : Reading Ω) (pos : Bool) (given : Strong m pos) :
    ∃ sep, (H3 m ↔ sep = true) ∧
      ∀ j, Pulse.law m j → Pulse.law (Pulse.restore (sample pos sep)) j := by
  classical
  obtain ⟨ok,d,e,_,b,_,deep,_,⟨x,_,f,n,ban⟩,_,⟨y,c,fy,_,na⟩,_,_,
    ⟨z,bz,tz⟩,⟨v,cv,fv,nv,_⟩⟩ := given
  have h2 : ¬H2 m := fun k => na (k y c)
  have h6 : ¬H6 m := fun k => na ((congrFun d y).mp
    ((congrFun (show m.d = _ from k) y).mpr fy))
  have h8 := (fifty_two m ok x
    (e.symm ▸ (show Intersect m.floating m.rapid x from ⟨f,n⟩)) ban).2.2
  have h4 : H4 m → ¬H3 m := fun k sep =>
    ExternalCases.named_tight m v cv fv nv sep
      (fun i => (congrFun (show m.b = _ from k) i).mpr)
  have h5 : H5 m → ¬H3 m ∧ pos = false := by
    intro k
    have p i := congrFun (show m.c = _ from k) i
    refine ⟨fun sep => sep z bz ((p z).mpr ⟨(b z bz).1,tz⟩),?_⟩
    cases pos
    · rfl
    · obtain ⟨i,ci,neg⟩ := deep rfl
      exact (neg ((p i).mp ci).1).elim
  let sep := decide (H3 m)
  have hs : H3 m ↔ sep = true := by simp [sep]
  have ns : ¬H3 m → sep = false := by simp [sep]
  obtain ⟨a,_,s,l,r,_,w,_⟩ := (sample_ok pos sep).2
  refine ⟨sep,hs,?_⟩
  intro j
  match j with
  | 0 => exact fun _ => a
  | 1 => exact fun h => (h2 h).elim
  | 2 => exact fun h => s.mpr (hs.mp h)
  | 3 => exact fun h => l.mpr (ns (h4 h))
  | 4 => exact fun h => r.mpr ⟨ns (h5 h).1,(h5 h).2⟩
  | 5 => exact fun h => (h6 h).elim
  | 6 => exact fun _ => w
  | 7 => exact fun h => (h8 h).elim

/-- 对任意可用关系，允许把三处任一处的取值互换。每对证据点均有一次
    混拼落在可行域外，就给任意多份联合编码器同样的逐份单射下界。 -/
theorem mixed_lower {X Y Z H : Type} {rel : X → Y → Z → Prop}
    (x : J → X) (y : J → Y) (z : J → Z) (live : ∀ i, rel (x i) (y i) (z i))
    (blocked : ∀ i j, (∀ a b c, (a = i ∨ a = j) → (b = i ∨ b = j) →
        (c = i ∨ c = j) → rel (x a) (y b) (z c)) → i = j)
    (localMaps : PulseTensor.Local (K → X) (K → Y) (K → Z) H)
    (ok : PulseTensor.Generates (PulseTensor.Copies rel K) localMaps) :
    ∃ code : (K → J) → H, ∀ i j, code i = code j → i = j := by
  have w (i : K → J) := (ok (x ∘ i) (y ∘ i) (z ∘ i)).mp (fun k => live (i k))
  refine ⟨fun i => Classical.choose (w i),?_⟩
  intro i j eq
  have a := Classical.choose_spec (w i)
  have b := Classical.choose_spec (w j)
  change Classical.choose (w i) = Classical.choose (w j) at eq
  rw [eq] at a
  funext k
  apply blocked
  rintro _ _ _ (rfl|rfl) (rfl|rfl) (rfl|rfl)
  all_goals
    first
    | exact live _
    | exact (ok _ _ _).mpr ⟨_,a.1,a.2.1,b.2.2⟩ k
    | exact (ok _ _ _).mpr ⟨_,a.1,b.2.1,a.2.2⟩ k
    | exact (ok _ _ _).mpr ⟨_,a.1,b.2.1,b.2.2⟩ k
    | exact (ok _ _ _).mpr ⟨_,b.1,a.2.1,a.2.2⟩ k
    | exact (ok _ _ _).mpr ⟨_,b.1,a.2.1,b.2.2⟩ k
    | exact (ok _ _ _).mpr ⟨_,b.1,b.2.1,a.2.2⟩ k


/-- 固定一息口径，另假设“应指急数”等前件相同。仅当每处少于五至
    或恰六至时，五六至、六至以上、六七至三个数量判别才一致。 -/
theorem three_rates (eligible : Region Ω) (beats : Ω → Nat) :
    (Intersect eligible (fun x => 5 ≤ beats x ∧ beats x ≤ 6) =
        Intersect eligible (fun x => 6 ≤ beats x) ∧
      Intersect eligible (fun x => 6 ≤ beats x) =
        Intersect eligible (fun x => 6 ≤ beats x ∧ beats x ≤ 7)) ↔
    ∀ x, eligible x → beats x < 5 ∨ beats x = 6 := by
  rw [PulseTradition.rate_agreement]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  apply funext
  intro x
  apply propext
  exact ⟨fun y => ⟨y.1,y.2,by have := h x y.1; omega⟩,fun y => ⟨y.1,y.2.1⟩⟩

/-- 若未另测至数、横向转侧，两项额外观测的同时补全不再收窄。
    取四与六仅证明存在，不能称为病案实际脉率。 -/
theorem unmeasured (m : Reading Ω) :
    ∃ (beats : Ω → Nat) (bound lateral : Region Ω),
      (∀ x, m.rapid x ↔ 5 ≤ beats x ∧ beats x ≤ 6) ∧
      (∀ x, m.rapid x ↔ 6 ≤ beats x) ∧
      (∀ x, m.rapid x ↔ 6 ≤ beats x ∧ beats x ≤ 7) ∧
      m.tight = bound ∧ m.tight = Intersect bound lateral := by
  classical
  refine ⟨fun x => if m.rapid x then 6 else 4,m.tight,fun _ => True,?_,?_,?_,rfl,?_⟩
  · intro x; by_cases h : m.rapid x <;> simp [h]
  · intro x; by_cases h : m.rapid x <;> simp [h]
  · intro x; by_cases h : m.rapid x <;> simp [h]
  · funext x; simp [Intersect]

end MedicalHarness.Unified.PulseSynthesis
