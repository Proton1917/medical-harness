import MedicalHarness.Unified.PulseTensor
import MedicalHarness.Unified.Medication
import MedicalHarness.Unified.LabelTensor
import MedicalHarness.Unified.Core
import MedicalHarness.Unified.Irredundance

/-! 两处只共享一个取值，各处在该值下独立选取本处读数。
    比较所有达到对角下界的表示，隐藏值允许改名，读数的身份保持不变。 -/
namespace MedicalHarness.Unified.Symmetry

structure Box (X H : Type) where
  left : X → H → Prop
  right : H → X → Prop

variable {X H J : Type} {r : X → X → Prop}

structure OrderLaws (r : X → X → Prop) : Prop where
  refl : ∀ x, r x x
  anti : ∀ {x y}, r x y → r y x → x = y
  trans : ∀ {x y z}, r x y → r y z → r x z

def Exact (r : X → X → Prop) (d : Box X H) :=
  ∀ x y, r x y ↔ ∃ h, d.left x h ∧ d.right h y

def Anchors (d : Box X H) (f : X → H) :=
  ∀ x, d.left x (f x) ∧ d.right (f x) x

def Normal (r : X → X → Prop) (d : Box X X) := Exact r d ∧ Anchors d id

def rename (d : Box X H) (f : J → H) : Box X J :=
  ⟨fun x j => d.left x (f j),fun j y => d.right (f j) y⟩

def Iso (a : Box X J) (b : Box X H) :=
  ∃ f : J → H, Function.Injective f ∧ Function.Surjective f ∧ a = rename b f

/-- 编号覆盖全部共享值时，任何只问有没有见证的问题都保持。 -/
private theorem reindex {f : J → H} (onto : Function.Surjective f) (q : H → Prop) :
    (∃ j, q (f j)) ↔ ∃ h, q h := by
  refine ⟨fun ⟨j,h⟩ => ⟨f j,h⟩,?_⟩
  rintro ⟨h,p⟩
  obtain ⟨j,rfl⟩ := onto h
  exact ⟨j,p⟩

theorem box_eq {a b : Box X H} (l : ∀ x h, a.left x h ↔ b.left x h)
    (u : ∀ h y, a.right h y ↔ b.right h y) : a = b := by
  have le : a.left = b.left := funext fun x => funext fun h => propext (l x h)
  have ri : a.right = b.right := funext fun h => funext fun y => propext (u h y)
  cases a; cases b
  simp_all

/-- 对角上的每个取值必须单独占用一个共享值。允许无限读数域。 -/
theorem diagonal (ord : OrderLaws r) {d : Box X H} (ok : Exact r d) :
    ∃ f : X → H, Function.Injective f ∧ Anchors d f := by
  refine Core.matching (fun x h => d.left x h ∧ d.right h x)
    (fun x => (ok x x).mp (ord.refl x)) ?_
  rintro x y h ⟨l,u⟩ ⟨l',u'⟩
  exact ord.anti ((ok _ _).mpr ⟨h,l,u'⟩) ((ok _ _).mpr ⟨h,l',u⟩)

def full (r : X → X → Prop) : Box X X := ⟨r,r⟩
def byRight (r : X → X → Prop) : Box X X := ⟨r,Eq⟩
def byLeft (r : X → X → Prop) : Box X X := ⟨Eq,r⟩

theorem attained (ord : OrderLaws r) :
    Normal r (full r) ∧ Normal r (byRight r) ∧ Normal r (byLeft r) := by
  refine ⟨⟨?_,fun x => ⟨ord.refl x,ord.refl x⟩⟩,
    ⟨?_,fun x => ⟨ord.refl x,rfl⟩⟩,⟨?_,fun x => ⟨rfl,ord.refl x⟩⟩⟩
  · exact fun x _ => ⟨fun h => ⟨x,ord.refl x,h⟩,fun ⟨_,l,u⟩ => ord.trans l u⟩
  · simp [Exact,byRight]
  · simp [Exact,byLeft]

private theorem size {xs ys : List H} (nd : xs.Nodup) (inY : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length ∧ (ys.length ≤ xs.length → ∀ y ∈ ys, y ∈ xs) := by
  have bound (l : List H) (nodup : l.Nodup) (sub : ∀ x ∈ l, x ∈ ys) :=
    Irredundance.count nodup Eq (fun x h => ⟨x,sub x h,rfl⟩)
      (fun _ _ _ _ _ a b => a.trans b.symm)
  refine ⟨bound xs nd inY,?_⟩
  intro le y hy
  apply Classical.byContradiction
  intro outside
  have bigger := bound (y::xs) (List.nodup_cons.mpr ⟨outside,nd⟩)
    (fun x h => (List.mem_cons.mp h).elim (fun e => e ▸ hy) (inY x))
  simp only [List.length_cons] at bigger
  omega

/-- 即使共享值有未用者，只要名册覆盖全部取值便有下界。取等时对角编号自动覆盖。 -/
theorem finite_minimum (ord : OrderLaws r) {d : Box X H} (ok : Exact r d)
    (xs : List X) (nd : xs.Nodup) (hs : List H) (all : ∀ h, h ∈ hs) :
    xs.length ≤ hs.length ∧ (hs.length ≤ xs.length →
      ∃ a, Normal r a ∧ Iso a d) := by
  obtain ⟨f,inj,pin⟩ := diagonal ord ok
  have clean : (xs.map f).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun ne eq => ne (inj eq)) nd)
  obtain ⟨le,rev⟩ := size (ys := hs) clean (fun h _ => all h)
  rw [List.length_map] at le rev
  refine ⟨le,fun max => ?_⟩
  have onto : Function.Surjective f := by
    intro h
    obtain ⟨x,_,hx⟩ := List.mem_map.mp (rev max h (all h))
    exact ⟨x,hx⟩
  refine ⟨rename d f,⟨?_,pin⟩,f,inj,onto,rfl⟩
  exact fun x y => (ok x y).trans (reindex onto (fun h => d.left x h ∧ d.right h y)).symm

theorem bounds {a : Box X X} (n : Normal r a) (x y : X) :
    (a.left x y → r x y) ∧ (a.right x y → r x y) :=
  ⟨fun e => (n.1 x y).mpr ⟨y,e,(n.2 y).2⟩,fun e => (n.1 x y).mpr ⟨x,(n.2 x).1,e⟩⟩

private theorem pinned (ord : OrderLaws r) {a : Box X X} (n : Normal r a)
    {x h : X} (hit : a.left x h ∧ a.right h x) : h = x :=
  ord.anti ((bounds n _ _).2 hit.2) ((bounds n _ _).1 hit.1)

/-- 对角已编号后同构必须逐点相等。两次选取同一个最小实现的编号也服从此结论。 -/
theorem iso_iff (ord : OrderLaws r) {a b : Box X X} (na : Normal r a) (nb : Normal r b) :
    Iso a b ↔ a = b := by
  constructor
  · rintro ⟨f,_,_,rfl⟩
    have e : f = id := funext fun x => pinned ord nb (na.2 x)
    rw [e]
    rfl
  · rintro rfl
    exact ⟨id,fun _ _ => id,fun x => ⟨x,rfl⟩,rfl⟩

theorem same_model (ord : OrderLaws r) {a b : Box X X} {d : Box X H}
    (na : Normal r a) (nb : Normal r b) (u : Iso a d) (v : Iso b d) : a = b := by
  obtain ⟨f,_,_,rfl⟩ := u
  obtain ⟨g,_,onto,rfl⟩ := v
  have e : f = g := by
    funext x
    obtain ⟨y,hy⟩ := onto (f x)
    have s := na.2 x
    change d.left x (f x) ∧ d.right (f x) x at s
    rw [← hy] at s
    exact hy.symm.trans (congrArg g (pinned ord nb (x := x) (h := y) s))
  rw [e]

def Maximal (r : X → X → Prop) (a : Box X H) :=
  ∀ b : Box X H, Exact r b → (∀ x y, a.left x y → b.left x y) →
    (∀ x y, a.right x y → b.right x y) → a = b

/-- 每个标记有一个对角见证。若按见证作中介仍然精确，这就是唯一极大表示。
    有无出处时分别取固定出处的对角点和读数本身。 -/
private theorem maximal_at {a : Box X H} (point : H → X) (ok : Exact r a)
    (pin : ∀ h, a.left (point h) h ∧ a.right h (point h))
    (top : Exact r (⟨fun x h => r x (point h),fun h y => r (point h) y⟩ : Box X H)) :
    Maximal r a ↔ a = ⟨fun x h => r x (point h),fun h y => r (point h) y⟩ := by
  constructor
  · exact fun m => m _ top
      (fun x h e => (ok x (point h)).mpr ⟨h,e,(pin h).2⟩)
      (fun h y e => (ok (point h) y).mpr ⟨h,(pin h).1,e⟩)
  · rintro rfl b ok l u
    exact box_eq
      (fun x h => ⟨l x h,fun e => (ok x (point h)).mpr ⟨h,e,u _ _ (pin h).2⟩⟩)
      (fun h y => ⟨u h y,fun e => (ok (point h) y).mpr ⟨h,l _ _ (pin h).1,e⟩⟩)

theorem maximal_iff (ord : OrderLaws r) {a : Box X X} (n : Normal r a) :
    Maximal r a ↔ a = full r :=
  maximal_at id n.1 n.2 (attained ord).1.1

/-- 固定右侧证据，只让左侧读数变化。所有这些解释是否共用唯一一个值？ -/
def Fixed (a : Box X X) :=
  ∀ x z y h k, a.left x h → a.right h y → a.left z k → a.right k y → h = k

theorem fixed_iff {a : Box X X} (n : Normal r a) : Fixed a ↔ a = byRight r := by
  constructor
  · intro k
    have same x y (h : a.right x y) : x = y :=
      k x y y x y (n.2 x).1 h (n.2 y).1 (n.2 y).2
    refine box_eq (fun x y => ⟨(bounds n x y).1,?_⟩)
      (fun x y => ⟨same x y,fun e => show a.right x y from (e : x = y) ▸ (n.2 x).2⟩)
    intro e
    obtain ⟨h,l,u⟩ := (n.1 x y).mp e
    exact same h y u ▸ l
  · rintro rfl _ _ _ _ _ _ h _ k
    exact Eq.trans h (Eq.symm k)

theorem multiple_iff (ord : OrderLaws r) :
    (∃ a b, Normal r a ∧ Normal r b ∧ ¬Iso a b) ↔ ∃ x y, r x y ∧ x ≠ y := by
  constructor
  · rintro ⟨a,b,p,q,ne⟩
    apply Classical.byContradiction
    intro none
    have same (d : Box X X) (ok : Normal r d) : Fixed d := by
      have eq {x y} (e : d.right x y) : x = y :=
        Classical.byContradiction fun n => none ⟨x,y,(bounds ok x y).2 e,n⟩
      exact fun _ _ _ _ _ _ e _ f => (eq e).trans (eq f).symm
    exact ne ((iso_iff ord p q).mpr (((fixed_iff p).mp (same _ p)).trans
      ((fixed_iff q).mp (same _ q)).symm))
  · rintro ⟨x,y,e,ne⟩
    have a := (attained ord).2.1
    have b := (attained ord).2.2
    refine ⟨_,_,a,b,fun iso => ne ?_⟩
    have h : (byRight r).left x y := e
    rw [(iso_iff ord a b).mp iso] at h
    exact h

/-- 加上任意不使用的标记，所有旧读数仍然相同。 -/
def duplicate (d : Box X H) : Box X (H × Bool) := rename d Prod.fst

theorem redundant {d : Box X H} (ok : Exact r d) (x y : X) (e : r x y) :
    Exact r (duplicate d) ∧ ∃ h k, h ≠ k ∧
      (duplicate d).left x h ∧ (duplicate d).right h y ∧
      (duplicate d).left x k ∧ (duplicate d).right k y := by
  obtain ⟨h,l,u⟩ := (ok x y).mp e
  refine ⟨?_,(h,false),(h,true),fun k => Bool.noConfusion (congrArg Prod.snd k),l,u,l,u⟩
  have onto : Function.Surjective (@Prod.fst H Bool) := fun i => ⟨(i,false),rfl⟩
  exact fun x y => (ok x y).trans (reindex onto (fun i => d.left x i ∧ d.right i y)).symm

section Metadata
variable {O : Type}

def tagged (r : X → X → Prop) (a b : O × X) := r a.2 b.2

def ignoreOrigin (r : X → X → Prop) : Box (O × X) X :=
  ⟨fun x h => r x.2 h,fun h y => r h y.2⟩

/-- 读数已判同义才可加任意来源。固定一个来源上的对角编号，最大表示自动消去来源。 -/
theorem erase_origin (ord : OrderLaws r) (o : O) {d : Box (O × X) X}
    (ok : Exact (tagged r) d) (pin : ∀ x, d.left (o,x) x ∧ d.right x (o,x)) :
    Maximal (tagged r) d ↔ d = ignoreOrigin r :=
  maximal_at (fun x => (o,x)) ok pin (fun x y => (attained ord).1.1 x.2 y.2)

end Metadata

/-- 完整读数上的正向蕴含。 -/
def bit (x y : Bool) : Prop := x → y

theorem bit_order : OrderLaws bit :=
  ⟨fun _ => id,fun {x y} h k => by cases x <;> cases y <;> simp_all [bit],
    fun h k x => k (h x)⟩

theorem origin_can_leak :
    ∃ d : Box (Bool × Bool) Bool, Exact (tagged bit) d ∧
      (∀ x, d.left (false,x) x ∧ d.right x (false,x)) ∧
      d.left (true,false) true ∧ ¬d.left (false,false) true := by
  let d : Box (Bool × Bool) Bool :=
    ⟨fun x h => x.2 = h ∨ (x.1 ∧ bit x.2 h),fun h y => bit h y.2⟩
  refine ⟨d,?_,fun _ => ⟨Or.inl rfl,id⟩,Or.inr ⟨rfl,fun _ => rfl⟩,by simp [d]⟩
  intro x y
  refine ⟨fun h => ⟨x.2,Or.inl rfl,h⟩,?_⟩
  rintro ⟨h,l,u⟩
  exact bit_order.trans (l.elim (fun e => e ▸ bit_order.refl x.2) And.right) u

/-! 已有三个独立问题的投影。下否用明给的观察表示，不把病情未记填为假。 -/

def pulsePair (m : PulseTensor.Mode) (a f : Bool) :=
  ∃ x y z, PulseTensor.pulse m x y z ∧ x.1 = a ∧ y.1 = f

theorem pulse_iff (m : PulseTensor.Mode) (a f : Bool) : pulsePair m a f ↔ bit a f := by
  constructor
  · rintro ⟨x,y,z,h,rfl,rfl⟩
    exact h.1
  · intro af
    refine ⟨(a,false,false),(f,false,false),(m.showScope && a,false,a,a,false),?_,rfl,rfl⟩
    simp [PulseTensor.pulse,PulseTensor.qualifies,PulseTensor.decision,bit] at af ⊢
    grind

def dosePair (s e : Bool) := Medication.Triggers (some e) none s (!e)

theorem dose_iff (s e : Bool) : dosePair s e ↔ bit s e := by
  cases s <;> cases e <;> simp [dosePair,Medication.triggers_iff,Global.completes_iff,bit]

def shiftPair (negativeLabel day : Bool) :=
  ∃ a c, LabelTensor.path a (!negativeLabel) c day

theorem shift_iff (b d : Bool) : shiftPair b d ↔ bit b d := by
  cases b <;> cases d <;> simp [shiftPair,LabelTensor.path,bit]

/-- 本段仅指允许独立组合的逻辑试验。不同题目的取值无须在同一人同次成立。 -/
abbrev Pair := Bool × Bool

def two (x y : Pair) := bit x.1 y.1 ∧ bit x.2 y.2

theorem two_order : OrderLaws two :=
  ⟨fun _ => ⟨id,id⟩,
    fun a b => Prod.ext (bit_order.anti a.1 b.1) (bit_order.anti a.2 b.2),
    fun a b => ⟨bit_order.trans a.1 b.1,bit_order.trans a.2 b.2⟩⟩

def joint (m : PulseTensor.Mode) (x y : Pair) := pulsePair m x.1 y.1 ∧ dosePair x.2 y.2

theorem joint_eq (m : PulseTensor.Mode) : joint m = two ∧
    (fun x y : Pair => pulsePair m x.1 y.1 ∧ shiftPair x.2 y.2) = two := by
  constructor <;> funext x y <;> simp [joint,two,pulse_iff,dose_iff,shift_iff]

def values : List Pair := [(false,false),(false,true),(true,false),(true,true)]

theorem four (m : PulseTensor.Mode) {d : Box Pair H} (ok : Exact (joint m) d)
    (hs : List H) (all : ∀ h, h ∈ hs) :
    4 ≤ hs.length ∧ (hs.length ≤ 4 → ∃ a, Normal two a ∧ Iso a d) := by
  rw [(joint_eq m).1] at ok
  exact finite_minimum two_order ok values (by decide) hs all

/-- 两问完全相关时各自的投影不变，但共享值只须两个。 -/
def locked (x y : Pair) := two x y ∧ x.1 = x.2 ∧ y.1 = y.2

theorem correlated :
    (∀ x y, (∃ a b, locked (x,a) (y,b)) ↔ bit x y) ∧
    (∀ x y, (∃ a b, locked (a,x) (b,y)) ↔ bit x y) ∧
    (∃ d : Box Pair Bool, Exact locked d) ∧
    (∀ (d : Box Pair H), Exact locked d → ∃ i j : H, i ≠ j) ∧
    (two (false,false) (false,true) ∧ ¬locked (false,false) (false,true)) := by
  refine ⟨fun x y => ⟨fun ⟨_,_,a,_,_⟩ => a.1,fun e => ⟨x,y,⟨e,e⟩,rfl,rfl⟩⟩,
    fun x y => ⟨fun ⟨_,_,a,_,_⟩ => a.2,fun e => ⟨x,y,⟨e,e⟩,rfl,rfl⟩⟩,
    ⟨⟨fun x h => x = (h,h),fun h y => bit h y.1 ∧ y.1 = y.2⟩,?_⟩,
    ?_,by simp [locked,two,bit]⟩
  · rintro ⟨x,a⟩ ⟨y,b⟩
    simp only [locked,two]
    constructor
    · rintro ⟨⟨h,_⟩,rfl,rfl⟩
      exact ⟨x,rfl,h,rfl⟩
    · rintro ⟨i,e,h,eq⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨⟨h,eq ▸ h⟩,rfl,eq⟩
  · intro d ok
    obtain ⟨i,_,u⟩ := (ok (false,false) (false,false)).mp ⟨⟨id,id⟩,rfl,rfl⟩
    obtain ⟨j,l,_⟩ := (ok (true,true) (true,true)).mp ⟨⟨id,id⟩,rfl,rfl⟩
    exact ⟨i,j,fun e => Bool.noConfusion (((ok _ _).mpr ⟨i,e.symm ▸ l,u⟩).1.1 rfl)⟩

namespace Square

/-- 四条短边和一条长边，每条记录“能否进左列、能否进右列”。 -/
abbrev Pattern := (Pair × Pair) × (Pair × Pair) × Pair

def entry (s : Pattern) : Pair → Pair → Pair
  | (false,false), (false,true) => s.1.1
  | (false,false), (true,false) => s.1.2
  | (false,true), (true,true) => s.2.1.1
  | (true,false), (true,true) => s.2.1.2
  | (false,false), (true,true) => s.2.2
  | x,y => if x = y then (true,true) else (false,false)

def model (s : Pattern) : Box Pair Pair :=
  ⟨fun x y => (entry s x y).1,fun x y => (entry s x y).2⟩

def hit (b : Pair) := b.1 || b.2

def usable (s : Pattern) :=
  hit s.1.1 && hit s.1.2 && hit s.2.1.1 && hit s.2.1.2 &&
    (hit s.2.2 || (s.1.1.1 && s.2.1.1.2) || (s.1.2.1 && s.2.1.2.2))

theorem usable_iff (s : Pattern) : usable s ↔ Normal two (model s) := by
  simp [Normal,Exact,Anchors,model,two,bit,entry,usable,hit]
  grind

theorem distinct {s t : Pattern} (eq : model s = model t) : s = t := by
  have line x y : entry s x y = entry t x y := by
    have l : (entry s x y).1 = true ↔ (entry t x y).1 = true :=
      Iff.of_eq (congrArg (fun m => m.left x y) eq)
    have u : (entry s x y).2 = true ↔ (entry t x y).2 = true :=
      Iff.of_eq (congrArg (fun m => m.right x y) eq)
    apply Prod.ext <;> grind
  exact Prod.ext (Prod.ext (line (false,false) (false,true)) (line (false,false) (true,false)))
    (Prod.ext (Prod.ext (line (false,true) (true,true)) (line (true,false) (true,true)))
      (line (false,false) (true,true)))

theorem exhaust {d : Box Pair Pair} (n : Normal two d) : ∃ s, d = model s := by
  classical
  let read (x y : Pair) := (decide (d.left x y),decide (d.right x y))
  let s : Pattern := ((read (false,false) (false,true),read (false,false) (true,false)),
    (read (false,true) (true,true),read (true,false) (true,true)),read (false,false) (true,true))
  refine ⟨s,?_⟩
  have both (x y : Pair) : (d.left x y ↔ (model s).left x y) ∧
      (d.right x y ↔ (model s).right x y) := by
    have b := bounds n x y
    have a := n.2 x
    rcases x with ⟨i,j⟩
    rcases y with ⟨k,l⟩
    cases i <;> cases j <;> cases k <;> cases l <;>
      simp [s,read,model,entry,two,bit] at a b ⊢ <;> grind
  exact box_eq (fun x y => (both x y).1) (fun x y => (both x y).2)

def cross {A B : Type} (a : List A) (b : List B) :=
  a.flatMap fun x => b.map fun y => (x,y)

private theorem grid {A B : Type} {a : List A} {b : List B} (ha : a.Nodup) (hb : b.Nodup) :
    (cross a b).Nodup := by
  induction a with
  | nil => simp [cross]
  | cons x a ih =>
    obtain ⟨fresh,tail⟩ := List.pairwise_cons.mp ha
    rw [show cross (x::a) b = (b.map (Prod.mk x)) ++ cross a b by simp [cross]]
    refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr ?_,ih tail,?_⟩
    · exact List.Pairwise.imp (fun ne e => ne (Prod.mk.inj e).2) hb
    · intro i hi j hj e
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hi
      obtain ⟨z,hz,hy⟩ := List.mem_flatMap.mp hj
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
      exact fresh z hz (Prod.mk.inj e).1

def patterns : List Pattern :=
  (cross (cross values values) (cross (cross values values) values)).filter usable

private theorem in_cross {A B : Type} {a : List A} {b : List B} (ha : ∀ x, x ∈ a)
    (hb : ∀ y, y ∈ b) (p : A × B) : p ∈ cross a b :=
  List.mem_flatMap.mpr ⟨p.1,ha _,List.mem_map.mpr ⟨p.2,hb _,rfl⟩⟩

theorem listed (s : Pattern) : s ∈ patterns ↔ Normal two (model s) := by
  rw [patterns,List.mem_filter,← usable_iff]
  have mem : ∀ a : Pair, a ∈ values := by simp [values,Prod.forall]
  have p := in_cross mem mem
  exact and_iff_right (in_cross p (in_cross p mem) s)

theorem classification (m : PulseTensor.Mode) (d : Box Pair H) (ok : Exact (joint m) d)
    (hs : List H) (all : ∀ h, h ∈ hs) (limit : hs.length ≤ 4) :
    ∃ s ∈ patterns, Iso (model s) d ∧
      ∀ t ∈ patterns, Iso (model t) d → t = s := by
  obtain ⟨a,n,e⟩ := (four m ok hs all).2 limit
  obtain ⟨s,rfl⟩ := exhaust n
  exact ⟨s,(listed _).mpr n,e,fun t inT f =>
    distinct (same_model two_order ((listed t).mp inT) n f e)⟩

def Unambiguous (d : Box Pair Pair) :=
  ∀ x y h k, d.left x h → d.right h y → d.left x k → d.right k y → h = k

def atMostOne (a b c d : Bool) :=
  !(a && (b || c || d)) && !(b && (c || d)) && !(c && d)

def single (b : Pair) := !(b.1 && b.2)

def simple (s : Pattern) :=
  single s.1.1 && single s.1.2 && single s.2.1.1 && single s.2.1.2 &&
    atMostOne s.2.2.1 s.2.2.2 (s.1.1.1 && s.2.1.1.2) (s.1.2.1 && s.2.1.2.2)

set_option maxHeartbeats 1000000 in
theorem simple_iff (s : Pattern) : simple s ↔ Unambiguous (model s) := by
  simp [Unambiguous,model,entry,simple,single,atMostOne]
  grind (splits := 32)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem counts : patterns.Nodup ∧ patterns.length = 299 ∧
    (patterns.filter simple).length = 24 := by
  have v : values.Nodup := by decide
  have p := grid v v
  refine ⟨List.Pairwise.filter _ (grid p (grid p v)),?_⟩
  decide +kernel

def paired (d e : Box Bool Bool) : Box Pair Pair :=
  ⟨fun x y => d.left x.1 y.1 ∧ e.left x.2 y.2,
   fun x y => d.right x.1 y.1 ∧ e.right x.2 y.2⟩

def ProductForm (a : Box Pair Pair) :=
  ∃ d e, Normal bit d ∧ Normal bit e ∧ a = paired d e

def edge (p : Pair) : Box Bool Bool :=
  ⟨fun x y => x = y ∨ (x = false ∧ y = true ∧ p.1),
    fun x y => x = y ∨ (x = false ∧ y = true ∧ p.2)⟩

def separated (s : Pattern) :=
  decide (s.1.1 = s.2.1.2 ∧ s.1.2 = s.2.1.1 ∧
    s.2.2 = (s.1.1.1 && s.1.2.1,s.1.1.2 && s.1.2.2))

private theorem edge_iff (p : Pair) : hit p ↔ Normal bit (edge p) := by
  simp [hit,Normal,Exact,Anchors,edge,bit]
  grind

private theorem edge_product (a b : Pair) :
    model ((b,a),(a,b),(b.1 && a.1,b.2 && a.2)) = paired (edge a) (edge b) := by
  apply box_eq <;> simp [model,entry,paired,edge] <;> grind

private theorem edge_cases {d : Box Bool Bool} (ok : Normal bit d) : ∃ a, d = edge a := by
  classical
  let a := (decide (d.left false true),decide (d.right false true))
  have u := bounds ok true false
  have v := ok.2 false
  have w := ok.2 true
  refine ⟨a,?_⟩
  apply box_eq <;> simp [a,edge,bit] at u v w ⊢ <;> grind

theorem product_iff (s : Pattern) (live : s ∈ patterns) :
    separated s ↔ ProductForm (model s) := by
  constructor
  · intro eq
    have t := (usable_iff s).mpr ((listed s).mp live)
    simp only [usable,Bool.and_eq_true] at t
    refine ⟨edge s.1.2,edge s.1.1,(edge_iff _).mp t.1.1.1.2,(edge_iff _).mp t.1.1.1.1,?_⟩
    rw [← edge_product]
    apply congrArg model
    obtain ⟨e,f,g⟩ := of_decide_eq_true eq
    exact Prod.ext rfl (Prod.ext (Prod.ext f.symm e.symm) g)
  · rintro ⟨d,e,ad,ae,same⟩
    obtain ⟨a,rfl⟩ := edge_cases ad
    obtain ⟨b,rfl⟩ := edge_cases ae
    rw [← edge_product] at same
    rw [distinct same]
    exact decide_eq_true ⟨rfl,rfl,rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem product_counts : (patterns.filter separated).length = 9 ∧
    ((patterns.filter simple).filter separated).length = 4 := by
  decide +kernel

end Square

/-! 不读取共享值的编号。只比较两组已给联合读数能否由同一个值支持，
    其中一组必须是对角读数。 -/

def Together (a : Box X H) (x y z : X) :=
  ∃ h, a.left x h ∧ a.right h y ∧ a.left z h ∧ a.right h z

theorem together_iff (ord : OrderLaws r) {a : Box X X} (n : Normal r a) (x y z : X) :
    Together a x y z ↔ a.left x z ∧ a.right z y := by
  constructor
  · rintro ⟨h,l,u,p,q⟩
    exact pinned ord n ⟨p,q⟩ ▸ And.intro l u
  · exact fun ⟨l,u⟩ => ⟨z,l,u,n.2 z⟩

theorem invariant {a : Box X J} {b : Box X H} (e : Iso a b) (x y z : X) :
    Together a x y z ↔ Together b x y z := by
  obtain ⟨f,_,onto,rfl⟩ := e
  exact reindex onto (fun h => b.left x h ∧ b.right h y ∧ b.left z h ∧ b.right h z)

def Separates (r : X → X → Prop) (ask : X → X → X → Prop) :=
  ∀ a b, Normal r a → Normal r b →
    (∀ x y z, ask x y z → (Together a x y z ↔ Together b x y z)) → Iso a b

private def moveLeft (r : X → X → Prop) (x y : X) (p : Prop) : Box X X :=
  ⟨fun i h => r i h ∧ (i = x → h = y → p),fun h j => h = j ∨ (h = x ∧ j = y)⟩

private def moveRight (r : X → X → Prop) (x y : X) (p : Prop) : Box X X :=
  ⟨fun i h => i = h ∨ (i = x ∧ h = y),fun h j => r h j ∧ (h = x → j = y → p)⟩

private theorem moves (ord : OrderLaws r) {x y : X} (e : r x y) (ne : x ≠ y) (p : Prop) :
    Normal r (moveLeft r x y p) ∧ Normal r (moveRight r x y p) := by
  have same (i : X) : i = x → i = y → p := by grind
  refine ⟨⟨?_,fun i => ⟨⟨ord.refl i,same i⟩,.inl rfl⟩⟩,
    ⟨?_,fun i => ⟨.inl rfl,ord.refl i,same i⟩⟩⟩
  · intro i j
    constructor
    · intro a
      by_cases ij : i = x ∧ j = y
      · exact ⟨i,⟨ord.refl i,same i⟩,.inr ij⟩
      · exact ⟨j,⟨a,by grind⟩,.inl rfl⟩
    · rintro ⟨h,⟨l,_⟩,u⟩
      rcases u with rfl | ⟨rfl,rfl⟩
      · exact l
      · exact ord.trans l e
  · intro i j
    constructor
    · intro a
      by_cases ij : i = x ∧ j = y
      · exact ⟨j,.inr ij,ord.refl j,same j⟩
      · exact ⟨i,.inl rfl,a,by grind⟩
    · rintro ⟨h,l,u,_⟩
      rcases l with rfl | ⟨rfl,rfl⟩
      · exact u
      · exact ord.trans e u

/-- 在所有与对角读数配对的提问中，严格可比的每条边都必须分别问两个端点。
    即使允许同时查看所有别的配对，也不能省去其中任意一问。 -/
theorem minimum_tests (ord : OrderLaws r) (ask : X → X → X → Prop) :
    Separates r ask ↔ ∀ x y, r x y → x ≠ y → ask x y x ∧ ask x y y := by
  let read (i : X × X × X) (a : Box X X) := Together a i.1 i.2.1 i.2.2
  let need (i : X × X × X) := (i.2.2 = i.1 ∨ i.2.2 = i.2.1) ∧ r i.1 i.2.1 ∧ i.1 ≠ i.2.1
  let keep (i : X × X × X) := ask i.1 i.2.1 i.2.2
  -- 对角编号已固定，分别查一条边的两端，恰好给出两个局部关系。
  have upper (a b) (na : Normal r a) (nb : Normal r b)
      (agree : ∀ i, need i → read i a = read i b) : a = b := by
    have same x y : (a.left x y ↔ b.left x y) ∧ (a.right x y ↔ b.right x y) := by
      have p := na.2 x
      have q := nb.2 x
      by_cases eq : x = y
      · subst y
        exact ⟨⟨fun _ => q.1,fun _ => p.1⟩,⟨fun _ => q.2,fun _ => p.2⟩⟩
      by_cases e : r x y
      · have lq := Iff.of_eq (agree (x,y,x) ⟨.inl rfl,e,eq⟩)
        have uq := Iff.of_eq (agree (x,y,y) ⟨.inr rfl,e,eq⟩)
        simp only [read,together_iff ord na,together_iff ord nb] at lq uq
        exact ⟨⟨fun h => (uq.mp ⟨h,(na.2 y).2⟩).1,fun h => (uq.mpr ⟨h,(nb.2 y).2⟩).1⟩,
          ⟨fun h => (lq.mp ⟨p.1,h⟩).2,fun h => (lq.mpr ⟨q.1,h⟩).2⟩⟩
      · have la := bounds na x y
        have lb := bounds nb x y
        grind
    exact box_eq (fun i j => (same i j).1) (fun i j => (same i j).2)
  -- 每个端点都有只改变该回答的一对表示，其他所有问题仍然同答。
  have lower : ∀ i, need i → ∃ a b, Normal r a ∧ Normal r b ∧ () = () ∧ a ≠ b ∧
      ∀ j, j ≠ i → read j a = read j b := by
    rintro ⟨x,y,z⟩ h
    change (z = x ∨ z = y) ∧ r x y ∧ x ≠ y at h
    obtain ⟨side,e,ne⟩ := h
    obtain ⟨l,u⟩ := moves ord e ne True
    obtain ⟨l',u'⟩ := moves ord e ne False
    rcases side with toX|toY <;> subst z
    · refine ⟨_,_,u,u',rfl,?_,?_⟩
      · intro eq
        have on : (moveRight r x y True).right x y := ⟨e,by simp⟩
        rw [eq] at on
        exact on.2 rfl rfl
      · rintro ⟨i,j,k⟩ diff
        simp only [read,together_iff ord u,together_iff ord u']
        simp [moveRight] at diff ⊢
        grind
    · refine ⟨_,_,l,l',rfl,?_,?_⟩
      · intro eq
        have on : (moveLeft r x y True).left x y := ⟨e,by simp⟩
        rw [eq] at on
        exact on.2 rfl rfl
      · rintro ⟨i,j,k⟩ diff
        simp only [read,together_iff ord l,together_iff ord l']
        simp [moveLeft] at diff ⊢
        grind
  simpa +contextual [Separates,iso_iff ord,read,keep,need,Prod.forall,eq_iff_iff,or_imp,forall_and]
    using Core.least (Normal r) (fun _ => ()) id read need keep
      (fun a b na nb _ => upper a b na nb) lower

def tests : List (Pair × Pair × Pair) :=
  (Square.cross values values).flatMap fun t =>
    if ((!t.1.1 || t.2.1) && (!t.1.2 || t.2.2) && (t.1 != t.2))
    then [(t.1,t.2,t.1),(t.1,t.2,t.2)] else []

theorem ten (menu : List (Pair × Pair × Pair)) :
    tests.length = 10 ∧ tests.Nodup ∧
    (Separates two (fun x y z => (x,y,z) ∈ menu) ↔ ∀ p ∈ tests, p ∈ menu) ∧
    (Separates two (fun x y z => (x,y,z) ∈ menu) → 10 ≤ menu.length) := by
  have len : tests.length = 10 := by decide
  have nd : tests.Nodup := by decide
  have mem (x y z : Pair) : (x,y,z) ∈ tests ↔ two x y ∧ x ≠ y ∧ (z = x ∨ z = y) := by
    rcases x with ⟨a,b⟩
    rcases y with ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [tests,Square.cross,values,two,bit]
  have iff : Separates two (fun x y z => (x,y,z) ∈ menu) ↔ ∀ p ∈ tests, p ∈ menu := by
    rw [minimum_tests two_order]
    constructor
    · rintro keep ⟨x,y,z⟩ h
      obtain ⟨e,ne,rfl|rfl⟩ := (mem x y z).mp h
      · exact (keep _ _ e ne).1
      · exact (keep _ _ e ne).2
    · exact fun keep x y e ne =>
        ⟨keep _ ((mem _ _ _).mpr ⟨e,ne,.inl rfl⟩),keep _ ((mem _ _ _).mpr ⟨e,ne,.inr rfl⟩)⟩
  exact ⟨len,nd,iff,fun s => len ▸ (size nd (iff.mp s)).1⟩

/-- 已下已除与明确未下都可不触发《伤寒论》再服条件。若要求两者绝不共享
    同一个隐藏值，在单题的最小表示中，恰好选出了以“已下”为索引的方案。 -/
theorem dose_test {a : Box Bool Bool} (n : Normal dosePair a) :
    Medication.Triggers (some true) (some false) False False ∧
    Medication.Triggers (some false) (some false) False True ∧
    (¬Together a false true false ↔ a = byRight bit) := by
  have eq : dosePair = bit := funext fun s => funext fun e => propext (dose_iff s e)
  rw [eq] at n
  refine ⟨(Medication.four_records.2.2.1 _ _).mpr ⟨id,id⟩,
    (Medication.four_records.2.1 _ _ _).mpr ⟨id,trivial⟩,?_⟩
  rw [together_iff bit_order n]
  constructor
  · intro ban
    have rigid (i j : Bool) (u : a.right i j) : i = j := by
      cases i <;> cases j
      · rfl
      · exact False.elim (ban ⟨(n.2 false).1,u⟩)
      · exact Bool.noConfusion ((bounds n true false).2 u rfl)
      · rfl
    exact (fixed_iff n).mp (fun _ _ _ _ _ _ u _ v => (rigid _ _ u).trans (rigid _ _ v).symm)
  · rintro rfl
    simp [byRight]

end MedicalHarness.Unified.Symmetry
