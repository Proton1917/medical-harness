import MedicalHarness.Unified.WarmCourse
import MedicalHarness.Unified.Defence

/-! 比较一次补证前后的可行答案。借用 ATG 比较同一读取在不同背景下增量的方法。
    这里直接对模型取交集，不使用张量、种子值、窗或高度定理。 -/
namespace MedicalHarness.Unified.Probe

variable {X A : Type}

def Attach (B E : X → Prop) : X → Prop := fun x => B x ∧ E x

def Can (B : X → Prop) (q : X → A) (a : A) :=
  ∃ x, B x ∧ q x = a

def Lost (q : X → A) (B E : X → Prop) (a : A) :=
  Can B q a ∧ ¬ Can (Attach B E) q a

def Free (q : X → A) (B E : X → Prop) :=
  ∀ a, Can B q a → Can (Attach B E) q a

/-- 只损失一次。各步的损失不相交，交换次序不改变总损失。 -/
theorem increments (q : X → A) (B E F : X → Prop) (a : A) :
    (Lost q B (Attach E F) a ↔ Lost q B E a ∨ Lost q (Attach B E) F a) ∧
    ¬(Lost q B E a ∧ Lost q (Attach B E) F a) := by
  have nested : Can (Attach B (Attach E F)) q a ↔ Can (Attach (Attach B E) F) q a :=
    by simp only [Can,Attach,and_assoc]
  refine ⟨?_,fun ⟨h,j⟩ => h.2 j.1⟩
  constructor
  · rintro ⟨h,n⟩
    by_cases m : Can (Attach B E) q a
    · exact .inr ⟨m,mt nested.mpr n⟩
    exact .inl ⟨h,m⟩
  · rintro (⟨h,n⟩|⟨⟨x,⟨b,_⟩,u⟩,n⟩)
    · exact ⟨h,fun ⟨y,⟨b,e,_⟩,u⟩ => n ⟨y,⟨b,e⟩,u⟩⟩
    · exact ⟨⟨x,b,u⟩,mt nested.mp n⟩

/-- R x y 表示协议允许的后续正证据中，x 能满足的 y 也都能满足。
    给定 R 后先考虑所有上闭条件；观察协议的完备性须另外检查。 -/
def Up (R : X → X → Prop) (F : X → Prop) :=
  ∀ x y, R x y → F x → F y

def Stable (R : X → X → Prop) (q : X → A) (B E : X → Prop) :=
  ∀ F, Up R F → Free q (Attach B F) E

theorem free_iff (q : X → A) (B E : X → Prop) :
    Free q B E ↔ ∀ x, B x → ∃ y, B y ∧ E y ∧ q y = q x := by
  constructor
  · intro h x b
    obtain ⟨y,⟨u,v⟩,e⟩ := h _ ⟨x,b,rfl⟩
    exact ⟨y,u,v,e⟩
  · rintro h _ ⟨x,b,rfl⟩
    obtain ⟨y,u,v,e⟩ := h x b
    exact ⟨y,⟨u,v⟩,e⟩

theorem stable_iff (R : X → X → Prop) (q : X → A) (B E : X → Prop)
    (refl : ∀ x, R x x) (trans : ∀ x y z, R x y → R y z → R x z) :
    Stable R q B E ↔ ∀ x, B x → ∃ y, B y ∧ E y ∧ q y = q x ∧ R x y := by
  constructor
  · intro h x b
    obtain ⟨y,⟨u,v⟩,e,d⟩ :=
      (free_iff _ _ _).mp (h (R x) (fun y z s r => trans x y z r s)) x ⟨b,refl x⟩
    exact ⟨y,u,e,d,v⟩
  · intro h F up
    apply (free_iff _ _ _).mpr
    rintro x ⟨b,f⟩
    obtain ⟨y,u,e,d,r⟩ := h x b
    exact ⟨y,⟨u,up _ _ r f⟩,e,d⟩

/-- 对任意后续资料稳定，恰好要求所有背景模型都已满足此项。 -/
theorem unrestricted (q : X → A) (B E : X → Prop) :
    Stable Eq q B E ↔ ∀ x, B x → E x := by
  rw [stable_iff _ _ _ _ (fun _ => rfl) (fun _ _ _ => Eq.trans)]
  constructor
  · intro h x b
    obtain ⟨_,_,e,_,rfl⟩ := h x b
    exact e
  · exact fun h x b => ⟨x,b,h x b,rfl,rfl⟩

theorem cut {R : X → X → Prop} {q : X → A} {B E F : X → Prop}
    (a : Stable R q B E) (b : Stable R q (Attach B E) F) : Stable R q B F := by
  rintro G g v c
  obtain ⟨x,⟨⟨u,j⟩,e⟩,k⟩ := a G g v c
  obtain ⟨y,⟨⟨⟨t,_⟩,z⟩,f⟩,w⟩ := b G g v ⟨x,⟨⟨u,e⟩,j⟩,k⟩
  exact ⟨y,⟨⟨t,z⟩,f⟩,w⟩

open WarmCourse

/-- 固定一个晚期时刻 v。只比较之前明确排除某次中焦或气分事件的资料。
    两项都未排除时该时刻可候选。 -/
structure Notes where
  noMiddle : Times := fun _ => False
  noQi : Times := fun _ => False

def InRange (v t : Nat) := 0 < t ∧ t < v

def Clears (n : Notes) (t : Nat) := ¬n.noMiddle t ∧ ¬n.noQi t

def Holds (v : Nat) (n : Notes) (p : Process) :=
  ∀ t, InRange v t →
    (n.noMiddle t → ¬(places p).middle t) ∧ (n.noQi t → ¬(layers p).qi t)

def Base (v : Nat) (n : Notes) := Attach Common (Holds v n)

def Target (v : Nat) (p : Process) := (layers p).blood v

def Room (v : Nat) (n : Notes) := ∃ t, InRange v t ∧ Clears n t

def together (a b : Notes) : Notes :=
  ⟨fun t => a.noMiddle t ∨ b.noMiddle t,fun t => a.noQi t ∨ b.noQi t⟩

theorem append (v : Nat) (a b : Notes) :
    Attach (Base v a) (Holds v b) = Base v (together a b) := by
  funext p
  apply propext
  constructor
  · rintro ⟨⟨h,x⟩,y⟩
    exact ⟨h,fun t i => ⟨fun s => s.elim (x t i).1 (y t i).1,
      fun s => s.elim (x t i).2 (y t i).2⟩⟩
  · rintro ⟨h,x⟩
    exact ⟨⟨h,fun t i => ⟨fun s => (x t i).1 (.inl s),fun s => (x t i).2 (.inl s)⟩⟩,
      fun t i => ⟨fun s => (x t i).1 (.inr s),fun s => (x t i).2 (.inr s)⟩⟩

theorem clears_union (a b : Notes) (t : Nat) :
    Clears (together a b) t ↔ Clears a t ∧ Clears b t := by
  simp [Clears,together]
  grind

/-- 在一切时刻约束下，任一仍可用的中间时点都能实际实现入血事件。
    证明引用任意长过程的构造，未限制为两次复诊。 -/
theorem positive_iff (v : Nat) (a : Notes) :
    (∃ p, Base v a p ∧ Target v p) ↔ Room v a := by
  constructor
  · rintro ⟨p,⟨h,f⟩,b⟩
    obtain ⟨t,u,w,m,q⟩ := (cross_time h v).2.1 b
    have g := f t ⟨u,w⟩
    exact ⟨t,⟨u,w⟩,fun e => g.1 e m,fun e => g.2 e q⟩
  · rintro ⟨t,⟨ht,tv⟩,em,eq⟩
    refine ⟨_,⟨example_ok t v 1 True ht tv (by decide),?_⟩,rfl,trivial⟩
    intro i g
    constructor
    · rintro k (rfl : i = t)
      exact em k
    · rintro k (⟨_,e|e⟩|e|⟨_,f⟩)
      · exact (Nat.ne_of_gt g.1) e
      · exact eq (e ▸ k)
      · exact eq (e ▸ k)
      · exact f trivial

/-- 任何这类明否都保留至少一种非入血解释。答案减少和全体无解可以分开。 -/
theorem negative_live (v : Nat) (a : Notes) :
    ∃ p, Base v a p ∧ ¬Target v p :=
  ⟨direct False,⟨(direct_ok False).1,
    fun t _ => ⟨fun _ => (direct_ok False).2.2.1 t,fun _ => (direct_ok False).2.2.2 t⟩⟩,
    id⟩

theorem now_iff (v : Nat) (a b : Notes) :
    Free (Target v) (Base v a) (Holds v b) ↔ (Room v a → Room v (together a b)) := by
  unfold Free
  rw [append]
  constructor
  · intro h r
    obtain ⟨p,x,d⟩ := (positive_iff _ _).mpr r
    obtain ⟨q,y,e⟩ := h _ ⟨p,x,rfl⟩
    exact (positive_iff _ _).mp ⟨q,y,e.symm ▸ d⟩
  · rintro h _ ⟨p,x,rfl⟩
    by_cases yes : Target v p
    · obtain ⟨q,y,z⟩ := (positive_iff _ _).mpr (h ((positive_iff _ _).mp ⟨p,x,yes⟩))
      exact ⟨q,y,propext ⟨fun _ => yes,fun _ => z⟩⟩
    obtain ⟨q,y,z⟩ := negative_live v (together a b)
    exact ⟨q,y,propext ⟨fun e => (z e).elim,fun e => (yes e).elim⟩⟩

def Always (v : Nat) (a b : Notes) :=
  ∀ c, Free (Target v) (Base v (together a c)) (Holds v b)

/-- 准许将来增加任意同类明否时，保留所有既有候选点才会永远无新增。
    反向由仅留被删点的延伸构造，不依赖已经观察到全部病例。 -/
theorem always_iff (v : Nat) (a b : Notes) :
    Always v a b ↔ ∀ t, InRange v t → Clears a t → Clears b t := by
  constructor
  · intro h t i u
    let c : Notes := { noMiddle := (· ≠ t) }
    have r : Room v (together a c) :=
      ⟨t,i,(clears_union _ _ _).mpr ⟨u,fun k => k rfl,id⟩⟩
    obtain ⟨s,_,f⟩ := (now_iff _ _ _).mp (h c) r
    obtain ⟨l,k⟩ := (clears_union _ _ _).mp f
    have st : s = t := Classical.byContradiction ((clears_union _ _ _).mp l).2.1
    exact st ▸ k
  · intro h c
    apply (now_iff _ _ _).mpr
    rintro ⟨t,i,k⟩
    exact ⟨t,i,(clears_union _ _ _).mpr ⟨k,h t i ((clears_union _ _ _).mp k).1⟩⟩

/-- 同一时刻气分明否已经排除中焦。反向虽对本问题的所有明否延伸有效，
    并未推出该时刻确实没有气分。 -/
def atMiddle (t : Nat) : Notes := { noMiddle := (· = t) }
def atQi (t : Nat) : Notes := { noQi := (· = t) }

theorem interchangeable (v t : Nat) :
    Always v (atQi t) (atMiddle t) ∧ Always v (atMiddle t) (atQi t) := by
  simp [always_iff,Clears,atMiddle,atQi]

/-- 在两处可用诊次中，逐项补入都不失答案，合用才排除入血支。 -/
theorem jointly_needed :
    Free (Target 3) (Base 3 {}) (Holds 3 (atMiddle 1)) ∧
    Free (Target 3) (Base 3 {}) (Holds 3 (atQi 2)) ∧
    ¬Free (Target 3) (Base 3 {}) (Holds 3 (together (atMiddle 1) (atQi 2))) ∧
    ¬Always 3 {} (atMiddle 1) ∧ ¬Always 3 {} (atQi 2) := by
  simp only [now_iff,always_iff]
  have start : Room 3 {} := ⟨1,⟨by decide,by decide⟩, id,id⟩
  refine ⟨fun _ => ⟨2,?_⟩,fun _ => ⟨1,?_⟩,?_,?_,?_⟩
  · simp [InRange,Clears,together,atMiddle]
  · simp [InRange,Clears,together,atQi]
  · intro h
    obtain ⟨t,i,f⟩ := h start
    simp [InRange,Clears,together,atMiddle,atQi] at *
    omega
  · intro h
    exact (h 1 ⟨by decide,by decide⟩ ⟨id,id⟩).1 rfl
  · intro h
    exact (h 2 ⟨by decide,by decide⟩ ⟨id,id⟩).2 rfl

/-- 实际答案集区分协议边界。只知中焦明否时，可同见上焦的肺经气分。 -/
def lungOnly (t : Nat) : Process :=
  { direct False with lung := fun s => s = 0 ∨ s = t }

theorem broader_followup (v t : Nat) (i : InRange v t) :
    (∀ p, Common p → Holds v (atQi t) p → Holds v (atMiddle t) p) ∧
    ¬Stable Eq (Target v) (Base v (atMiddle t)) (Holds v (atQi t)) := by
  constructor
  · intro p _ h s k
    exact ⟨fun e m => (h s k).2 e ((aligned p).stomach s m),fun f => f.elim⟩
  · rw [unrestricted]
    intro h
    have c : Common (lungOnly t) := by
      refine ⟨.inl rfl,fun _ f => f.elim,?_,fun _ f => f.elim False.elim False.elim,
        ⟨fun _ _ f => f.elim,fun _ _ f => f.elim,fun _ f => f.elim,?_⟩⟩
      · exact fun _ e => e.2.elim
      · exact fun _ e => e.2.elim
    have d : Base v (atMiddle t) (lungOnly t) :=
      ⟨c,fun _ _ => ⟨fun _ => id,fun f => f.elim⟩⟩
    exact (h _ d t i).2 rfl (.inl ⟨i.1,.inr rfl⟩)

/-- 全部补证以逐时点明否为单位。比较的是包含关系，未给多时段检查定价。 -/
def Part (a b : Notes) :=
  (∀ t, a.noMiddle t → b.noMiddle t) ∧ (∀ t, a.noQi t → b.noQi t)

def Excludes (v : Nat) (a b : Notes) :=
  ∀ p, Base v (together a b) p → ¬Target v p

def Minimal (v : Nat) (a b : Notes) :=
  Excludes v a b ∧ ∀ d, Part d b → Excludes v a d → Part b d

def Candidate (v : Nat) (a : Notes) (t : Nat) := InRange v t ∧ Clears a t

theorem cover_iff (v : Nat) (a b : Notes) :
    Excludes v a b ↔ ∀ t, Candidate v a t → b.noMiddle t ∨ b.noQi t := by
  constructor
  · intro h t i
    apply Classical.byContradiction
    intro n
    obtain ⟨p,c,d⟩ := (positive_iff v (together a b)).mpr
      ⟨t,i.1,(clears_union _ _ _).mpr ⟨i.2,fun m => n (.inl m),fun q => n (.inr q)⟩⟩
    exact h p c d
  · intro h p c d
    obtain ⟨t,i,u⟩ := (positive_iff _ _).mp ⟨p,c,d⟩
    obtain ⟨k,m,q⟩ := (clears_union _ _ _).mp u
    exact (h t ⟨i,k⟩).elim m q

/-- 任选保留的证据种类即可构造全部极小补证。 -/
def select (v : Nat) (a : Notes) (chooseMiddle : Times) : Notes :=
  ⟨fun t => Candidate v a t ∧ chooseMiddle t,fun t => Candidate v a t ∧ ¬chooseMiddle t⟩

theorem congrNotes {m n s t : Times} (a : m = n) (b : s = t) :
    Notes.mk m s = Notes.mk n t := by rw [a,b]

theorem minimum_family (v : Nat) (a b : Notes) :
    Minimal v a b ↔ ∃ chooseMiddle, b = select v a chooseMiddle := by
  constructor
  · rintro ⟨e,h⟩
    let c := select v a b.noMiddle
    have part : Part c b :=
      ⟨fun _ i => i.2,fun t i => ((cover_iff _ _ _).mp e t i.1).resolve_left i.2⟩
    have other := h c part ((cover_iff _ _ _).mpr (fun t k =>
      (Classical.em (b.noMiddle t)).imp (fun z => ⟨k,z⟩) (fun z => ⟨k,z⟩)))
    have m : b.noMiddle = c.noMiddle := funext fun t => propext ⟨other.1 t,part.1 t⟩
    have q : b.noQi = c.noQi := funext fun t => propext ⟨other.2 t,part.2 t⟩
    refine ⟨b.noMiddle,?_⟩
    change b = c
    exact congrNotes m q
  · rintro ⟨pick,rfl⟩
    refine ⟨(cover_iff _ _ _).mpr (fun t k =>
      (Classical.em (pick t)).imp (fun z => ⟨k,z⟩) (fun z => ⟨k,z⟩)),?_⟩
    intro c part cov
    have hit := (cover_iff _ _ _).mp cov
    exact ⟨fun t i => (hit t i.1).resolve_right (fun x => (part.2 t x).2 i.2),
      fun t i => (hit t i.1).resolve_left (fun x => i.2 (part.1 t x).2)⟩

/-- 同一候选点上选哪种明否才有区别，候选域外选择全都等效。 -/
theorem select_eq (v : Nat) (a : Notes) (f g : Times) :
    select v a f = select v a g ↔ ∀ t, Candidate v a t → (f t ↔ g t) := by
  constructor
  · intro h t k
    have e := congrArg (fun z => z.noMiddle t) h
    simpa [select,k] using e
  · intro h
    apply congrNotes
    all_goals
      funext t
      apply propext
      by_cases i : Candidate v a t
      · simp [i,h t i]
      · simp [i]

/-- 上焦篇第15条的四项前件固定。独立询问初传时点与绛中兼色。
    完整解释保留气分的可能真值，不将缺乏肯定依据视作否定。 -/
structure Check where
  first : Bool
  colour : Bool
  state : Defence.Query → Prop

def tongue (x : Check) : Defence.Exam :=
  { Defence.mixed with firstTransfer := x.first, mixedOnCrimson := x.colour }

def legal (x : Check) := (Defence.support {} (tongue x)).Fits x.state
def residual (x : Check) := x.state .qi

/-- 对任意允许的时点与兼色资料，同时恢复其全部可行答案。 -/
theorem tongue_answers (x y : Bool) (v : Prop) :
    (∃ z, legal z ∧ z.first = x ∧ z.colour = y ∧ (residual z ↔ v)) ↔
    (x = true → y = true → v) := by
  constructor
  · rintro ⟨⟨a,b,m⟩,h,rfl,rfl,e⟩ u w
    exact e.mp (((Defence.mixed_controls a b).mpr ⟨u,w⟩).2 _ h)
  · intro k
    let m : Defence.Query → Prop := fun z => match z with
      | .qi => v
      | .ying => True
      | _ => False
    refine ⟨⟨x,y,m⟩,⟨?_,?_⟩,rfl,rfl,Iff.rfl⟩
    · intro q h
      cases q with
      | ying => trivial
      | wei | blood => cases x <;> cases y <;> revert h <;> simp only [tongue,m,Defence.support] <;> decide
      | qi =>
        have g := (Defence.forced_iff {} { Defence.mixed with firstTransfer := x, mixedOnCrimson := y } rfl .qi).1.mpr h
        have j := (Defence.mixed_controls x y).mp g
        exact k j.1 j.2
    · intro q n
      cases q with
      | blood => exact id
      | _ => exact n.elim

def timing (x : Check) := x.first = true
def colour (x : Check) := x.colour = true

/-- 单加初传或兼色各自都不缩小气分答案，合并后排除“无余邪”而仍可有解。 -/
theorem tongue_gain :
    Free residual legal timing ∧ Free residual legal colour ∧
    Lost residual legal (Attach timing colour) False ∧
    Can (Attach legal (Attach timing colour)) residual True := by
  refine ⟨?_,?_,?_,?_⟩
  · intro v _
    obtain ⟨z,h,t,_,e⟩ := (tongue_answers true false v).mpr (by simp)
    exact ⟨z,⟨h,t⟩,propext e⟩
  · intro v _
    obtain ⟨z,h,_,c,e⟩ := (tongue_answers false true v).mpr (by simp)
    exact ⟨z,⟨h,c⟩,propext e⟩
  · obtain ⟨z,h,_,_,e⟩ := (tongue_answers false false False).mpr (by simp)
    refine ⟨⟨z,h,propext e⟩,?_⟩
    rintro ⟨w,⟨l,t,c⟩,p⟩
    exact (tongue_answers true true False).mp ⟨w,l,t,c,Iff.of_eq p⟩ rfl rfl
  · obtain ⟨z,h,t,c,e⟩ := (tongue_answers true true True).mpr (by simp)
    exact ⟨z,⟨h,t,c⟩,propext e⟩

/-- 对此观察协议，任意多条明否取并仍是同类观察。以下极端记录只用于逐模型
    验证可区分性，不将随访中没有记载的症状直接填成阴性。 -/
def Retains (v : Nat) (x y : Process) :=
  ∀ n, Holds v n x → Holds v n y

theorem protocol_iff (v : Nat) (a b : Notes) :
    Stable (Retains v) (Target v) (Base v a) (Holds v b) ↔ Always v a b := by
  constructor
  · intro h c
    rw [← append]
    exact h (Holds v c) (fun _ _ r => r c)
  · intro h
    apply (stable_iff _ _ _ _ (fun _ _ => id)
      (fun _ _ _ l r n g => r n (l n g))).mpr
    intro x k
    let c : Notes := ⟨fun t => ¬(places x).middle t,fun t => ¬(layers x).qi t⟩
    have g := h c
    rw [← append] at g
    obtain ⟨y,⟨⟨l,d⟩,e⟩,w⟩ :=
      g _ ⟨x,⟨k,fun _ _ => ⟨id,id⟩⟩,rfl⟩
    exact ⟨y,l,e,w,fun _ z t i => ⟨fun m => (d t i).1 ((z t i).1 m),
      fun q => (d t i).2 ((z t i).2 q)⟩⟩

end MedicalHarness.Unified.Probe
