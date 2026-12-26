import MedicalHarness.Unified.Observation

/-! WHO 2022 年中医药学国际标准术语。比较两条描述的指定部分和《伤寒论》
两条命名的前件。编号只定位文本，不用作临床诊断或观察输入。 -/
namespace MedicalHarness.Unified.Coding

open MedicalHarness.Unified.Observation (Trial)

/-- 同人同诊的记录栏。后两项脉栏仅在没有对应前提时另取值。
    末三项是 WGM2 1758 首句中的三种表现。 -/
inductive Field where
  | fever | sweat | wind | chill | relaxed | surface | delayed | eat
  | faint | hemi | deviation
  deriving DecidableEq
open Field

abbrev Row := Field → Bool

/-- 分别试验第 1 条的浮能否用于本诊、delayed 是否取缓、斜线是否取并见。 -/
structure Reading where
  supplied : Bool
  linked : Bool
  both : Bool

/-- 固定另有太阳病和阳明病的依据。第二位为阳明中风支，明否能食时才走中寒支。 -/
def old (x : Row) : Bool × Bool :=
  (x fever && x sweat && x wind && x relaxed, x eat)

def adverse (r : Reading) (x : Row) :=
  if r.both then x wind && x chill else x wind || x chill

def pattern (r : Reading) (x : Row) :=
  x fever && x sweat && adverse r x &&
    (if r.linked then x relaxed else x delayed) && (r.supplied || x surface)

def sign (x : Row) := x faint || x hemi || x deviation

def modern (r : Reading) (x : Row) := (pattern r x, sign x)

/-- 在启用对应的读法中，实际浮、delayed 两栏由共用信息给出。
    未启用时各按自身记录取值。 -/
def actual (r : Reading) (x : Row) : Row
  | surface => r.supplied || x surface
  | delayed => if r.linked then x relaxed else x delayed
  | j => x j

def Valid (r : Reading) (x : Row) :=
  (r.supplied → x surface) ∧ (r.linked → x delayed = x relaxed)

theorem exact_domain (r : Reading) (x : Row) :
    (∃ y, actual r y = x) ↔ Valid r x := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨fun h => by simp [actual,h],fun h => by simp [actual,h]⟩
  · rintro ⟨a,b⟩
    refine ⟨x,?_⟩
    funext j
    cases j <;> try rfl
    · cases h : r.supplied
      · simp [actual,h]
      · simp [actual,h,a h]
    · cases h : r.linked
      · simp [actual,h]
      · simp [actual,h,b h]

theorem retains (r : Reading) (x : Row) :
    old (actual r x) = old x ∧
    modern ⟨false,false,r.both⟩ (actual r x) = modern r x := by
  cases h : r.both <;> simp [modern,old,pattern,adverse,actual,sign,h]

/-- 联合像按两项命名、证描述、病描述及半身不遂观察排列。 -/
def Allowed (r : Reading) (a p d h : Bool) : Prop :=
  (h → d) ∧ (r.linked → r.both → p → a) ∧
    (r.linked → r.supplied → r.both = false → a → p)

def exampleRow (r : Reading) (a e p d h : Bool) : Row
  | fever => a || p
  | sweat => true
  | wind => a || (r.both && p)
  | chill => p
  | relaxed => a || (r.linked && p)
  | surface | delayed => p
  | eat => e
  | faint => d
  | hemi => h
  | deviation => false

theorem exact_image (r : Reading) (a e p d h : Bool) :
    (∃ x, old x = (a,e) ∧ modern r x = (p,d) ∧ x hemi = h) ↔ Allowed r a p d h := by
  constructor
  · rintro ⟨x,o,m,rfl⟩
    simp only [old, modern, Prod.mk.injEq] at o m
    rcases o with ⟨rfl,rfl⟩
    rcases m with ⟨rfl,rfl⟩
    refine ⟨fun k => by simp [sign,k],?_,?_⟩
    · intro l b ok
      simp [pattern,adverse,l,b] at ok
      simp [ok]
    · intro l u b ok
      simp at ok
      simp [pattern,adverse,l,u,b,ok]
  · intro ok
    refine ⟨exampleRow r a e p d h,?_,?_,rfl⟩
    · rcases r with ⟨u,l,b⟩
      cases a <;> cases p <;> cases b <;> cases l <;> simp_all [Allowed,old,exampleRow]
    · rcases r with ⟨u,l,b⟩
      simp only [modern,Prod.mk.injEq]
      constructor
      · cases a <;> cases p <;> cases b <;> cases l <;> cases u <;>
          simp_all [Allowed,pattern,exampleRow,adverse]
      · cases h <;> cases d <;> simp_all [Allowed,sign,exampleRow]

/-- 仅凭两边各自的整组判断，任何读法都不能双向换算。 -/
theorem no_translation (r : Reading) :
    (¬∃ f : Bool × Bool → Bool × Bool, ∀ x, f (old x) = modern r x) ∧
    (¬∃ g : Bool × Bool → Bool × Bool, ∀ x, g (modern r x) = old x) := by
  obtain ⟨x,ox,mx,_⟩ := (exact_image r false false false false false).mpr (by simp [Allowed])
  obtain ⟨y,oy,my,_⟩ := (exact_image r false false false true false).mpr (by simp [Allowed])
  obtain ⟨z,oz,mz,_⟩ := (exact_image r false true false false false).mpr (by simp [Allowed])
  constructor
  · rintro ⟨f,h⟩
    have k := (h x).symm.trans ((congrArg f (ox.trans oy.symm)).trans (h y))
    simp [mx,my] at k
  · rintro ⟨g,h⟩
    have k := (h x).symm.trans ((congrArg g (mx.trans mz.symm)).trans (h z))
    simp [ox,oz] at k

/-- 两个方向的全称包含各自需要哪些对应。两个充要条件不可能同时成立。 -/
theorem directions (r : Reading) :
    ((∀ x, (old x).1 → pattern r x) ↔
      r.supplied ∧ r.linked ∧ r.both = false) ∧
    ((∀ x, pattern r x → (old x).1) ↔ r.linked ∧ r.both) := by
  have visible (x : Row) : Allowed r (old x).1 (pattern r x) (sign x) (x hemi) :=
    (exact_image r _ (old x).2 _ _ _).mp ⟨x,rfl,rfl,rfl⟩
  constructor
  · constructor
    · intro f
      by_cases e : r.supplied ∧ r.linked ∧ r.both = false
      · exact e
      have ok : Allowed r true false false false :=
        ⟨id,fun _ _ _ => rfl,fun l u b _ => (e ⟨u,l,b⟩).elim⟩
      obtain ⟨x,h,m,_⟩ := (exact_image r _ false _ _ _).mpr ok
      have a := f x (congrArg Prod.fst h)
      exact Bool.noConfusion (a.symm.trans (congrArg Prod.fst m))
    · rintro ⟨u,l,b⟩ x
      exact (visible x).2.2 l u b
  · constructor
    · intro f
      by_cases e : r.linked ∧ r.both
      · exact e
      have ok : Allowed r false true false false :=
        ⟨id,fun l b _ => (e ⟨l,b⟩).elim,fun _ _ _ _ => rfl⟩
      obtain ⟨x,h,m,_⟩ := (exact_image r _ false _ _ _).mpr ok
      have a := f x (congrArg Prod.fst m)
      exact Bool.noConfusion (a.symm.trans (congrArg Prod.fst h))
    · rintro ⟨l,b⟩ x
      exact (visible x).2.1 l b

/-- 不把“中风病”描述反推为必有半身不遂。另两种表现均可单独满足该首句。 -/
theorem symptom_direction (r : Reading) :
    (∀ x, x hemi = true → sign x) ∧
      ∃ x y, old x = old y ∧ modern r x = modern r y ∧ sign x ∧
        x hemi = false ∧ y hemi = true := by
  obtain ⟨x,a,b,c⟩ := (exact_image r false false false true false).mpr (by simp [Allowed])
  obtain ⟨y,j,k,l⟩ := (exact_image r false false false true true).mpr (by simp [Allowed])
  exact ⟨fun x h => by simp [sign,h],x,y,a.trans j.symm,b.trans k.symm,congrArg Prod.snd b,c,l⟩

/-! 定向补证。原观察里启用合读的重复栏只计一次，按缓栏取值。
    补证集在得到记录前选定，允许用任意解码函数。 -/

def toModern (r : Reading) : Field → Bool
  | faint | hemi | deviation | chill => true
  | fever | sweat => !(r.linked && r.both)
  | wind | delayed => !r.linked
  | relaxed => r.linked && !r.both
  | surface => !r.supplied
  | eat => false

def toOld (r : Reading) : Field → Bool
  | eat | wind => true
  | fever | sweat | relaxed => !(r.supplied && r.linked && !r.both)
  | _ => false

def masked (need : Field → Bool) (x : Row) : Row := fun i => need i && x i

def forwardRead (r : Reading) (a : Bool × Bool) (x : Row) :=
  let core := if r.linked then
      if r.both then a.1 && x chill else a.1 || (x fever && x sweat && x chill && x relaxed)
    else x fever && x sweat && adverse r x && x delayed
  (core && (r.supplied || x surface),sign x)

def backwardRead (r : Reading) (m : Bool × Bool) (x : Row) :=
  if r.supplied && r.linked && !r.both then (m.1 && x wind,x eat) else old x

private theorem combine (f s w h c b : Bool) :
    (if b then (f && s && w && h) && c else (f && s && w && h) || (f && s && c && h)) =
     (f && s && (if b then w && c else w || c) && h) := by decide +revert

private theorem restrict (f s w h c : Bool) :
    (f && s && (w || c) && h && w) = (f && s && w && h) := by decide +revert

theorem forward_ok (r : Reading) (x : Row) :
    forwardRead r (old x) (masked (toModern r) x) = modern r x := by
  have k := combine (x fever) (x sweat) (x wind) (x relaxed) (x chill) r.both
  rcases r with ⟨u,l,b⟩
  cases u <;> cases l <;> cases b <;>
    simp [forwardRead,masked,toModern,modern,pattern,old,adverse,sign] at k ⊢ <;> rw [k]

theorem backward_ok (r : Reading) (x : Row) :
    backwardRead r (modern r x) (masked (toOld r) x) = old x := by
  rcases r with ⟨u,l,b⟩
  cases u <;> cases l <;> cases b <;>
    simp [backwardRead,masked,toOld,modern,pattern,old,adverse,restrict]

def change (x : Row) (i : Field) (b : Bool) : Row :=
  fun j => if j = i then b else x j

def testForward (r : Reading) (i : Field) : Row
  | wind => r.both
  | chill => if i = wind then r.both else true
  | relaxed => r.linked
  | faint | hemi | deviation => false
  | _ => true

def testBackward (r : Reading) (i : Field) : Row
  | fever | sweat | wind | relaxed => true
  | chill => decide (i = wind) && !r.both
  | _ => false

def necessaryPair {A B : Type} (f : Row → A) (g : Row → B)
    (base : Field → Row) (i : Field) :=
  let x := change (base i) i false
  let y := change (base i) i true
  f x = f y ∧ g x ≠ g y

theorem forward_pairs (r : Reading) (i : Field) (h : toModern r i) :
    necessaryPair old (modern r) (testForward r) i := by
  rcases r with ⟨u,l,b⟩
  cases i <;> cases u <;> cases l <;> cases b <;>
    first | contradiction | exact ⟨rfl,by decide⟩

theorem backward_pairs (r : Reading) (i : Field) (h : toOld r i) :
    necessaryPair (modern r) old (testBackward r) i := by
  rcases r with ⟨u,l,b⟩
  cases i <;> cases u <;> cases l <;> cases b <;>
    first | contradiction | exact ⟨rfl,by decide⟩

def query {A B : Type} (f : Row → A) (g : Row → B) :
    Trial Row A B (fun _ : Field => Bool) := ⟨f,id,g⟩

/-- 一列单独改变就能改变答案时，任意充分集都须含它。
    下界取自逐列见证，上界由直接读出函数实现。 -/
theorem least {A B : Type} (f : Row → A) (g : Row → B) (base : Field → Row)
    (need : Field → Bool) (read : A → Row → B)
    (ok : ∀ x, read (f x) (masked need x) = g x)
    (pairs : ∀ i, need i → necessaryPair f g base i) (keep : Field → Prop) :
    (query f g).Sufficient keep ↔ ∀ i, need i → keep i := by
  constructor
  · intro s i hi
    obtain ⟨a,b⟩ := pairs i hi
    obtain ⟨j,hj,ne⟩ := ((query f g).hits_iff keep).mp s _ _ a b
    by_cases e : j = i
    · exact e ▸ hj
    exact (ne (by simp [query,change,e])).elim
  · rintro enough x y ⟨a,b⟩
    have m : masked need x = masked need y := by
      funext i
      cases he : need i
      · simp [masked,he]
      · have k : x i = y i := b i (enough i he)
        simp [masked,he,k]
    change f x = f y at a
    change g x = g y
    rw [← ok x, ← ok y, a, m]

theorem forward_minimum (r : Reading) (keep : Field → Prop) :
    (query old (modern r)).Sufficient keep ↔ ∀ i, toModern r i → keep i :=
  least old (modern r) (testForward r) (toModern r) (forwardRead r)
    (forward_ok r) (forward_pairs r) keep

theorem backward_minimum (r : Reading) (keep : Field → Prop) :
    (query (modern r) old).Sufficient keep ↔ ∀ i, toOld r i → keep i :=
  least (modern r) old (testBackward r) (toOld r) (backwardRead r)
    (backward_ok r) (backward_pairs r) keep

/-! 只保留“中风”时，同一行可能有太阳、阳明两项依据。此处比较存档所需
    的附加符号，和上文限定为逐栏观察的补证问题分开。 -/

def bare (x : Row) := (old x).1 || (old x).2

def mark (x : Row) : Fin 3 :=
  if (old x).2 then (if (old x).1 then 2 else 1) else 0

def unpack (name : Bool) (i : Fin 3) := (name && !(i == 1), !(i == 0))

theorem three_enough (x : Row) : unpack (bare x) (mark x) = old x := by
  unfold bare mark
  cases old x with
  | mk a e => cases a <;> cases e <;> decide

/-- 三种来源共用同一个现代向量。任何一位附记都有两种来源相撞。
    反例不限于某种预选编码。 -/
theorem two_insufficient (r : Reading) (note : Row → Bool) :
    ∃ x y, bare x ∧ bare y ∧ modern r x = modern r y ∧ note x = note y ∧ old x ≠ old y := by
  obtain ⟨x,a,b,_⟩ := (exact_image r false true (!r.both) false false).mpr
    (by cases e : r.both <;> simp [Allowed,e])
  obtain ⟨y,c,d,_⟩ := (exact_image r true false (!r.both) false false).mpr
    (by cases e : r.both <;> simp [Allowed,e])
  obtain ⟨z,f,g,_⟩ := (exact_image r true true (!r.both) false false).mpr
    (by cases e : r.both <;> simp [Allowed,e])
  by_cases u : note x = note y
  · exact ⟨x,y,by simp [bare,a],by simp [bare,c],b.trans d.symm,u,by simp [a,c]⟩
  by_cases v : note y = note z
  · exact ⟨y,z,by simp [bare,c],by simp [bare,f],d.trans g.symm,v,by simp [c,f]⟩
  refine ⟨x,z,by simp [bare,a],by simp [bare,f],b.trans g.symm,?_,by simp [a,f]⟩
  cases ax : note x <;> cases ay : note y <;> cases az : note z <;> simp_all

/-- 第 38 条首句反例。scope 是该句的原有太阳中风范围，并非第 2 条必已触发。
    分别保留范围兼无汗、两处汗的同次同义、由范围推出证、证必有汗四个前提。 -/
def match38 (keep align project insist : Bool) : Prop :=
  ∃ scope s t p : Bool, (keep → scope ∧ s = false) ∧
    (align → s = t) ∧ (project → scope → p) ∧ (insist → p → t)

theorem conflict38 (keep align project insist : Bool) :
    match38 keep align project insist ↔ ¬(keep ∧ align ∧ project ∧ insist) := by
  constructor
  · rintro ⟨_,_,_,_,k,a,p,i⟩ ⟨hk,ha,hp,hi⟩
    exact Bool.noConfusion ((k hk).2.symm.trans ((a ha).trans (i hi (p hp (k hk).1))))
  · intro ok
    refine ⟨keep,false,!align,keep && project,fun h => ⟨h,rfl⟩,
      fun h => by simp [h],fun p k => by simp [p,k],?_⟩
    intro i h
    obtain ⟨k,p⟩ := Bool.and_eq_true_iff.mp h
    cases a : align
    · rfl
    · exact (ok ⟨k,a,p,i⟩).elim

theorem without_sweat (r : Reading) (x : Row) (h : x sweat = false) :
    (old x).1 = false ∧ pattern r x = false := by simp [old,pattern,h]

/-! 病的全过程与某一阶段不同。这里只问所给诊次中是否曾见首句任一表现。
    诊次集不预设上界，各诊完整保留旧命名和现代证的描述位。 -/

variable {T : Type}

def episode (r : Reading) :
    Trial (T → Row) (T → (Bool × Bool) × Bool) Prop (fun _ : T × Field => Bool) where
  code x t := (old (x t),pattern r (x t))
  read x i := x i.1 i.2
  answer x := ∃ t, sign (x t)

def strokeField (j : Field) : Bool :=
  match j with
  | faint | hemi | deviation => true
  | _ => false

/-- 任意长度、任意挑选的时点集合。已知全部命名条件和证描述，仍须逐诊保留三项。 -/
theorem episode_minimum (r : Reading) (w : T × Field → Prop) :
    (episode r).Sufficient w ↔ ∀ t j, strokeField j → w (t,j) := by
  constructor
  · intro enough t j hj
    classical
    let x : T → Row := fun _ _ => false
    let y : T → Row := fun u i => decide ((u,i) = (t,j))
    have same : (episode r).code x = (episode r).code y := by
      funext i
      cases j <;> simp_all [strokeField,episode,old,pattern,x,y]
    have diff : (episode r).answer x ≠ (episode r).answer y := by
      intro eq
      have a : (episode r).answer y := by
        refine ⟨t,?_⟩
        cases j <;> simp_all [strokeField,sign,y]
      have b : (episode r).answer x := eq.symm ▸ a
      obtain ⟨u,ok⟩ := b
      simp [x,sign] at ok
    obtain ⟨⟨v,k⟩,wk,ne⟩ := ((episode r).hits_iff w).mp enough x y same diff
    by_cases e : (v,k) = (t,j)
    · exact e ▸ wk
    exact (ne (show false = decide ((v,k) = (t,j)) from (decide_eq_false e).symm)).elim
  · rintro need x y ⟨_,a⟩
    change (∃ t, sign (x t)) = (∃ t, sign (y t))
    apply congrArg Exists
    funext t
    have e (j : Field) (p : strokeField j) : x t j = y t j := a (t,j) (need t j p)
    simp only [sign,e faint rfl,e hemi rfl,e deviation rfl]

/-- 同一病程总位即使为真，也不能倒填每个诊次。 -/
theorem episode_not_visit (r : Reading) :
    ∃ x y : Bool → Row, (episode r).code x = (episode r).code y ∧
       (episode r).answer x ∧ (episode r).answer y ∧
       sign (x false) ∧ sign (y false) = false := by
  refine ⟨fun t i => !t && decide (i = hemi),fun t i => t && decide (i = hemi),
    ?_,⟨false,rfl⟩,⟨true,rfl⟩,rfl,rfl⟩
  funext t
  cases t <;> rfl

/-! 命名律只给充分条件。另问与这三条单向律相容的全部命名真值，
    顺序依次为太阳中风、阳明中风、阳明中寒。不给“未触发即否定”加公理。 -/

def supports (x : Row) (t y c : Bool) : Prop :=
  ((old x).1 → t) ∧ ((old x).2 → y) ∧ ((old x).2 = false → c)

theorem names_image (r : Reading) (t y c p d h : Bool) :
    (∃ x, supports x t y c ∧ modern r x = (p,d) ∧ x hemi = h) ↔
      (y ∨ c) ∧ (h → d) ∧ (r.linked → r.both → p → t) := by
  constructor
  · rintro ⟨x,⟨tt,yy,cc⟩,m,hx⟩
    obtain ⟨hd,pa,_⟩ :=
      (exact_image r (old x).1 (old x).2 p d h).mp ⟨x,rfl,m,hx⟩
    refine ⟨?_,hd,fun l b hp => tt (pa l b hp)⟩
    cases e : (old x).2
    · exact .inr (cc e)
    · exact .inl (yy e)
  · rintro ⟨yc,hd,pt⟩
    have ok : Allowed r (r.linked && r.both && p) p d h :=
      ⟨hd,fun l b hp => by simp [l,b,hp], fun _ _ _ a => (Bool.and_eq_true_iff.mp a).2⟩
    obtain ⟨x,o,m,hx⟩ := (exact_image r _ y _ _ _).mpr ok
    refine ⟨x,?_,m,hx⟩
    rw [supports,o]
    refine ⟨?_,id,?_⟩
    · intro a
      obtain ⟨k,l⟩ := Bool.and_eq_true_iff.mp a
      obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp k
      exact pt u v l
    · intro n
      exact yc.resolve_left (fun a => Bool.noConfusion (a.symm.trans n))

theorem names_open (x : Row) :
    supports x true true true ∧ supports x true (x eat) (!(x eat)) ∧
      (true,true,true) ≠ (true,x eat,!(x eat)) := by
  cases e : x eat <;> simp [supports,old,e]

/-- 斜线异读。给定同一份完整观察，浮和缓都已经对齐，仍会有不同判断。 -/
theorem slash_open :
    ∃ x, (∀ r, Valid r x) ∧ (old x).1 ∧
      (∀ u l, pattern ⟨u,l,false⟩ x ∧ pattern ⟨u,l,true⟩ x = false) := by
  refine ⟨fun i => decide (i ≠ chill),?_,rfl,?_⟩
  · intro r
    exact ⟨fun _ => rfl,fun _ => rfl⟩
  · intro u l
    cases u <;> cases l <;> decide

/-! WGM2 803 和 1761 的英文主名均为 Hemiplegia。第 1758 项首句采用前义。
    另试后一义时，先有独立的既往记录，再取舌强和废用性肌萎缩。
    既往记录不能用本次待判断的结果填写。 -/

inductive Post where
  | prior | tongue | atrophy
  deriving DecidableEq
open Post

abbrev File := Row × (Post → Bool)

def afterEvent (z : Post → Bool) := z prior && z tongue && z atrophy
def replace (s : File) : Row := change s.1 hemi (afterEvent s.2)

/-- 两读结果相同，恰在另有一项表现或两处同名条件恰好同值时。 -/
theorem agree_iff (r : Reading) (s : File) :
    modern r s.1 = modern r (replace s) ↔
    s.1 faint ∨ s.1 deviation ∨ s.1 hemi = afterEvent s.2 := by
  have step (x y z h : Bool) :
      (x || y || z) = (x || h || z) ↔ x ∨ z ∨ y = h := by decide +revert
  change (pattern r s.1,sign s.1) = (pattern r s.1,s.1 faint || afterEvent s.2 || s.1 deviation) ↔ _
  exact (Prod.mk.injEq ..).to_iff.trans (and_iff_right rfl |>.trans (step _ _ _ _))

theorem different_senses :
    (∃ s : File, sign s.1 ∧ sign (replace s) = false) ∧
    (∃ s : File, sign s.1 = false ∧ sign (replace s)) :=
  ⟨⟨(fun i => decide (i = hemi),fun _ => false),rfl,rfl⟩,
   ⟨(fun _ => false,fun _ => true),rfl,rfl⟩⟩

variable {A B : Type}

def detailed (f : Row → A) (g : Row → B) :
    Trial File A B (fun _ : Field ⊕ Post => Bool) where
  code s := f (replace s)
  read s i := Sum.elim s.1 s.2 i
  answer s := g (replace s)

/-- 指定任一新栏为变动量。其余新栏置真，原半身不遂栏保持不动。 -/
def embed (j : Post) (x : Row) : File :=
  (change x hemi false,fun k => if k = j then x hemi else true)

theorem project_embed (j : Post) (x : Row) : replace (embed j x) = x := by
  funext i
  cases i <;> try rfl
  cases j <;> simp [replace,embed,change,afterEvent]

def DetailedNeeds (need : Field → Bool) (w : Field ⊕ Post → Prop) : Prop :=
  (∀ i, i ≠ hemi → need i → w (.inl i)) ∧ (need hemi → ∀ j, w (.inr j))

/-- 任意函数对都适用的替换规则。原来必需的半身不遂栏换成三个必需栏。
    若原来无需此栏，替换不增加要求。 -/
theorem replacement_minimum (f : Row → A) (g : Row → B) (need : Field → Bool)
    (base : ∀ k, (query f g).Sufficient k ↔ ∀ i, need i → k i)
    (w : Field ⊕ Post → Prop) :
    (detailed f g).Sufficient w ↔ DetailedNeeds need w := by
  constructor
  · intro enough
    have each (j : Post) : ∀ i, need i → (if i = hemi then w (.inr j) else w (.inl i)) := by
      refine (base (fun i => if i = hemi then w (.inr j) else w (.inl i))).mp ?_
      rintro x y ⟨c,d⟩
      have e : (detailed f g).Same w (embed j x) (embed j y) := by
        refine ⟨?_,?_⟩
        · change f (replace _) = f (replace _)
          rw [project_embed, project_embed]
          exact c
        · rintro (i | k) ok
          · by_cases h : i = hemi
            · subst i; rfl
            have a : x i = y i := d i (by simpa [h] using ok)
            simp [detailed,embed,change,h,a]
          · by_cases h : k = j
            · subst k
              have a : x hemi = y hemi := d hemi (by simpa using ok)
              simp [detailed,embed,a]
            simp [detailed,embed,h]
      have ans := enough _ _ e
      change g (replace _) = g (replace _) at ans
      rw [project_embed,project_embed] at ans
      exact ans
    exact ⟨fun i h k => by simpa [h] using each prior i k,
      fun k j => by simpa using each j hemi k⟩
  · rintro ⟨a,b⟩ x y ⟨c,d⟩
    apply (base (fun i => need i)).mpr (fun _ h => h) (replace x) (replace y)
    refine ⟨c,?_⟩
    intro i hi
    by_cases e : i = hemi
    · subst i
      have s : x.2 = y.2 := funext fun j => d (.inr j) (b hi j)
      exact congrArg afterEvent s
    have h : x.1 i = y.1 i := d (.inl i) (a i e hi)
    simp [query,replace,change,e,h]

theorem alternative_minima (r : Reading) (w : Field ⊕ Post → Prop) :
    ((detailed old (modern r)).Sufficient w ↔ DetailedNeeds (toModern r) w) ∧
    ((detailed (modern r) old).Sufficient w ↔ DetailedNeeds (toOld r) w) :=
  ⟨replacement_minimum _ _ _ (forward_minimum r) w,
   replacement_minimum _ _ _ (backward_minimum r) w⟩

end MedicalHarness.Unified.Coding
