import MedicalHarness.Global.Semantics.Theory
import MedicalHarness.Studies.X01
import MedicalHarness.Studies.X02
import MedicalHarness.Studies.X05
import MedicalHarness.Studies.SH05A
import MedicalHarness.Studies.JG01B
import MedicalHarness.Studies.WB01B
import MedicalHarness.Studies.WB06B
import MedicalHarness.Studies.BC000
import MedicalHarness.Studies.SW31
import MedicalHarness.Studies.JG04
import MedicalHarness.Studies.NJ53

/-! 治未病的对象、预期、时序和实际结局。干预表可以无限长且可以反复改变。
    事件目标固定后，记录的是“截至此时发生过”，不把它等同于现在仍有病。 -/
namespace MedicalHarness.Unified.PreventionTransfer
open Global
variable {A : Type}

structure Cut (A : Type) where
  plan : Nat → A
  time : Nat

/-- 时刻 n 的结局只受严格在 n 前的干预影响。其他初始条件固定。
    n 后仍可重复干预，时间取有顺序的记录步。 -/
def Earlier (x y : Cut A) :=
  x.time ≤ y.time ∧ ∀ i, i < x.time → x.plan i = y.plan i

theorem same (x : Cut A) : Earlier x x := ⟨Nat.le_refl _,fun _ _ => rfl⟩

theorem chain {x y z : Cut A} (u : Earlier x y) (v : Earlier y z) : Earlier x z :=
  ⟨Nat.le_trans u.1 v.1,fun i h => (u.2 i h).trans (v.2 i (Nat.lt_of_lt_of_le h u.1))⟩

abbrev Response (A : Type) := Cut A → Prop

/-- 只约束首次事件的累计发生。不同干预下不要求单调获益。 -/
def Law (r : Response A) := ∀ x y, Earlier x y → r x → r y

structure Data (A : Type) where
  yes : Response A
  no : Response A

def Fits (d : Data A) (r : Response A) :=
  Law r ∧ (∀ x, d.yes x → r x) ∧ (∀ x, d.no x → ¬r x)

def lower (d : Data A) (x : Cut A) := ∃ u, d.yes u ∧ Earlier u x

def upper (d : Data A) (x : Cut A) := ∀ u, d.no u → ¬Earlier x u

def Coherent (d : Data A) := ∀ x y, d.yes x → d.no y → ¬Earlier x y

theorem bounds (d : Data A) (r : Response A) :
    Fits d r ↔ Law r ∧ (∀ x, lower d x → r x) ∧ ∀ x, r x → upper d x := by
  constructor
  · rintro ⟨l,p,n⟩
    refine ⟨l,?_,fun x h y k e => n y k (l _ _ e h)⟩
    rintro x ⟨u,h,e⟩
    exact l _ _ e (p u h)
  · rintro ⟨l,p,n⟩
    exact ⟨l,fun x h => p x ⟨x,h,same x⟩,fun x k h => n x h _ k (same x)⟩

theorem sharp {d : Data A} (h : Coherent d) :
    Fits d (lower d) ∧ Fits d (upper d) := by
  refine ⟨⟨?_,fun x k => ⟨x,k,same x⟩,?_⟩,
    ?_,fun x k y n => h x y k n,fun x n u => u x n (same x)⟩
  · rintro x y e ⟨u,p,k⟩
    exact ⟨u,p,chain k e⟩
  · rintro x k ⟨u,p,e⟩
    exact h u x p k e
  · exact fun _ _ e u z k f => u z k (chain e f)

theorem feasible_iff (d : Data A) : Possible (Fits d) ↔ Coherent d :=
  ⟨fun ⟨_,l,p,n⟩ _ _ k t e => n _ t (l _ _ e (p _ k)),fun h => ⟨_,(sharp h).1⟩⟩

theorem exact_answers {d : Data A} (h : Coherent d) (x : Cut A) :
    (Forced (Fits d) (fun r => r x) ↔ lower d x) ∧
    (Reachable (Fits d) (fun r => r x) ↔ upper d x) ∧
    (Underdetermined (Fits d) (fun r => r x) ↔ upper d x ∧ ¬lower d x) := by
  obtain ⟨l,u⟩ := sharp h
  have yes : Reachable (Fits d) (fun r => r x) ↔ upper d x :=
    ⟨fun ⟨_,k,p⟩ => ((bounds _ _).mp k).2.2 x p,fun q => ⟨_,u,q⟩⟩
  have no : Reachable (Fits d) (fun r => ¬r x) ↔ ¬lower d x :=
    ⟨fun ⟨_,k,n⟩ p => n (((bounds _ _).mp k).2.1 x p),fun q => ⟨_,l,q⟩⟩
  exact ⟨⟨fun f => f.2 _ l,fun p => ⟨⟨_,u⟩,fun _ k => ((bounds _ _).mp k).2.1 x p⟩⟩,
    yes,and_congr yes no⟩

/-- 任意多个问题的一组回答能共同实现的准确判据。逐项可行还不够。 -/
theorem joint_answers {d : Data A} (h : Coherent d) {Q : Type} (query : Q → Cut A)
    (answer : Q → Prop) :
    (∃ r, Fits d r ∧ ∀ i, r (query i) ↔ answer i) ↔
    (∀ i, lower d (query i) → answer i) ∧
    (∀ i, answer i → upper d (query i)) ∧
    (∀ i j, Earlier (query i) (query j) → answer i → answer j) := by
  constructor
  · rintro ⟨r,k,v⟩
    obtain ⟨l,p,n⟩ := (bounds _ _).mp k
    exact ⟨fun i x => (v i).mp (p _ x),fun i a => n _ ((v i).mpr a),
      fun i j e a => (v j).mp (l _ _ e ((v i).mpr a))⟩
  · rintro ⟨l,u,m⟩
    let r : Response A := fun x => lower d x ∨ ∃ i, answer i ∧ Earlier (query i) x
    obtain ⟨k,_,n⟩ := (sharp h).1
    refine ⟨r,⟨?_,fun x t => .inl ⟨x,t,same x⟩,?_⟩,?_⟩
    · rintro x y e (a|⟨i,b,t⟩)
      · exact .inl (k _ _ e a)
      · exact .inr ⟨i,b,chain t e⟩
    · rintro x z (b|⟨i,a,e⟩)
      · exact n _ z b
      · exact u i a x z e
    · intro i
      refine ⟨?_,fun y => .inr ⟨i,y,same _⟩⟩
      rintro (a|⟨j,b,e⟩)
      · exact l i a
      · exact m _ _ e b

/-- x 下发生、y 下没有发生。若 x 是未干预对照，才可在同人同窗下解作预防。 -/
theorem contrast {d : Data A} (h : Coherent d) (x y : Cut A) :
    (Reachable (Fits d) (fun r => r x ∧ ¬r y) ↔
      upper d x ∧ ¬lower d y ∧ ¬Earlier x y) ∧
    (Forced (Fits d) (fun r => r x ∧ ¬r y) ↔ lower d x ∧ ¬upper d y) := by
  obtain ⟨l,u⟩ := sharp h
  constructor
  · constructor
    · rintro ⟨_,k,p,n⟩
      obtain ⟨a,b,c⟩ := (bounds _ _).mp k
      exact ⟨c x p,fun z => n (b y z),fun e => n (a _ _ e p)⟩
    · rintro ⟨p,n,diff⟩
      let r : Response A := fun z => lower d z ∨ Earlier x z
      exact ⟨r,⟨fun _ _ e q => q.imp (l.1 _ _ e) (fun b => chain b e),
        fun z a => .inl (l.2.1 z a),fun z b q => q.elim (l.2.2 z b) (p z b)⟩,
        .inr (same x),fun q => q.elim n diff⟩
  · exact ⟨fun k => ⟨(k.2 _ l).1,(k.2 _ u).2⟩,fun ⟨p,n⟩ => ⟨⟨_,l⟩,fun _ k =>
      ⟨((bounds _ _).mp k).2.1 x p,fun q => n (((bounds _ _).mp k).2.2 y q)⟩⟩⟩

/-- 只看截至时刻的累计结果。反复处理、改变行动和明确不处理都可放入 A。
    按观测方案翻译后若在同一前缀上答案不同，就没有共同的响应规律。 -/
theorem recode {B : Type} (r : Response A) (encode : A → B) :
    (∃ f : Response B, Law f ∧ ∀ u n, f ⟨encode ∘ u,n⟩ ↔ r ⟨u,n⟩) ↔
      ∀ u v n m, n ≤ m → (∀ i, i < n → encode (u i) = encode (v i)) →
        r ⟨u,n⟩ → r ⟨v,m⟩ := by
  constructor
  · rintro ⟨f,l,q⟩ u v n m le eq k
    exact (q v m).mp (l _ _ ⟨le,eq⟩ ((q u n).mpr k))
  · intro h
    let f : Response B := fun y => ∃ x : Cut A,
      r x ∧ Earlier ⟨encode ∘ x.plan,x.time⟩ y
    refine ⟨f,?_,?_⟩
    · rintro x y e ⟨z,k,b⟩
      exact ⟨z,k,chain b e⟩
    · intro u n
      refine ⟨?_,fun k => ⟨⟨u,n⟩,k,same _⟩⟩
      rintro ⟨z,k,e⟩
      exact h _ _ _ _ e.1 e.2 k

namespace Liver
open Prevention Studies.X02

def occurred (h : History Bool) (n : Nat) :=
  ∃ i, i ≤ n+1 ∧ h.ill true .spleen i

def project (h : (Nat → A) → History Bool) : Response A :=
  fun x => occurred (h x.plan) x.time

/-- 以旧例的 1 为决策起点。预期时刻固定在 2，独立于计划。
    不等于要求时刻 2 患病。 -/
def Family (h : (Nat → A) → History Bool) :=
  (∀ u, joint (h u) ∧ (h u).expects true .liver .spleen 1 2) ∧
  ∀ u v n, (∀ i, i < n → u i = v i) → occurred (h u) n → occurred (h v) n

def Initial (r : Response A) := ∀ u, ¬r ⟨u,0⟩

/-- 给定累计结果，构造一次只把首次受病记在本病病程中的扩充。
    后来可以不再患病。 -/
def first (r : Response A) (u : Nat → A) (n : Nat) :=
  r ⟨u,n⟩ ∧ ∀ i, i < n → ¬r ⟨u,i⟩

def realize (r : Response A) (u : Nat → A) : History Bool where
  ill d o t := liverOnly.ill d o t ∨
    (d = true ∧ o = .spleen ∧ ∃ n, t = n+1 ∧ first r u n)
  enters d o phase t := liverOnly.enters d o phase t ∨
    (d = true ∧ o = .spleen ∧ phase = .onset ∧ ∃ n, t = n+1 ∧ first r u n)
  expects := liverOnly.expects

theorem attained {r : Response A} (l : Law r) (u : Nat → A) (n : Nat) :
    r ⟨u,n⟩ ↔ ∃ i, i ≤ n ∧ first r u i := by
  constructor
  · induction n with
    | zero => exact fun h => ⟨0,Nat.le_refl _,h,fun i k => (Nat.not_lt_zero i k).elim⟩
    | succ n ih =>
      intro y
      by_cases past : r ⟨u,n⟩
      · obtain ⟨i,k,f⟩ := ih past
        exact ⟨i,Nat.le_succ_of_le k,f⟩
      · exact ⟨n+1,Nat.le_refl _,y,fun i k a =>
          past (l ⟨u,i⟩ ⟨u,n⟩ ⟨Nat.le_of_lt_succ k,fun _ _ => rfl⟩ a)⟩
  · rintro ⟨i,k,h⟩
    exact l ⟨u,i⟩ ⟨u,n⟩ ⟨k,fun _ _ => rfl⟩ h.1

theorem replay {r : Response A} (l : Law r) : project (realize r) = r := by
  funext x
  apply propext
  rw [attained l x.plan x.time]
  constructor
  · rintro ⟨i,k,old|⟨_,_,n,e,y⟩⟩
    · exact (by decide : Organ.spleen ≠ Organ.liver) old.2.1 |>.elim
    · exact ⟨n,by omega,y⟩
  · rintro ⟨i,k,y⟩
    exact ⟨i+1,by omega,.inr ⟨rfl,rfl,i,rfl,y⟩⟩

theorem base {r : Response A} (i : Initial r) (u : Nat → A) :
    joint (realize r u) ∧ (realize r u).expects true .liver .spleen 1 2 := by
  refine ⟨align (h := realize r u) ⟨⟨.inl liver_example.1,liver_example.2⟩,nanjing_model.2⟩ ?_,rfl,rfl,rfl,rfl,rfl⟩
  · rintro k le (old|⟨_,_,n,e,y⟩)
    · exact (by decide : Organ.spleen ≠ Organ.liver) old.2.1
    · have : n = 0 := by omega
      subst n
      exact i u y.1

theorem exact_history :
    ExactProjection (fun r : Response A => Initial r ∧ Law r) Family project := by
  intro r
  constructor
  · rintro ⟨i,l⟩
    refine ⟨realize r,⟨base i,?_⟩,replay l⟩
    intro u v n eq
    change project (realize r) ⟨u,n⟩ → project (realize r) ⟨v,n⟩
    rw [replay l]
    exact l _ _ ⟨Nat.le_refl n,eq⟩
  · rintro ⟨h,⟨j,z⟩,rfl⟩
    constructor
    · rintro u ⟨k,p,x⟩
      exact (j u).1.1.2 _ rfl k p x
    · intro x y e k
      obtain ⟨n,le,p⟩ := z x.plan y.plan x.time e.2 k
      exact ⟨n,Nat.le_trans le (Nat.succ_le_succ e.1),p⟩

theorem pending_iff (h : (Nat → A) → History Bool) (u : Nat → A) (n : Nat) :
    Pending (h u) (n+1) (.incoming true .spleen) ↔ ¬project h ⟨u,n⟩ :=
  ⟨fun p ⟨i,k,y⟩ => p i k y,fun p i k y => p ⟨i,k,y⟩⟩

/-- 保留旧假例的前三家与同一知传时点，换入所检验的那一份金匮建议。
    不把普通例与脾旺例同时强加给一个人。 -/
def Advice (j : JinAdvice) (carry sameAction : Prop) :=
  (¬Prevention.Exception j → j.fortify) ∧ (Prevention.Exception j → ¬j.supplement) ∧
  (carry → nan.fortifyQi → j.fortify) ∧ (sameAction → j.fortify → j.supplement)

def FamilyAt (j : JinAdvice) (carry sameAction : Prop) (h : (Nat → A) → History Bool) :=
  (∀ u, Suwen (h u) 1 (· = .incoming true .spleen) ∧ Lingshu ranks ∧
    UpperReading (h u) 1 ranks (.incoming true .spleen) ∧ Nanjing (h u) true 1 nan ∧
    Jingui (h u) true 1 j ∧ (h u).expects true .liver .spleen 1 2) ∧
  (carry → nan.fortifyQi → j.fortify) ∧ (sameAction → j.fortify → j.supplement) ∧
  ∀ u v n, (∀ i, i < n → u i = v i) → occurred (h u) n → occurred (h v) n

theorem separate_advice (a : A) (j : JinAdvice) (c s : Prop) (h : (Nat → A) → History Bool) :
    FamilyAt j c s h ↔ Family h ∧ Advice j c s := by
  constructor
  · rintro ⟨k,p,q,l⟩
    obtain ⟨_,_,_,_,z,_⟩ := k (fun _ => a)
    refine ⟨⟨?_,l⟩,z.2.1,z.2.2,p,q⟩
    intro u
    obtain ⟨x,_,_,n,_,e⟩ := k u
    exact ⟨align n (x.2 _ rfl),e⟩
  · rintro ⟨⟨k,l⟩,x,y,p,q⟩
    refine ⟨?_,p,q,l⟩
    intro u
    obtain ⟨⟨z,b,d,n,_⟩,e⟩ := k u
    exact ⟨z,b,d,n,⟨n.1,x,y⟩,e⟩

/-- 共用的预防目标使所有干预的初始记录与病程前缀受限。
    在原前提以外不增加任何关于疗效的公理。 -/
theorem exact_advice (a : A) (j : JinAdvice) (c s : Prop) :
    ExactProjection (fun r : Response A => Advice j c s ∧ Initial r ∧ Law r)
      (FamilyAt j c s) project := by
  intro r
  constructor
  · rintro ⟨adv,y⟩
    obtain ⟨h,k,z⟩ := (exact_history r).mp y
    exact ⟨h,(separate_advice a _ _ _ _).mpr ⟨k,adv⟩,z⟩
  · rintro ⟨h,y,rfl⟩
    obtain ⟨k,b⟩ := (separate_advice a _ _ _ _).mp y
    exact ⟨b,(exact_history _).mpr ⟨h,k,rfl⟩⟩

/-- 至少有一项可用行动时，同时保留两项转用与脾旺例外会排空整个机制类。
    任意附加结局假设都不能修复这一冲突。 -/
theorem empty_if_same (a : A) (j : JinAdvice) (e : Prevention.Exception j) :
    ¬Possible (FamilyAt (A := A) j True True) := by
  rintro ⟨h,y⟩
  obtain ⟨_,_,b,c,s⟩ := (separate_advice a _ _ _ _).mp y
  exact b e (s trivial (c trivial nanjing_model.2.1))

abbrev Act := Option Instruction

/-- 已明确不实施、实脾气、实脾、补脾是四种干预赋值。none 在这里是明确不实施。
    同一实际处置可以反复，见证只需让首次发生取决于第一步。 -/
def testResponse (label : Act → Prop) (x : Cut Act) :=
  0 < x.time ∧ label (x.plan 0)

theorem first_law (label : Act → Prop) : Initial (testResponse label) ∧ Law (testResponse label) := by
  refine ⟨fun _ k => Nat.lt_irrefl 0 k.1,?_⟩
  rintro x y e ⟨p,q⟩
  exact ⟨Nat.lt_of_lt_of_le p e.1,(e.2 _ p) ▸ q⟩

def only (a : Act) : Cut Act := ⟨fun _ => a,1⟩

/-- 甚至固定未干预会发生，而实脾气、实脾、补脾在第一个随访时点的累计结果
    仍可任意给出。不是逐病例切换同一性，而是对一个共同响应函数同时赋值。 -/
theorem eight (q f b : Prop) :
    ∃ h, FamilyAt ordinary True True h ∧
      project h (only none) ∧
      (project h (only (some fortifySpleenQi)) ↔ q) ∧
      (project h (only (some fortifySpleen)) ↔ f) ∧
      (project h (only (some supplementSpleen)) ↔ b) := by
  classical
  let label := fun a : Act => if a = some fortifySpleenQi then q else
    if a = some fortifySpleen then f else if a = some supplementSpleen then b else True
  have adv : Advice ordinary True True :=
    ⟨jingui_model.1.1.2.1,jingui_model.1.1.2.2,fun _ _ => .inl rfl,fun _ _ => .inr rfl⟩
  obtain ⟨h,u,e⟩ := (exact_advice none ordinary True True _).mp ⟨adv,first_law label⟩
  refine ⟨h,u,?_⟩
  rw [e]
  have nq : fortifySpleen ≠ fortifySpleenQi := by decide
  have bq : supplementSpleen ≠ fortifySpleenQi := by decide
  have bf : supplementSpleen ≠ fortifySpleen := by decide
  simp [testResponse,only,label,nq,bq,bf]

/-- 已知安排下全程记录一致，也不能控制另一个从中途起分叉的安排。
    两份响应函数在分叉时点及其以前相同，并共用预断。 -/
theorem divergence (u v : Nat → Act) (n : Nat) (diff : u n ≠ v n) :
    ∃ h k, FamilyAt ordinary True True h ∧ FamilyAt ordinary True True k ∧
      (∀ m, project h ⟨u,m⟩ ↔ project k ⟨u,m⟩) ∧
      (∀ w m, m ≤ n → (project h ⟨w,m⟩ ↔ project k ⟨w,m⟩)) ∧
      project h ⟨v,n+1⟩ ∧ ¬project k ⟨v,n+1⟩ := by
  let r : Response Act := fun x => n < x.time ∧ x.plan n = v n
  have ok : Initial r ∧ Law r := by
    refine ⟨fun _ y => Nat.not_lt_zero _ y.1,?_⟩
    rintro x y e ⟨p,q⟩
    exact ⟨Nat.lt_of_lt_of_le p e.1,(e.2 _ p).symm.trans q⟩
  have adv : Advice ordinary True True :=
    ⟨jingui_model.1.1.2.1,jingui_model.1.1.2.2,fun _ _ => .inl rfl,fun _ _ => .inr rfl⟩
  obtain ⟨h,a,eh⟩ := (exact_advice none ordinary True True r).mp ⟨adv,ok⟩
  obtain ⟨k,b,ek⟩ := (exact_advice none ordinary True True (fun _ => False)).mp
    ⟨adv,fun _ => id,fun _ _ _ => id⟩
  refine ⟨h,k,a,b,?_⟩
  rw [eh,ek]
  exact ⟨fun _ => ⟨fun y => diff y.2,False.elim⟩,
    fun _ _ z => ⟨fun y => Nat.not_lt_of_le z y.1,False.elim⟩,
    ⟨Nat.lt_succ_self _,rfl⟩,id⟩

end Liver

namespace Spring
open Studies

/-- 每次以一个冬季为索引，结果记在其紧随的春季。
    各冬独立编号，不把发病一次直接写成以后每个春季都有病。 -/
abbrev Series (A : Type) := (Nat → A) → Nat → Prop

def Past (p : Series A) :=
  ∀ u v w, (∀ i, i ≤ w → u i = v i) → p u w → p v w

def localRule (exception cold stored outcome : Prop) :=
  (cold → (exception → ¬stored) → outcome) ∧ (stored → ¬outcome)

theorem readings (c s o : Prop) :
    (localRule False c s o ↔ WB00B.Literal c s o) ∧
    (localRule True c s o ↔ WB00B.ExceptionReading c s o) := by
  simp [localRule,WB00B.Literal,WB00B.ExceptionReading]

def Spec (exception : Prop) (c s y : Series A) :=
  Past y ∧ ∀ u w, localRule exception (c u w) (s u w) (y u w)

def project (h : (Nat → A) → SW03.Course) : Series A :=
  fun u w => (h u).illWarm (w+1)

def Family (exception : Prop) (c s : Series A) (h : (Nat → A) → SW03.Course) :=
  Past (project h) ∧ Past (fun u w => (h u).warm (w+1)) ∧
  ∀ u, (h u).cold = c u ∧ (h u).stored = s u ∧ X05.linked (h u) ∧
    (exception → X05.qualified (h u)) ∧ (¬exception → SW03.Seasons (h u))

/-- 吴氏联合结果每一个可行模型都可反向补出《素问》分列的两个结果谓词。
    升回仅是见证，绝非从病温普遍倒推温病。 -/
theorem exact (e : Prop) (c s : Series A) :
    ExactProjection (Spec e c s) (Family e c s) project := by
  intro y
  constructor
  · rintro ⟨p,h⟩
    let run := fun u : Nat → A => fun t : Nat =>
      match t with
      | 0 => False
      | w+1 => y u w
    let model := fun u => (⟨c u,s u,run u,run u⟩ : SW03.Course)
    refine ⟨model,⟨p,p,fun u => ⟨rfl,rfl,fun _ => id,?_,?_⟩⟩,rfl⟩
    · exact fun _ => ⟨fun w a b => (h u w).1 a (fun _ => b),fun w => (h u w).2⟩
    · exact fun n => ⟨fun w a => (h u w).1 a (fun e => (n e).elim),fun w => (h u w).2⟩
  · rintro ⟨h,⟨p,_,r⟩,rfl⟩
    refine ⟨p,?_⟩
    intro u w
    obtain ⟨a,b,link,x,z⟩ := r u
    rw [← a,← b]
    by_cases ex : e
    · have t := X05.transfer_exception (x ex) link w
      exact ⟨fun r k => t.1 r (k ex),t.2⟩
    · have t := X05.transfer (z ex) link w
      exact ⟨fun r _ => t.1 r,t.2⟩

/-- 同一使用域可以含任意计划。原读不得在任何一条路径上同冬兼有两前件。
    采用例外时不需要预先删去这一类路径。 -/
theorem family_iff (e : Prop) (c s : Series A) (pc : Past c) (ps : Past s) :
    Possible (Family e c s) ↔ (∀ u w, c u w → s u w → e) := by
  constructor
  · rintro ⟨h,k⟩ u w a b
    have ok := ((exact e c s _).mpr ⟨h,k,rfl⟩).2 u w
    exact Classical.byContradiction fun n => ok.2 b (ok.1 a (fun q => (n q).elim))
  · intro good
    let y := fun (u : Nat → A) w => c u w ∧ ¬s u w
    have spec : Spec e c s y := by
      refine ⟨?_,fun u w => ⟨fun k l => ⟨k,fun z => l (good u w k z) z⟩,
        fun z a => a.2 z⟩⟩
      exact fun u v w eq k => ⟨pc u v w eq k.1,
        fun a => k.2 (ps v u w (fun i b => (eq i b).symm) a)⟩
    obtain ⟨h,k,_⟩ := (exact e c s _).mp spec
    exact ⟨h,k⟩

/-- 若额外挂接干预与藏精状态，吴氏读法在同受寒的两条路径上有可区分预断。
    这里只作结构推理，干预是否真能改变藏精须独立检验。 -/
theorem changed_storage {c s : Series A} {u v : Nat → A} {w : Nat}
    (pc : Past c) (ps : Past s) (a : c u w) (b : c v w) (x : ¬s u w) (z : s v w) :
    ¬Possible (Family False c s) ∧
    Forced (Family True c s) (fun h => project h u w ∧ ¬project h v w) := by
  refine ⟨fun k => (family_iff _ _ _ pc ps).mp k v w b z,
    (family_iff _ _ _ pc ps).mpr (fun _ _ _ _ => trivial),?_⟩
  intro h ok
  have p := ((exact _ _ _ _).mpr ⟨h,ok,rfl⟩).2
  exact ⟨(p u w).1 a (fun _ => x),(p v w).2 z⟩

/-- 即使所有记录都预见冬伤而春温，一旦不提供从行动到藏精的关系，
    观察到某一方案下实际春温也不能识别另一个方案的结果。 -/
theorem unmeasured (u v : Nat → A) (w : Nat) (diff : u w ≠ v w) :
    let c : Series A := fun _ _ => True
    ∃ s t h k, Past s ∧ Past t ∧ Family True c s h ∧ Family True c t k ∧
      (∀ n, (project h u n ∧ project k u n) ∧ (s u n ↔ t u n)) ∧
      project h v w ∧ ¬project k v w := by
  let c : Series A := fun _ _ => True
  let s : Series A := fun _ _ => False
  let t : Series A := fun r n => n = w ∧ r n = v w
  have pc : Past c := fun _ _ _ _ => id
  have ps : Past s := fun _ _ _ _ => id
  have pt : Past t := fun _ _ n eq a => ⟨a.1,(eq n (Nat.le_refl n)).symm.trans a.2⟩
  obtain ⟨h,hk⟩ := (family_iff True c s pc ps).mpr (fun _ _ _ _ => trivial)
  obtain ⟨k,kt⟩ := (family_iff True c t pc pt).mpr (fun _ _ _ _ => trivial)
  have p := ((exact _ _ _ _).mpr ⟨h,hk,rfl⟩).2
  have q := ((exact _ _ _ _).mpr ⟨k,kt,rfl⟩).2
  have off : ∀ n, ¬t u n := by rintro n ⟨rfl,a⟩; exact diff a
  exact ⟨s,t,h,k,ps,pt,hk,kt,fun n =>
    ⟨⟨(p u n).1 trivial (fun _ => id),(q u n).1 trivial (fun _ => off n)⟩,
     False.elim,off n⟩,(p v w).1 trivial (fun _ => id),(q v w).2 ⟨rfl,rfl⟩⟩

end Spring

namespace Spring

/-- 把逐春记录投到同一个首次事件问题。w 是第 w 冬，w+1 为紧随的春季。 -/
def ever (y : Series A) (x : Cut A) := ∃ w, w < x.time ∧ y x.plan w

theorem ever_law {y : Series A} (h : Past y) :
    Liver.Initial (ever y) ∧ Law (ever y) := by
  constructor
  · rintro u ⟨w,k,_⟩
    exact Nat.not_lt_zero w k
  · rintro x z e ⟨w,k,a⟩
    exact ⟨w,Nat.lt_of_lt_of_le k e.1,h _ _ w (fun i b => e.2 i (Nat.lt_of_le_of_lt b k)) a⟩

/-- 藏精保护限定在目标春季。若当前已累计发病，必有更早发病记录。
    不能倒推既往从未发病。 -/
def Accumulated (e : Prop) (c s : Series A) (r : Response A) :=
  Liver.Initial r ∧ Law r ∧
  (∀ u w, c u w → (e → ¬s u w) → r ⟨u,w+1⟩) ∧
  (∀ u w, s u w → r ⟨u,w+1⟩ → r ⟨u,w⟩)

theorem cumulative_exact (e : Prop) (c s : Series A) (ps : Past s)
    (valid : ∀ u w, c u w → s u w → e) :
    ExactProjection (Accumulated e c s) (Family e c s) (fun h => ever (project h)) := by
  intro r
  constructor
  · rintro ⟨init,l,cold,stored⟩
    let y : Series A := fun u w => r ⟨u,w+1⟩ ∧ ¬s u w
    have g : Spec e c s y := by
      constructor
      · rintro u v w eq ⟨p,q⟩
        exact ⟨l ⟨u,w+1⟩ ⟨v,w+1⟩ ⟨Nat.le_refl _,fun i k => eq i (Nat.le_of_lt_succ k)⟩ p,
          fun a => q (ps v u w (fun i k => (eq i k).symm) a)⟩
      · exact fun u w => ⟨fun p ex => ⟨cold u w p ex,fun a => ex (valid u w p a) a⟩,
          fun a q => q.2 a⟩
    obtain ⟨h,k,eq⟩ := (exact e c s y).mp g
    refine ⟨h,k,?_⟩
    change ever (project h) = r
    rw [eq]
    funext x
    rcases x with ⟨u,n⟩
    apply propext
    constructor
    · rintro ⟨w,p,a⟩
      exact l ⟨u,w+1⟩ ⟨u,n⟩ ⟨p,fun _ _ => rfl⟩ a.1
    · induction n with
      | zero => exact fun a => (init u a).elim
      | succ n ih =>
        intro a
        by_cases store : s u n
        · obtain ⟨w,p,b⟩ := ih (stored _ _ store a)
          exact ⟨w,Nat.lt_succ_of_lt p,b⟩
        · exact ⟨n,Nat.lt_succ_self n,a,store⟩
  · rintro ⟨h,k,rfl⟩
    obtain ⟨p,y⟩ := (exact e c s _).mpr ⟨h,k,rfl⟩
    obtain ⟨z,l⟩ := ever_law p
    refine ⟨z,l,fun u w a h => ⟨w,Nat.lt_succ_self _,(y u w).1 a h⟩,?_⟩
    rintro u w a ⟨i,le,b⟩
    change i < w+1 at le
    have ne : i ≠ w := by rintro rfl; exact (y u i).2 a b
    exact ⟨i,by change i < w; omega,b⟩

theorem earlier_year :
    let y : Series Unit := fun _ w => w = 0
    let u : Nat → Unit := fun _ => ()
    ever y ⟨u,2⟩ ∧ ¬y u 1 ∧
      Spec True (fun _ _ => True) (fun _ w => w ≠ 0) y := by
  refine ⟨⟨0,by decide,rfl⟩,by decide,fun _ _ _ _ => id,?_⟩
  exact fun _ _ => ⟨fun _ k => Classical.byContradiction (k trivial),fun a => a⟩

end Spring

namespace Check
open Studies

/-- 取首次或复发前的明确窗口。不把上次发作算成本次已经发作。 -/
def waiting (onset : Nat → Prop) (start now : Nat) :=
  start ≤ now ∧ ∀ i, start ≤ i → i ≤ now → ¬onset i

theorem shift (onset : Nat → Prop) {start now : Nat} (h : start ≤ now) :
    waiting onset 0 now ↔ (∀ i, i < start → ¬onset i) ∧ waiting onset start now := by
  constructor
  · intro p
    exact ⟨fun i k => p.2 i (Nat.zero_le _) (Nat.le_trans (Nat.le_of_lt k) h),
      h,fun i _ k => p.2 i (Nat.zero_le _) k⟩
  · rintro ⟨past,_,f⟩
    exact ⟨Nat.zero_le _,fun i _ le => (Nat.lt_or_ge i start).elim (past i) (fun u => f i u le)⟩

theorem recurrence :
    let onset := fun i : Nat => i = 0 ∨ i = 2
    onset 0 ∧ waiting onset 1 1 ∧ ¬waiting onset 0 1 ∧ onset 2 ∧ ¬waiting onset 1 2 := by
  exact ⟨.inl rfl,⟨Nat.le_refl _,fun i a b q => by omega⟩,
    fun p => p.2 0 (by decide) (by decide) (.inl rfl),.inr rfl,
    fun p => p.2 2 (by decide) (by decide) (.inr rfl)⟩

/-- 原支与三份另取的文本。明确“未传”“未痉”才进入相应条件。
    把没有记载当作阴性会使其中两项误触发。 -/
theorem early_rows :
    JGCore.check JG01B.branches[5] ["适中经络","未流传脏腑"] ∧
    ¬JGCore.check JG01B.branches[5] ["适中经络"] ∧
    JG01B.branches[5].conclusion = "即医治之" ∧
    SH05A.readings[16].groups = [["太阳病"],["欲作再经"]] ∧
    SHCore.fires SH05A.readings[16] SHCore.firstOnly ∧
    WBCore.answers WB06B.paths[21] ["已感外邪","未痉","知所感之邪"] = ["先治其因"] ∧
    WBCore.answers WB06B.paths[21] ["已感外邪","知所感之邪"] = [] ∧
    WBCore.answers WB01B.paths[16] ["太阴温病","气血两燔"] = ["玉女煎去牛膝加元参"] ∧
    WBCore.answers WB06B.paths[24] ["内伤饮食痉"] = ["必先吐泻"] ∧
    WBCore.answers WB06B.paths[24] ["吐泻"] = [] := by decide

/-- “见赤色”是有阳性资料的防治窗口。不能先规定未病时无任何先兆。 -/
theorem red_sign :
    (∀ m, SWCore.Valid SW31.rules
      [⟨.context,"热病"⟩,⟨.stage,"病未发"⟩,⟨.sign,"见赤色"⟩] m → m ⟨.advice,"刺之"⟩) ∧
    SWCore.OpenAt SW31.rules [⟨.context,"热病"⟩,⟨.stage,"病未发"⟩] ⟨.advice,"刺之"⟩ :=
  SW31.red

theorem attributed :
    (13,"预期","五臟未虛，六腑未竭，血脈未亂，精神未散","服藥必活") ∈ BC000.rules ∧
    (13,"预期","若病已成","可得半愈") ∈ BC000.rules ∧
    (∃ r ∈ JG04.branches, r.needs = ["蜀漆散","未发前"]) := by decide

/-- 强读对照。固定序录中四项“未”和服药后存活，把结局观察窗另行固定。
    true 表示已服，false 为对照，响应为观察窗内死亡。 -/
def survival (r : Response Bool) :=
  Liver.Initial r ∧ Law r ∧ ∀ u, u 0 = true → ¬r ⟨u,1⟩

theorem strong_not_causal :
    Underdetermined survival (fun r => r ⟨fun _ => false,1⟩) ∧
    Forced survival (fun r => ¬r ⟨fun _ => true,1⟩) := by
  let r : Response Bool := fun x => 0 < x.time ∧ x.plan 0 = false
  have h : survival r := by
    refine ⟨fun _ k => Nat.lt_irrefl _ k.1,?_,fun u e k =>
      (by decide : true ≠ false) (e.symm.trans k.2)⟩
    rintro _ _ k ⟨p,q⟩
    exact ⟨Nat.lt_of_lt_of_le p k.1,(k.2 _ p).symm.trans q⟩
  have zero : survival (fun _ => False) := ⟨fun _ => id,fun _ _ _ => id,fun _ _ => id⟩
  exact ⟨⟨⟨_,h,Nat.lt_succ_self _,rfl⟩,_,zero,id⟩,⟨_,h⟩,fun _ k => k.2.2 _ rfl⟩

end Check

namespace Common
open Prevention

/-- 试把“截至当前曾及脾”和“截至当前春季曾病温”压到同一二值响应。
    这里只比较对齐后的预定步数与受试安排，不主张病类、处置、季节相同。 -/
def Shared (e : Prop) (c s : Spring.Series A) (j : JinAdvice) (carry sameAction : Prop)
    (r : Response A) :=
  (∃ h, Liver.FamilyAt j carry sameAction h ∧ Liver.project h = r) ∧
  ∃ k, Spring.Family e c s k ∧ Spring.ever (Spring.project k) = r

theorem joint_iff (a : A) (e : Prop) (c s : Spring.Series A) (ps : Spring.Past s)
    (valid : ∀ u w, c u w → s u w → e) (j : JinAdvice) (q f : Prop) (r : Response A) :
    Shared e c s j q f r ↔ Liver.Advice j q f ∧ Spring.Accumulated e c s r := by
  constructor
  · rintro ⟨h,k⟩
    exact ⟨((Liver.exact_advice a j q f r).mpr h).1,
      (Spring.cumulative_exact e c s ps valid r).mpr k⟩
  · rintro ⟨adv,k⟩
    exact ⟨(Liver.exact_advice a j q f r).mp ⟨adv,k.1,k.2.1⟩,
      (Spring.cumulative_exact e c s ps valid r).mp k⟩

/-- 共同实例存在的精确条件，允许重复干预和无限多个冬季。 -/
theorem exists_iff (a : A) (e : Prop) (c s : Spring.Series A)
    (pc : Spring.Past c) (ps : Spring.Past s) (j : JinAdvice) (q f : Prop) :
    Possible (Shared e c s j q f) ↔ Liver.Advice j q f ∧ (∀ u w, c u w → s u w → e) := by
  constructor
  · rintro ⟨r,h,k,ok,_⟩
    exact ⟨((Liver.exact_advice a j q f r).mpr h).1,(Spring.family_iff _ _ _ pc ps).mp ⟨k,ok⟩⟩
  · rintro ⟨adv,valid⟩
    obtain ⟨k,ok⟩ := (Spring.family_iff _ _ _ pc ps).mpr valid
    exact ⟨_,(joint_iff a e c s ps valid j q f _).mpr ⟨adv,
      (Spring.cumulative_exact e c s ps valid _).mpr ⟨k,ok,rfl⟩⟩⟩

/-- 允许恢复每一个原有肝脾响应时，连一条路径的一次藏精或冬伤也会阻断
    这项强同值假说。无症状目标和恰在次春首次出现的目标分别检验两类条件。 -/
theorem lossless_iff (e : Prop) (c s : Spring.Series A) :
    (∀ r : Response A, Liver.Initial r → Law r → Spring.Accumulated e c s r) ↔
      (∀ u w, ¬s u w ∧ ¬c u w) := by
  constructor
  · intro all u w
    let hit : Response A := fun x => w < x.time
    have a := all hit (fun _ => Nat.not_lt_zero _) (fun _ _ k y => Nat.lt_of_lt_of_le y k.1)
    have off : ¬s u w := fun p =>
      Nat.lt_irrefl _ (a.2.2.2 u w p (Nat.lt_succ_self w))
    have z := all (fun _ => False) (fun _ => id) (fun _ _ _ => id)
    exact ⟨off,fun p => z.2.2.1 u w p (fun _ => off)⟩
  · intro no r i k
    exact ⟨i,k,fun u w p => ((no u w).2 p).elim,fun u w p => ((no u w).1 p).elim⟩

end Common

namespace Check
open Studies

/-- 独立留出的疟病两次不差。保留两个预断和最后一支的可达性。
    当与实际等同的强读在任一预断上成立，都会排除这份病史。 -/
def review (firmFirst firmNext fifteenth monthEnd : Prop) :=
  let g := ["疟","一日发","十五日不差","月尽不差"]
  let p := JGCore.Supports JG04.branches g "当十五日愈"
  let q := JGCore.Supports JG04.branches g "当月尽解"
  ¬fifteenth ∧ ¬monthEnd ∧ p ∧ q ∧ JGCore.Supports JG04.branches g "疟母，宜鳖甲煎丸" ∧
  (firmFirst → p → fifteenth) ∧ (firmNext → q → monthEnd)

theorem failed_forecasts (a b : Prop) :
    (∃ x y, review a b x y) ↔ ¬a ∧ ¬b := by
  constructor
  · rintro ⟨x,y,f,m,p,q,_,u,v⟩
    exact ⟨fun k => f (u k p),fun k => m (v k q)⟩
  · rintro ⟨n,m⟩
    refine ⟨False,False,id,id,?_,?_,?_,fun h => (n h).elim,fun h => (m h).elim⟩
    all_goals apply (JGCore.exact_support _ _ _).mp <;> decide

end Check

namespace Five
open Studies Prevention

/-- 每一项只沿所胜方向取“当传”的目标。原表给出了来者、受病者和当传者，
    末位另载时令。没有用病名预填实际受邪。 -/
theorem held_out :
    NJ53.entries.map (List.take 3) =
      [["肺","肝","脾"],["肾","心","肺"],["肝","脾","肾"],["心","肺","肝"],["脾","肾","心"]] ∧
    NJ53.entries.all (fun r => NJ53.walk NJ53.overcomes (r.headD "") 2 == r.take 3) ∧
    NJ53.entries.all (fun r => NJ53.walk NJ53.nourishes (r.headD "") 2 != r.take 3) ∧
    NJCore.applyTable NJ53.blocked ["来传","当传者适王不受","欲还","来者不受"] = ["留结为积"] ∧
    NJCore.applyTable NJ53.blocked ["来传","当传者适王不受","欲还"] = [] := by decide

/-- 肥气例。把“季夏适王”对应到这一诊的脾旺例外是附加假设。
    sameWindow 再指向同一病邪、同一受事和同一随访窗。只有在此范围内把“不受”
    译成该次没有入脾，其他时间和其他干预路径仍然开放。 -/
def Combined (u : Nat → Liver.Act) (carry sameAction certain sameWindow : Prop)
    (h : (Nat → Liver.Act) → History Bool) :=
  (∃ j, Prevention.Exception j ∧ Liver.FamilyAt j carry sameAction h) ∧
  (certain → (h u).expects true .liver .spleen 1 2 → Liver.project h ⟨u,1⟩) ∧
  (sameWindow → ¬Liver.project h ⟨u,1⟩)

theorem coexist (u : Nat → Liver.Act) (c s p w : Prop) :
    Possible (Combined u c s p w) ↔ ¬(c ∧ s) ∧ ¬(p ∧ w) := by
  constructor
  · rintro ⟨h,⟨j,e,r⟩,f,n⟩
    obtain ⟨g,_,b,x,y⟩ := (Liver.separate_advice none _ _ _ _).mp r
    exact ⟨fun a => b e (y a.2 (x a.1 nanjing_model.2.1)),
      fun k => n k.2 (f k.1 (g.1 u).2)⟩
  · rintro ⟨act,future⟩
    let j : JinAdvice := ⟨True,True,True,fun a => a = fortifySpleen ∧ c⟩
    have e : Prevention.Exception j := ⟨trivial,trivial,trivial⟩
    have no : supplementSpleen ≠ fortifySpleen := by decide
    have adv : Liver.Advice j c s := ⟨fun k => (k e).elim,fun _ y => no y.1,
      fun a _ => ⟨rfl,a⟩,fun b z => (act ⟨z.2,b⟩).elim⟩
    obtain ⟨h,k,r⟩ := (Liver.exact_advice none j c s _).mp
      ⟨adv,Liver.first_law (fun _ => p)⟩
    refine ⟨h,⟨j,e,k⟩,?_,?_⟩
    · rw [r]
      exact fun a _ => ⟨Nat.lt_succ_self 0,a⟩
    · rw [r]
      exact fun b y => future ⟨y.2,b⟩

/-- 该路未传和发生另一种不利后果可以同在。
    “未受”只足以保护指定目标，不能替换成没有任何不利结局。 -/
theorem adverse (u : Nat → Liver.Act) :
    ∃ h, Combined u True False False True h ∧ ¬Liver.project h ⟨u,1⟩ ∧
      "留结为积" ∈ NJCore.applyTable NJ53.blocked ["来传","当传者适王不受","欲还","来者不受"] := by
  obtain ⟨h,k⟩ := (coexist u True False False True).mpr (by simp)
  exact ⟨h,k,k.2.2 trivial,by decide⟩

end Five
end MedicalHarness.Unified.PreventionTransfer
