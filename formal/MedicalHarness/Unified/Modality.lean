import MedicalHarness.Unified.Core
import MedicalHarness.Global.Interpretation.ActionDomains
import MedicalHarness.Global.Moisture
import MedicalHarness.Studies.X16

/-! 分开一般指征、宜、可、要求、禁止、实施、预断与所见。
    复用行动实参、四种处置关系、传脾病程和湿家转述。 -/
namespace MedicalHarness.Unified.Modality
open Global Global.Interpretation Global.Interpretation.ActionDomains
open Global.Interpretation.Regions

/-- X 为已定实参的行动。Y 为带受事、时点等信息的定位或结果命题。
    实施者若有关，连同方法存入 Action.method。 -/
structure World (X Y : Type) extends ActionDomains.Norms X where
  indication : X → Prop
  required : X → Prop
  forecast : Y → Prop
  holds : Y → Prop

variable {X Y : Type}

/-- 仅当采用相应的最终语气，禁令才排斥同次的宜、可或要求。 -/
def RespectsAt (adv perm req : Prop) (m : World X Y) :=
  Excludes m.toNorms adv perm ∧ (req → Disjoint m.required m.ban)

/-- 在固定的正面要求上，给所有实施和结果记录留出自由度。
    未另加兑现、遵嘱等关系时，任何记录都可以扩充同一份规范。 -/
theorem free_history (m : World X Y) {adv perm req : Prop} (h : RespectsAt adv perm req m)
    (did : X → Prop) (results : Y → Prop) :
    RespectsAt adv perm req { m with done := did, holds := results } := h

section Sweat

/-- 一条共用读法。由指征进入最终许可、由宜方进入法许可是两条独立路径。 -/
structure Reading where
  settle : Prop
  viaFormula : Prop
  exclusive : Prop

/-- 两条的前件分别落实到 a、b，f 为第一条所荐的方。
    这里把“病在表”保留在结果域中的当前判断上。 -/
def Sweat (r : Reading) (a b f : X) (external : Y) (pulse dry : Prop) (m : World X Y) :=
  (pulse → m.holds external ∧ m.indication a ∧ m.advice f) ∧
  (dry → m.ban b) ∧
  (r.settle → m.indication a → m.permit a) ∧
  (r.viaFormula → m.advice f → m.permit a) ∧
  RespectsAt False r.exclusive False m

def Blocked (r : Reading) (a b : X) (pulse dry : Prop) :=
  pulse ∧ dry ∧ a = b ∧ r.exclusive ∧ (r.settle ∨ r.viaFormula)

/-- 两路中任一生效即可。每个模型都须满足的结果不依赖求解器、出处或实现。 -/
theorem obstruct {r : Reading} {a b f : X} {e : Y} {p d : Prop}
    (bad : Blocked r a b p d) : ¬Possible (Sweat r a b f e p d) := by
  rintro ⟨m,l,h,u,v,ok⟩
  obtain ⟨hp,hd,rfl,sep,path⟩ := bad
  exact ok.1.2 sep a (path.elim (fun i => u i (l hp).2.1)
    (fun i => v i (l hp).2.2)) (h hd)

/-- 任意保留条件的见证。da 是任给的实际实施记录。 -/
def leastSweat (r : Reading) (a b f : X) (e : Y) (p d : Prop) (da : X → Prop) : World X Y where
  advice := Requires f p
  permit := Requires a (p ∧ (r.settle ∨ r.viaFormula))
  ban := Requires b d
  done := da
  indication := Requires a p
  required := fun _ => False
  holds := Requires e p
  forecast := fun _ => False

theorem sweat_extension {r : Reading} {a b : X} (f : X) (e : Y) {p d : Prop}
    (ok : ¬Blocked r a b p d) (da : X → Prop) :
    Sweat r a b f e p d (leastSweat r a b f e p d da) := by
  refine ⟨fun h => ⟨⟨h,rfl⟩,⟨h,rfl⟩,h,rfl⟩,fun h => ⟨h,rfl⟩,
    fun s h => ⟨⟨h.1,.inl s⟩,rfl⟩,fun s h => ⟨⟨h.1,.inr s⟩,rfl⟩,
    ⟨False.elim,?_⟩,False.elim⟩
  exact fun s _ h k => ok ⟨h.1.1,k.1,h.2.symm.trans k.2,s,h.1.2⟩

theorem sweat_iff (r : Reading) (a b f : X) (e : Y) (p d : Prop) :
    Possible (Sweat r a b f e p d) ↔ ¬Blocked r a b p d :=
  ⟨fun m bad => obstruct bad m,fun h => ⟨_,sweat_extension f e h (fun _ => False)⟩⟩

/-- 范围 D 可以无限。行动对齐和语气固定，不按病例挑选。相容的所有 D 都包含
    在右边给出的范围内，且该范围本身有同一构造的联合见证。 -/
theorem greatest_domain {S : Type} (D : S → Prop) (r : Reading)
    (a b f : S → X) (e : S → Y) (p d : S → Prop) :
    (∃ v : S → World X Y, ∀ s, D s → Sweat r (a s) (b s) (f s) (e s) (p s) (d s) (v s)) ↔
      Included D (fun s => ¬Blocked r (a s) (b s) (p s) (d s)) := by
  -- 独立病例只共用 r，给证域以外不要求任何结果。
  rw [Unified.Core.fixed (fun s v => D s →
    Sweat r (a s) (b s) (f s) (e s) (p s) (d s) v)]
  refine ⟨fun all s k bad => ?_,fun h s => ?_⟩
  · obtain ⟨v,hv⟩ := all s
    exact obstruct bad ⟨v,hv k⟩
  · exact ⟨leastSweat r (a s) (b s) (f s) (e s) (p s) (d s) (fun _ => False),
      fun k => sweat_extension _ _ (h s k) _⟩

/-- 不要求候选内部使用本章的类型。只要有从模型到这几种判断的保真投影，
    就能排除整类候选。甚至不必要求“病在表”或方的翻译。 -/
theorem all_translations {C S H : Type} (fit : C → S → H → Prop)
    (s : S) (visit : C → H → X) (v : C → H → ActionDomains.Norms X)
    (pos : ∀ c h, fit c s h → (v c h).permit (visit c h))
    (neg : ∀ c h, fit c s h → (v c h).ban (visit c h))
    (norm : ∀ c h, fit c s h → Disjoint (v c h).permit (v c h).ban) :
    (∀ c, ¬Possible (fit c s)) ∧
    (∀ D, D s → ¬Uniform D fit) ∧
    (∀ T : C → Prop, (∀ c, T c → Possible (fit c s)) → ¬Possible T) := by
  have none : ∀ c, ¬Possible (fit c s) :=
    fun c ⟨h,k⟩ => norm c h k _ (pos c h k) (neg c h k)
  exact ⟨none,fun _ hs ⟨c,w⟩ => none c (w s hs),fun _ need ⟨c,t⟩ => none c (need c t)⟩

/-- 一般指征方案仍保留病在表、宜方、禁令，排斥的是同一法的最终许可。
    禁令不能决定是否实际实施。 -/
theorem layered (a f : X) (e : Y) :
    let T := Sweat ⟨False,False,True⟩ a a f e True True
    Forced T (fun m => m.holds e ∧ m.indication a ∧ m.advice f ∧ m.ban a ∧ ¬m.permit a)
    ∧ Underdetermined T (fun m => m.done a) := by
  have h : ¬Blocked ⟨False,False,True⟩ a a True True := by simp [Blocked]
  have yes := sweat_extension f e h (fun _ => True)
  have no := sweat_extension f e h (fun _ => False)
  exact ⟨⟨⟨_,yes⟩,fun m k => ⟨(k.1 trivial).1,(k.1 trivial).2.1,(k.1 trivial).2.2,
    k.2.1 trivial,fun pos => k.2.2.2.2.1.2 trivial a pos (k.2.1 trivial)⟩⟩,
    ⟨_,yes,trivial⟩,⟨_,no,id⟩⟩

end Sweat

namespace Core

/-- 51 为整条同一前件的合取后件，83 为禁令。两条许可路径各自作开关。
    行动的病程、发作和诊号固定为本人的第一份记录，决定序号与方法可另给。 -/
inductive Item
  | pulse | dry | rule51 | rule83 | patient | decision | method | exclusive | direct | formula
  deriving DecidableEq

abbrev Act := Action String Unit Nat

def act (person decision method : Nat) : Act :=
  ⟨⟨⟨⟨person,0⟩,0⟩,0⟩,decision,0,"發汗",(),method⟩

def recipe : Act := { act 0 0 0 with operation := "麻黃湯" }

theorem aligned_iff (i j k : Nat) :
    act 0 0 0 = act i j k ↔ i = 0 ∧ j = 0 ∧ k = 0 := by
  simp [act,eq_comm]

/-- 保留一项只要求它成立；撤项不要求它为假。 -/
def Feasible (K : Item → Prop) :=
  ∃ (i j k : Nat) (p d : Prop) (m : World Act Unit),
    (K .patient → i = 0) ∧ (K .decision → j = 0) ∧ (K .method → k = 0) ∧
    (K .pulse → p) ∧ (K .dry → d) ∧
    Sweat ⟨K .direct,K .formula,K .exclusive⟩ (act 0 0 0) (act i j k) recipe ()
      (K .rule51 ∧ p) (K .rule83 ∧ d) m

def core (via : Bool) : Item → Prop
  | .direct => via = false
  | .formula => via = true
  | _ => True

def Shared (K : Item → Prop) :=
  K .pulse ∧ K .dry ∧ K .rule51 ∧ K .rule83 ∧ K .patient ∧ K .decision ∧
    K .method ∧ K .exclusive

theorem covered (K : Item → Prop) :
    (∃ v, Included (core v) K) ↔ Shared K ∧ (K .direct ∨ K .formula) := by
  constructor
  · rintro ⟨v,h⟩
    refine ⟨⟨h .pulse trivial,h .dry trivial,h .rule51 trivial,h .rule83 trivial,
      h .patient trivial,h .decision trivial,h .method trivial,h .exclusive trivial⟩,?_⟩
    cases v
    · exact .inl (h .direct rfl)
    · exact .inr (h .formula rfl)
  · rintro ⟨⟨a,b,c,d,e,f,g,h⟩,u|v⟩
    · refine ⟨false,?_⟩
      intro i; cases i <;> simp [core, *]
    · refine ⟨true,?_⟩
      intro i; cases i <;> simp [core, *]

/-- 完备性同时包括两个路径之一与两者都开的情形。 -/
theorem cores_iff (K : Item → Prop) :
    Feasible K ↔ ¬∃ v, Included (core v) K := by
  classical
  rw [covered]
  constructor
  · rintro ⟨i,j,k,p,d,m,a,b,c,u,v,h⟩ ⟨⟨x,y,z,w,q,r,s,t⟩,path⟩
    exact obstruct ⟨⟨z,u x⟩,⟨w,v y⟩,(aligned_iff i j k).mpr ⟨a q,b r,c s⟩,t,path⟩ ⟨m,h⟩
  · intro ok
    let n := fun x : Item => if K x then 0 else 1
    have nz (x) : n x = 0 ↔ K x := by simp [n]
    refine ⟨n .patient,n .decision,n .method,K .pulse,K .dry,_,(nz _).mpr,(nz _).mpr,
      (nz _).mpr,id,id,sweat_extension _ _ ?_ (fun _ => False)⟩
    rintro ⟨⟨l,p⟩,⟨r,d⟩,same,sep,path⟩
    obtain ⟨a,b,c⟩ := (aligned_iff _ _ _).mp same
    exact ok ⟨⟨p,d,l,r,(nz _).mp a,(nz _).mp b,(nz _).mp c,sep⟩,path⟩

theorem minimal (v : Bool) :
    ¬Feasible (core v) ∧ ∀ i, core v i → Feasible (fun j => core v j ∧ j ≠ i) := by
  refine ⟨fun h => (cores_iff _).mp h ⟨v,fun _ => id⟩,?_⟩
  intro i member
  apply (cores_iff _).mpr
  rintro ⟨u,h⟩
  have same : u = v := by
    cases u
    · exact Eq.symm (h .direct rfl).1
    · exact Eq.symm (h .formula rfl).1
  subst u
  exact (h i member).2 rfl

/-- 两种互不包含的极大保留方案。保留所有共享项时只能一并放开两条许可桥。
    任一共享项可以单独撤去。下式刻画两类方案对所有可行子集的覆盖。 -/
theorem frontier (K : Item → Prop) :
    Feasible K ↔ (∃ i, core false i ∧ core true i ∧ ¬K i) ∨
      (¬K .direct ∧ ¬K .formula) := by
  classical
  rw [cores_iff, covered]
  constructor
  · intro h
    by_cases g : Shared K
    · exact .inr ⟨fun a => h ⟨g,.inl a⟩,fun a => h ⟨g,.inr a⟩⟩
    left
    apply Classical.byContradiction
    intro none
    have all (i) (a : core false i) (b : core true i) : K i :=
      Classical.byContradiction fun n => none ⟨i,a,b,n⟩
    exact g ⟨all .pulse trivial trivial,all .dry trivial trivial,all .rule51 trivial trivial,
      all .rule83 trivial trivial,all .patient trivial trivial,all .decision trivial trivial,
      all .method trivial trivial,all .exclusive trivial trivial⟩
  · rintro (⟨i,c,d,n⟩|⟨n,m⟩) ⟨⟨a,b,e,f,g,h,j,k⟩,p⟩
    · cases i <;> simp_all [core]
    · exact p.elim n m

end Core

section JointRecords

/-- 同一决定被分记在多份材料时，不许各自补出相反的结论。
    只有在同一次给方指向同一法的前提下才可统一使用由方到法的路径。 -/
theorem shared_records {S : Type} (D : S → Prop) (r : Reading)
    (a b f : S → X) (e : S → Y) (p d : S → Prop)
    (link : r.viaFormula → ∀ i j, D i → D j → f i = f j → a i = a j) :
    (∃ m : World X Y, ∀ i, D i → Sweat r (a i) (b i) (f i) (e i) (p i) (d i) m) ↔
      ∀ i j, D i → D j → ¬Blocked r (a i) (b j) (p i) (d j) := by
  constructor
  · rintro ⟨m,h⟩ i j di dj
    obtain ⟨l,_,u,v,ok⟩ := h i di
    exact fun bad => obstruct bad ⟨m,l,(h j dj).2.1,u,v,ok⟩
  · intro safe
    -- 每个结论按自己的实参取像。指征和宜方同源，禁令可以来自另一份记录。
    let pos := fun i => D i ∧ p i
    let seed := Unified.Core.image pos a
    let m : World X Y := {
      advice := Unified.Core.image pos f
      permit := fun x => seed x ∧ (r.settle ∨ r.viaFormula)
      ban := Unified.Core.image (fun i => D i ∧ d i) b
      done := fun _ => False
      indication := seed
      required := fun _ => False
      forecast := fun _ => False
      holds := Unified.Core.image pos e }
    refine ⟨m,?_⟩
    intro i di
    refine ⟨fun pi => ⟨⟨i,⟨di,pi⟩,rfl⟩,⟨i,⟨di,pi⟩,rfl⟩,i,⟨di,pi⟩,rfl⟩,
      fun hi => ⟨i,⟨di,hi⟩,rfl⟩,fun k x => ⟨x,.inl k⟩,?_,⟨False.elim,?_⟩,False.elim⟩
    · rintro k ⟨j,⟨dj,pj⟩,same⟩
      exact ⟨⟨j,⟨dj,pj⟩,link k j i dj di same⟩,.inr k⟩
    · rintro ex x ⟨⟨j,⟨dj,pj⟩,eq⟩,path⟩ ⟨k,⟨dk,hk⟩,ek⟩
      exact safe j k dj dk ⟨pj,hk,eq.trans ek.symm,ex,path⟩

/-- 同一次决定拆成两份报告时，两份各有见证，合并无解。
    因而独立记录的最大域结论不能原样套用。 -/
theorem split_information (a f : X) (e : Y) :
    let T := fun i : Bool => Sweat ⟨True,False,True⟩ a a f e (i = true) (i = false)
    (∀ i, Possible (T i)) ∧ ¬∃ m, ∀ i, T i m := by
  constructor
  · intro i
    apply (sweat_iff _ _ _ _ _ _ _).mpr
    cases i <;> simp [Blocked]
  · rintro ⟨m,h⟩
    exact (h true).2.2.2.2.1.2 trivial a
      ((h true).2.2.1 trivial ((h true).1 rfl).2.1) ((h false).2.1 rfl)

end JointRecords

namespace Wet
open Global.Moisture

/-- 只在《金匮》该条所指的本次决定中比较。汗法、火攻、与方三者分开。
    由方许可转成法许可为另一个显式假设，原转述的采信和兼寒范围不变。 -/
def Rules (s : Setting) (bridge : Prop) (sweat fire recipe : X)
    (w : Moisture.World) (m : Modality.World X Unit) :=
  TheoryAt s w ∧
  (w.advised ↔ m.advice sweat) ∧
  (w.fireBan ↔ m.ban fire) ∧
  (s.wet ∧ w.appliedBan ↔ m.ban sweat) ∧
  (w.actual ↔ m.done sweat) ∧
  (s.wet ∧ s.painful → m.permit recipe) ∧
  (bridge → m.permit recipe → m.permit sweat) ∧
  (s.wet → w.appliedBan → w.actual → m.forecast ()) ∧
  RespectsAt s.exclusive True False m

def tightened (s : Setting) (bridge : Prop) : Setting :=
  { s with exclusive := s.exclusive ∨ bridge }

/-- 在既有转述读法上增加“可与方”分量。宜禁相斥或由方许可转为法许可，
    任一即可闭合冲突；火攻的禁令不能自行转成汗禁。 -/
theorem wet_iff (s : Setting) (bridge : Prop) (a b f : X)
    (ab : a ≠ b) (af : a ≠ f) (bf : b ≠ f) (actual result : Prop) :
    (∃ w m, Rules s bridge a b f w m ∧ (m.done a ↔ actual) ∧ (m.holds () ↔ result)) ↔
      ¬clash (tightened s bridge) := by
  constructor
  · rintro ⟨w,m,⟨⟨r,c,j,h,x⟩,_,_,ban,_,permit,tr,_,n⟩,_⟩
    rintro ⟨wet,pain,d,e,g,k,old|new,l⟩
    · exact x old (j ⟨wet,pain⟩).1 (h ⟨r,d,e,g,k,fun u => c (l u)⟩)
    · exact n.1.2 trivial a (tr new (permit ⟨wet,pain⟩))
        (ban.mp ⟨wet,h ⟨r,d,e,g,k,fun u => c (l u)⟩⟩)
  · intro safe
    let t := tightened s bridge
    let w := sample t actual
    obtain ⟨r,c,j,h,x⟩ := model safe actual
    let m : Modality.World X Unit := {
      advice := Requires a w.advised
      permit := fun y => (s.wet ∧ s.painful) ∧ (y = f ∨ (bridge ∧ y = a))
      ban := fun y => (w.fireBan ∧ y = b) ∨ ((s.wet ∧ w.appliedBan) ∧ y = a)
      done := Requires a actual
      indication := fun _ => False
      required := fun _ => False
      forecast := fun _ => s.wet ∧ w.appliedBan ∧ w.actual
      holds := fun _ => result }
    refine ⟨w,m,⟨⟨r,c,j,h,fun old => x (.inl old)⟩,
      ⟨fun u => ⟨u,rfl⟩,And.left⟩,?_,?_,⟨fun u => ⟨u,rfl⟩,And.left⟩,
      fun u => ⟨u,.inl rfl⟩,fun k u => ⟨u.1,.inr ⟨k,rfl⟩⟩,
      fun q z l => ⟨q,z,l⟩,⟨?_,?_⟩,False.elim⟩,⟨And.left,fun u => ⟨u,rfl⟩⟩,Iff.rfl⟩
    · exact ⟨fun u => .inl ⟨u,rfl⟩,fun u => u.elim And.left fun k => (ab k.2.symm).elim⟩
    · exact ⟨fun u => .inr ⟨u,rfl⟩,fun u => u.elim (fun k => (ab k.2).elim) And.left⟩
    · rintro old y ⟨u,rfl⟩ (⟨_,no⟩|⟨k,_⟩)
      · exact ab no
      · exact x (.inl old) u k.2
    · rintro _ y ⟨u,rfl|⟨k,rfl⟩⟩ (⟨_,no⟩|⟨v,z⟩)
      · exact bf no.symm
      · exact af z.symm
      · exact ab no
      · exact x (.inr k) (j u).1 v.2

end Wet

namespace Liver
open Prevention Studies.Conflict

/-- 沿用《难经》假例，病种 true、时刻 1。同一防治目的与肝传脾预期已给。
    这里试读“当先”为要求，“故先”为建议，两者都未断言已经实施。
    先后以预期受邪为参照，防治决定在时刻 1。 -/
def Rules (h : History Bool) (j : JinAdvice) (m : World Instruction Nat) :=
  Nanjing h true 1 nan ∧ Jingui h true 1 j ∧
  (m.advice fortifySpleenQi ↔ nan.fortifyQi) ∧
  (m.advice fortifySpleen ↔ j.fortify) ∧
  (m.advice supplementSpleen ↔ j.supplement) ∧
  (¬Prevention.Exception j → m.required fortifySpleen) ∧
  (m.required fortifySpleen → m.advice fortifySpleen) ∧
  (Prevention.Exception j → m.ban supplementSpleen) ∧
  (∀ t, m.forecast t ↔ 1 < t ∧ h.expects true .liver .spleen 1 t) ∧
  (∀ t, m.holds t ↔ h.ill true .spleen t) ∧
  RespectsAt True True True m

/-- 允许任意给出实施情况，见证仍保留旧题全部前提。 -/
def lift (h : History Bool) (j : JinAdvice) (done : Instruction → Prop) :
    World Instruction Nat where
  advice := fun a => a = fortifySpleenQi ∨ j.recommends a
  permit := fun _ => False
  ban := Requires supplementSpleen (Prevention.Exception j)
  done := done
  indication := fun _ => False
  required := Requires fortifySpleen (¬Prevention.Exception j)
  forecast := fun t => 1 < t ∧ h.expects true .liver .spleen 1 t
  holds := h.ill true .spleen

theorem restored (h : History Bool) (j : JinAdvice) (done : Instruction → Prop) :
    Rules h j (lift h j done) ↔ Nanjing h true 1 nan ∧ Jingui h true 1 j := by
  constructor
  · exact fun r => ⟨r.1,r.2.1⟩
  · rintro ⟨n,g⟩
    have diff : fortifySpleen ≠ fortifySpleenQi := by decide
    have other : supplementSpleen ≠ fortifySpleenQi := by decide
    refine ⟨n,g,⟨fun _ => n.2.1,fun _ => .inl rfl⟩,
      ⟨fun e => e.elim (fun u => (diff u).elim) id,Or.inr⟩,
      ⟨fun e => e.elim (fun u => (other u).elim) id,Or.inr⟩,
      fun k => ⟨k,rfl⟩,fun k => .inr (g.2.1 k.1),fun k => ⟨k,rfl⟩,
      fun _ => Iff.rfl,fun _ => Iff.rfl,⟨?_,fun _ _ k => k.elim⟩,?_⟩
    · rintro _ a e ⟨k,rfl⟩
      exact e.elim other (g.2.2 k)
    · exact fun _ _ e k => e.1 k.1

def links (j : JinAdvice) (m : World Instruction Nat) : Limit → Prop
  | .season => j.seasonApplies
  | .strong => j.spleenStrong
  | .resistant => j.resistant
  | .carry => m.advice fortifySpleenQi → m.advice fortifySpleen
  | .equate => m.advice fortifySpleen → m.advice supplementSpleen

theorem link_iff {h : History Bool} {j : JinAdvice} {m : World Instruction Nat}
    (r : Rules h j m) (i : Limit) : links j m i ↔ conditions j i := by
  obtain ⟨_,_,a,b,c,_⟩ := r
  cases i <;> simp [links,conditions,a,b,c]

/-- 任一保留子集和任一实施记录都与旧五项试验精确对应。没有另加实施义务。 -/
theorem liver_iff (K : Limit → Prop) (done : Instruction → Prop) :
    (∃ j m, Rules liverOnly j m ∧ m.done = done ∧ ∀ i, K i → links j m i) ↔
      ∃ i, ¬ K i := by
  rw [← proper_iff transfer_core]
  constructor
  · rintro ⟨j,m,r,_,k⟩
    exact ⟨j,r.2.1,fun i u => (link_iff r i).mp (k i u)⟩
  · rintro ⟨j,g,k⟩
    have r := (restored liverOnly j done).mpr ⟨nanjing_model,g⟩
    exact ⟨j,_,r,rfl,fun i u => (link_iff r i).mpr (k i u)⟩

/-- 同一建议、同一防治要求与实施记录，后续是否入脾仍可不同。 -/
theorem two_outcomes (done : Instruction → Prop) :
    let m := lift liverOnly ordinary done
    let n := lift laterEntry ordinary done
    Rules liverOnly ordinary m ∧ Rules laterEntry ordinary n ∧
      m.advice = n.advice ∧ m.required = n.required ∧ m.done = n.done ∧
      m.forecast = n.forecast ∧ m.forecast 2 ∧ ¬m.holds 2 ∧ n.holds 2 := by
  obtain ⟨⟨left,_,no⟩,right,_,yes⟩ := forecast_open
  have g := jingui_model.1.1
  exact ⟨(restored _ _ _).mpr ⟨left,g⟩,
    (restored _ _ _).mpr ⟨right,right.1,g.2⟩,rfl,rfl,rfl,rfl,
    ⟨by decide,rfl,rfl,rfl,rfl,rfl⟩,no,yes⟩

end Liver

namespace Fifth
open Studies.WBCore Studies.X16

/-- 当前记录的证据范围由 X16 给定。共同前件只推出禁刺与死候预断。
    结局变量仅指预定的后续观察，未把结局当作处置的因果效果。 -/
def Rules (g : List String) (r : Path) (needle : X) (later : Y) (m : World X Y) :=
  ("不可刺" ∈ answers r g → m.ban needle ∧ m.forecast later) ∧
  RespectsAt True True True m

def witness (g : List String) (r : Path) (needle : X) (later : Y)
    (act outcome : Prop) : World X Y where
  advice := fun _ => False
  permit := fun _ => False
  ban := Requires needle ("不可刺" ∈ answers r g)
  done := Requires needle act
  indication := fun _ => False
  required := fun _ => False
  forecast := Requires later ("不可刺" ∈ answers r g)
  holds := Requires later outcome

theorem open_outcomes (g : List String) (r : Path) (needle : X) (later : Y)
    (act outcome : Prop) :
    let m := witness g r needle later act outcome
    Rules g r needle later m ∧ (m.done needle ↔ act) ∧ (m.holds later ↔ outcome) ∧
      ∀ x, x ≠ needle → ¬m.ban x :=
  ⟨⟨fun h => ⟨⟨h,rfl⟩,h,rfl⟩,⟨fun _ _ h => h.elim,fun _ _ h => h.elim⟩,fun _ _ h => h.elim⟩,
    ⟨And.left,fun h => ⟨h,rfl⟩⟩,⟨And.left,fun h => ⟨h,rfl⟩⟩,fun _ ne k => ne k.2⟩

theorem recover (g : List String) (r : Path) (needle : X) (later : Y) :
    Forced (Rules g r needle later) (fun m => m.ban needle ∧ m.forecast later) ↔
      "不可刺" ∈ answers r g := by
  have h := (open_outcomes g r needle later False False).1
  exact ⟨fun k => (k.2 _ h).1.1,fun x => ⟨⟨_,h⟩,fun _ q => q.1 x⟩⟩

/-- 校读恢复的是这两种模态的整组模型。原引的两个汗候在一致报告内不能齐备。 -/
theorem parallel (g : List String) (needle : X) (later : Y)
    (consistent : "汗大出" ∈ g → "汗不出" ∉ g) :
    (∀ m, Rules g earlier needle later m ↔ Rules g corrected needle later m) ∧
    (Forced (Rules g earlier needle later) (fun m => m.ban needle ∧ m.forecast later) ↔
      "热病" ∈ g ∧ "汗不出" ∈ g ∧ "呕" ∈ g ∧ "下血" ∈ g) ∧
    ¬(Forced (Rules g earlier needle later) (fun m => m.ban needle ∧ m.forecast later) ∧
      Forced (Rules g original needle later) (fun m => m.ban needle ∧ m.forecast later)) := by
  refine ⟨fun _ => Iff.rfl,(recover _ _ _ _).trans (exact_condition g),?_⟩
  rintro ⟨l,r⟩
  have a := (exact_condition g).mp ((recover _ _ _ _).mp l)
  have b := (answers_iff _ _ _).mp ((recover _ _ _ _).mp r)
  exact consistent (b.1 "汗大出" (by decide)) a.2.1

/-- 只增加“凡预断皆兑现”这一额外条件时，才由该路排除相反结局。 -/
theorem realization (needle : X) (later : Y) (force : Prop) :
    (∃ m, Rules corrected.needs corrected needle later m ∧
      (force → m.forecast later → m.holds later) ∧ ¬m.holds later) ↔ ¬force := by
  constructor
  · rintro ⟨m,h,k,n⟩ f
    exact n (k f (h.1 (by decide)).2)
  · intro no
    obtain ⟨h,_,o,_⟩ := open_outcomes corrected.needs corrected needle later False False
    exact ⟨_,h,fun f => (no f).elim,o.mp⟩

end Fifth

/-- 限定直接许可的条件不自动限制宜方。再把由方到法的转用拆成“宜方须获准”
    与“本次所准给方属于这项汗法”。两个动作不能先合并。 -/
def Refined (direct scope authorize belongs : Prop) (a f : X) (e : Y)
    (p d : Prop) (m : World X Y) :=
  Sweat ⟨direct ∧ scope,False,True⟩ a a f e p d m ∧
  (authorize → m.advice f → m.permit f) ∧
  (belongs → m.permit f → m.permit a)

theorem refined_iff (direct scope authorize belongs : Prop) (a f : X) (e : Y)
    (p d : Prop) (diff : a ≠ f) :
    Possible (Refined direct scope authorize belongs a f e p d) ↔
      ¬(p ∧ d ∧ ((direct ∧ scope) ∨ (authorize ∧ belongs))) := by
  constructor
  · rintro ⟨m,⟨l,h,u,_,ok⟩,v,w⟩ ⟨x,y,path⟩
    exact obstruct (r := ⟨direct ∧ scope,authorize ∧ belongs,True⟩)
      (f := f) (e := e) ⟨x,y,rfl,trivial,path⟩ ⟨m,l,h,u,fun z t => w z.2 (v z.1 t),ok⟩
  · intro safe
    let r : Reading := ⟨direct ∧ scope,authorize ∧ belongs,True⟩
    have good : ¬Blocked r a a p d := fun k => safe ⟨k.1,k.2.1,k.2.2.2.2⟩
    let m := leastSweat r a a f e p d (fun _ => False)
    obtain ⟨l,h,u,v,n⟩ := sweat_extension f e good (fun _ => False)
    refine ⟨{ m with permit := fun x => m.permit x ∨ (x = f ∧ p ∧ authorize) },
      ⟨l,h,fun z i => .inl (u z i),False.elim,
       ⟨False.elim,?_⟩,False.elim⟩,fun z q => .inr ⟨rfl,q.1,z⟩,?_⟩
    · rintro _ x (h'|⟨eq,_⟩) b
      · exact n.1.2 trivial x h' b
      · exact diff (b.2.symm.trans eq)
    · rintro z (q|⟨_,x,y⟩)
      · exact (diff q.2.symm).elim
      · exact .inl (v ⟨y,z⟩ ⟨x,rfl⟩)

namespace Core

def Maximal (K : Item → Prop) :=
  Feasible K ∧ ∀ i, ¬K i → ¬Feasible (fun j => K j ∨ j = i)

/-- 撤去任一公共项，或同时撤去两项许可推论。每种再加一项都失败。
    结合 frontier 对任意可行集的覆盖，穷尽按包含关系极大的方案。 -/
theorem maximal_options :
    (∀ i, core false i → core true i → Maximal (fun j => j ≠ i)) ∧
    Maximal (fun j => core false j ∧ core true j) := by
  -- 固定两路推论，仅撤去给定项，所以任一可行方案的子集也可行。
  have down (S T : Item → Prop) (sub : Included S T) (h : Feasible T) : Feasible S :=
    (cores_iff _).mpr fun ⟨v,k⟩ => (cores_iff _).mp h ⟨v,included_trans k sub⟩
  constructor
  · intro i a b
    apply (Unified.Core.maximal_iff Feasible down _).mp
    refine ⟨(frontier _).mpr (.inl ⟨i,a,b,fun h => h rfl⟩),?_⟩
    rintro T sub ok j hj rfl
    exact (cores_iff _).mp ok ⟨false,fun k _ =>
      (Classical.em (k = j)).elim (fun e => e.symm ▸ hj) (sub k)⟩
  · apply (Unified.Core.maximal_iff Feasible down _).mp
    refine ⟨(frontier _).mpr (.inr (by simp [core])),?_⟩
    intro T sub ok i hi
    rcases (frontier T).mp ok with ⟨j,a,b,n⟩ | ⟨d,f⟩
    · exact (n (sub j ⟨a,b⟩)).elim
    · cases i <;> simp_all [core]

end Core

/-- 不给本次禁令，一般指征也没有自动提升为许可或自动变成禁令。 -/
theorem permission_open (a f : X) (e : Y) :
    Underdetermined (Sweat ⟨False,False,True⟩ a a f e True False) (fun m => m.permit a) := by
  have h : ¬Blocked ⟨False,False,True⟩ a a True False := by simp [Blocked]
  let m := leastSweat ⟨False,False,True⟩ a a f e True False (fun _ => False)
  have r := sweat_extension f e h (fun _ => False)
  refine ⟨⟨{m with permit := fun _ => True},⟨r.1,r.2.1,False.elim,False.elim,
    ⟨False.elim,fun _ _ _ k => k.1⟩,False.elim⟩,trivial⟩,⟨_,r,?_⟩⟩
  exact fun k => k.1.2.elim id id

namespace Fifth

/-- 同一条预断不能代替处置要求。明确禁刺排除要求刺，药物禁令仍未定。 -/
theorem forecast_not_duty (a drug : X) (different : drug ≠ a) (later : Y) :
    let T := Fifth.Rules Studies.X16.corrected.needs Studies.X16.corrected a later
    Forced T (fun m => m.forecast later ∧ ¬m.required a) ∧
    Underdetermined T (fun m => m.ban drug) := by
  let r := Studies.X16.corrected
  let m := Fifth.witness r.needs r a later False False
  obtain ⟨h,_,_,n⟩ := Fifth.open_outcomes r.needs r a later False False
  refine ⟨⟨⟨_,h⟩,?_⟩,⟨{m with ban := fun _ => True},?_,trivial⟩,⟨_,h,n drug different⟩⟩
  · intro w k
    obtain ⟨b,q⟩ := k.1 (by decide)
    exact ⟨q,fun req => k.2.2 trivial a req b⟩
  · exact ⟨fun x => ⟨trivial,(h.1 x).2⟩,⟨fun _ _ x => x.elim,fun _ _ x => x.elim⟩,
      fun _ _ x => x.elim⟩

end Fifth
end MedicalHarness.Unified.Modality
