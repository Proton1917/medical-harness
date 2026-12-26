import MedicalHarness.Unified.ActionSequence
import MedicalHarness.Unified.EventClock
import MedicalHarness.Unified.PreventionTransfer
import MedicalHarness.Unified.Trajectories
import MedicalHarness.Studies.JG03
import MedicalHarness.Studies.JG10
import MedicalHarness.Studies.JG12B

/-! 有顺序的事件、未施治和同一过去上的全部未来。每个元素代表一次出现。
    本次用到的医学名称都取自原有分支。体征、操作和记录缺失分开解释。 -/
namespace MedicalHarness.Unified.ClinicalHistory
open MedicalHarness.Global.Interpretation.TemporalDomains
open Trajectories

variable {A I V : Type}

namespace Visits

/-- 截至一次观察，哪些事件串至少按序出现过，哪些单项从未出现。
    指定的时窗起点必须一致。 -/
structure Demand (A : Type) where
  prior : List (List A)
  absent : List A

def Satisfies (h : List A) (v : Demand A) :=
  (∀ w ∈ v.prior, w.Sublist h) ∧ ∀ a ∈ v.absent, a ∉ h

def Route (h : List A) : List (Demand A) → Prop
  | [] => True
  | v :: vs => ∃ u, Satisfies (h ++ u) v ∧ Route (h ++ u) vs

def Clear (h : List A) (vs : List (Demand A)) :=
  ∀ v ∈ vs, ∀ a ∈ v.absent, a ∉ h

/-- 任一处要求出现的事件都不能在本次或后诊从同一既往中被排除。 -/
def Compatible : List (Demand A) → Prop
  | [] => True
  | v :: vs => Clear v.prior.flatten (v :: vs) ∧ Compatible vs

private theorem joined (h u : List A) (vs : List (Demand A)) :
    Clear (h ++ u) vs ↔ Clear h vs ∧ Clear u vs := by
  simp only [Clear,List.mem_append,not_or]
  exact ⟨fun p => ⟨fun v m a n => (p v m a n).1,fun v m a n => (p v m a n).2⟩,
    fun ⟨l,r⟩ v m a n => ⟨l v m a n,r v m a n⟩⟩

/-- 不限重复、各诊之间可以补任意有限事件的精确条件。
    构造时只需把每诊的全部正串依次接上。 -/
theorem route_iff (h : List A) (vs : List (Demand A)) :
    Route h vs ↔ Clear h vs ∧ Compatible vs := by
  induction vs generalizing h with
  | nil => simp [Route,Clear,Compatible]
  | cons v vs ih =>
    rw [Route,Compatible]
    constructor
    · rintro ⟨u,⟨pos,neg⟩,rest⟩
      obtain ⟨later,ok⟩ := (ih _).mp rest
      have free : Clear (h ++ u) (v :: vs) := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | m
        · exact neg
        · exact later _ m
      refine ⟨((joined _ _ _).mp free).1,?_,ok⟩
      intro z hz a ha m
      obtain ⟨w,mw,inw⟩ := List.mem_flatten.mp m
      exact free z hz a ha ((pos _ mw).subset inw)
    · rintro ⟨old,new,ok⟩
      have free := (joined _ _ _).mpr ⟨old,new⟩
      refine ⟨v.prior.flatten,⟨?_,free v List.mem_cons_self⟩,
        (ih _).mpr ⟨fun z hz => free _ (List.mem_cons_of_mem _ hz),ok⟩⟩
      exact fun _ hw => List.sublist_append_of_sublist_right (List.sublist_flatten_of_mem hw)

/-- 诊前明否和在此后实施的相容性。若把两字样同作既往，结论恰在后段
    需要一个此前未作的动作时改变。 -/
theorem two_cuts (prior later : List (List A)) (absent : List A) :
    Route [] [⟨prior,absent⟩,⟨later,[]⟩] ↔ ∀ w ∈ prior, ∀ a ∈ w, a ∉ absent := by
  simp only [route_iff,Compatible,Clear,List.mem_cons,List.not_mem_nil,or_false,
    forall_eq_or_imp,forall_eq,not_false_eq_true,false_implies,implies_true,
    and_true,true_and]
  constructor
  · intro h w hw a m n
    exact h a n (List.mem_flatten.mpr ⟨w,hw,m⟩)
  · intro h a n hm
    obtain ⟨w,hw,m⟩ := List.mem_flatten.mp hm
    exact h w hw a m n

/-- 任意长诊次序列的拼接。必须固定同一中间历史。 -/
theorem cut (h : List A) (us vs : List (Demand A)) :
    Route h (us ++ vs) ↔ ∃ k, Route h us ∧ h.IsPrefix k ∧
      (∀ v ∈ us, ∀ w ∈ v.prior, w.Sublist k) ∧ Route k vs := by
  constructor
  · induction us generalizing h with
    | nil => exact fun r => ⟨h,trivial,List.prefix_rfl,by simp,r⟩
    | cons u us ih =>
      rintro ⟨s,p,r⟩
      obtain ⟨k,t,sub,words,endp⟩ := ih _ r
      refine ⟨k,⟨s,p,t⟩,(List.prefix_append h s).trans sub,?_,endp⟩
      intro v hv w mw
      rcases List.mem_cons.mp hv with rfl | m
      · exact (p.1 _ mw).trans sub.sublist
      exact words _ m _ mw
  · rintro ⟨k,first,pre,words,last⟩
    obtain ⟨cl,ok⟩ := (route_iff h us).mp first
    have later := ((route_iff k vs).mp last).1
    have cross : ∀ v ∈ us, Clear v.prior.flatten vs := by
      intro v hv z hz a ha hm
      obtain ⟨w,hw,m⟩ := List.mem_flatten.mp hm
      exact later z hz a ha ((words v hv w hw).subset m)
    have mix : ∀ (xs : List (Demand A)), Compatible xs →
        (∀ v ∈ xs, Clear v.prior.flatten vs) → Compatible (xs ++ vs) := by
      intro xs
      induction xs with
      | nil => exact fun _ _ => ((route_iff k vs).mp last).2
      | cons u tail ih =>
        rintro ⟨uok,rest⟩ ext
        refine ⟨?_,ih rest (fun v mv => ext _ (List.mem_cons_of_mem _ mv))⟩
        intro v mv
        change v ∈ (u :: tail) ++ vs at mv
        rcases List.mem_append.mp mv with l|r
        · exact uok _ l
        exact ext u List.mem_cons_self v r
    refine (route_iff h _).mpr ⟨?_,mix _ ok cross⟩
    intro v hv a ha m
    rcases List.mem_append.mp hv with l|r
    · exact cl _ l _ ha m
    exact later _ r _ ha (pre.sublist.subset m)

end Visits

namespace Future
open PreventionTransfer
variable [DecidableEq A]

/-- 消去已经出现的最长前段。一次出现至多消去一个位置。 -/
def tick : List A → A → List A
  | [], _ => []
  | a :: t, b => if a = b then t else a :: t

def due (p h : List A) := h.foldl tick p

theorem append (p h u : List A) : due p (h ++ u) = due (due p h) u := List.foldl_append

theorem residual (p h u : List A) : p.Sublist (h ++ u) ↔ (due p h).Sublist u := by
  induction h generalizing p with
  | nil => rfl
  | cons a h ih =>
    rw [List.cons_append]
    change _ ↔ (due (tick p a) h).Sublist u
    rw [← ih]
    cases p with
    | nil => simp [tick]
    | cons b p =>
      by_cases e : b = a
      · subst b
        simp [tick,List.cons_sublist_cons]
      · rw [List.sublist_cons_iff]
        simp [tick,e]

def debt (p : I → List A) (h : List A) := fun i => due (p i) h
def hits (p : I → List A) (h : List A) := fun i (u : List A) => (p i).Sublist (h ++ u)

/-- 所有后续串可精确恢复各项余串。见证可以选为两侧某一余串。 -/
theorem debt_iff (p : I → List A) (h k : List A) : debt p h = debt p k ↔ hits p h = hits p k := by
  constructor
  · intro e
    funext i u
    apply propext
    rw [hits,hits,residual,residual]
    exact iff_of_eq (congrArg (fun w => w.Sublist u) (congrFun e i))
  · intro e
    funext i
    have same (u) : (due (p i) h).Sublist u ↔ (due (p i) k).Sublist u := by
      rw [← residual,← residual]
      exact iff_of_eq (congrFun (congrFun e i) u)
    exact ((same _).mpr (List.Sublist.refl _)).eq_of_length_le
      ((same _).mp (List.Sublist.refl _)).length_le

/-- dflt 只填观察截止以后的位置，不能作为尚未记录动作的补值。 -/
def atEnd (dflt : A) (h : List A) : Cut A :=
  ⟨fun i => h[i]?.getD dflt,h.length⟩

omit [DecidableEq A] in
theorem earlier (dflt : A) (h k : List A) :
    Earlier (atEnd dflt h) (atEnd dflt k) ↔ h.IsPrefix k := by
  rw [List.prefix_iff_getElem]
  constructor
  · rintro ⟨le,same⟩
    refine ⟨le,fun i hi => ?_⟩
    have hk : i < k.length := Nat.lt_of_lt_of_le hi le
    simpa [atEnd,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hk] using same i hi
  · rintro ⟨le,same⟩
    refine ⟨le,fun i hi => ?_⟩
    change i < h.length at hi
    have hk := Nat.lt_of_lt_of_le hi le
    simpa [atEnd,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hk] using same i hi

def extend (dflt : A) (h : List A) (r : Response A) :=
  fun u : List A => r (atEnd dflt (h ++ u))

def profile (dflt : A) (p : I → List A) (d : Data A) (h : List A) :=
  (debt p h,extend dflt h (lower d),extend dflt h (upper d))

/-- 同一个响应规律要给全体后续作答，含无后续时的问题。 -/
def answers (dflt : A) (p : I → List A) (d : Data A) (h : List A)
    (t : (I → List A → Prop) × (List A → Prop)) :=
  t.1 = hits p h ∧ ∃ r, PreventionTransfer.Fits d r ∧ t.2 = extend dflt h r

theorem joint {d : Data A} (ok : Coherent d) (z : A) (p : I → List A) (h : List A) (t) :
    answers z p d h t ↔
    (∀ i u, t.1 i u ↔ (debt p h i).Sublist u) ∧
    (∀ u, extend z h (lower d) u → t.2 u) ∧
    (∀ u, t.2 u → extend z h (upper d) u) ∧
    ∀ u v, List.IsPrefix u v → t.2 u → t.2 v := by
  have left : t.1 = hits p h ↔ ∀ i u, t.1 i u ↔ (debt p h i).Sublist u := by
    simp only [debt,← residual]
    exact ⟨fun e => by rw [e]; exact fun _ _ => Iff.rfl,
      fun f => funext fun i => funext fun u => propext (f i u)⟩
  rw [answers,left]
  apply and_congr_right
  intro _
  have hq := joint_answers ok (fun u => atEnd z (h ++ u)) t.2
  simp only [earlier,List.prefix_append_right_inj] at hq
  refine Iff.trans ?_ hq
  constructor
  · rintro ⟨r,hr,e⟩
    exact ⟨r,hr,by rw [e]; exact fun _ => Iff.rfl⟩
  · rintro ⟨r,hr,e⟩
    exact ⟨r,hr,funext fun u => propext (e u).symm⟩

private theorem compare {d : Data A} (ok : Coherent d) (z : A) (p : I → List A)
    {h k : List A} (e : answers z p d h = answers z p d k) :
    debt p h = debt p k ∧
    (∀ u, extend z k (lower d) u → extend z h (lower d) u) ∧
    (∀ u, extend z h (upper d) u → extend z k (upper d) u) := by
  have test (r) (hr : PreventionTransfer.Fits d r) :
      answers z p d k (hits p h, extend z h r) := by
    rw [← e]
    exact ⟨rfl,r,hr,rfl⟩
  have l := test _ (sharp ok).1
  have r := test _ (sharp ok).2
  exact ⟨(debt_iff _ _ _).mpr l.1,((joint ok z p k _).mp l).2.1,
    ((joint ok z p k _).mp r).2.2.1⟩

/-- 相容的预后资料固定时，恰好保留每个余串及上下界就够了。
    两个界由正反证据生成，不存放某一具体解释的结局。 -/
theorem minimum {d : Data A} (ok : Coherent d) (z : A) (p : I → List A) (h k : List A) :
    profile z p d h = profile z p d k ↔ answers z p d h = answers z p d k := by
  constructor
  · intro e
    have e₁ := congrArg Prod.fst e
    have e₂ := congrArg (fun t => t.2.1) e
    have e₃ := congrArg (fun t => t.2.2) e
    dsimp only [profile] at e₁ e₂ e₃
    funext t
    apply propext
    rw [joint ok,joint ok,e₁,e₂,e₃]
  · intro e
    obtain ⟨a,b,c⟩ := compare ok z p e
    obtain ⟨_,x,y⟩ := compare ok z p e.symm
    exact Prod.ext a (Prod.ext (funext fun u => propext ⟨x u,b u⟩)
      (funext fun u => propext ⟨c u,y u⟩))

theorem advance (z : A) (p : I → List A) (d : Data A) {h k : List A}
    (e : profile z p d h = profile z p d k) (u : List A) :
    profile z p d (h ++ u) = profile z p d (k ++ u) := by
  have a := congrArg Prod.fst e
  have b := congrArg (fun t => t.2.1) e
  have c := congrArg (fun t => t.2.2) e
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun v => ?_) (funext fun v => ?_))
  · change due (p i) (h ++ u) = due (p i) (k ++ u)
    rw [append,append]
    exact congrArg (fun j => due j u) (congrFun a i)
  · simpa only [profile,extend,List.append_assoc] using congrFun b (u ++ v)
  · simpa only [profile,extend,List.append_assoc] using congrFun c (u ++ v)

open ActionSequence.FirstAct

/-- 只把明确的汗下处置送入第90条。其余事件在该项上为空，仍占用原位置。 -/
def first (read : A → Option Bool) (h : List A) := sequence (h.map (single ∘ read))

omit [DecidableEq A] in
theorem first_join (read : A → Option Bool) (h u : List A) :
    first read (h ++ u) = join (first read h) (first read u) := by
  simp only [first,List.map_append,split]

def state (z : A) (p : I → List A) (d : Data A) (read : A → Option Bool) (h : List A) :=
  (first read h,profile z p d h)

def current (z : A) (p : I → List A) (d : Data A) (read : A → Option Bool) (h : List A) :=
  (first read h,(fun i => (p i).Sublist h),lower d (atEnd z h),upper d (atEnd z h))

/-- 这是可以继续录入任一标记的试验。实际可行的处置菜单可以更窄。 -/
def machine (z : A) (p : I → List A) (d : Data A) (read : A → Option Bool) :
    System (List A) A (Summary × (I → Prop) × Prop × Prop) where
  read := current z p d read
  menu _ _ := True
  step h a k := k = h ++ [a]
  legal _ _ _ _ := trivial

theorem update (z : A) (p : I → List A) (d : Data A) (read : A → Option Bool)
    {h k : List A} (e : state z p d read h = state z p d read k) (u : List A) :
    state z p d read (h ++ u) = state z p d read (k ++ u) := by
  refine Prod.ext ?_ (advance _ _ _ (congrArg Prod.snd e) u)
  simp only [state,first_join]
  exact congrArg (fun s => join s (first read u)) (congrArg Prod.fst e)

private theorem state_iff (z : A) (p : I → List A) (d : Data A) (read : A → Option Bool)
    (h k : List A) :
    state z p d read h = state z p d read k ↔
      ∀ u : List A, current z p d read (h ++ u) = current z p d read (k ++ u) := by
  constructor
  · intro e u
    have same := update _ _ _ _ e u
    have a := (debt_iff p (h ++ u) (k ++ u)).mp (congrArg (fun s => s.2.1) same)
    have b := congrArg (fun s => s.2.2.1 []) same
    have c := congrArg (fun s => s.2.2.2 []) same
    have f := congrArg Prod.fst same
    refine Prod.ext f (Prod.ext (funext fun i => ?_) (Prod.ext ?_ ?_))
    · simpa only [hits,List.append_nil] using congrFun (congrFun a i) []
    · simpa only [state,profile,extend,List.append_nil] using b
    · simpa only [state,profile,extend,List.append_nil] using c
  · intro e
    refine Prod.ext ?_ (Prod.ext ((debt_iff _ _ _).mpr ?_)
      (Prod.ext (funext fun u => ?_) (funext fun u => ?_)))
    · simpa only [current,List.append_nil] using congrArg Prod.fst (e [])
    · exact funext fun i => funext fun u => congrArg (fun r => r.2.1 i) (e u)
    · exact congrArg (fun r => r.2.2.1) (e u)
    · exact congrArg (fun r => r.2.2.2) (e u)

/-- 能实现全部未来联合回答的最少区分，同时逐步保持此前的轨迹模型。 -/
theorem branch_exact (z : A) (p : I → List A) (d : Data A) (read : A → Option Bool)
    (h k : List A) :
    state z p d read h = state z p d read k ↔ (branching (machine z p d read)).r h k := by
  let M := machine z p d read
  constructor
  · intro e
    refine code_criterion M (state z p d read) ?_ _ _ e
    constructor
    · intro x y eq
      have now := (state_iff _ _ _ _ _ _).mp eq []
      simp only [List.append_nil] at now
      refine Prod.ext now (Prod.ext rfl ?_)
      funext a
      apply propext
      exact ⟨fun _ => ⟨_,rfl⟩,fun _ => ⟨_,rfl⟩⟩
    · rintro x y eq a _ rfl
      exact ⟨_,rfl,update _ _ _ _ eq [a]⟩
    · rintro y x eq a _ rfl
      exact ⟨_,rfl,update _ _ _ _ eq [a]⟩
  · intro b
    apply (state_iff _ _ _ _ _ _).mpr
    intro u
    induction u generalizing h k with
    | nil =>
      simp only [List.append_nil]
      exact congrArg Prod.fst ((greatest M).same b)
    | cons a u ih =>
      obtain ⟨_,step,after⟩ := (greatest M).forth b (a := a) (x' := h ++ [a]) rfl
      change _ = k ++ [a] at step
      rw [step] at after
      simpa only [List.append_assoc,List.singleton_append] using ih _ _ after

theorem branch_answers {d : Data A} (ok : Coherent d) (z : A) (p : I → List A)
    (read : A → Option Bool) (h k : List A) :
    (branching (machine z p d read)).r h k ↔
      first read h = first read k ∧ answers z p d h = answers z p d k := by
  rw [← branch_exact,← minimum ok]
  simp only [state,Prod.mk.injEq]

/-- 没有干预和漏记不能互换。即使只看首项和相同的既往，漏记可给出两个相反答案。 -/
theorem untreated (h : List (Option Bool)) (free : first id h = single none) :
    first id (h ++ [none]) = single none ∧
    first id (h ++ [some true]) ≠ first id (h ++ [some false]) := by
  rw [first_join,first_join,first_join,free]
  decide

end Future

namespace Trial

/-- 一项可以在几个有序串中任选其一。各项仍须在同一病史上同时成立。 -/
abbrev Requests (A : Type) := List (List (List A))

def Covers (h : List A) (rs : Requests A) :=
  ∀ r ∈ rs, ∃ w ∈ r, w.Sublist h

def Avoids (h forbid : List A) := ∀ a ∈ h, a ∉ forbid

def Open (rs : Requests A) (forbid : List A) :=
  ∀ r ∈ rs, ∃ w ∈ r, Avoids w forbid

theorem choose_iff (rs : Requests A) (forbid : List A) :
    (∃ h, Covers h rs ∧ Avoids h forbid) ↔ Open rs forbid := by
  constructor
  · rintro ⟨h,hc,free⟩ r hr
    obtain ⟨w,hw,sub⟩ := hc r hr
    exact ⟨w,hw,fun a ha => free a (sub.subset ha)⟩
  · induction rs with
    | nil => exact fun _ => ⟨[],by simp [Covers],by simp [Avoids]⟩
    | cons r rs ih =>
      intro ok
      obtain ⟨w,hw,free⟩ := ok _ List.mem_cons_self
      obtain ⟨u,more,old⟩ := ih (fun x hx => ok _ (List.mem_cons_of_mem _ hx))
      refine ⟨w ++ u,?_,?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | m
        · exact ⟨w,hw,List.sublist_append_left _ _⟩
        obtain ⟨v,hv,t⟩ := more x m
        exact ⟨v,hv,List.sublist_append_of_sublist_right t⟩
      · exact fun a ha => (List.mem_append.mp ha).elim (free a) (old a)

structure Window (A : Type) where
  prior : Requests A
  byResult : Requests A
  absent : List A

def Window.allows (w : Window A) (h u : List A) :=
  Covers h w.prior ∧ Avoids h w.absent ∧ Covers (h ++ u) w.byResult

theorem stages (w : Window A) :
    (∃ h u, w.allows h u) ↔ Open w.prior w.absent ∧ Open w.byResult [] := by
  constructor
  · rintro ⟨h,u,p,n,q⟩
    exact ⟨(choose_iff _ _).mp ⟨h,p,n⟩,(choose_iff _ _).mp ⟨_,q,by simp [Avoids]⟩⟩
  · rintro ⟨p,q⟩
    obtain ⟨h,a,b⟩ := (choose_iff _ _).mpr p
    obtain ⟨u,c,_⟩ := (choose_iff _ _).mpr q
    refine ⟨h,u,a,b,?_⟩
    intro r hr
    obtain ⟨w,m,s⟩ := c r hr
    exact ⟨w,m,List.sublist_append_of_sublist_right s⟩

structure Calendar (V : Type) where
  days : List (Edge V)
  order : List (V × V)
  pins : List V
  date : V → Int

def Dated (g : Calendar V) :=
  ∃ day slot, Fits g.days day ∧ (∀ a ∈ g.pins, day a = g.date a) ∧
    ∀ a b, (a,b) ∈ g.order → EventClock.Earlier day slot a b

def Bounds (g : Calendar V) :=
  EventClock.Consistent (g.days ++ EventClock.steps g.order 0) ∧
  EventClock.Compatible (g.days ++ EventClock.steps g.order 0) g.pins g.date ∧
  EventClock.Consistent (EventClock.steps g.order 1)

theorem calendar_iff (g : Calendar V) : Dated g ↔ Bounds g :=
  EventClock.two_scales _ _ _ _

open MedicalHarness.Global.Joint MedicalHarness.Global.Solver

/-- 任意有符号的程序位置。不允许按观察结果重选共享量。
    限制为相关位置的真值表，传到日历与病史的必须是同一张表。 -/
def project (rel m : Int → Prop) := fun a => rel a ∧ m a

def Extendible (days : (Int → Prop) → Calendar V) (word : (Int → Prop) → Window A)
    (m : Int → Prop) := Dated (days m) ∧ ∃ h u, (word m).allows h u

/-- 包含任选事件串的任意禁配集，允许三项以上共同受阻。
    旧模型可裁掉未由相关前件推出的多余记录，不能裁掉真析取的选择。 -/
theorem all_records (rules : List (Law Int)) (choices : List Options.Choice)
    (given rel : Int → Prop)
    (closed : ∀ r ∈ rules, ∀ a, r.gives = some a → rel a → ∀ b ∈ r.needs, rel b)
    (outside : ∀ o ∈ choices, ∀ p ∈ o.members, ¬rel p.1)
    (days : (Int → Prop) → Calendar V) (word : (Int → Prop) → Window A)
    (weaken : ∀ m n, (∀ a, m a → n a) → Extendible days word n → Extendible days word m) :
    (∃ m, Derivations.Model rules choices given m ∧ Extendible days word (project rel m)) ↔
    (∃ m, Derivations.Model rules choices given m) ∧
    let f := project rel (Derived (· ∈ rules) given)
    Bounds (days f) ∧ Open (word f).prior (word f).absent ∧ Open (word f).byResult [] := by
  let f := project rel (Derived (· ∈ rules) given)
  have test : Extendible days word f ↔
      Bounds (days f) ∧ Open (word f).prior (word f).absent ∧ Open (word f).byResult [] :=
    and_congr (calendar_iff _) (stages _)
  constructor
  · rintro ⟨m,old,live⟩
    exact ⟨⟨m,old⟩,test.mp (weaken f _ (fun _ h => ⟨h.1,least old.1 h.2⟩) live)⟩
  · rintro ⟨⟨m,old⟩,clean⟩
    obtain ⟨v,hv,eq,_⟩ := EventClock.time_projection rules choices given rel closed outside m old
    exact ⟨v,hv,weaken _ f (fun a h => ⟨h.1,(eq a h.1).mp h.2⟩) (test.mpr clean)⟩

/-- 给每份具体履历一个事件表，可另指定同一服次、日距、次序等关系。
    首项、后续记录和累计结局均在同一中间履历上求值。 -/
theorem linked [DecidableEq A] {X O : Type} (M : System X A O) (x y : X)
    (calendar : List A → List A → Calendar V) (w : Window A)
    (read : A → Option Bool) (f : ActionSequence.FirstAct.Summary)
    (z : A) (p : I → List A) {d : PreventionTransfer.Data A}
    (ok : PreventionTransfer.Coherent d) (t : (I → List A → Prop) × (List A → Prop)) :
    (∃ h u, w.allows h u ∧ Dated (calendar h u) ∧ walk M.step x (h ++ u) y ∧
      Future.first read (h ++ u) = f ∧ Future.answers z p d h t) ↔
    (∃ h u mid, w.allows h u ∧ Bounds (calendar h u) ∧
      walk M.step x h mid ∧ walk M.step mid u y ∧
      ActionSequence.FirstAct.join (Future.first read h) (Future.first read u) = f ∧
      (∀ i v, t.1 i v ↔ (Future.debt p h i).Sublist v) ∧
      (∀ v, Future.extend z h (PreventionTransfer.lower d) v → t.2 v) ∧
      (∀ v, t.2 v → Future.extend z h (PreventionTransfer.upper d) v) ∧
      ∀ a b, List.IsPrefix a b → t.2 a → t.2 b) := by
  simp only [calendar_iff,walk_append,Future.first_join,Future.joint ok]
  constructor
  · rintro ⟨h,u,a,b,⟨mid,c,e⟩,f',q⟩
    exact ⟨h,u,mid,a,b,c,e,f',q⟩
  · rintro ⟨h,u,mid,a,b,c,e,f',q⟩
    exact ⟨h,u,a,b,⟨mid,c,e⟩,f',q⟩

end Trial

namespace Series

/-- 整个病程取同一起算日。lag 只约束有明文日距的那次下法，无此要求时取零。
    对“二三日”等连续日差窗，允许另取一次下法，故可取下限。 -/
structure Card (A : Type) where
  lo : Nat
  hi : Option Nat
  lag : Nat
  event : Trial.Window A

structure Mark (A : Type) where
  day : Nat
  latest : Nat
  seen : A → Prop

def earlier (x y : Mark A) :=
  x.day ≤ y.day ∧ x.latest ≤ y.latest ∧ ∀ a, x.seen a → y.seen a

def earliest (x : Mark A) (v : Card A) := max x.day (max v.lo (x.latest + v.lag))

def within (v : Card A) (n : Nat) := ∀ b, v.hi = some b → n ≤ b

def possible (x : Mark A) (v : Card A) :=
  ∀ a ∈ v.event.absent, ¬x.seen a

variable [DecidableEq A]

def update (p : A) (keep : A → Prop) (x : Mark A) (v : Card A)
    (n : Nat) (h u : List A) : Mark A :=
  ⟨n, if p ∈ v.event.absent then n else x.latest,
    fun a => x.seen a ∨ (keep a ∧ a ∈ h ++ u)⟩

/-- 一次诊察的医学前件另由原表核实。诊前明否既检查从前的全部记录，
    也检查本段诊前的动作。本次实际选择可以晚于最早可达日。 -/
def step (p : A) (keep : A → Prop) (x : Mark A) (v : Card A) (y : Mark A) :=
  possible x v ∧ ∃ h u n, v.event.allows h u ∧ within v n ∧
    x.day ≤ n ∧ v.lo ≤ n ∧ (∃ d, x.latest ≤ d ∧ d + v.lag = n) ∧
    y = update p keep x v n h u

def quick (p : A) (keep : A → Prop) (x : Mark A) (v : Card A) (y : Mark A) :=
  possible x v ∧ within v (earliest x v) ∧ ∃ h u, v.event.allows h u ∧
    y = update p keep x v (earliest x v) h u

omit [DecidableEq A] in
/-- 已知上次未下日后，可以同日稍后行下法。若再要求严格跨日，应把界加一。 -/
theorem gap (last lo hi visit : Nat) (h : lo ≤ hi) :
    (∃ t, last ≤ t ∧ t + lo ≤ visit ∧ visit ≤ t + hi) ↔ last + lo ≤ visit :=
  ⟨fun ⟨_,_,_,_⟩ => by omega,fun _ => ⟨visit-lo,by omega,by omega,by omega⟩⟩

theorem sound {p : A} {keep : A → Prop} {x y : Mark A} {v : Card A} :
    quick p keep x v y → step p keep x v y := by
  rintro ⟨ok,hi,h,u,w,rfl⟩
  refine ⟨ok,h,u,earliest x v,w,hi,?_,?_,⟨earliest x v - v.lag,?_,?_⟩,rfl⟩ <;>
    unfold earliest <;> omega

/-- 删去较迟且已做动作较多的候选，仍可从留下的代表逐诊跟随同一组选择。 -/
theorem follow {p : A} {keep : A → Prop} {x y z : Mark A} {v : Card A}
    (e : earlier x y) (s : step p keep y v z) :
    ∃ x', quick p keep x v x' ∧ earlier x' z := by
  obtain ⟨a,b,c⟩ := e
  obtain ⟨ok,h,u,n,w,hi,m,l,⟨d,f,q⟩,rfl⟩ := s
  have mn : earliest x v ≤ n := by unfold earliest; omega
  refine ⟨_,⟨fun t ht found => ok t ht (c t found), fun _ he => Nat.le_trans mn (hi _ he),
    h,u,w,rfl⟩,mn,?_,?_⟩
  · simp only [update]
    split <;> assumption
  · exact fun t seen => Or.imp (c t) id seen

abbrev Moves (A : Type) := Mark A → Card A → Mark A → Prop

def accepts (r : Moves A) (x : Mark A) (l : List (Card A)) :=
  ∃ y, walk r x l y

theorem simulation {p : A} {keep : A → Prop} {x y : Mark A} {l : List (Card A)}
    (e : earlier x y) (a : accepts (step p keep) y l) : accepts (quick p keep) x l := by
  obtain ⟨z,t⟩ := a
  induction l generalizing x y with
  | nil => exact ⟨x,rfl⟩
  | cons v l ih =>
    obtain ⟨u,s,w⟩ := t
    obtain ⟨k,h,b⟩ := follow e s
    obtain ⟨r,hr⟩ := ih b w
    exact ⟨r,k,h,hr⟩

theorem compress (p : A) (keep : A → Prop) (x : Mark A) (l : List (Card A)) :
    accepts (step p keep) x l ↔ accepts (quick p keep) x l := by
  refine ⟨simulation ⟨Nat.le_refl _,Nat.le_refl _,fun _ => id⟩,?_⟩
  rintro ⟨y,h⟩
  refine ⟨y,?_⟩
  induction l generalizing x with
  | nil => exact h
  | cons v l ih =>
    obtain ⟨u,s,t⟩ := h
    exact ⟨u,sound s,ih _ t⟩

theorem trim (p : A) (keep : A → Prop) (S F : Mark A → Prop)
    (inside : ∀ x, F x → S x)
    (covers : ∀ y, S y → ∃ x, F x ∧ earlier x y) (l : List (Card A)) :
    (∃ x, S x ∧ accepts (step p keep) x l) ↔ ∃ x, F x ∧ accepts (quick p keep) x l := by
  constructor
  · rintro ⟨y,k,a⟩
    obtain ⟨x,h,e⟩ := covers y k
    exact ⟨x,h,simulation e a⟩
  · rintro ⟨x,k,a⟩
    exact ⟨x,inside x k,(compress _ _ _ _).mpr a⟩

/-- 超过全部有限上界后，后面凡有上界的一诊均不可达。其余诊次只需
    检查原动作窗口。封顶取所有有限上界的最大值加一。 -/
theorem saturated (p : A) (keep : A → Prop) (cap : Nat) (l : List (Card A))
    (bound : ∀ v ∈ l, ∀ b, v.hi = some b → b < cap)
    (x y : Mark A) (hx : cap ≤ x.day) (hy : cap ≤ y.day) (same : x.seen = y.seen) :
    accepts (quick p keep) x l → accepts (quick p keep) y l := by
  rintro ⟨z,path⟩
  induction l generalizing x y with
  | nil => exact ⟨y,rfl⟩
  | cons v l ih =>
    obtain ⟨_,⟨ok,lim,h,u,s,rfl⟩,w⟩ := path
    have both : within v (earliest y v) := by
      intro b e
      have := bound v List.mem_cons_self b e
      have := lim b e
      unfold earliest at *
      omega
    have valid : possible y v := by unfold possible at *; rw [← same]; exact ok
    obtain ⟨a,k⟩ := ih (fun _ m => bound _ (List.mem_cons_of_mem _ m)) _
      (update p keep y v (earliest y v) h u) (by simp [update,earliest]; omega)
      (by simp [update,earliest]; omega) (by simp [update,same]) w
    exact ⟨a,_,⟨valid,both,h,u,s,rfl⟩,k⟩

/-- 四份资料依次为第二病日、截至本次未下、下后两至三日、第三病日。
    两端以起病日为零。每一份被撤去时，只保留其余诊次的次序。 -/
theorem four_visits (a b c d : Prop) :
    (∃ x y z t p : Nat, x ≤ y ∧ y ≤ z ∧ z ≤ t ∧ (a → x = 1) ∧
      (b → c → y ≤ p) ∧ (c → p+2 ≤ z ∧ z ≤ p+3) ∧ (d → t = 2)) ↔
    ¬(a ∧ b ∧ c ∧ d) := by
  constructor
  · rintro ⟨x,y,z,t,p,_,_,_,u,v,w,l⟩ ⟨ha,hb,hc,hd⟩
    have := u ha
    have := v hb hc
    have := w hc
    have := l hd
    omega
  · intro neg
    by_cases ha : a
    · by_cases hb : b
      · by_cases hc : c
        · exact ⟨1,1,3,3,1,by simp [show ¬d from fun hd => neg ⟨ha,hb,hc,hd⟩]⟩
        · exact ⟨1,1,1,2,0,by simp [hc]⟩
      · exact ⟨1,1,2,2,0,by simp [hb]⟩
    · exact ⟨0,0,2,2,0,by simp [ha]⟩

/-- 束中每一项是此前已经用过的动作集合。跨诊可问某几种动作是否能一直未作。 -/
abbrev Family (A : Type) := (A → Prop) → Prop

def free (R : Family A) (ban : A → Prop) :=
  ∃ past, R past ∧ ∀ a, ban a → ¬past a

/-- 当次的诊前要求先在本段满足。B 是截至该诊的明否，
    N 给本段直到结果的动作集合，可以包含在初诊明否后才实施的动作。 -/
def carry (R N : Family A) (B : A → Prop) : Family A :=
  fun total => ∃ past act, R past ∧ N act ∧ (∀ a, B a → ¬past a) ∧
    total = fun a => past a ∨ act a

omit [DecidableEq A] in
theorem free_next (R N : Family A) (B U : A → Prop) :
    free (carry R N B) U ↔ free R (fun a => B a ∨ U a) ∧ free N U := by
  constructor
  · rintro ⟨_,⟨p,q,h,k,e,rfl⟩,f⟩
    refine ⟨⟨p,h,?_⟩,q,k,fun a u m => f a u (.inr m)⟩
    rintro a (b|u) m
    · exact e a b m
    · exact f a u (.inl m)
  · rintro ⟨⟨p,h,e⟩,q,k,f⟩
    refine ⟨_,⟨p,q,h,k,fun a b => e a (.inl b),rfl⟩,?_⟩
    intro a u m
    exact m.elim (e a (.inr u)) (f a u)

/-- 把到达日和上次明否日压缩成所有实际会问及的延迟下界。 -/
def date (cap day last lag : Nat) := min cap (max day (last + lag))

theorem date_step (cap day last lag lo : Nat) (recent : Bool) (k : Nat) :
    let n := max lo (max day (last + lag))
    let c := min cap (max lo (date cap day last lag))
    min cap n = c ∧
    date cap n (if recent then n else last) k =
      if recent then min cap (c + k) else max c (date cap day last k) := by
  cases recent <;> simp only [date,Bool.false_eq_true,↓reduceIte] <;> omega

end Series

namespace Machine
variable {S B C : Type}

def run (move : S → B → Option S) (s : S) : List B → Prop
  | [] => True
  | b :: l => ∃ t, move s b = some t ∧ run move t l

/-- 经逐边核实的稳定分组，加每对异组的区分串，给出全部有限未来的最少区分。
    部分转移的失败由 none 表示，不计入可达病史。 -/
theorem minimal (move : S → B → Option S) (code : S → C)
    (stable : ∀ s t, code s = code t → ∀ b, (move s b).map code = (move t b).map code)
    (distinguish : ∀ s t, code s ≠ code t → ∃ l, ¬(run move s l ↔ run move t l)) (s t : S) :
    code s = code t ↔ ∀ l, run move s l ↔ run move t l := by
  have keep (x y : S) (h : code x = code y) (l : List B) : run move x l → run move y l := by
    induction l generalizing x y with
    | nil => exact id
    | cons b l ih =>
      rintro ⟨r,e,k⟩
      have eq := stable x y h b
      rw [e] at eq
      cases other : move y b with
      | none => simp [other] at eq
      | some u =>
        simp [other] at eq
        exact ⟨u,other,ih _ _ eq k⟩
  constructor
  · exact fun h l => ⟨keep _ _ h l,keep _ _ h.symm l⟩
  · intro same
    apply Classical.byContradiction
    intro ne
    obtain ⟨l,k⟩ := distinguish s t ne
    exact k (same l)

end Machine

namespace Cases
open MedicalHarness.Studies

def extract (b : JGCore.Branch) := (b.source.line,b.needs,b.conclusion)

theorem old_rows :
    ((JG03.branches.drop 8).take 4).map extract =
      [(1635,["百合病","发汗后"],"百合知母汤"),(1640,["百合病","下后"],"滑石代赭汤"),
       (1645,["百合病","吐后"],"百合鸡子汤"),
       (1650,["百合病","未经吐","未经下","未经发汗","病形如初"],"百合地黄汤")] ∧
    (JG10.branches[4]?).map extract = some (2018,["舌黄","未下","后下"],"黄自去") ∧
    (JG12B.branches[7]?).map extract =
      some (2230,["实者三日复发","后与不愈"],"木防己汤去石膏加茯苓芒硝汤") := by decide

/-- “未下”只及此次处置以前。若又有截至同一点已经下过的记录，原要求才落空。 -/
theorem tongue (p : A) (past : List A) :
    (∃ u : List A, p ∉ past ∧ p ∈ past ++ u) ↔ p ∉ past :=
  ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨[p],h,List.mem_append.mpr (.inr List.mem_cons_self)⟩⟩

/-- 从三种明确未施治的起点出发，可续接一切所问动作。反序则恰须没有这些动作。 -/
theorem lily (actions : List A) (observed : List (List A)) :
    Visits.Route [] [⟨[],actions⟩,⟨observed,[]⟩] ∧
    (Visits.Route [] [⟨observed,[]⟩,⟨[],actions⟩] ↔
      ∀ w ∈ observed, ∀ a ∈ w, a ∉ actions) := by
  constructor
  · exact (Visits.two_cuts [] _ _).mpr (by simp)
  · constructor
    · rintro ⟨h,⟨p,_⟩,u,⟨_,n⟩,_⟩ w hw a ma deny
      exact n a deny (List.mem_append.mpr (.inl ((p w hw).subset ma)))
    · intro c
      obtain ⟨h,s,_⟩ := (Visits.two_cuts observed [] actions).mpr c
      exact ⟨h,⟨s.1,by simp⟩,[],⟨by simp,by simpa using s.2⟩,trivial⟩

/-- 同一份按序给药事实只能约束它自己的路径。对照处分叉前，两模型逐时相同。 -/
theorem counterfactual (z a b : A) (ne : a ≠ b) (h : List A) :
    ∃ r s : PreventionTransfer.Response A,
      PreventionTransfer.Law r ∧ PreventionTransfer.Law s ∧
      (∀ x : PreventionTransfer.Cut A, x.time ≤ h.length → ¬r x ∧ ¬s x) ∧
      r (Future.atEnd z (h ++ [a])) ∧ s (Future.atEnd z (h ++ [a])) ∧
      r (Future.atEnd z (h ++ [b])) ∧ ¬s (Future.atEnd z (h ++ [b])) := by
  let r : PreventionTransfer.Response A := fun x => h.length < x.time
  let s : PreventionTransfer.Response A := fun x => r x ∧ x.plan h.length = a
  have l : PreventionTransfer.Law r := fun _ _ e m => Nat.lt_of_lt_of_le m e.1
  have k : PreventionTransfer.Law s := by
    rintro x y e ⟨u,v⟩
    exact ⟨l _ _ e u,(e.2 _ u).symm.trans v⟩
  refine ⟨r,s,l,k,fun _ e => ⟨Nat.not_lt.mpr e,fun t => Nat.not_lt.mpr e t.1⟩,?_⟩
  simp [r,s,Future.atEnd,Ne.symm ne]

end Cases
end MedicalHarness.Unified.ClinicalHistory
