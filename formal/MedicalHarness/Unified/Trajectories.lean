import MedicalHarness.Global.Books.JG
import MedicalHarness.Studies.X18
import MedicalHarness.Unified.Core

/-! 固定参数下的有标号转移。状态可以是整份病史，读数可以是联合回答。
    后续安排比较所有有限长度；另给无限分支的逐步延伸定理。 -/
namespace MedicalHarness.Unified.Trajectories

variable {X Y Z A O C : Type}

structure System (X A O : Type) where
  read : X → O
  menu : X → A → Prop
  step : X → A → X → Prop
  legal : ∀ x a y, step x a y → menu x a

abbrev View (A O : Type) := O × (A → Prop) × (A → Prop)

def view (M : System X A O) (x : X) : View A O :=
  (M.read x, M.menu x, fun a => ∃ y, M.step x a y)

/-- 可用性和可实现性在出发处判断。结果缺记录只沿实际存在的后继报告。 -/
inductive Report (O : Type) where
  | outside
  | impossible
  | result (value : Option O)

def reports (M : System X A (Option O)) (x : X) (a : A) : Report O → Prop
  | .outside => ¬ M.menu x a
  | .impossible => M.menu x a ∧ ¬ ∃ y, M.step x a y
  | .result o => ∃ y, M.step x a y ∧ M.read y = o

theorem report_cases (M : System X A (Option O)) (x : X) (a : A) :
    (reports M x a .outside ∧ ¬ reports M x a .impossible ∧
      ∀ o, ¬ reports M x a (.result o)) ∨
    (¬ reports M x a .outside ∧ reports M x a .impossible ∧
      ∀ o, ¬ reports M x a (.result o)) ∨
    (¬ reports M x a .outside ∧ ¬ reports M x a .impossible ∧
      ∃ o, reports M x a (.result o)) := by
  by_cases h : ∃ y, M.step x a y
  · obtain ⟨y,p⟩ := h
    exact .inr (.inr ⟨fun n => n (M.legal x a y p), fun i => i.2 ⟨y,p⟩, _, y,p,rfl⟩)
  · by_cases m : M.menu x a
    · exact .inr (.inl ⟨fun n => n m, ⟨m,h⟩, fun _ ⟨y,p,_⟩ => h ⟨y,p⟩⟩)
    · exact .inl ⟨m, fun i => m i.1, fun _ ⟨y,p,_⟩ => h ⟨y,p⟩⟩

def missing : System Bool (Fin 3) (Option Bool) where
  read _ := none
  menu _ a := a ≠ 0
  step _ a y := a = 2 ∧ y = true
  legal _ _ _ h := h.1.symm ▸ (by decide : (2 : Fin 3) ≠ 0)

theorem missing_witness :
    reports missing false 0 .outside ∧ reports missing false 1 .impossible ∧
    reports missing false 2 (.result none) ∧
    ¬ reports missing false 2 (.result (some false)) := by
  simp [reports, missing]

/-- 每一步同时保留出发点的联合观察和所选操作，末尾单列终点的联合观察。 -/
def records (M : System X A O) (x : X) : List (View A O × A) → View A O → Prop
  | [], v => view M x = v
  | (w,a) :: l, v => view M x = w ∧ ∃ y, M.step x a y ∧ records M y l v

def endpoint (M : System X A O) (x : X) (u : List A) (v : View A O) :=
  ∃ l, l.map Prod.snd = u ∧ records M x l v

def linear (M : System X A O) : Setoid X :=
  ⟨fun x y => records M x = records M y, fun _ => rfl, Eq.symm, Eq.trans⟩

theorem end_of_linear {M : System X A O} {x y : X} (e : records M x = records M y) :
    endpoint M x = endpoint M y := by
  unfold endpoint
  rw [e]

/-- 对任意问题族，若两病史在此精度下可区分，就有最短区分安排。 -/
theorem shortest {B V : Type} {f g : List B → V → Prop} (h : f ≠ g) :
    ∃ l v, ¬ (f l v ↔ g l v) ∧ ∀ k, k.length < l.length → ∀ w, f k w ↔ g k w := by
  classical
  have d : ∃ l v, ¬ (f l v ↔ g l v) := by
    apply Classical.byContradiction
    intro eq
    exact h (funext fun l => funext fun v => propext (Classical.byContradiction fun n => eq ⟨l,v,n⟩))
  obtain ⟨l,v,p⟩ := d
  suffices ∀ n, ∀ s : List B, s.length = n → ∀ a, ¬(f s a ↔ g s a) →
      ∃ l v, ¬ (f l v ↔ g l v) ∧ ∀ k, k.length < l.length → ∀ w, f k w ↔ g k w from
    this _ l rfl v p
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s len a diff
    by_cases b : ∀ k : List B, k.length < s.length → ∀ w, f k w ↔ g k w
    · exact ⟨s,a,diff,b⟩
    · have aux : ∃ k : List B, k.length < s.length ∧ ∃ w, ¬(f k w ↔ g k w) := by
        apply Classical.byContradiction
        intro ne
        exact b fun k lt w => Classical.byContradiction fun p => ne ⟨k,lt,w,p⟩
      obtain ⟨k,lt,w,ne⟩ := aux
      exact ih _ (len ▸ lt) k rfl w ne

/-- 任何不丢失目标区分的编码，在实际像上唯一地映到商，且覆盖整个商。 -/
theorem minimal (s : Setoid X) (code : X → C)
    (fine : ∀ x y, code x = code y → s.r x y) :
    ∃ f : {c // ∃ x, code x = c} → Quotient s,
      (∀ x, f ⟨code x,x,rfl⟩ = Quotient.mk s x) ∧
      (∀ q, ∃ c, f c = q) ∧
      ∀ g : {c // ∃ x, code x = c} → Quotient s,
        (∀ x, g ⟨code x,x,rfl⟩ = Quotient.mk s x) → g = f := by
  obtain ⟨read,valid⟩ := (Core.on_image (fun _ => True) code (Quotient.mk s)).mpr
    (fun x y _ _ e => Quotient.sound (fine x y e))
  let f : {c // ∃ x, code x = c} → Quotient s :=
    fun c => read ⟨c.val,c.property.imp fun _ h => ⟨trivial,h⟩⟩
  have fac (x : X) : f ⟨code x,x,rfl⟩ = Quotient.mk s x := valid x trivial
  refine ⟨f,fac,?_,?_⟩
  · intro q
    exact Quotient.inductionOn q fun x => ⟨_,fac x⟩
  · intro g hg
    funext c
    obtain ⟨_,x,rfl⟩ := c
    exact (hg x).trans (fac x).symm

def readLinear (M : System X A O) :
    Quotient (linear M) → List (View A O × A) → View A O → Prop :=
  Quotient.lift (records M) (fun _ _ h => h)

theorem linear_exact (M : System X A O) (x y : X) :
    (readLinear M (Quotient.mk (linear M) x) = records M x) ∧
    (Quotient.mk (linear M) x = Quotient.mk (linear M) y ↔ records M x = records M y) :=
  ⟨rfl,⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩⟩


variable {M : System X A O} {N : System Y A O} {K : System Z A O}
  {R : X → Y → Prop} {S : Y → Z → Prop}

def Matches (M : System X A O) (N : System Y A O) (R : X → Y → Prop) :=
  ∀ ⦃x y⦄, R x y → ∀ ⦃a x'⦄, M.step x a x' → ∃ y', N.step y a y' ∧ R x' y'

structure Bisim (M : System X A O) (N : System Y A O) (R : X → Y → Prop) : Prop where
  same : ∀ ⦃x y⦄, R x y → view M x = view N y
  forth : Matches M N R
  back : Matches N M (fun y x => R x y)

/-- 给定当前读数和适用菜单，实际可行的操作由两向逐步匹配保证。 -/
theorem Bisim.ofMatches
    (now : ∀ ⦃x y⦄, R x y → M.read x = N.read y ∧ M.menu x = N.menu y)
    (forth : Matches M N R) (back : Matches N M (fun y x => R x y)) : Bisim M N R := by
  refine ⟨fun x y h => Prod.ext (now h).1 (Prod.ext (now h).2 ?_),forth,back⟩
  funext a
  apply propext
  exact ⟨fun ⟨_,p⟩ => (forth h p).imp fun _ k => k.1,
    fun ⟨_,p⟩ => (back h p).imp fun _ k => k.1⟩

/-- 状态投影保分支，恰须每个出发代表的后继像都等于局部允许的后继集。 -/
theorem projection_iff (M : System X A O) (N : System Y A O) (π : X → Y)
    (read : ∀ x, M.read x = N.read (π x)) (menu : ∀ x, M.menu x = N.menu (π x)) :
    Bisim M N (fun x y => π x = y) ↔
      ∀ x a, Global.ExactProjection (N.step (π x) a) (M.step x a) π := by
  constructor
  · intro b x a
    apply Core.projection
    · intro z p
      obtain ⟨_,q,rfl⟩ := b.forth rfl p
      exact q
    · exact fun _ p => b.back rfl p
  · intro one
    apply Bisim.ofMatches
    · rintro x _ rfl
      exact ⟨read x,menu x⟩
    · rintro x _ rfl a z p
      exact ⟨π z,(one x a _).mpr ⟨z,p,rfl⟩,rfl⟩
    · rintro _ x rfl a y p
      exact (one x a y).mp p

theorem Bisim.flip (b : Bisim M N R) : Bisim N M (fun y x => R x y) :=
  ⟨fun _ _ h => (b.same h).symm,b.back,b.forth⟩

theorem Bisim.comp (b : Bisim M N R) (c : Bisim N K S) :
    Bisim M K (fun x z => ∃ y, R x y ∧ S y z) := by
  constructor
  · rintro x z ⟨y,r,s⟩
    exact (b.same r).trans (c.same s)
  · rintro x z ⟨y,r,s⟩ a u p
    obtain ⟨v,q,t⟩ := b.forth r p
    obtain ⟨w,j,k⟩ := c.forth s q
    exact ⟨w,j,v,t,k⟩
  · rintro z x ⟨y,r,s⟩ a w j
    obtain ⟨v,q,k⟩ := c.back s j
    obtain ⟨u,p,t⟩ := b.back r q
    exact ⟨u,p,v,t,k⟩

theorem Bisim.trace (b : Bisim M N R) {x y} (r : R x y) :
    records M x = records N y := by
  funext l v
  induction l generalizing x y with
  | nil => simp only [records,b.same r]
  | cons z l ih =>
    rcases z with ⟨w,a⟩
    simp only [records,b.same r]
    apply propext
    constructor
    · rintro ⟨e,u,p,k⟩
      obtain ⟨t,q,h⟩ := b.forth r p
      exact ⟨e,t,q,(ih h).mp k⟩
    · rintro ⟨e,t,q,k⟩
      obtain ⟨u,p,h⟩ := b.back r q
      exact ⟨e,u,p,(ih h).mpr k⟩

/-- 固定出发代表后，一次构造一条无限延伸。这里没有把各长度各自有解当作同一延伸。 -/
theorem lift_stream (b : Matches M N R) (x : Nat → X) (a : Nat → A)
    (p : ∀ n, M.step (x n) (a n) (x (n+1))) {y : Y} (r : R (x 0) y) :
    ∃ z : Nat → Y, z 0 = y ∧ ∀ n, R (x n) (z n) ∧ N.step (z n) (a n) (z (n+1)) := by
  let D := fun n => {t // R (x n) t}
  have grow (n) (u : D n) : ∃ v : D (n+1), N.step u.val (a n) v.val := by
    obtain ⟨v,q,h⟩ := b u.property (p n)
    exact ⟨⟨v,h⟩,q⟩
  let z : ∀ n, D n := Nat.rec (motive := D) ⟨y,r⟩ (fun n u => Classical.choose (grow n u))
  exact ⟨fun n => (z n).val,rfl,fun n => ⟨(z n).property, Classical.choose_spec (grow n (z n))⟩⟩

/-- 全部双模拟的并给出保分支所能取的最粗等价。 -/
def branching (M : System X A O) : Setoid X where
  r x y := ∃ R, Bisim M M R ∧ R x y
  iseqv := by
    constructor
    · intro x
      refine ⟨Eq,⟨?_,?_,?_⟩,rfl⟩
      · rintro _ _ rfl
        rfl
      · rintro _ _ rfl a u p
        exact ⟨u,p,rfl⟩
      · rintro _ _ rfl a u p
        exact ⟨u,p,rfl⟩
    · rintro _ _ ⟨r,b,h⟩
      exact ⟨_,b.flip,h⟩
    · rintro _ y _ ⟨r,b,h⟩ ⟨s,c,j⟩
      exact ⟨_,b.comp c,y,h,j⟩

theorem greatest (M : System X A O) : Bisim M M (branching M).r := by
  constructor
  · rintro x y ⟨R,b,h⟩
    exact b.same h
  · rintro x y ⟨R,b,h⟩ a u p
    obtain ⟨v,q,k⟩ := b.forth h p
    exact ⟨v,q,R,b,k⟩
  · rintro y x ⟨R,b,h⟩ a v q
    obtain ⟨u,p,k⟩ := b.back h q
    exact ⟨u,p,R,b,k⟩

/-- 分支商中的边先用存在代表定义，再证可从任意代表走出。 -/
def contract (M : System X A O) : System (Quotient (branching M)) A O where
  read := Quotient.lift M.read (fun _ _ h => congrArg Prod.fst ((greatest M).same h))
  menu := Quotient.lift M.menu (fun _ _ h => congrArg (·.2.1) ((greatest M).same h))
  step q a t := ∃ x y, Quotient.mk (branching M) x = q ∧ M.step x a y ∧
    Quotient.mk (branching M) y = t
  legal := by
    rintro q a t ⟨x,y,rfl,p,rfl⟩
    exact M.legal x a y p

theorem contract_exact (M : System X A O) :
    Bisim M (contract M) (fun x q => Quotient.mk (branching M) x = q) := by
  apply (projection_iff M (contract M) (Quotient.mk (branching M))
    (fun _ => rfl) (fun _ => rfl)).mpr
  intro x a q
  constructor
  · rintro ⟨u,v,e,p,rfl⟩
    obtain ⟨y,h,r⟩ := (greatest M).forth (Quotient.exact e) p
    exact ⟨y,h, (Quotient.sound (s := branching M) r).symm⟩
  · exact fun ⟨y,p,e⟩ => ⟨x,y,rfl,p,e⟩


theorem endpoint_nil (M : System X A O) (x : X) (v : View A O) :
    endpoint M x [] v ↔ view M x = v := by
  simp [endpoint,records]

theorem endpoint_cons (M : System X A O) (x : X) (a : A) (u : List A) (v : View A O) :
    endpoint M x (a::u) v ↔ ∃ y, M.step x a y ∧ endpoint M y u v := by
  constructor
  · rintro ⟨l,h,p⟩
    cases l with
    | nil => contradiction
    | cons w l =>
      rcases w with ⟨w,b⟩
      simp only [List.map_cons,List.cons.injEq] at h
      obtain ⟨rfl,h⟩ := h
      obtain ⟨_,y,q,t⟩ := p
      exact ⟨y,q,l,h,t⟩
  · rintro ⟨y,q,l,h,t⟩
    exact ⟨(view M x,a)::l, by simp [h],rfl,y,q,t⟩

/-- 单值后继时，所有终点问答已经足够。后继的等价由给每个安排添同一前缀导出。 -/
theorem deterministic (M : System X A O)
    (one : ∀ ⦃x a y z⦄, M.step x a y → M.step x a z → y = z) :
    Bisim M M (fun x y => endpoint M x = endpoint M y) := by
  have obs {x y} (r : endpoint M x = endpoint M y) : view M x = view M y :=
    (endpoint_nil _ _ _).mp (r.symm ▸ (endpoint_nil M y _).mpr rfl)
  have lift : Matches M M (fun x y => endpoint M x = endpoint M y) := by
    intro x y h a u p
    have yes : (view M y).2.2 a := obs h ▸ (show (view M x).2.2 a from ⟨u,p⟩)
    obtain ⟨v,q⟩ := yes
    refine ⟨v,q,?_⟩
    funext l w
    apply propext
    constructor
    · intro t
      have f := (endpoint_cons M x a l w).mpr ⟨u,p,t⟩
      rw [h] at f
      obtain ⟨z,j,k⟩ := (endpoint_cons _ _ _ _ _).mp f
      exact one j q ▸ k
    · intro t
      have f := (endpoint_cons M y a l w).mpr ⟨v,q,t⟩
      rw [← h] at f
      obtain ⟨z,j,k⟩ := (endpoint_cons _ _ _ _ _).mp f
      exact one j p ▸ k
  refine ⟨fun _ _ h => obs h,lift,?_⟩
  intro y x h a v q
  obtain ⟨u,p,r⟩ := lift h.symm q
  exact ⟨u,p,r.symm⟩

/-- 充分编码的同值关系若可逐步匹配，编码必保留最大双模拟所需的一切区分。 -/
theorem code_criterion (M : System X A O) (code : X → C)
    (stable : Bisim M M (fun x y => code x = code y)) :
    ∀ x y, code x = code y → (branching M).r x y :=
  fun _ _ h => ⟨_,stable,h⟩


namespace Separation

/-- 中间联合读数与末值约束分开。none 表示末值仍可任选。 -/
inductive Node where
  | start (family : Bool → Option Bool → Prop)
  | mid (seen : Bool) (bound : Option Bool)
  | stop (last : Bool)

open Node MedicalHarness.Global

def next : Node → Node → Prop
  | .start f, .mid b p => f b p
  | .mid _ p, .stop c => Completes p c
  | _, _ => False

def demo : System Node Unit Bool where
  read
    | .start _ => false
    | .mid b _ => b
    | .stop c => c
  menu _ _ := True
  step x _ y := next x y
  legal _ _ _ _ := trivial

def active (b : Bool) : View Unit Bool := (b,fun _ => True,fun _ => True)
def done (b : Bool) : View Unit Bool := (b,fun _ => True,fun _ => False)

theorem root_view {f} (h : ∃ b p, f b p) : view demo (start f) = active false := by
  obtain ⟨b,p,t⟩ := h
  exact Prod.ext rfl (Prod.ext rfl (funext fun _ => propext ⟨fun _ => trivial,
    fun _ => ⟨mid b p,t⟩⟩))

theorem mid_view (b p) : view demo (mid b p) = active b := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun _ => propext ⟨fun _ => trivial,fun _ => ?_⟩))
  cases p with
  | none => exact ⟨stop false,(completes_iff none false).mpr (.inl rfl)⟩
  | some c => exact ⟨stop c,(completes_iff (some c) c).mpr (.inr rfl)⟩

theorem stop_view (c) : view demo (stop c) = done c := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun _ => propext ⟨?_,False.elim⟩))
  rintro ⟨x,p⟩
  cases x <;> exact p

theorem next_start (f : Bool → Option Bool → Prop) (P : Node → Prop) :
    (∃ y, demo.step (start f) () y ∧ P y) ↔ ∃ b p, f b p ∧ P (mid b p) := by
  constructor
  · rintro ⟨y,t,h⟩
    cases y with
    | mid b p => exact ⟨b,p,t,h⟩
    | _ => contradiction
  · rintro ⟨b,p,t,h⟩
    exact ⟨mid b p,t,h⟩

theorem next_mid (b p) (P : Node → Prop) :
    (∃ y, demo.step (mid b p) () y ∧ P y) ↔ ∃ c, Completes p c ∧ P (stop c) := by
  constructor
  · rintro ⟨y,t,h⟩
    cases y with
    | stop c => exact ⟨c,t,h⟩
    | _ => contradiction
  · rintro ⟨c,t,h⟩
    exact ⟨stop c,t,h⟩

def paired (swap : Bool) (b : Bool) (p : Option Bool) := p = some (b ^^ swap)

theorem same_marginals :
    endpoint demo (start (paired false)) = endpoint demo (start (paired true)) := by
  have h (s) : view demo (start (paired s)) = active false :=
    root_view ⟨false,_,rfl⟩
  funext l v
  match l with
  | [] => simp only [endpoint_nil,h]
  | [()] => simp only [endpoint_cons,next_start,endpoint_nil,mid_view,paired,exists_eq_left]
  | ()::()::u =>
    simp only [endpoint_cons,next_start,next_mid,paired,exists_eq_left,completes_iff,
      Option.some.injEq,reduceCtorEq,false_or,Bool.xor_false,Bool.xor_true]
    apply propext
    constructor <;> rintro ⟨b,c,w,t⟩
    · exact ⟨!b,c,by simpa using w,t⟩
    · exact ⟨!b,c,w,t⟩

theorem broken_path :
    records demo (start (paired false)) ≠ records demo (start (paired true)) := by
  intro e
  have t : records demo (start (paired false)) [(active false,()),(active false,())]
      (done false) :=
    ⟨root_view ⟨false,_,rfl⟩,mid false (some false),rfl,mid_view _ _,stop false,
     (completes_iff _ _).mpr (.inr rfl),stop_view _⟩
  rw [e] at t
  simp only [records,next_start,next_mid,paired,exists_eq_left,completes_iff,mid_view,
    stop_view,active,done,Prod.mk.injEq,reduceCtorEq,false_or,Option.some.injEq,
    Bool.xor_true] at t
  simp at t

def early (b : Bool) (p : Option Bool) := b = false ∧ ∃ c, p = some c
def late (b : Bool) (p : Option Bool) := b = false ∧ p = none

theorem same_traces : records demo (start early) = records demo (start late) := by
  have e : view demo (start early) = active false := root_view ⟨_,_,rfl,false,rfl⟩
  have t : view demo (start late) = active false := root_view ⟨_,_,rfl,rfl⟩
  funext l v
  match l with
  | [] => simp only [records,e,t]
  | [(w,())] =>
    simp [records,next_start,e,t,early,late,mid_view]
  | (w,())::(z,())::u =>
    simp [records,next_start,next_mid,e,t,early,late,mid_view,completes_iff]
    exact fun _ => and_or_left.symm

theorem different_branches : ¬ (branching demo).r (start early) (start late) := by
  intro h
  have b := greatest demo
  have first : demo.step (start early) () (mid false (some false)) := ⟨rfl,false,rfl⟩
  obtain ⟨y,p,r⟩ := b.forth h first
  cases y with
  | mid j q =>
    obtain ⟨rfl,rfl⟩ := (show late j q from p)
    have last : demo.step (mid false none) () (stop true) :=
      (completes_iff _ _).mpr (.inl rfl)
    obtain ⟨x,s,d⟩ := b.back r last
    cases x with
    | stop c =>
      have k : false = c := (show Completes (some false) c from s) false rfl
      have j : c = true := congrArg Prod.fst (b.same d)
      exact Bool.false_ne_true (k.trans j)
    | _ => contradiction
  | _ => contradiction

end Separation


/-- 逐边关系的有序复合。 -/
def walk (r : X → A → X → Prop) (x : X) : List A → X → Prop
  | [], y => x = y
  | a::u, y => ∃ z, r x a z ∧ walk r z u y

/-- 逐步模拟只需一个方向。指定起点后，下一步须接着刚选出的代表继续。 -/
theorem lift_walk {r : X → A → X → Prop} {s : Y → A → Y → Prop}
    (follow : ∀ ⦃x y⦄, R x y → ∀ ⦃a z⦄, r x a z → ∃ w, s y a w ∧ R z w)
    {x y z u} (start : R x y) (path : walk r x u z) :
    ∃ w, walk s y u w ∧ R z w := by
  induction u generalizing x y with
  | nil => exact ⟨y,rfl,(show x = z from path) ▸ start⟩
  | cons a u ih =>
    obtain ⟨v,p,q⟩ := path
    obtain ⟨t,b,h⟩ := follow start p
    obtain ⟨w,k,e⟩ := ih h q
    exact ⟨w,⟨t,b,k⟩,e⟩

/-- 将同一投影的图和反向图分别用于逐步模拟，可恢复整列操作的后继像。 -/
theorem walk_projection (r : X → A → X → Prop) (s : Y → A → Y → Prop) (π : X → Y)
    (one : ∀ x a, Global.ExactProjection (s (π x) a) (r x a) π)
    (x : X) (l : List A) : Global.ExactProjection (walk s (π x) l) (walk r x l) π := by
  apply Core.projection
  · intro z path
    obtain ⟨_,p,e⟩ := lift_walk (s := s) (R := fun x y => π x = y)
      (by rintro u _ rfl a v h; exact ⟨_,(one u a _).mpr ⟨v,h,rfl⟩,rfl⟩)
      (show π x = π x from rfl) path
    exact e.symm ▸ p
  · intro y path
    exact lift_walk (s := r) (R := fun y x => π x = y)
      (by rintro _ u rfl a v h; exact (one u a v).mp h)
      (show π x = π x from rfl) path

theorem walk_append (r : X → A → X → Prop) (x : X) (u v : List A) (y : X) :
    walk r x (u ++ v) y ↔ ∃ z, walk r x u z ∧ walk r z v y := by
  induction u generalizing x with
  | nil => simp [walk]
  | cons a u ih =>
    simp only [List.cons_append,walk,ih]
    constructor
    · rintro ⟨t,p,z,q,k⟩
      exact ⟨z,⟨t,p,q⟩,k⟩
    · rintro ⟨z,⟨t,p,q⟩,k⟩
      exact ⟨t,p,z,q,k⟩

namespace Timed

/-- 每段以前若干项省略记录开始，以一次可见事件结束。省略只影响标号，
    有限段中的全部时间都计入本段。末尾有省略时须另设可见的随访截止事件。 -/
structure Block (A : Type) where
  hidden : List Nat
  visible : A
  delay : Nat

def raw (b : Block A) : List (Option A × Nat) :=
  b.hidden.map (fun n => (none,n)) ++ [(some b.visible,b.delay)]

def pack (b : Block A) : A × Nat := (b.visible,b.hidden.sum + b.delay)

def elapsed (l : List (A × Nat)) := (l.map Prod.snd).sum

theorem time_and_order (bs : List (Block A)) :
    elapsed (bs.flatMap raw) = elapsed (bs.map pack) ∧
    (bs.flatMap raw).filterMap Prod.fst = (bs.map pack).map Prod.fst := by
  induction bs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih =>
    obtain ⟨h,k⟩ := ih
    unfold elapsed at h ⊢
    simp [raw,pack,List.map_map,Function.comp_def,Nat.add_assoc] at h k ⊢
    have vanish (l : List Nat) : l.filterMap (fun _ => (none : Option A)) = [] := by
      induction l <;> simp_all
    exact ⟨h,by rw [vanish,List.nil_append,k]⟩

variable (r : X → Option A × Nat → X → Prop)

def coarse (x : X) (a : A × Nat) (y : X) :=
  ∃ b : Block A, pack b = a ∧ walk r x (raw b) y

/-- 每一段都必须接到前一段共同的末状态。 -/
theorem pack_iff (x : X) (l : List (A × Nat)) (y : X) :
    walk (coarse r) x l y ↔ ∃ bs : List (Block A), bs.map pack = l ∧
      walk r x (bs.flatMap raw) y := by
  induction l generalizing x with
  | nil => simp [walk]
  | cons a l ih =>
    constructor
    · rintro ⟨z,⟨b,rfl,p⟩,h⟩
      obtain ⟨bs,rfl,q⟩ := (ih z).mp h
      exact ⟨b::bs,rfl,(walk_append _ _ _ _ _).mpr ⟨z,p,q⟩⟩
    · rintro ⟨bs,e,h⟩
      cases bs with
      | nil => contradiction
      | cons b bs =>
        simp only [List.map_cons,List.cons.injEq] at e
        obtain ⟨rfl,rfl⟩ := e
        obtain ⟨z,p,q⟩ := (walk_append _ _ _ _ _).mp h
        exact ⟨z,⟨b,rfl,p⟩,(ih z).mpr ⟨bs,rfl,q⟩⟩

/-- 对外部给定的局部模型，逐条检查每个代表的后继像，等价于全长双向扩充。 -/
theorem project_iff (s : Y → A × Nat → Y → Prop) (π : X → Y) :
    (∀ x a y, s (π x) a y ↔ ∃ z, coarse r x a z ∧ π z = y) ↔
    (∀ x l y, walk s (π x) l y ↔ ∃ z, walk (coarse r) x l z ∧ π z = y) := by
  constructor
  · exact walk_projection (coarse r) s π
  · intro h x a y
    simpa [walk] using h x [a] y

theorem project_bisim (M : System X (A × Nat) O) (N : System Y (A × Nat) O)
    (π : X → Y) (steps : M.step = coarse r)
    (read : ∀ x, M.read x = N.read (π x)) (menu : ∀ x, M.menu x = N.menu (π x))
    (one : ∀ x a y, N.step (π x) a y ↔ ∃ z, coarse r x a z ∧ π z = y) :
    Bisim M N (fun x y => π x = y) := by
  rw [← steps] at one
  exact (projection_iff M N π read menu).mpr one

end Timed


namespace Days

open MedicalHarness.Studies

/-- 分段日数可在同一细分上重划，段界无须互相对应。只检验时间轴。 -/
def refines (fine coarse : List Nat) :=
  ∃ groups : List (List Nat), groups.flatten = fine ∧ groups.map List.sum = coarse

def common (xs ys : List Nat) := ∃ l, refines l xs ∧ refines l ys

theorem sum_of_refines {l xs} (h : refines l xs) : l.sum = xs.sum := by
  obtain ⟨gs,rfl,rfl⟩ := h
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [ih]

theorem unit_refines (xs : List Nat) : refines (List.replicate xs.sum 1) xs := by
  induction xs with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons d xs ih =>
    obtain ⟨gs,e,k⟩ := ih
    exact ⟨List.replicate d 1 :: gs,by simp [e],by simp [k]⟩

theorem common_iff (xs ys : List Nat) : common xs ys ↔ xs.sum = ys.sum := by
  constructor
  · rintro ⟨_,p,q⟩
    exact (sum_of_refines p).symm.trans (sum_of_refines q)
  · intro e
    exact ⟨_,unit_refines xs,by rw [e]; exact unit_refines ys⟩

/-- 对既有按起病处配对的全部七组逐项验证，排除所有保时细分。 -/
theorem routes_iff {a : SW65.Transfer} {b : LS42.Course} (p : (a,b) ∈ X18.matched) :
    common a.intervals (X18.intervals b) ↔ a.origin ≠ "胃" := by
  rw [common_iff,X18.sum_days]
  have table : X18.matched.all (fun z =>
      (z.1.intervals.sum == LS42.elapsed z.2) == (z.1.origin != "胃")) := by decide
  have h := List.all_eq_true.mp table (a,b) p
  have t := congrArg (fun z => z = true) (beq_iff_eq.mp h)
  simpa using t

theorem gastric :
    (SW65.transfers[5],LS42.routes[4]) ∈ X18.matched ∧
    common [5,3,5] [5,3,5] ∧ ¬ common [5,3,5,6] [5,3,5,2] ∧
    ∀ n, common [5,3,5,6] [5,3,5,n] ↔ n = 6 := by
  refine ⟨X18.match_iff.mpr ⟨?_,?_,rfl⟩,(common_iff _ _).mpr rfl,
    fun h => (by decide : ¬([5,3,5,6] : List Nat).sum = [5,3,5,2].sum)
      ((common_iff _ _).mp h),fun n => ?_⟩
  · exact List.getElem_mem _
  · exact List.getElem_mem _
  · rw [common_iff]
    simp only [List.sum_cons,List.sum_nil]
    omega

/-- 任何两种省略安排若来自同一原病程，则其分段必能共同细分。 -/
theorem one_course {B : Type} (xs : List (Timed.Block A)) (ys : List (Timed.Block B))
    (sameTime : Timed.elapsed (xs.flatMap Timed.raw) = Timed.elapsed (ys.flatMap Timed.raw)) :
    common ((xs.map Timed.pack).map Prod.snd) ((ys.map Timed.pack).map Prod.snd) :=
  (common_iff _ _).mpr ((Timed.time_and_order xs).1.symm.trans
    (sameTime.trans (Timed.time_and_order ys).1))

end Days


namespace EpisodeLog

open MedicalHarness.Global MedicalHarness.Global.Books

/-- 所研究的是有先后次序的记录。每个事件按首次登记定位，重复登记不重置时标。
    T、V 指该标识有渴、呕的阳性资料。未登记的症状不作否定。 -/
def fits (T V : Event → Prop) (l : List Event) (m : JG.CourseModel) :=
  JG.clauses m ∧ ∀ e ∈ l, m.time e = l.idxOf e ∧ (T e → m.thirsty e) ∧ (V e → m.vomits e)

def least (T V : Event → Prop) (l : List Event) :=
  JG.extend l.idxOf (fun e => e ∈ l ∧ T e) (fun e => e ∈ l ∧ V e)

theorem consistent (T V : Event → Prop) (l : List Event) : fits T V l (least T V l) :=
  ⟨JG.extension _ _ _,fun _ h => ⟨rfl,fun p => ⟨h,p⟩,fun p => ⟨h,p⟩⟩⟩

theorem monotone {T V l m} (h : fits T V l m) (t v : Event) :
    (JG.forward (least T V l) t v → JG.forward m t v) ∧
    (JG.reverseOrder (least T V l) t v → JG.reverseOrder m t v) := by
  constructor <;> rintro ⟨⟨ht,a⟩,⟨hv,b⟩,same,d⟩ <;>
    exact ⟨(h.2 t ht).2.1 a,(h.2 v hv).2.2 b,same,by rw [(h.2 t ht).1,(h.2 v hv).1]; exact d⟩

theorem forced (T V : Event → Prop) (l : List Event) (t v : Event) :
    ((∀ m, fits T V l m → m.water t v ∧ m.drink t v ∧ m.indicated t v) ↔
      JG.forward (least T V l) t v) ∧
    ((∀ m, fits T V l m → m.easing t v) ↔ JG.reverseOrder (least T V l) t v) :=
  ⟨⟨fun h => (h _ (consistent T V l)).1,
    fun p _ h => (h.1 t v).1 ((monotone h t v).1 p)⟩,
    ⟨fun h => h _ (consistent T V l),
    fun p _ h => (h.1 t v).2 ((monotone h t v).2 p)⟩⟩

abbrev Answers := Event → Event → Prop × Prop × Prop × Prop

def value (m : JG.CourseModel) (t v : Event) :=
  (m.water t v,m.drink t v,m.indicated t v,m.easing t v)

def joint (T V : Event → Prop) (keep : Event → Bool) (l : List Event) (a : Answers) :=
  ∃ m, fits T V l m ∧ ∀ t v, keep t → keep v → value m t v = a t v

/-- 一个共同模型必须并且能够同时实现所有指定事件对的答案。 -/
theorem joint_iff (T V : Event → Prop) (keep : Event → Bool) (l : List Event) (a : Answers) :
    joint T V keep l a ↔ ∀ t v, keep t → keep v →
      (JG.forward (least T V l) t v → (a t v).1 ∧ (a t v).2.1 ∧ (a t v).2.2.1) ∧
      (JG.reverseOrder (least T V l) t v → (a t v).2.2.2) := by
  constructor
  · rintro ⟨m,h,g⟩ t v kt kv
    rw [← g t v kt kv]
    exact ⟨fun p => (h.1 t v).1 ((monotone h t v).1 p),
      fun p => (h.1 t v).2 ((monotone h t v).2 p)⟩
  · intro h
    let f := fun t v => if keep t ∧ keep v then a t v else value (least T V l) t v
    let m := { least T V l with
      water := fun t v => (f t v).1
      drink := fun t v => (f t v).2.1
      indicated := fun t v => (f t v).2.2.1
      easing := fun t v => (f t v).2.2.2 }
    refine ⟨m,⟨?_,(consistent T V l).2⟩,?_⟩
    · intro t v
      change (JG.forward (least T V l) t v → (f t v).1 ∧ (f t v).2.1 ∧ (f t v).2.2.1) ∧
        (JG.reverseOrder (least T V l) t v → (f t v).2.2.2)
      unfold f
      split
      · rename_i k
        exact h t v k.1 k.2
      · exact (consistent T V l).1 t v
    · intro t v kt kv
      change f t v = _
      exact if_pos ⟨kt,kv⟩

theorem relative (keep : Event → Bool) (l : List Event) {t v : Event}
    (kt : keep t) (kv : keep v) :
    (l.filter keep).idxOf t < (l.filter keep).idxOf v ↔ l.idxOf t < l.idxOf v := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases k : keep x
    · simp only [List.filter_cons,k,↓reduceIte,List.idxOf_cons,cond_eq_ite,beq_iff_eq]
      split <;> split <;> simp_all
    · have a : x ≠ t := fun h => k (h.symm ▸ kt)
      have b : x ≠ v := fun h => k (h.symm ▸ kv)
      simp [List.idxOf_cons,cond_eq_ite,k,a,b,ih]

theorem retain (T V : Event → Prop) (keep : Event → Bool) (l : List Event) :
    joint T V keep (l.filter keep) = joint T V keep l := by
  funext a
  apply propext
  rw [joint_iff,joint_iff]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro v
  apply imp_congr_right
  intro kt
  apply imp_congr_right
  intro kv
  simp [JG.forward,JG.reverseOrder,least,JG.extend,Event.Before,kt,kv,
    relative keep l kt kv,relative keep l kv kt]


/-- 追加一项登记，所有目标问题共享一份补全。 -/
def ledger (T V : Event → Prop) (keep : Event → Bool) :
    System (List Event) Event (Answers → Prop) where
  read := joint T V keep
  menu _ _ := True
  step l e u := u = l ++ [e]
  legal _ _ _ _ := trivial

theorem sample_view (T V : Event → Prop) (keep : Event → Bool) (l : List Event) :
    view (ledger T V keep) l = (joint T V keep l,fun _ => True,fun _ => True) :=
  Prod.ext rfl (Prod.ext rfl (funext fun _ => propext ⟨fun _ => trivial,fun _ => ⟨_,rfl⟩⟩))

theorem future (T V : Event → Prop) (keep : Event → Bool) :
    Bisim (ledger T V keep) (ledger T V keep) (fun l k => l.filter keep = k.filter keep) := by
  constructor
  · intro l k h
    rw [sample_view,sample_view,← retain T V keep l,← retain T V keep k,h]
  · rintro l k h e u rfl
    exact ⟨k ++ [e],rfl,by simp only [List.filter_append,h]⟩
  · rintro k l h e u rfl
    exact ⟨l ++ [e],rfl,by simp only [List.filter_append,h]⟩

def allEvents (_ : Event) := true

/-- 两项阳性记录的集合完全一致，交换次序却改变联合答案。
    反序的一个模型缺水停，另一个仍可有水停。 -/
theorem reverse_loss (t v : Event) (same : t.episode = v.episode) (ne : t ≠ v) :
    [t,v].Perm [v,t] ∧
    joint (· = t) (· = v) allEvents [t,v] ≠ joint (· = t) (· = v) allEvents [v,t] ∧
    (∀ m, fits (· = t) (· = v) [v,t] m → m.easing t v) ∧
    (∃ m, fits (· = t) (· = v) [v,t] m ∧ ¬m.water t v) ∧
    (∃ m, fits (· = t) (· = v) [v,t] m ∧ m.water t v) := by
  let m := least (· = t) (· = v) [v,t]
  have hm : fits (· = t) (· = v) [v,t] m := consistent _ _ _
  have f : JG.forward (least (· = t) (· = v) [t,v]) t v :=
    ⟨⟨by simp,rfl⟩,⟨by simp,rfl⟩,same,by simp [least,JG.extend,List.idxOf_cons,cond_eq_ite,ne]⟩
  have p : JG.reverseOrder m t v :=
    ⟨⟨by simp,rfl⟩,⟨by simp,rfl⟩,same.symm,
      by simp [m,least,JG.extend,List.idxOf_cons,cond_eq_ite,Ne.symm ne]⟩
  have no : ¬m.water t v := fun h => (Event.before_scope p.2.2).2.2.2 h.2.2
  refine ⟨List.Perm.swap _ _ _,?_,(forced _ _ _ _ _).2.mpr p,⟨m,hm,no⟩,?_⟩
  · intro eq
    have h : joint (· = t) (· = v) allEvents [v,t] (value m) := ⟨m,hm,fun _ _ _ _ => rfl⟩
    rw [← eq] at h
    exact no ((((joint_iff _ _ _ _ _).mp h t v rfl rfl).1 f).1)
  · let n := { m with water := fun _ _ => True }
    refine ⟨n,⟨?_,hm.2⟩,trivial⟩
    exact fun i j => ⟨fun h => ⟨trivial,((hm.1 i j).1 h).2⟩,(hm.1 i j).2⟩

/-- 查询只问四种判断，暂时不显示症状。空记录和只给渴的记录目前同答，
    增加同一次发作的呕记录恰好一步即可区分。 -/
theorem one_more (t v : Event) (same : t.episode = v.episode) (ne : t ≠ v) :
    let L := ledger (· = t) (· = v) allEvents
    view L [] = view L [t] ∧ endpoint L [] [v] ≠ endpoint L [t] [v] := by
  let empty : Answers := fun _ _ => (False,False,False,False)
  have easy (l : List Event) (absent : v ∉ l ∨ t ∉ l) (a : Answers) :
      joint (· = t) (· = v) allEvents l a := by
    apply (joint_iff _ _ _ _ _).mpr
    intro i j _ _
    have no (p : i ∈ l ∧ i = t) (q : j ∈ l ∧ j = v) : False :=
      absent.elim (fun n => n (q.2 ▸ q.1)) (fun n => n (p.2 ▸ p.1))
    exact ⟨fun h => (no h.1 h.2.1).elim,fun h => (no h.1 h.2.1).elim⟩
  intro L
  constructor
  · unfold L
    rw [sample_view,sample_view]
    exact Prod.ext (funext fun a => propext
      ⟨fun _ => easy _ (.inl (by simp [Ne.symm ne])) a,
       fun _ => easy _ (.inl (by simp)) a⟩) rfl
  · intro eq
    have hit : endpoint L [] [v] (view L [v]) :=
      (endpoint_cons _ _ _ _ _).mpr ⟨[v],rfl,(endpoint_nil _ _ _).mpr rfl⟩
    rw [eq] at hit
    obtain ⟨u,rfl,h⟩ := (endpoint_cons _ _ _ _ _).mp hit
    have e : joint (· = t) (· = v) allEvents [t,v] = joint (· = t) (· = v) allEvents [v] :=
      congrArg Prod.fst ((endpoint_nil _ _ _).mp h)
    have j := easy [v] (.inr (by simp [ne])) empty
    rw [← e] at j
    have f : JG.forward (least (· = t) (· = v) [t,v]) t v :=
      ⟨⟨by simp,rfl⟩,⟨by simp,rfl⟩,same,by simp [least,JG.extend,List.idxOf_cons,cond_eq_ite,ne]⟩
    exact (((joint_iff _ _ _ _ _).mp j t v rfl rfl).1 f).1

end EpisodeLog

namespace Timed

/-- 局部安排还可逐次点名整个后继状态。每个中间代表都要投到指定状态。 -/
theorem itinerary (r : X → Option A × Nat → X → Prop) (s : Y → A × Nat → Y → Prop)
    (π : X → Y) (one : ∀ x a y, s (π x) a y ↔ ∃ z, coarse r x a z ∧ π z = y)
    (x : X) (l : List ((A × Nat) × Y)) (y : Y) :
    walk (fun u a v => s u a.1 v ∧ v = a.2) (π x) l y ↔
    ∃ z, walk (fun u a v => coarse r u a.1 v ∧ π v = a.2) x l z ∧ π z = y :=
  walk_projection (fun u a v => coarse r u a.1 v ∧ π v = a.2)
    (fun u a v => s u a.1 v ∧ v = a.2) π
    (fun u a => Core.restrict (one u a.1) (· = a.2)) x l y

open MedicalHarness.Global

/-- 若原步均按同次发作的事件计日，任意省略后仍是同人、同病程、同发作与相同总日差。 -/
theorem calendar (r : X → Option A × Nat → X → Prop) (event : X → Event)
    (day : Event → Nat)
    (step : ∀ x a y, r x a y → Event.DayGap day (event x) (event y) a.2)
    {x y l} (h : walk (coarse r) x l y) :
    Event.DayGap day (event x) (event y) (elapsed l) := by
  obtain ⟨bs,rfl,q⟩ := (pack_iff _ _ _ _).mp h
  rw [← (time_and_order bs).1]
  suffices ∀ u x, walk r x u y → Event.DayGap day (event x) (event y) (elapsed u) from
    this _ _ q
  intro u
  induction u with
  | nil =>
    rintro x rfl
    exact ⟨rfl,rfl⟩
  | cons a u ih =>
    rintro x ⟨z,p,t⟩
    obtain ⟨id1,d⟩ := step _ _ _ p
    obtain ⟨id2,e⟩ := ih _ t
    refine ⟨id1.trans id2,?_⟩
    change day (event x) + (a.2 + elapsed u) = _
    rw [← Nat.add_assoc,d,e]

/-- 非空例。原时钟只允许按标记计日，局部时钟忽略整段内的登记次数。 -/
def ticks (x : Nat) (a : Option Unit × Nat) (y : Nat) := x + a.2 = y

theorem ticking (x : Nat) (a : Unit × Nat) (y : Nat) :
    x + a.2 = y ↔ ∃ z, coarse ticks x a z ∧ id z = y := by
  constructor
  · intro p
    exact ⟨y,⟨⟨[],a.1,a.2⟩,by simp [pack],y,p,rfl⟩,rfl⟩
  · rintro ⟨z,⟨b,rfl,h⟩,rfl⟩
    have d := calendar ticks (fun n => ⟨⟨⟨0,0⟩,0⟩,n⟩) Event.occurrence
      (fun _ _ _ p => ⟨rfl,p⟩)
      (show walk (coarse ticks) x [pack b] z from ⟨z,⟨b,rfl,h⟩,rfl⟩)
    exact d.2

theorem hidden_witness (x : Nat) :
    walk ticks x (raw ⟨[2,3],(),4⟩) (x + 9) ∧
    coarse ticks x ((),9) (x + 9) := by
  have p : walk ticks x (raw ⟨[2,3],(),4⟩) (x + 9) :=
    ⟨x+2,rfl,x+5,rfl,x+9,rfl,rfl⟩
  exact ⟨p,⟨⟨[2,3],(),4⟩,rfl,p⟩⟩

end Timed

end MedicalHarness.Unified.Trajectories
