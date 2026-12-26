import MedicalHarness.Unified.Unification
import MedicalHarness.Unified.CorpusBoundary
import MedicalHarness.Unified.TreeExtension
import MedicalHarness.Unified.WarmCourse

/-! 任意大小的读数表。每次试验能满足任意指定的有限组条件，如何将所有读数
固定在同一解释中？以下只取同一极大有限相交族中的读数，保留联合依赖。 -/
namespace MedicalHarness.Unified.Compact

open MedicalHarness.Global
universe u v w z
variable {I : Type u} {V : I → Type v} {J : Type w}

abbrev Values (V : I → Type v) := ∀ i, V i

/-- 每一批检验只要求一份同时通过的解释。 -/
def Trials {X : Type u} (C : J → X → Prop) :=
  ∀ F : List J, ∃ x, ∀ j ∈ F, C j x

/-- 一个不合要求的赋值总能由它的一组有限读数排除。
    允许不同的反例需要不同数量的读数。 -/
def Closed (P : Values V → Prop) :=
  ∀ x, (∀ L : List I, ∃ y, P y ∧ ∀ i ∈ L, y i = x i) → P x

def On (L : List I) (P : Values V → Prop) :=
  ∀ x y, (∀ i ∈ L, x i = y i) → P x → P y

theorem on_closed {P : Values V → Prop} {L : List I} (h : On L P) : Closed P := by
  intro x approx
  obtain ⟨y,ok,e⟩ := approx L
  exact h y x e ok

theorem closed_all {C : J → Values V → Prop} (h : ∀ j, Closed (C j)) :
    Closed (fun x => ∀ j, C j x) := by
  intro x a j
  apply h j x
  intro L
  obtain ⟨y,ok,e⟩ := a L
  exact ⟨y,ok j,e⟩

/-- 允许坐标本身的类型较大，只须有限批条件能将这一格限制在给定的有限表内。 -/
def Tight (C : J → Values V → Prop) :=
  ∀ i, ∃ (pool : List (V i)) (F : List J),
    ∀ x, (∀ j ∈ F, C j x) → x i ∈ pool

def Small (V : I → Type v) := ∀ i, ∃ pool : List (V i), ∀ x, x ∈ pool

theorem small_tight (C : J → Values V → Prop) (h : Small V) : Tight C := by
  intro i
  obtain ⟨l,hl⟩ := h i
  exact ⟨l,[],fun x _ => hl (x i)⟩

theorem truth_small : Small (fun _ : I => Prop) := by
  intro i
  refine ⟨[True,False],fun p => ?_⟩
  rcases Classical.em p with h|h <;> simp [h]

namespace Selection
open Expansion

variable {X : Type u}

def Intersects (B : (X → Prop) → Prop) :=
  ∀ F : List (X → Prop), ∃ x, ∀ p ∈ F, B p → p x

/-- 选中一项就记作事实。不能相交的每个有限组合都是拒绝律。
    由此可以复用原有的极大扩充定理，不另设极大性公理。 -/
def tests (X : Type u) : Rules (X → Prop) (X → Prop) :=
  fun p F a => (F = [] ∧ a = some p) ∨ (a = none ∧ ¬∃ x, ∀ t ∈ F, t x)

theorem encode [Nonempty X] (B : (X → Prop) → Prop) :
    Intersects B ↔ Feasible (tests X) B (fun _ => False) := by
  constructor
  · intro h
    refine ⟨CorpusBoundary.read B,⟨id,by simp,?_⟩⟩
    rintro p hp F a (⟨rfl,rfl⟩|⟨rfl,no⟩) got
    · exact hp
    · obtain ⟨x,hx⟩ := h F
      exact no ⟨x,fun t ht => hx t ht (got t ht)⟩
  · classical
    rintro ⟨m,ok⟩ F
    by_cases someTest : ∃ t, B t
    · obtain ⟨p,hp⟩ := someTest
      let G := F.filter (fun q => decide (B q))
      have poss : ∃ x, ∀ t ∈ G, t x := by
        apply Classical.byContradiction
        intro no
        apply ok.1
        apply ok.2.2 p hp G none (.inr ⟨rfl,no⟩)
        intro t ht
        have h : B t := of_decide_eq_true (List.mem_filter.mp ht).2
        exact ok.2.2 t h [] _ (.inl ⟨rfl,rfl⟩) (by simp)
      obtain ⟨x,h⟩ := poss
      exact ⟨x,fun t ht bt => h t (List.mem_filter.mpr ⟨ht,decide_eq_true bt⟩)⟩
    · exact ⟨Classical.choice (inferInstance : Nonempty X),fun t _ bt => (someTest ⟨t,bt⟩).elim⟩

/-- 试验集合为有限清单。凡是加入更多要求后始终成立的事件都保留。 -/
def Tail (p : List J → Prop) := ∃ F, ∀ G, F ⊆ G → p G

theorem tails : Intersects (Tail (J := J)) := by
  intro l
  suffices h : ∃ F, ∀ G, F ⊆ G → ∀ p ∈ l, Tail p → p G by
    obtain ⟨F,f⟩ := h
    exact ⟨F,f F (fun _ => id)⟩
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons p l ih =>
    obtain ⟨F,h⟩ := ih
    by_cases t : Tail p
    · obtain ⟨K,hk⟩ := t
      refine ⟨K ++ F,fun G sub q m => ?_⟩
      rcases List.mem_cons.mp m with rfl|hl
      · exact fun _ => hk G (fun _ u => sub (List.mem_append_left _ u))
      · exact h G (fun _ u => sub (List.mem_append_right _ u)) q hl
    · refine ⟨F,fun G sub q m => ?_⟩
      rcases List.mem_cons.mp m with rfl|hl
      · exact fun a => (t a).elim
      · exact h G sub q hl

/-- 每个有限值读数至少有一个取值可以保留在同一极大族中。
    允许有限批检验以后才出现这个界。 -/
theorem cell [Nonempty X] {B : (X → Prop) → Prop}
    (b : Maximal (tests X) B (fun _ => False))
    {Y : Type v} (f : X → Y) (pool : List Y) (bound : B (fun x => f x ∈ pool)) :
    ∃ y, B (fun x => f x = y) := by
  let Q (y : Y) (l : List (X → Prop)) := ∃ x, f x = y ∧ ∀ p ∈ l, B p → p x
  have all : ∀ l, ∃ y ∈ pool, Q y l := by
    intro l
    obtain ⟨x,hx⟩ := (encode B).mpr b.1 ((fun x => f x ∈ pool) :: l)
    exact ⟨f x,hx _ List.mem_cons_self bound,x,rfl,fun p m => hx p (List.mem_cons_of_mem _ m)⟩
  have weak : ∀ y l k, (∀ p ∈ l, p ∈ k) → Q y k → Q y l := by
    rintro y l k sub ⟨x,e,hx⟩
    exact ⟨x,e,fun p m => hx p (sub p m)⟩
  obtain ⟨y,_,hy⟩ := TreeExtension.finite_choice pool Q weak all
  let P : X → Prop := fun x => f x = y
  refine ⟨y,b.2 (add B P) (fun _ h => .inl h) ((encode _).mp ?_) _ (.inr rfl)⟩
  intro l
  obtain ⟨x,e,hx⟩ := hy l
  refine ⟨x,fun p m => ?_⟩
  rintro (h|rfl)
  · exact hx p m h
  · exact e

/-- 所有有限批的试验结果有一个共同的极限。对任意指定的有限批要求、
    有限组读数，总能找到一次含该批要求的试验，在这些读数上完全相同。 -/
theorem limit (x : List J → Values V)
    (bound : ∀ i, ∃ pool : List (V i), Tail (fun F => x F i ∈ pool)) :
    ∃ y : Values V, ∀ (F : List J) (L : List I), ∃ G, F ⊆ G ∧ ∀ i ∈ L, x G i = y i := by
  obtain ⟨B,big,maximal⟩ := maximal_extension ((encode _).mp (tails (J := J)))
  have each : ∀ i, ∃ v, B (fun F => x F i = v) := by
    intro i
    obtain ⟨pool,h⟩ := bound i
    exact cell maximal (fun F => x F i) pool (big _ h)
  let y := fun i => Classical.choose (each i)
  let event (i : I) (F : List J) := x F i = y i
  refine ⟨y,fun F L => ?_⟩
  obtain ⟨G,g⟩ := (encode B).mpr maximal.1 ((fun G => F ⊆ G) :: L.map event)
  exact ⟨G,g _ List.mem_cons_self (big _ ⟨F,fun _ => id⟩),fun i m =>
    g _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,m,rfl⟩)) (Classical.choose_spec (each i))⟩

end Selection

/-- 不限制要求数量、坐标数量和依赖图。 -/
theorem compact {C : J → Values V → Prop} (bound : Tight C) (closed : ∀ j, Closed (C j)) :
    (∃ x, ∀ j, C j x) ↔ Trials C := by
  refine ⟨fun ⟨x,h⟩ _ => ⟨x,fun j _ => h j⟩,fun h => ?_⟩
  let x := fun F => Classical.choose (h F)
  have ok : ∀ F, ∀ j ∈ F, C j (x F) := fun F => Classical.choose_spec (h F)
  have b : ∀ i, ∃ pool : List (V i), Selection.Tail (fun F => x F i ∈ pool) := by
    intro i
    obtain ⟨pool,F,sub⟩ := bound i
    exact ⟨pool,F,fun G m => sub (x G) (fun j e => ok G j (m e))⟩
  obtain ⟨y,hy⟩ := Selection.limit x b
  refine ⟨y,fun j => closed j y (fun L => ?_)⟩
  obtain ⟨G,m,a⟩ := hy [j] L
  exact ⟨x G,ok G j (m List.mem_cons_self),a⟩

/-- 整体失败有一组有限反证，撤去其中任一条都有余项的完整见证。 -/
theorem obstruction {C : J → Values V → Prop} (bound : Tight C) (closed : ∀ j, Closed (C j))
    (bad : ¬∃ x, ∀ j, C j x) :
    ∃ F : List J, (¬∃ x, ∀ j ∈ F, C j x) ∧
      ∀ j ∈ F, ∃ x, ∀ i ∈ F, i ≠ j → C i x := by
  classical
  obtain ⟨l,hl⟩ := Classical.not_forall.mp (mt (compact bound closed).mpr bad)
  suffices reduce : ∀ n, ∀ l : List J, l.length ≤ n → (¬∃ x, ∀ j ∈ l, C j x) →
      ∃ F : List J, (¬∃ x, ∀ j ∈ F, C j x) ∧
        ∀ j ∈ F, ∃ x, ∀ i ∈ F, i ≠ j → C i x from
    reduce l.length l (Nat.le_refl _) hl
  intro n
  induction n with
  | zero =>
    intro a len h
    have e : a = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
    exact ⟨a,h,by simp [e]⟩
  | succ n ih =>
    intro a len h
    by_cases clear : ∀ j ∈ a, ∃ x, ∀ i ∈ a, i ≠ j → C i x
    · exact ⟨a,h,clear⟩
    obtain ⟨j,d⟩ := Classical.not_forall.mp clear
    have mem : j ∈ a := Classical.byContradiction fun no => d fun y => (no y).elim
    apply ih (a.erase j) (by rw [List.length_erase_of_mem mem]; omega)
    rintro ⟨x,hx⟩
    exact d fun _ => ⟨x,fun i hi ne => hx i ((List.mem_erase_of_ne ne).mpr hi)⟩

/-- P 可固定整份旧模型。即使没有一条新增律，也须先满足 P。 -/
theorem fiber (sm : Small V) {P : Values V → Prop} (p : Closed P)
    {C : J → Values V → Prop} (c : ∀ j, Closed (C j)) :
    (∃ x, P x ∧ ∀ j, C j x) ↔ ∀ F : List J, ∃ x, P x ∧ ∀ j ∈ F, C j x := by
  refine ⟨fun ⟨x,h,t⟩ _ => ⟨x,h,fun j _ => t j⟩,fun h => ?_⟩
  let D : Option J → Values V → Prop := fun j => j.elim P C
  have closed : ∀ j, Closed (D j) := by rintro (_|j); exact p; exact c j
  have trials : Trials D := by
    intro F
    obtain ⟨x,hx,t⟩ := h (F.filterMap id)
    refine ⟨x,?_⟩
    rintro (_|j) m
    · exact hx
    · exact t j (List.mem_filterMap.mpr ⟨some j,m,rfl⟩)
  obtain ⟨x,hx⟩ := (compact (small_tight D sm) closed).mpr trials
  exact ⟨x,hx none,fun j => hx (some j)⟩

variable {K : Type w} {W : K → Type z}

/-- 每一个读数的固定值可据有限违例判退。整份投影可以有任意多读数。 -/
def Readable (f : Values V → Values W) :=
  ∀ k y, Closed (fun x => f x k = y)

theorem pinned {f : Values V → Values W} (r : Readable f) (y : Values W) :
    Closed (fun x => f x = y) := by
  intro x a
  funext k
  apply r k (y k) x
  intro L
  obtain ⟨t,e,m⟩ := a L
  exact ⟨t,congrFun e k,m⟩

theorem image_closed (sm : Small V) {f : Values V → Values W} (r : Readable f)
    {P : Values V → Prop} (p : Closed P) :
    Closed (fun y => ∃ x, P x ∧ f x = y) := by
  intro y a
  have t : ∀ F : List K, ∃ x, P x ∧ ∀ k ∈ F, f x k = y k := by
    intro F
    obtain ⟨_,⟨x,h,rfl⟩,e⟩ := a F
    exact ⟨x,h,e⟩
  obtain ⟨x,h,e⟩ := (fiber sm p (fun k => r k (y k))).mpr t
  exact ⟨x,h,funext e⟩

/-- 要保住所有旧模型，必须先给一份任意的旧解释，再检验每一批新增要求。
    背景可依赖整份旧解释，投影方向须独立证明。 -/
theorem extension_iff {M : Type z} (sm : Small V) (old : M → Prop) (f : Values V → M)
    (pin : ∀ m, old m → Closed (fun x => f x = m))
    {C : J → Values V → Prop} (c : ∀ j, Closed (C j))
    (sound : ∀ x, (∀ j, C j x) → old (f x)) :
    ExactProjection old (fun x => ∀ j, C j x) f ↔
      ∀ m, old m → ∀ F : List J, ∃ x, f x = m ∧ ∀ j ∈ F, C j x := by
  constructor
  · intro h m hm F
    obtain ⟨x,hx,e⟩ := (h m).mp hm
    exact ⟨x,e,fun j _ => hx j⟩
  · intro h m
    constructor
    · intro hm
      obtain ⟨x,e,hx⟩ := (fiber sm (pin m hm) c).mpr (h m hm)
      exact ⟨x,hx,e⟩
    · rintro ⟨x,hx,rfl⟩
      exact sound x hx

/-- 同时固定整张参数表，而后允许每份输入使用各自的补全。
    有共同隐量的记录须放在同一输入内，或把该量放入参数表。 -/
theorem uniform {S : Type _} (sm : Small V) (params : Small W)
    (C : S → J → Values V → Prop) (closed : ∀ s j, Closed (C s j))
    (f : Values V → Values W) (r : Readable f) :
    (∃ θ, ∀ s, ∃ x, f x = θ ∧ ∀ j, C s j x) ↔
    ∀ (F : List S) (L : List J), ∃ θ, ∀ s ∈ F, ∃ x, f x = θ ∧ ∀ j ∈ L, C s j x := by
  constructor
  · rintro ⟨θ,h⟩ F L
    refine ⟨θ,fun s _ => ?_⟩
    obtain ⟨x,e,g⟩ := h s
    exact ⟨x,e,fun j _ => g j⟩
  · intro t
    let D := fun (k : S × List J) θ => ∃ x, (∀ j ∈ k.2, C k.1 j x) ∧ f x = θ
    have c : ∀ k, Closed (D k) := by
      intro k
      apply image_closed sm r
      intro x h j m
      apply closed k.1 j x
      intro L
      obtain ⟨y,hy,e⟩ := h L
      exact ⟨y,hy j m,e⟩
    have trials : Trials D := by
      intro l
      obtain ⟨θ,h⟩ := t (l.map Prod.fst) (l.flatMap Prod.snd)
      refine ⟨θ,fun k m => ?_⟩
      obtain ⟨x,e,hx⟩ := h k.1 (List.mem_map_of_mem m)
      exact ⟨x,fun j hj => hx j (List.mem_flatMap.mpr ⟨k,m,hj⟩),e⟩
    obtain ⟨θ,h⟩ := (compact (small_tight D params) c).mpr trials
    refine ⟨θ,fun s => (fiber sm (pinned r θ) (closed s)).mpr ?_⟩
    intro L
    obtain ⟨x,hx,e⟩ := h (s,L)
    exact ⟨x,e,hx⟩

namespace Bridges
open Unification Projection
variable {A B : Type}

abbrev Line (k : Family B A) := {c // k.bridge c}

def seen (k : Family B A) (a : A) := ∃ b, k.visible b a

def batch (k : Family B A) (F : List (Line k)) : System A :=
  fun c => ∃ t ∈ F, t.val = c

/-- 只需覆盖无人可见的位置。允许一行还引用任意多已固定的位置。 -/
def Covers (k : Family B A) (L : List A) (c : Clause A) :=
  (∀ a ∈ L, ¬seen k a) ∧ ∀ a b, c a b → a ∈ L ∨ seen k a

def FiniteHidden (k : Family B A) := ∀ t : Line k, ∃ L, Covers k L t.val

theorem together (k : Family B A) (h : FiniteHidden k) (F : List (Line k)) :
    ∃ L, (∀ a ∈ L, ¬seen k a) ∧ ∀ c, batch k F c → Covers k L c := by
  induction F with
  | nil => exact ⟨[],by simp [batch]⟩
  | cons t F ih =>
    obtain ⟨L,g,f⟩ := ih
    obtain ⟨K,e,s⟩ := h t
    have neg : ∀ a ∈ K ++ L, ¬seen k a :=
      fun a ha => (List.mem_append.mp ha).elim (e a) (g a)
    refine ⟨K ++ L,neg,?_⟩
    rintro _ ⟨p,m,rfl⟩
    refine ⟨neg,fun a b c => ?_⟩
    rcases List.mem_cons.mp m with rfl|n
    · exact (s _ _ c).imp (List.mem_append_left _) id
    · exact ((f _ ⟨p,n,rfl⟩).2 _ _ c).imp (List.mem_append_right _) id

theorem inherited (k : Family B A) (L H : List A) (S : System A)
    (s : ∀ c, S c → Covers k L c) : ∀ c, project S H c → Covers k L c := by
  induction H generalizing S with
  | nil => exact s
  | cons x H ih =>
    apply ih (remove x S)
    rintro _ ⟨_,⟨p,_⟩|⟨u,v,p,_,_,q,_,_,rfl⟩⟩
    · exact s _ p
    · exact ⟨(s u p).1,fun a b t => t.2.elim ((s u p).2 a b) ((s v q).2 a b)⟩

theorem at_visible {k : Family B A} {x y : A → Prop} (e : view k x = view k y)
    {a : A} (s : seen k a) : x a = y a := by
  obtain ⟨i,h⟩ := s
  have t := congrFun (congrFun e i) a
  simpa [view,h] using t

theorem keep (k : Family B A) (r : Row B A) :
    Closed (V := fun _ : A => Prop) (fun v => view k v = r) := by
  intro x h
  funext i a
  obtain ⟨y,e,p⟩ := h [a]
  rw [← e]
  exact congrArg (fun b => k.visible i a ∧ b) (p a List.mem_cons_self).symm

theorem closed_line (k : Family B A) (h : FiniteHidden k) (r : Row B A) (t : Line k) :
    Closed (V := fun _ : A => Prop) (fun v => view k v = r ∧ sat v t.val) := by
  intro x a
  have eq : view k x = r := by
    apply keep k r x
    intro L
    obtain ⟨y,⟨p,_⟩,e⟩ := a L
    exact ⟨y,p,e⟩
  obtain ⟨L,_,s⟩ := h t
  obtain ⟨y,⟨p,i,b,lit,hit⟩,e⟩ := a L
  have same : y i = x i := (s _ _ lit).elim (e i) (at_visible (p.trans eq.symm))
  exact ⟨eq,i,b,lit,same ▸ hit⟩

/-- 只比较既有行。每批在有限组隐变量上调用已验证的消元表。 -/
def allowed (k : Family B A) (r : Row B A) :=
  compatible k r ∧ ∀ F : List (Line k), ∃ L : List A, (∀ a ∈ L, ¬seen k a) ∧
    (∀ c, batch k F c → Covers k L c) ∧ models (project (batch k F) L) (shared r)

theorem simultaneous (k : Family B A) (h : FiniteHidden k) :
    ExactProjection (allowed k) (fits k) (view k) := by
  intro r
  constructor
  · rintro ⟨good,checks⟩
    have t : ∀ F : List (Line k), ∃ x, view k x = r ∧
        ∀ j ∈ F, view k x = r ∧ sat x j.val := by
      intro F
      obtain ⟨L,neg,_,done⟩ := checks F
      obtain ⟨model,pin⟩ := construction _ _ _ done
      let v := restore (batch k F) L (shared r)
      have exactRow : view k v = r := by
        refine Eq.trans ?_ (recover k r good)
        funext i a
        by_cases vis : k.visible i a
        · have missing : a ∉ L := fun m => neg a m ⟨i,vis⟩
          exact congrArg (fun q => k.visible i a ∧ q) (propext (pin a missing))
        · simp [view,vis]
      exact ⟨v,exactRow,fun j m => ⟨exactRow,model _ ⟨j,m,rfl⟩⟩⟩
    obtain ⟨x,e,hx⟩ := (fiber truth_small (keep k r) (closed_line k h r)).mpr t
    exact ⟨x,⟨by rw [e]; exact good.1,fun c hc => (hx ⟨c,hc⟩).2⟩,e⟩
  · rintro ⟨v,ok,rfl⟩
    refine ⟨forget k v ok,fun F => ?_⟩
    obtain ⟨L,n,s⟩ := together k h F
    have model : models (batch k F) v := by
      rintro _ ⟨j,_,rfl⟩
      exact ok.2 j.val j.property
    refine ⟨L,n,s,fun c hc => ?_⟩
    obtain ⟨a,b,t,e⟩ := to_table _ L _ model c hc
    have vis := (inherited k L L _ s c hc).2 a b t
    obtain ⟨i,hi⟩ := vis.resolve_left (fun m => disappears _ L a m _ hc b t)
    exact ⟨a,b,t,Iff.trans ⟨fun ⟨_,_,q⟩ => q,fun q => ⟨i,hi,q⟩⟩ e⟩

/-- 单家原模型须连同整行一起给出，其他各家的选择也必须一次定好。 -/
theorem full (k : Family B A) (h : FiniteHidden k) (i : B) :
    ExactProjection (whole k i) (fits k) (fun v => view k v i) ↔
    ∀ m, whole k i m → ∃ r, allowed k r ∧ r i = m := by
  constructor
  · intro f m ok
    obtain ⟨v,t,e⟩ := (f m).mp ok
    exact ⟨_,(simultaneous k h _).mpr ⟨v,t,rfl⟩,e⟩
  · intro f m
    constructor
    · intro ok
      obtain ⟨r,t,e⟩ := f m ok
      obtain ⟨v,d,g⟩ := (simultaneous k h r).mp t
      exact ⟨v,d,(congrFun g i).trans e⟩
    · rintro ⟨v,t,rfl⟩
      exact ⟨t.1 i,fun _ p => p.1⟩

/-- 任意候选若保持各家意义和桥律，就只能实现通过上述检验的行。 -/
theorem upper {M : Type} (k : Family B A) (h : FiniteHidden k)
    (d : Reading k M) (m : M) (ok : d.accepts m) : allowed k (d.observe m) := by
  have e : view k (d.assign m) = d.observe m :=
    funext fun i => funext fun a => propext (d.meanings m ok i a).symm
  exact (simultaneous k h _).mpr
    ⟨_,⟨by rw [e]; exact d.localSound m ok,d.respects m ok⟩,e⟩

/-- 隐变量已能列全时，与原逐项消元结论严格相同。 -/
theorem same_finite (k : Family B A) (L : List A) (l : hidden k L) :
    allowed k = admissible k L := by
  have h : FiniteHidden k := by
    intro t
    refine ⟨L,fun a m => (l a).mp m,fun a _ _ => ?_⟩
    exact (Classical.em (seen k a)).symm.imp (l a).mpr id
  exact funext fun r => propext ((simultaneous k h r).trans (Unification.simultaneous k L l r).symm)

end Bridges

/-- 若每个模型都有某次可以核实的见证，紧致性还能给出与模型无关的
    有限候选表。候选下标可以是无界自然时刻。 -/
theorem finite_cover (sm : Small V) {P : Values V → Prop} (p : Closed P)
    (Q : J → Values V → Prop) (q : ∀ j, Closed (fun x => ¬Q j x)) :
    (∀ x, P x → ∃ j, Q j x) ↔ ∃ F : List J, ∀ x, P x → ∃ j ∈ F, Q j x := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    have each : ∀ F : List J, ∃ x, P x ∧ ∀ j ∈ F, ¬Q j x := by
      intro F
      apply Classical.byContradiction
      intro fail
      apply no
      refine ⟨F,fun x hx => Classical.byContradiction ?_⟩
      exact fun n => fail ⟨x,hx,fun j m a => n ⟨j,m,a⟩⟩
    obtain ⟨x,hx,negative⟩ := (fiber sm p q).mpr each
    obtain ⟨j,a⟩ := h x hx
    exact negative j a
  · rintro ⟨F,f⟩ x hx
    obtain ⟨j,_,a⟩ := f x hx
    exact ⟨j,a⟩

namespace Signed
open Projection
variable {A B : Type}

def Short (s : System A) := ∀ c, s c → ∃ L : List A, ∀ a b, c a b → a ∈ L

theorem short_closed {s : System A} (h : Short s) :
    Closed (V := fun _ : A => Prop) (models s) := by
  intro x approx c hc
  obtain ⟨L,g⟩ := h c hc
  obtain ⟨y,m,e⟩ := approx L
  obtain ⟨a,b,t,d⟩ := m c hc
  exact ⟨a,b,t,(e a (g a b t)) ▸ d⟩

/-- 有限析取的任意合取，额外允许任意多辅助问项、重用同一个可见问项。 -/
def Expressible (R : (A → Prop) → Prop) :=
  ∃ (B : Type) (j : A → B) (s : System B), Short s ∧
    R = fun y => ∃ x, models s x ∧ (x ∘ j) = y

def ban (L : List A) (p : A → Prop) : Clause A :=
  fun a b => a ∈ L ∧ ¬(p a ↔ b = true)

def clauses (R : (A → Prop) → Prop) : System A :=
  fun c => ∃ L p, (¬∃ x, R x ∧ ∀ a ∈ L, x a = p a) ∧ c = ban L p

theorem direct (R : (A → Prop) → Prop) (h : Closed (V := fun _ : A => Prop) R) :
    Short (clauses R) ∧ R = models (clauses R) := by
  constructor
  · rintro _ ⟨L,p,_,rfl⟩
    exact ⟨L,fun _ _ t => t.1⟩
  · funext x
    apply propext
    constructor
    · rintro ok _ ⟨L,p,no,rfl⟩
      apply Classical.byContradiction
      intro n
      refine no ⟨x,ok,fun a m => ?_⟩
      by_cases hx : x a
      · have hp : p a ↔ true = true := Classical.byContradiction fun fail =>
          n ⟨a,true,⟨m,fail⟩,by simp [hx]⟩
        exact propext ((show x a ↔ true = true by simp [hx]).trans hp.symm)
      · have hp : p a ↔ false = true := Classical.byContradiction fun fail =>
          n ⟨a,false,⟨m,fail⟩,by simp [hx]⟩
        exact propext ((show x a ↔ false = true by simp [hx]).trans hp.symm)
    · intro m
      apply h x
      intro L
      apply Classical.byContradiction
      intro no
      obtain ⟨a,b,⟨_,bad⟩,ok⟩ := m (ban L x) ⟨L,x,no,rfl⟩
      exact bad ok

theorem expressible_iff (R : (A → Prop) → Prop) :
    Expressible R ↔ Closed (V := fun _ : A => Prop) R := by
  constructor
  · rintro ⟨B,j,s,small,rfl⟩
    apply image_closed (W := fun _ : A => Prop) truth_small _ (short_closed small)
    intro a v
    refine on_closed (V := fun _ : B => Prop) (P := fun x => x (j a) = v) (L := [j a]) ?_
    exact fun x y e hx => (e (j a) List.mem_cons_self).symm.trans hx
  · intro h
    obtain ⟨s,e⟩ := direct R h
    refine ⟨A,id,clauses R,s,?_⟩
    funext x
    apply propext
    constructor
    · exact fun hx => ⟨x,congrFun e x ▸ hx,rfl⟩
    · rintro ⟨y,m,rfl⟩
      exact (congrFun e y).symm ▸ m

/-- 有界记录下的单后件障碍来自合取闭包。有限析取没有这项限制。 -/
theorem alternatives (i : A) (both : Prop) :
    Expressible (CorpusBoundary.Alternatives.allowed A both) ∧
    ¬CorpusBoundary.Representable (CorpusBoundary.Alternatives.allowed A both) := by
  refine ⟨(expressible_iff _).mpr ?_,CorpusBoundary.Alternatives.no_hidden_fix i both⟩
  intro x h a
  obtain ⟨y,hy,e⟩ := h [(a,false),(a,true)]
  have l := e (a,false) (by simp)
  have r := e (a,true) (by simp)
  rw [← l,← r]
  exact hy a

end Signed

namespace Signed
open CorpusBoundary
variable {A : Type}

/-- 可见模型族已能用有限析取表示时，回到单后件语言所需补查的恰是二元交。 -/
theorem horn_iff {R : (A → Prop) → Prop} (h : Expressible R) :
    Representable R ↔ ∀ x y, R x → R y → R (fun i => x i ∧ y i) := by
  refine ⟨fun p _ _ => both_models p,fun both => ?_⟩
  have cl := (expressible_iff R).mp h
  apply representable_iff.mpr
  constructor
  · rintro F sub ⟨x,hx⟩
    apply cl
    intro L
    suffices merge : ∃ y, R y ∧ (∀ i, meet F i → y i) ∧ (∀ i ∈ L, y i → meet F i) by
      obtain ⟨y,ok,lo,hi⟩ := merge
      exact ⟨y,ok,fun i m => propext ⟨hi i m,lo i⟩⟩
    induction L with
    | nil => exact ⟨x,sub x hx,fun i b => b x hx,by simp⟩
    | cons i L ih =>
      obtain ⟨y,ok,lo,hi⟩ := ih
      by_cases p : meet F i
      · refine ⟨y,ok,lo,fun j m => ?_⟩
        rcases List.mem_cons.mp m with rfl|n
        · exact fun _ => p
        · exact hi j n
      · obtain ⟨z,hz,n⟩ : ∃ z, F z ∧ ¬z i := Classical.byContradiction fun fail =>
          p fun z a => Classical.byContradiction fun r => fail ⟨z,a,r⟩
        refine ⟨_,both y z ok (sub z hz),fun j b => ⟨lo j b,b z hz⟩,fun j m a => ?_⟩
        rcases List.mem_cons.mp m with rfl|m'
        · exact (n a.2).elim
        · exact hi j m' a.1
  · intro F sub d
    apply cl
    intro L
    have witnesses : ∀ i ∈ L, ∃ x, F x ∧ (Expansion.Tower.Union F i → x i) := by
      intro i _
      by_cases p : Expansion.Tower.Union F i
      · obtain ⟨x,hx,xi⟩ := p
        exact ⟨x,hx,fun _ => xi⟩
      · obtain ⟨x,hx⟩ := d.1
        exact ⟨x,hx,fun h => (p h).elim⟩
    obtain ⟨x,hx,v⟩ := finite_bound d L (fun s i => Expansion.Tower.Union F i → s i)
      (fun _ _ _ st i a p => st i (a p)) witnesses
    exact ⟨x,sub x hx,fun i m => propext ⟨fun a => ⟨x,hx,a⟩,v i m⟩⟩

end Signed

namespace Domain

/-- 固定名册的第 i 个位置必须选取 Fin (n i) 中的元素。
    时刻、患者和条件间的约束形式都不限定。 -/
theorem fixed (n : I → Nat) (C : J → Values (fun i => Fin (n i)) → Prop)
    (h : ∀ j, Closed (C j)) : (∃ x, ∀ j, C j x) ↔ Trials C :=
  compact (small_tight C (fun i => ⟨List.finRange (n i),List.mem_finRange⟩)) h

theorem in_sum {i : Nat} {F : List Nat} (m : i ∈ F) : i ≤ F.sum := by
  induction F with
  | nil => contradiction
  | cons a l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp m with rfl|n
    · omega
    · have := ih n
      omega

/-- 即使只看一格，放开该格的取值域也可失去紧致性。 -/
theorem escaping :
    Trials (fun (j : Nat) (x : Unit → Nat) => j < x ()) ∧
    (∀ j : Nat, On (V := fun _ : Unit => Nat) [()] (fun x => j < x ())) ∧
    ¬∃ x : Unit → Nat, ∀ j, j < x () := by
  refine ⟨fun F => ⟨fun _ => F.sum + 1,fun _ m => Nat.lt_succ_of_le (in_sum m)⟩,?_,?_⟩
  · exact fun _ _ _ e a => Nat.lt_of_lt_of_le a (Nat.le_of_eq (e () List.mem_cons_self))
  · exact fun ⟨x,h⟩ => Nat.lt_irrefl _ (h (x ()))

end Domain

namespace Course
open WarmCourse

/-- 第 t 次的触发既由模型判断，见证的位置又可以依模型而变。
    若全体允许模型可用有限违例刻画，则对每个 t 分别能找一个共同上界。 -/
def Deadline {X : Type u} (P : X → Prop) (fire hit : X → Times) :=
  ∀ t, ∃ n, ∀ x, P x → fire x t → ∃ j, t < j ∧ j ≤ n ∧ hit x j

def Local (a : Values V → Times) :=
  ∀ t, ∃ L : List I, ∀ x y, (∀ i ∈ L, x i = y i) → (a x t ↔ a y t)

variable {P : Values V → Prop} {f g : Values V → Times}

theorem necessary (sm : Small V) (p : Closed P) (a : Local f) (b : Local g)
    (duty : ∀ x, P x → ∀ t, f x t → Later (g x) t) : Deadline P f g := by
  intro t
  let Q := fun j x => f x t → t < j ∧ g x j
  have q : ∀ j, Closed (V := V) (fun x => ¬Q j x) := by
    intro j x h
    obtain ⟨K,hk⟩ := a t
    obtain ⟨L,hl⟩ := b j
    obtain ⟨y,no,e⟩ := h (K ++ L)
    have u := hk y x (fun _ m => e _ (List.mem_append_left _ m))
    have v := hl y x (fun _ m => e _ (List.mem_append_right _ m))
    exact fun eq => no fun fy => ⟨(eq (u.mp fy)).1,v.mpr (eq (u.mp fy)).2⟩
  have all : ∀ x, P x → ∃ j, Q j x := by
    intro x hx
    by_cases trigger : f x t
    · obtain ⟨u,m⟩ := duty x hx t trigger
      exact ⟨u,fun _ => m⟩
    · exact ⟨0,fun z => (trigger z).elim⟩
  obtain ⟨F,hF⟩ := (finite_cover sm p Q q).mp all
  refine ⟨F.sum,fun x hx trigger => ?_⟩
  obtain ⟨j,m,v⟩ := hF x hx
  exact ⟨j,(v trigger).1,Domain.in_sum m,(v trigger).2⟩

theorem realize (a : Local f) (b : Local g) (d : Deadline P f g)
    (x : Values V) (h : ∀ L : List I, ∃ y, P y ∧ ∀ i ∈ L, y i = x i) :
    ∀ t, f x t → Later (g x) t := by
  intro t start
  obtain ⟨n,unif⟩ := d t
  obtain ⟨K,hk⟩ := a t
  let L := fun j => Classical.choose (b j)
  obtain ⟨y,hy,e⟩ := h (K ++ (List.range (n + 1)).flatMap L)
  have first := (hk y x (fun _ m => e _ (List.mem_append_left _ m))).mpr start
  obtain ⟨j,gt,le,hit⟩ := unif y hy first
  refine ⟨j,gt,(Classical.choose_spec (b j) y x ?_).mp hit⟩
  exact fun i m => e i (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨j,List.mem_range.mpr (Nat.lt_succ_of_le le),m⟩))

/-- 沿用三焦病程的八列，四处事件、两处未治、俱急和逆传。
    每格是完整模型里的真值，不以空白记录作明否。 -/
abbrev Key := Fin 8 × Nat
abbrev Log := Key → Prop
def row (i : Fin 8) (x : Log) (t : Nat) := x (i,t)

def positions (x : Log) : Positions :=
  ⟨row 0 x,row 1 x,row 2 x,row 3 x,⟨row 4 x,row 5 x,row 6 x,row 7 x⟩⟩

def pack (p : Positions) : Log
  | (0,t) => p.upper t
  | (1,t) => p.middle t
  | (2,t) => p.lower t
  | (3,t) => p.sac t
  | (4,t) => p.conditions.upperUntreated t
  | (5,t) => p.conditions.middleUntreated t
  | (6,t) => p.conditions.urgent t
  | (7,t) => p.conditions.reverse t

theorem entire (p : Positions) : positions (pack p) = p := rfl

def permitted (B : Log → Prop) (x : Log) :=
  B x ∧ ∃ p, Common p ∧ places p = positions x

theorem located (B : Log → Prop) (x : Log) :
    permitted B x ↔ B x ∧ Located (positions x) :=
  and_congr_right (fun _ => recover_positions _)

def together (i j : Fin 8) (x : Log) (t : Nat) := x (i,t) ∧ x (j,t)

theorem one_read (i : Fin 8) : Local (V := fun _ : Key => Prop) (row i) :=
  fun t => ⟨[(i,t)],fun _ _ h => Iff.of_eq (h _ List.mem_cons_self)⟩

theorem two_reads (i j : Fin 8) : Local (V := fun _ : Key => Prop) (together i j) :=
  fun t => ⟨[(i,t),(j,t)],fun _ _ h =>
    and_congr (Iff.of_eq (h (i,t) (by simp))) (Iff.of_eq (h (j,t) (by simp)))⟩

def Windows (B : Log → Prop) :=
  Deadline (permitted B) (together 0 4) (row 1) ∧
  Deadline (permitted B) (together 1 5) (row 2) ∧
  Deadline (permitted B) (row 7) (row 3)

/-- 完整的三焦位置史可投影自任意多个有限析取条件，当且仅当三种
    后续义务各自有逐起点的统一上界。背景是另给的闭条件。 -/
theorem history_iff (B : Log → Prop) (closed : Closed (V := fun _ : Key => Prop) B) :
    Signed.Expressible (permitted B) ↔ Windows B := by
  rw [Signed.expressible_iff]
  constructor
  · intro c
    have fit := fun x h => ((located B x).mp h).2.moves
    exact ⟨necessary truth_small c (two_reads 0 4) (one_read 1)
      (fun x h t a => (fit x h).upper t a.1 a.2),
      necessary truth_small c (two_reads 1 5) (one_read 2)
      (fun x h t a => (fit x h).middle t a.1 a.2),
      necessary truth_small c (one_read 7) (one_read 3) (fun x h => (fit x h).reverse)⟩
  · rintro ⟨u,m,r⟩ x h
    have approx : ∀ L : List Key, ∃ y, B y ∧ Located (positions y) ∧ ∀ i ∈ L, y i = x i := by
      intro L
      obtain ⟨y,p,e⟩ := h L
      have a := (located B y).mp p
      exact ⟨y,a.1,a.2,e⟩
    have bg : B x := by
      apply closed x
      intro L
      obtain ⟨y,b,_,e⟩ := approx L
      exact ⟨y,b,e⟩
    refine (located B x).mpr ⟨bg,⟨?_,?_,?_,?_,⟨?_,?_,?_,?_⟩⟩⟩
    · obtain ⟨y,_,g,e⟩ := approx [(0,0)]
      exact (Iff.of_eq (e _ List.mem_cons_self)).mp g.onset
    · intro t a
      obtain ⟨y,_,g,e⟩ := approx [(1,t)]
      exact g.entry t ((Iff.of_eq (e _ List.mem_cons_self)).mpr a)
    · intro t a
      obtain ⟨y,_,g,e⟩ := approx [(3,t),(0,t)]
      have d := g.inward t ((Iff.of_eq (e _ List.mem_cons_self)).mpr a)
      exact ⟨d.1,(Iff.of_eq (e (0,t) (by simp))).mp d.2⟩
    · intro t a
      obtain ⟨y,_,g,e⟩ := approx ((2,t) :: (List.range t).map (fun j => (1,j)))
      obtain ⟨j,lt,b⟩ := g.via t ((Iff.of_eq (e _ List.mem_cons_self)).mpr a)
      exact ⟨j,lt,(Iff.of_eq (e (1,j) (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨j,List.mem_range.mpr lt,rfl⟩)))).mp b⟩
    · exact fun t a k => realize (two_reads 0 4) (one_read 1) u x h t ⟨a,k⟩
    · exact fun t a k => realize (two_reads 1 5) (one_read 2) m x h t ⟨a,k⟩
    · intro t a
      obtain ⟨y,_,g,e⟩ := approx [(6,t),(0,t),(1,t)]
      have d := g.moves.urgent t ((Iff.of_eq (e _ List.mem_cons_self)).mpr a)
      exact ⟨(Iff.of_eq (e (0,t) (by simp))).mp d.1,
        (Iff.of_eq (e (1,t) (by simp))).mp d.2⟩
    · exact realize (one_read 7) (one_read 3) r x h

/-- 有窗口时，任意多可据有限反例排除的追加记录，可以逐批核对。
    同一个共同过程保留 B 和全部记录。 -/
theorem records {B : Log → Prop} (closed : Closed (V := fun _ : Key => Prop) B)
    (w : Windows B) (C : J → Log → Prop)
    (h : ∀ j, Closed (V := fun _ : Key => Prop) (C j)) :
    (∃ x, permitted B x ∧ ∀ j, C j x) ↔
      ∀ F : List J, ∃ x, permitted B x ∧ ∀ j ∈ F, C j x :=
  fiber truth_small ((Signed.expressible_iff _).mp ((history_iff B closed).mpr w)) h

/-- 无额外期限时，逐批明排中焦仍有共同过程，一并明排则不行。
    0 时上焦未治是明确给定的试验条件。 -/
def delay (t : Nat) (x : Log) := x (4,0) ∧ ¬x (1,t)

theorem finite_delay (F : List Nat) :
    ∃ x, permitted (fun _ => True) x ∧ ∀ j ∈ F, delay j x := by
  let p := exampleAt (F.sum+1) (F.sum+2) (F.sum+3) False
  have ok : Common p := example_ok _ _ _ _ (by omega) (by omega) (by omega)
  refine ⟨pack (places p),⟨trivial,p,ok,rfl⟩,fun j m => ⟨rfl,?_⟩⟩
  change ¬j = F.sum+1
  have := Domain.in_sum m
  omega

theorem no_delay :
    ¬∃ x, permitted (fun _ => True) x ∧ ∀ j, delay j x := by
  rintro ⟨x,fit,h⟩
  have l := ((located _ x).mp fit).2
  obtain ⟨j,_,m⟩ := l.moves.upper 0 l.onset (h 0).1
  exact (h j).2 m

theorem no_finite_language :
    ¬Signed.Expressible (permitted (fun _ => True)) := by
  intro e
  have c : ∀ j, Closed (V := fun _ : Key => Prop) (delay j) := by
    intro j x h
    obtain ⟨y,⟨a,b⟩,f⟩ := h [(4,0),(1,j)]
    exact ⟨(Iff.of_eq (f _ List.mem_cons_self)).mp a,
      fun m => b ((Iff.of_eq (f (1,j) (by simp))).mpr m)⟩
  exact no_delay ((fiber truth_small ((Signed.expressible_iff _).mp e) c).mpr finite_delay)

/-- 已核的三次后续事件。另有明确的触发范围限制，不靠未记排除其他起点。
    其余事件仍可在任意自然时刻发生。 -/
def panel (x : Log) :=
  x (1,1) ∧ x (2,2) ∧ x (3,3) ∧
  ∀ t, (x (4,t) → t = 0) ∧ (x (5,t) → t = 1) ∧ (x (7,t) → t = 0)

theorem panel_closed : Closed (V := fun _ : Key => Prop) panel := by
  intro x h
  obtain ⟨y,⟨a,b,c,_⟩,f⟩ := h [(1,1),(2,2),(3,3)]
  refine ⟨(Iff.of_eq (f _ List.mem_cons_self)).mp a,
    (Iff.of_eq (f (2,2) (by simp))).mp b,(Iff.of_eq (f (3,3) (by simp))).mp c,?_⟩
  intro t
  obtain ⟨z,⟨_,_,_,ok⟩,g⟩ := h [(4,t),(5,t),(7,t)]
  exact ⟨fun v => (ok t).1 ((Iff.of_eq (g _ List.mem_cons_self)).mpr v),
    fun v => (ok t).2.1 ((Iff.of_eq (g (5,t) (by simp))).mpr v),
    fun v => (ok t).2.2 ((Iff.of_eq (g (7,t) (by simp))).mpr v)⟩

theorem panel_windows : Windows panel := by
  refine ⟨fun t => ⟨1,?_⟩,fun t => ⟨2,?_⟩,fun t => ⟨3,?_⟩⟩
  · intro x h u
    have e := (h.1.2.2.2 t).1 u.2
    exact ⟨1,by omega,by decide,h.1.1⟩
  · intro x h u
    have e := (h.1.2.2.2 t).2.1 u.2
    exact ⟨2,by omega,by decide,h.1.2.1⟩
  · intro x h u
    have e := (h.1.2.2.2 t).2.2 u
    exact ⟨3,by omega,by decide,h.1.2.2.1⟩

/-- 位置史有有限析取表示，三项触发均可达。时刻二是否仍有中焦未定。 -/
theorem panel_live :
    Signed.Expressible (permitted panel) ∧
    ∃ x y, permitted panel x ∧ permitted panel y ∧
      together 0 4 x 0 ∧ together 1 5 x 1 ∧ row 7 x 0 ∧ ¬x (1,2) ∧ y (1,2) := by
  let p := exampleAt 1 2 3 True
  refine ⟨(history_iff _ panel_closed).mpr panel_windows,
    pack (places p),pack (places diffuse),
    ⟨?_,p,example_ok _ _ _ _ (by decide) (by decide) (by decide),rfl⟩,
    ⟨?_,diffuse,diffuse_live.1,rfl⟩,
    ⟨.inl (.inl rfl),rfl⟩,⟨rfl,rfl⟩,rfl,?_,.inr rfl⟩
  · exact ⟨rfl,.inr ⟨rfl,trivial⟩,rfl,fun _ => ⟨id,id,id⟩⟩
  · exact ⟨.inl rfl,.inl ⟨rfl,id⟩,rfl,fun _ => ⟨id,id,id⟩⟩
  · change ¬(2 : Nat) = 1
    decide

end Course

/-- 必然性的有限证据仍须有整个背景非空。保证每个反答案能由有限违例排除
    时，一批有限要求已经足以推出该答案。 -/
theorem forced_iff (sm : Small V) {C : J → Values V → Prop} (c : ∀ j, Closed (C j))
    (Q : Values V → Prop) (neg : Closed (fun x => ¬Q x)) :
    Forced (fun x => ∀ j, C j x) Q ↔ Trials C ∧
      ∃ F : List J, ∀ x, (∀ j ∈ F, C j x) → Q x := by
  have all := compact (small_tight C sm) c
  constructor
  · rintro ⟨live,h⟩
    refine ⟨all.mp live,Classical.byContradiction ?_⟩
    intro no
    have t : ∀ F : List J, ∃ x, ¬Q x ∧ ∀ j ∈ F, C j x := by
      intro F
      apply Classical.byContradiction
      intro bad
      exact no ⟨F,fun x ok => Classical.byContradiction fun z => bad ⟨x,z,ok⟩⟩
    obtain ⟨x,n,a⟩ := (fiber sm neg c).mpr t
    exact n (h x a)
  · rintro ⟨trials,F,f⟩
    exact ⟨all.mpr trials,fun x hx => f x (fun j _ => hx j)⟩

namespace Search
variable [DecidableEq I]

def put (x : Values V) (i : I) (a : V i) : Values V :=
  fun j => if e : i = j then e ▸ a else x j

def candidates (pool : ∀ i, List (V i)) (seed : Values V) : List I → List (Values V)
  | [] => [seed]
  | i :: L => (candidates pool seed L).flatMap (fun x => (pool i).map (put x i))

theorem extend (pool : ∀ i, List (V i)) (all : ∀ i a, a ∈ pool i) (seed x : Values V)
    (L : List I) : ∃ y ∈ candidates pool seed L, ∀ i ∈ L, x i = y i := by
  induction L with
  | nil => exact ⟨seed,by simp [candidates]⟩
  | cons i L ih =>
    obtain ⟨y,m,e⟩ := ih
    refine ⟨put y i (x i),List.mem_flatMap.mpr ⟨y,m,List.mem_map_of_mem (all i (x i))⟩,?_⟩
    intro j hj
    by_cases eq : i = j
    · subst j
      simp [put]
    · have t := (List.mem_cons.mp hj).resolve_left (Ne.symm eq)
      simp [put,eq,e j t]


def keys : List I → List I
  | [] => []
  | i :: L =>
    let tail := keys L
    if i ∈ tail then tail else i :: tail

theorem keep_keys (L : List I) : L ⊆ keys L := by
  induction L with
  | nil => exact fun _ m => m
  | cons i L ih =>
    intro j m
    rw [keys]
    split
    · rename_i h
      exact (List.mem_cons.mp m).elim (fun e => e.symm ▸ h) (fun z => ih z)
    · exact (List.mem_cons.mp m).elim (fun e => List.mem_cons.mpr (.inl e))
        (fun z => List.mem_cons_of_mem i (ih z))

/-- 有可判定键、明列的有限域与可计算的局部检验时，每一批都有实算入口。
    对未触及的坐标只要求有一个底值。 -/
def scan (pool : ∀ i, List (V i)) (seed : Values V) (support : J → List I)
    (check : J → Values V → Bool) (F : List J) : Bool :=
  (candidates pool seed (keys (F.flatMap support))).any fun x => F.all (fun j => check j x)

theorem batch_iff (pool : ∀ i, List (V i)) (all : ∀ i a, a ∈ pool i)
    (seed : Values V) (support : J → List I) (check : J → Values V → Bool)
    (h : ∀ j, On (support j) (fun x => check j x = true)) (F : List J) :
    scan pool seed support check F = true ↔ ∃ x, ∀ j ∈ F, check j x = true := by
  constructor
  · intro ok
    obtain ⟨x,_,f⟩ := List.any_eq_true.mp ok
    exact ⟨x,List.all_eq_true.mp f⟩
  · rintro ⟨x,g⟩
    obtain ⟨y,m,e⟩ := extend pool all seed x (keys (F.flatMap support))
    refine List.any_eq_true.mpr ⟨y,m,List.all_eq_true.mpr ?_⟩
    intro j hj
    exact h j x y (fun i hi => e i (keep_keys _ (List.mem_flatMap.mpr ⟨j,hj,hi⟩))) (g j hj)

theorem global_iff (pool : ∀ i, List (V i)) (all : ∀ i a, a ∈ pool i)
    (seed : Values V) (support : J → List I) (check : J → Values V → Bool)
    (h : ∀ j, On (support j) (fun x => check j x = true)) :
    (∃ x, ∀ j, check j x = true) ↔ ∀ F, scan pool seed support check F = true := by
  have sm : Small V := fun i => ⟨pool i,all i⟩
  exact (compact (small_tight _ sm) (fun j => on_closed (h j))).trans
    (forall_congr' (fun F => (batch_iff pool all seed support check h F).symm))

end Search

namespace Circuit
open Search

/-- 前 n 条要求相邻两值相等，第 n 条要求首尾不同，其余各条恒真。 -/
def gate (n i : Nat) (x : Nat → Bool) :=
  if i < n then x i == x (i+1) else if i = n then x n != x 0 else true

def reads (n i : Nat) := if i < n then [i,i+1] else if i = n then [n,0] else []

theorem support (n i : Nat) :
    On (V := fun _ : Nat => Bool) (reads n i) (fun x => gate n i x = true) := by
  intro x y e t
  by_cases h : i < n
  · have a := e i (by simp [reads,h])
    have b := e (i+1) (by simp [reads,h])
    simpa only [gate,h,if_true,← a,← b] using t
  · by_cases v : i = n
    · have a := e n (by simp [reads,v])
      have b := e 0 (by simp [reads,v])
      simpa [gate,v,← a,← b] using t
    · simp [gate,h,v]

def run (n : Nat) (F : List Nat) :=
  scan (V := fun _ : Nat => Bool) (fun _ => [false,true]) (fun _ => false)
    (reads n) (gate n) F

/-- 反证长度无统一上界。每一条都不可少。 -/
theorem exact (n : Nat) (F : List Nat) : run n F = true ↔ ∃ j ≤ n, j ∉ F := by
  unfold run
  rw [batch_iff _ (fun _ b => by cases b <;> simp) _ _ _ (support n)]
  constructor
  · rintro ⟨x,h⟩
    apply Classical.byContradiction
    intro no
    have mem : ∀ j, j ≤ n → j ∈ F := fun j t =>
      Classical.byContradiction fun m => no ⟨j,t,m⟩
    have chain : ∀ j, j ≤ n → x j = x 0 := by
      intro j
      induction j with
      | zero => exact fun _ => rfl
      | succ j ih =>
        intro t
        have a := h j (mem j (by omega))
        have b : x j = x (j+1) := by simpa [gate,show j < n by omega] using a
        exact b.symm.trans (ih (by omega))
    have e := h n (mem n (Nat.le_refl _))
    simp [gate,chain n (Nat.le_refl _)] at e
  · rintro ⟨j,le,no⟩
    refine ⟨fun i => decide (i ≤ j),fun i m => ?_⟩
    have ne : i ≠ j := by rintro rfl; exact no m
    by_cases lt : i < n
    · have e : i ≤ j ↔ i+1 ≤ j := by omega
      simp [gate,lt,e]
    · by_cases v : i = n
      · have p : ¬n ≤ j := by omega
        simp [gate,v,p]
      · simp [gate,lt,v]

theorem triangle :
    run 2 [0,1,2] = false ∧ run 2 [0,1] = true ∧ run 2 [0,2] = true ∧ run 2 [1,2] = true := by
  decide

end Circuit

namespace Bridges
open Unification Projection
variable {A B : Type}

/-- 原来的有向律和有限选择均符合短子句条件。选择项要求相斥的部分
    须按原选择语义另验。 -/
theorem short_legacy (laws : Global.Joint.Law Int → Prop)
    (choices : Global.Solver.Options.Choice → Prop) :
    Signed.Short (fun c => (∃ r, laws r ∧ rule r = c) ∨
      (∃ q, choices q ∧ members q = c)) := by
  rintro _ (⟨r,_,rfl⟩|⟨q,_,rfl⟩)
  · refine ⟨r.needs ++ r.gives.toList,?_⟩
    rintro a b (⟨_,m⟩|⟨_,e⟩)
    · exact List.mem_append_left _ m
    · exact List.mem_append_right _ (by simp [e])
  · refine ⟨q.trigger :: q.members.map Prod.fst,?_⟩
    rintro a b (⟨_,rfl⟩|⟨_,p,m,rfl⟩)
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem m)

def condition (k : Family B A) : B ⊕ Line k → (A → Prop) → Prop
  | .inl i,x => k.theory i (view k x i)
  | .inr j,x => sat x j.val

theorem all_conditions (k : Family B A) (x : A → Prop) :
    (∀ j, condition k j x) ↔ fits k x := by
  constructor
  · exact fun h => ⟨fun i => h (.inl i),fun c hc => h (.inr ⟨c,hc⟩)⟩
  · rintro ⟨a,b⟩ (i|j)
    · exact a i
    · exact b j.val j.property

/-- 如果每家本身也符合有限违例条件，可以只给一家整行，其余各家与桥律
    逐批同时检验，无需事先为其他各家选定原模型。 -/
theorem one_finite (k : Family B A) (i : B) (short : Signed.Short k.bridge)
    (ok : ∀ b, Closed (V := fun _ : A => Prop) (fun v => k.theory b (view k v b))) :
    ExactProjection (whole k i) (fits k) (fun v => view k v i) ↔
    ∀ m, whole k i m → ∀ F : List (B ⊕ Line k),
      ∃ x, view k x i = m ∧ ∀ j ∈ F, condition k j x := by
  have c : ∀ j, Closed (V := fun _ : A => Prop) (condition k j) := by
    rintro (b|t)
    · exact ok b
    · intro x h
      obtain ⟨L,s⟩ := short _ t.property
      obtain ⟨y,⟨a,b,l,e⟩,p⟩ := h L
      exact ⟨a,b,l,(p a (s a b l)) ▸ e⟩
  have pin : ∀ m, Closed (V := fun _ : A => Prop) (fun v => view k v i = m) := by
    intro m x h
    funext a
    obtain ⟨y,e,p⟩ := h [a]
    rw [← e]
    exact congrArg (fun q => k.visible i a ∧ q) (p _ List.mem_cons_self).symm
  have e : fits k = fun x => ∀ j, condition k j x :=
    funext fun x => propext (all_conditions k x).symm
  rw [e]
  exact extension_iff truth_small (whole k i) (fun v => view k v i) (fun m _ => pin m) c
    (fun x h => ⟨h (.inl i),fun _ p => p.1⟩)

open TreeExtension TreeExtension.Wuling in
/-- 同一份四候表的全部病史限制允许任意循环。
    保留《金匮要略》和《伤寒论》两份旧视图，逐批检验须始终固定该表。 -/
theorem wuling {E : Type u} (C : (E → Signs) → Prop)
    (D : (E → Signs) → J → (E → Bool) → Prop)
    (h : ∀ r j, Closed (V := fun _ : E => Bool) (D r j)) :
    let H := fun r a => ∀ j, D r j a
    (∀ i, ExactProjection (books C H i) (Joint (books C H)) (fun g => cut g i)) ↔
      ∀ r, C r → Trials (D r) := by
  dsimp only
  rw [projection_iff_history]
  have sm : Small (fun _ : E => Bool) :=
    fun _ => ⟨[false,true],fun b => by cases b <;> simp⟩
  exact forall_congr' fun r => imp_congr_right fun _ => compact (small_tight _ sm) (h r)

end Bridges

namespace Signed
open CorpusBoundary
variable {A : Type}

/-- 两种规则语言的完整关系。 -/
theorem languages (R : (A → Prop) → Prop) :
    Representable R ↔ Expressible R ∧ ∀ x y, R x → R y → R (fun i => x i ∧ y i) := by
  refine ⟨fun h => ⟨?_,fun _ _ => both_models h⟩,fun ⟨e,b⟩ => (horn_iff e).mpr b⟩
  obtain ⟨i,u⟩ := representable_iff.mp h
  apply (expressible_iff _).mpr
  intro x approx
  apply rebuild i u x
  intro b a rule body
  obtain ⟨y,ok,e⟩ := approx (b ++ a.toList)
  have f := rule y ok (fun j m => (Iff.of_eq (e j (List.mem_append_left _ m))).mpr (body j m))
  cases a with
  | none => exact f
  | some j => exact (Iff.of_eq (e j (List.mem_append_right _ (by simp)))).mp f

end Signed
end MedicalHarness.Unified.Compact
