import MedicalHarness.Unified.Core
import MedicalHarness.Global.Correspondence
import MedicalHarness.Global.Solver.Options
import MedicalHarness.Studies.LS56
import MedicalHarness.Studies.SW21
import MedicalHarness.Studies.NJ48
import MedicalHarness.Studies.NJ30
import MedicalHarness.Studies.JG24

/-!
旧结构及读法预先固定。新增谓词可有不同元数，X 是谓词名连同诸实参的类型。
旧语言条件在相应旧模型中求值；对新谓词只允许有限个正前件、至多一个正结论。
不限制学说、实参、旧模型和律的总数。末节核对五味的不同关系。
-/
namespace MedicalHarness.Unified.Expansion

universe u v w
variable {I : Type u} {X : Type v} {M : Type w}

/-- I 可按单条律、学派、文本层次或候选对应分组。none 表示矛盾。 -/
abbrev Rules (I : Type u) (X : Type v) := I → List X → Option X → Prop

def Fits (T : Rules I X) (J : I → Prop) (E : X → Prop) (m : Option X → Prop) :=
  ¬m none ∧ (∀ x, E x → m (some x)) ∧
    ∀ i, J i → ∀ b a, T i b a → (∀ x ∈ b, m (some x)) → m a

def Feasible (T : Rules I X) (J : I → Prop) (E : X → Prop) :=
  ∃ m, Fits T J E m

inductive Derives (T : Rules I X) (J : I → Prop) (E : X → Prop) : Option X → Prop where
  | given (x : X) : E x → Derives T J E (some x)
  | step (i : I) (b : List X) (a : Option X) :
      J i → T i b a → (∀ x ∈ b, Derives T J E (some x)) → Derives T J E a

variable {T : Rules I X} {J K : I → Prop} {E : X → Prop} {a : Option X}

theorem least (d : Derives T J E a) {m} (h : Fits T J E m) : m a := by
  induction d with
  | given x e => exact h.2.1 x e
  | step i b y j r _ ih => exact h.2.2 i j b y r ih

theorem canonical (h : ¬Derives T J E none) : Fits T J E (Derives T J E) :=
  ⟨h, Derives.given, fun i j b y => Derives.step i b y j⟩

/-- 由旧结构生成全部被迫的新断言。最小解释仅为一份见证。 -/
theorem extension_iff : Feasible T J E ↔ ¬Derives T J E none :=
  ⟨fun ⟨_,h⟩ d => h.1 (least d h), fun h => ⟨_,canonical h⟩⟩

theorem compelled (live : Feasible T J E) :
    (∀ m, Fits T J E m → m a) ↔ Derives T J E a :=
  ⟨fun h => h _ (canonical (extension_iff.mp live)), fun h _ v => least h v⟩

def add {A : Type u} (s : A → Prop) (a : A) (x : A) := s x ∨ x = a

theorem refusal (x : X) :
    (∀ m, Fits T J E m → ¬m (some x)) ↔ Derives T J (add E x) none := by
  constructor
  · intro no
    apply Classical.byContradiction
    intro n
    obtain ⟨m,h⟩ := extension_iff.mpr n
    exact no m ⟨h.1,fun z e => h.2.1 z (.inl e),h.2.2⟩ (h.2.1 x (.inr rfl))
  · intro d m h yes
    apply h.1
    apply least d
    refine ⟨h.1,?_,h.2.2⟩
    rintro z (e|rfl)
    · exact h.2.1 z e
    · exact yes

/-- 允许把比较中的两个新判断放在任意位置，且允许合取、递归和传递。
在每种相容解释中都须区分它们，当且仅当一个已被强制而另一个被排除。 -/
theorem distinction (live : Feasible T J E) (x y : X) :
    (∀ m, Fits T J E m → ¬(m (some x) ↔ m (some y))) ↔
    (Derives T J E (some x) ∧ Derives T J (add E y) none) ∨
    (Derives T J E (some y) ∧ Derives T J (add E x) none) := by
  constructor
  · intro h
    have sep := h _ (canonical (extension_iff.mp live))
    by_cases hx : Derives T J E (some x)
    · exact .inl ⟨hx,(refusal y).mp fun m v hy =>
        h m v ⟨fun _ => hy, fun _ => least hx v⟩⟩
    · have hy : Derives T J E (some y) :=
        Classical.byContradiction fun n => sep ⟨fun e => (hx e).elim, fun e => (n e).elim⟩
      exact .inr ⟨hy,(refusal x).mp fun m v ex =>
        h m v ⟨fun _ => least hy v, fun _ => ex⟩⟩
  · rintro (⟨dx,ny⟩|⟨dy,nx⟩) m h eq
    · exact (refusal y).mpr ny m h (eq.mp (least dx h))
    · exact (refusal x).mpr nx m h (eq.mpr (least dy h))

/-- 每一项或能推出，或补入后必矛盾，才没有两个不同的新解释。 -/
theorem unique_iff (live : Feasible T J E) :
    (∀ m n, Fits T J E m → Fits T J E n → ∀ x, (m (some x) ↔ n (some x))) ↔
    ∀ x, Derives T J E (some x) ∨ Derives T J (add E x) none := by
  constructor
  · intro h x
    by_cases yes : Derives T J E (some x)
    · exact .inl yes
    · exact .inr ((refusal x).mp fun m f a =>
        yes ((h _ _ f (canonical (extension_iff.mp live)) x).mp a))
  · intro h m n f g x
    rcases h x with d|d
    · exact ⟨fun _ => least d g,fun _ => least d f⟩
    · exact ⟨fun e => ((refusal x).mpr d m f e).elim,
             fun e => ((refusal x).mpr d n g e).elim⟩


/-- M 中只放旧理论实际允许的完整模型。每一组问题的联合回答由一个函数表示。 -/
def Preserves (F : M → Rules I X) (J : I → Prop) (E : X → Prop) :=
  ∀ s, Feasible (F s) J E

theorem preserve_iff (F : M → Rules I X) :
    Preserves F J E ↔ ∀ s, ¬Derives (F s) J E none :=
  ⟨fun h s => extension_iff.mp (h s),fun h s => extension_iff.mpr (h s)⟩

theorem conservative {F : M → Rules I X} (h : Preserves F J E)
    {Y : Type u} (q : M → Y) (y : Y) (p : M → Prop) :
    ((∃ s m, Fits (F s) J E m ∧ q s = y) ↔ ∃ s, q s = y) ∧
    ((∀ s m, Fits (F s) J E m → p s) ↔ ∀ s, p s) := by
  let U := fun z : M × (Option X → Prop) => Fits (F z.1) J E z.2
  have forget := Core.projection (fun _ => True) U Prod.fst (fun _ _ => trivial)
    (fun s _ => by obtain ⟨m,v⟩ := h s; exact ⟨(s,m),v,rfl⟩)
  constructor
  · simpa only [Core.image,U,Prod.exists,Function.comp_apply,true_and] using
      Iff.of_eq (congrFun (Core.image_eq forget q) y)
  · simpa only [U,Prod.forall,true_implies] using (Core.forall_iff forget p).symm

/-- 旧模型间同一新实参必须得到同值。跨模型允许的区分必须事先进入 X。 -/
def pool (F : M → Rules I X) : Rules I X := fun i b a => ∃ s, F s i b a

theorem shared_iff (F : M → Rules I X) [Nonempty M] :
    (∃ m, ∀ s, Fits (F s) J E m) ↔ ¬Derives (pool F) J E none := by
  rw [← extension_iff]
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨s⟩ := ‹Nonempty M›
    refine ⟨m,(h s).1,(h s).2.1,?_⟩
    rintro i j b x ⟨t,r⟩
    exact (h t).2.2 i j b x r
  · rintro ⟨m,h⟩
    exact ⟨m,fun s => ⟨h.1,h.2.1,fun i j b x r => h.2.2 i j b x ⟨s,r⟩⟩⟩

theorem monotone (h : ∀ i, J i → K i) (d : Derives T J E a) : Derives T K E a := by
  induction d with
  | given x e => exact .given x e
  | step i b y j r _ ih => exact .step i b y (h i j) r ih

theorem restrict (h : ∀ i, J i → K i) (live : Feasible T K E) : Feasible T J E :=
  extension_iff.mpr fun d => extension_iff.mp live (monotone h d)

/-- 收齐一条有限前件律各个子证明用到的学说。 -/
theorem combine (b : List X)
    (p : ∀ x ∈ b, ∃ l : List I, (∀ i ∈ l, J i) ∧ Derives T (· ∈ l) E (some x)) :
    ∃ l : List I, (∀ i ∈ l, J i) ∧ ∀ x ∈ b, Derives T (· ∈ l) E (some x) := by
  induction b with
  | nil => exact ⟨[],by simp⟩
  | cons x b ih =>
    obtain ⟨u,hu,du⟩ := p x (by simp)
    obtain ⟨v,hv,dv⟩ := ih (fun y m => p y (List.mem_cons_of_mem _ m))
    refine ⟨u ++ v,fun i m => ?_,fun y e => ?_⟩
    · exact (List.mem_append.mp m).elim (hu i) (hv i)
    · rcases List.mem_cons.mp e with rfl|h
      · exact monotone (fun _ m => List.mem_append.mpr (.inl m)) du
      · exact monotone (fun _ m => List.mem_append.mpr (.inr m)) (dv y h)

theorem finite_support (d : Derives T J E a) :
    ∃ l : List I, (∀ i ∈ l, J i) ∧ Derives T (· ∈ l) E a := by
  induction d with
  | given x e => exact ⟨[],by simp,.given x e⟩
  | step i b y j r _ ih =>
    obtain ⟨l,hl,dl⟩ := combine b ih
    refine ⟨i :: l,?_,.step i b y (by simp) r ?_⟩
    · intro k e
      rcases List.mem_cons.mp e with rfl|m
      · exact j
      · exact hl k m
    · exact fun x m => monotone (fun _ k => List.mem_cons_of_mem i k) (dl x m)

theorem all_schools :
    Feasible T J E ↔ ∀ l : List I, (∀ i ∈ l, J i) → Feasible T (· ∈ l) E := by
  refine ⟨fun h _ p => restrict p h,fun h => extension_iff.mpr ?_⟩
  intro d
  obtain ⟨l,p,f⟩ := finite_support d
  exact extension_iff.mp (h l p) f

def Maximal (T : Rules I X) (J : I → Prop) (E : X → Prop) :=
  Feasible T J E ∧ ∀ K, (∀ i, J i → K i) → Feasible T K E → ∀ i, K i → J i

theorem maximal_iff :
    Maximal T J E ↔ Feasible T J E ∧ ∀ i, ¬J i →
      ∃ l : List I, i ∈ l ∧ (∀ k ∈ l, add J i k) ∧ Derives T (· ∈ l) E none := by
  unfold Maximal
  rw [Core.maximal_iff (fun s => Feasible T s E) (fun _ _ sub => restrict sub)]
  apply and_congr_right
  intro v
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  change ¬Feasible T (add J i) E ↔ _
  rw [extension_iff,Classical.not_not]
  constructor
  · intro d
    obtain ⟨l,p,f⟩ := finite_support d
    refine ⟨l,?_,p,f⟩
    apply Classical.byContradiction
    intro absent
    exact extension_iff.mp v (monotone (fun k mem =>
      (p k mem).resolve_right (fun e => absent (e ▸ mem))) f)
  · rintro ⟨_,_,p,d⟩
    exact monotone p d

/- 对任意大小的理论族，证明每个可行子族都能扩到极大子族。
以下使用选择来挑可添项，不要求给学说编号。 -/
namespace Tower

abbrev Sub (p q : I → Prop) := ∀ i, p i → q i

theorem trans {p q r : I → Prop} (a : Sub p q) (b : Sub q r) :
    Sub p r := fun i h => b i (a i h)

theorem antisymm {p q : I → Prop} (a : Sub p q) (b : Sub q p) :
    p = q := funext fun i => propext ⟨a i,b i⟩

abbrev Family (I : Type u) := (I → Prop) → Prop
def Union (A : Family I) (i : I) := ∃ p, A p ∧ p i
def Chain (A : Family I) :=
  ∀ p, A p → ∀ q, A q → Sub p q ∨ Sub q p

theorem inUnion {A : Family I} {p} (h : A p) : Sub p (Union A) :=
  fun _ m => ⟨p,h,m⟩

theorem bounded {A : Family I} (ne : ∃ p, A p) (c : Chain A) (l : List I)
    (h : ∀ i ∈ l, Union A i) : ∃ p, A p ∧ ∀ i ∈ l, p i := by
  induction l with
  | nil =>
    obtain ⟨p,yes⟩ := ne
    exact ⟨p,yes,by simp⟩
  | cons i l ih =>
    obtain ⟨p,hp,pi⟩ := h i (by simp)
    obtain ⟨q,hq,ql⟩ := ih (fun _ m => h _ (List.mem_cons_of_mem i m))
    rcases c p hp q hq with a|a
    · exact ⟨q,hq,by simp only [List.forall_mem_cons]; exact ⟨a i pi,ql⟩⟩
    · exact ⟨p,hp,by simp only [List.forall_mem_cons]; exact ⟨pi,fun x m => a x (ql x m)⟩⟩

theorem union_live {A : Family I} (ne : ∃ p, A p) (c : Chain A)
    (ok : ∀ p, A p → Feasible T p E) : Feasible T (Union A) E := by
  apply all_schools.mpr
  intro l h
  obtain ⟨p,v,a⟩ := bounded ne c l h
  exact restrict a (ok p v)

/-- 从原子族出发，可反复扩大一步，也可取非空链的并。 -/
inductive Stage (s : I → Prop) (f : (I → Prop) → I → Prop) : Family I where
  | start : Stage s f s
  | next (p) : Stage s f p → Stage s f (f p)
  | join (A : Family I) : (∃ p, A p) → Chain A →
      (∀ p, A p → Stage s f p) → Stage s f (Union A)

variable {s : I → Prop} {f : (I → Prop) → I → Prop} {p q : I → Prop}

theorem above (grow : ∀ p, Sub p (f p)) (v : Stage s f p) : Sub s p := by
  induction v with
  | start => exact fun _ => id
  | next p _ ih => exact trans ih (grow p)
  | join A ne _ _ ih =>
    obtain ⟨x,h⟩ := ne
    exact trans (ih x h) (inUnion h)

def ClosedBelow (s : I → Prop) (f : (I → Prop) → I → Prop) (p : I → Prop) :=
  ∀ q, Stage s f q → Sub q p → ¬Sub p q → Sub (f q) p

theorem compare (grow : ∀ p, Sub p (f p)) (hp : Stage s f p)
    (stable : ClosedBelow s f p) (hq : Stage s f q) : Sub q p ∨ Sub (f p) q := by
  induction hq with
  | start => exact .inl (above grow hp)
  | next x v ih =>
    rcases ih with a|a
    · by_cases b : Sub p x
      · rw [antisymm a b]
        exact .inr (fun _ => id)
      · exact .inl (stable x v a b)
    · exact .inr (trans a (grow x))
  | join A _ _ _ ih =>
    by_cases sub : Sub (Union A) p
    · exact .inl sub
    · right
      apply Classical.byContradiction
      intro n
      apply sub
      rintro i ⟨x,hx,xi⟩
      exact (ih x hx).elim (fun e => e i xi) (fun e => (n (trans e (inUnion hx))).elim)

theorem stable (grow : ∀ p, Sub p (f p)) (hp : Stage s f p) :
    ClosedBelow s f p := by
  induction hp with
  | start => exact fun _ v _ n => (n (above grow v)).elim
  | next x v ih =>
    intro y w _ n
    rcases compare grow v ih w with a|a
    · by_cases b : Sub x y
      · rw [antisymm a b]
        exact fun _ => id
      · exact trans (ih y w a b) (grow x)
    · exact (n a).elim
  | join A _ _ stages ih =>
    intro y w _ n
    apply Classical.byContradiction
    intro fail
    apply n
    rintro i ⟨x,hx,xi⟩
    by_cases b : Sub x y
    · exact b i xi
    · rcases compare grow (stages x hx) (ih x hx) w with a|a
      · exact (fail (trans (ih x hx y w a b) (inUnion hx))).elim
      · exact (b (trans (grow x) a)).elim

theorem fixed (grow : ∀ p, Sub p (f p)) (seed : Feasible T s E)
    (ok : ∀ p, Feasible T p E → Feasible T (f p) E) :
    ∃ p, Sub s p ∧ Feasible T p E ∧ Sub (f p) p := by
  have c : Chain (Stage s f) := by
    intro p hp q hq
    exact (compare grow hp (stable grow hp) hq).symm.imp (trans (grow p)) id
  have top : Stage s f (Union (Stage s f)) :=
    .join _ ⟨s,.start⟩ c (fun _ => id)
  refine ⟨_,above grow top,?_,inUnion (.next _ top)⟩
  suffices h : ∀ p, Stage s f p → Feasible T p E from h _ top
  intro p v
  induction v with
  | start => exact seed
  | next p _ ih => exact ok p ih
  | join A ne ch _ ih => exact union_live ne ch ih

end Tower

open Tower in
theorem maximal_extension (v : Feasible T J E) :
    ∃ K, (∀ i, J i → K i) ∧ Maximal T K E := by
  classical
  let better (p q : I → Prop) := Sub p q ∧ Feasible T q E ∧ ¬Sub q p
  let f := fun p => if h : ∃ q, better p q then Classical.choose h else p
  have grow : ∀ p, Sub p (f p) := by
    intro p
    dsimp [f]
    split
    · rename_i h
      exact (Classical.choose_spec h).1
    · exact fun _ => id
  have ok : ∀ p, Feasible T p E → Feasible T (f p) E := by
    intro p live
    dsimp [f]
    split
    · rename_i h
      exact (Classical.choose_spec h).2.1
    · exact live
  obtain ⟨p,sub,live,bound⟩ := fixed grow v ok
  refine ⟨p,sub,live,fun q pq sat => ?_⟩
  apply Classical.byContradiction
  intro n
  have h : ∃ q, better p q := ⟨q,pq,sat,n⟩
  have e : f p = Classical.choose h := dif_pos h
  rw [e] at bound
  exact (Classical.choose_spec h).2.2 bound


/-- 删除若干实参差异。f 是先指定的可见信息，不能从目标判断倒填。 -/
def rename {Y : Type w} (f : X → Y) (T : Rules I X) : Rules I Y :=
  fun i b a => ∃ c d, T i c d ∧ b = c.map f ∧ a = d.map f

def push {Y : Type w} (f : X → Y) (E : X → Prop) (y : Y) :=
  ∃ x, E x ∧ f x = y

theorem reduced_iff {Y : Type w} (f : X → Y) (r : Option Y → Prop) :
    Fits (rename f T) J (push f E) r ↔ Fits T J E (fun x => r (x.map f)) := by
  constructor
  · rintro ⟨n,e,h⟩
    refine ⟨n,fun x v => e (f x) ⟨x,v,rfl⟩,fun i j c d k body => ?_⟩
    apply h i j (c.map f) _ ⟨c,d,k,rfl,rfl⟩
    intro y m
    obtain ⟨x,v,rfl⟩ := List.mem_map.mp m
    exact body x v
  · rintro ⟨n,e,h⟩
    refine ⟨n,?_,?_⟩
    · rintro _ ⟨x,v,rfl⟩
      exact e x v
    · rintro i j _ _ ⟨c,d,k,rfl,rfl⟩ body
      exact h i j c d k (fun x m => body (f x) (List.mem_map.mpr ⟨x,m,rfl⟩))

/-- 所有强制区分必须保留。要保证足够，还要查合并后才接通的证明。 -/
theorem coding_iff {Y : Type w} (f : X → Y) :
    (∃ r : Option Y → Prop, Fits T J E (fun x => r (x.map f))) ↔
      ¬Derives (rename f T) J (push f E) none := by
  rw [← extension_iff]
  exact ⟨fun ⟨r,h⟩ => ⟨r,(reduced_iff f r).mpr h⟩,
         fun ⟨r,h⟩ => ⟨r,(reduced_iff f r).mp h⟩⟩

theorem required {Y : Type w} (f : X → Y)
    (ok : ¬Derives (rename f T) J (push f E) none)
    (x y : X) (pos : Derives T J E (some x)) (neg : Derives T J (add E y) none) :
    f x ≠ f y := by
  obtain ⟨r,h⟩ := (coding_iff f).mpr ok
  intro e
  have u : r (some (f x)) := least pos h
  rw [e] at u
  exact (refusal y).mpr neg _ h u

/- 新关系 Q 跨越任意批旧模型。左向资料推出 Q，右向要求 Q 有旧依据。
字段 v 可以包含旧模型已满足的所有限制。 -/
namespace Columns

def Links (v : I → X → Prop) (l r : I → Prop) (q : X → Prop) :=
  (∀ i, l i → ∀ x, v i x → q x) ∧ (∀ i, r i → ∀ x, q x → v i x)

def Join (v : I → X → Prop) (l : I → Prop) (x : X) := ∃ i, l i ∧ v i x

def Meet (v : I → X → Prop) (r : I → Prop) (x : X) := ∀ i, r i → v i x

def rules (v : I → X → Prop) : Rules (Bool × I) X :=
  fun i b a => match i.1 with
  | true => ∃ x, v i.2 x ∧ b = [] ∧ a = some x
  | false => ∃ x, ¬v i.2 x ∧ b = [x] ∧ a = none

def select (l r : I → Prop) (i : Bool × I) := if i.1 then l i.2 else r i.2

variable {v : I → X → Prop} {l r : I → Prop}

theorem interval (q : X → Prop) :
    Links v l r q ↔ (∀ x, Join v l x → q x) ∧ (∀ x, q x → Meet v r x) := by
  constructor
  · rintro ⟨a,b⟩
    refine ⟨?_,fun x h i j => b i j x h⟩
    rintro x ⟨i,j,k⟩
    exact a i j x k
  · rintro ⟨a,b⟩
    exact ⟨fun i j x k => a x ⟨i,j,k⟩,fun i j x k => b x k i j⟩

theorem compatible :
    (∃ q, Links v l r q) ↔ ∀ i, l i → ∀ j, r j → ∀ x, v i x → v j x := by
  constructor
  · rintro ⟨_,a,b⟩
    exact fun i u j w x m => b j w x (a i u x m)
  · intro h
    refine ⟨Join v l,fun i a x b => ⟨i,a,b⟩,?_⟩
    rintro j b x ⟨i,a,k⟩
    exact h i a j b x k

theorem compile :
    (∃ q, Links v l r q) ↔ Feasible (rules v) (select l r) (fun _ => False) := by
  constructor
  · rintro ⟨q,a,b⟩
    refine ⟨(fun y => match y with | none => False | some x => q x),
      id,fun _ h => h.elim,?_⟩
    rintro ⟨(_|_),i⟩ j _ _ k
    · obtain ⟨x,n,rfl,rfl⟩ := k
      exact fun h => n (b i j x (h x (by simp)))
    · obtain ⟨x,m,rfl,rfl⟩ := k
      exact fun _ => a i j x m
  · rintro ⟨q,n,_,h⟩
    refine ⟨fun x => q (some x),fun i j x m => ?_,fun i j x m => ?_⟩
    · exact h (true,i) j [] (some x) ⟨x,m,rfl,rfl⟩ (by simp)
    · apply Classical.byContradiction
      intro k
      exact n (h (false,i) j [x] none ⟨x,k,rfl,rfl⟩ (by simp [m]))

/-- 若两端资料完整，每一列是一个单值表。此时一条跨列蕴含便强制两列逐项相同。 -/
def graph {Y : Type w} (t : I → X → Y) (i : I) (z : X × Y) := t i z.1 = z.2

theorem same_table {Y : Type w} (t : I → X → Y) :
    (∃ q, Links (graph t) l r q) ↔ ∀ i, l i → ∀ j, r j → ∀ x, t i x = t j x := by
  rw [compatible]
  constructor
  · exact fun h i a j b x => (h i a j b (x,t i x) rfl).symm
  · exact fun h i a j b x e => (h i a j b x.1).symm.trans e

end Columns


/- 用所有允许的新证据检验两套律的替换。只须查第二套律的原前件，
每次至多再加一个否定。两套理论在同一页上都相容仍不够。 -/
def Tests (T U : Rules I X) (J K : I → Prop) :=
  ∀ i, K i → ∀ b a, U i b a →
    Derives T J (· ∈ b) none ∨ Derives T J (· ∈ b) a

variable {U : Rules I X}

theorem tests_iff :
    Tests T U J K ↔ ∀ E m, Fits T J E m → Fits U K E m := by
  constructor
  · intro ok _ m h
    refine ⟨h.1,h.2.1,fun i j b a r body => ?_⟩
    have v : Fits T J (· ∈ b) m := ⟨h.1,body,h.2.2⟩
    exact (ok i j b a r).elim (fun d => (h.1 (least d v)).elim) (fun d => least d v)
  · intro ok i j b a r
    by_cases h : Derives T J (· ∈ b) none
    · exact .inl h
    · exact .inr ((ok _ _ (canonical h)).2.2 i j b a r Derives.given)

/-- 检验任意共同背景可换成只加一条原前件及其结论的否定。 -/
theorem context_iff :
    Tests T U J K ↔ ∀ E (N : Option X → Prop),
      (∃ m, Fits T J E m ∧ ∀ x, N x → ¬m x) →
      ∃ m, Fits U K E m ∧ ∀ x, N x → ¬m x := by
  constructor
  · rintro ok _ _ ⟨m,h,n⟩
    exact ⟨m,tests_iff.mp ok _ _ h,n⟩
  · intro h i j b a r
    apply Classical.byContradiction
    intro bad
    have v := canonical (T := T) (J := J) (E := (· ∈ b)) (fun d => bad (.inl d))
    have no : ∀ x, x = a → ¬Derives T J (· ∈ b) x := by
      rintro _ rfl
      exact fun d => bad (.inr d)
    obtain ⟨m,g,n⟩ := h (· ∈ b) (· = a) ⟨_,v,no⟩
    exact n a rfl (g.2.2 i j b a r g.2.1)

/-- 两组新增律若能双向通过上述检验，就可在任意后续共同限制下替换。
后续限制可以连同新判断一起询问。 -/
theorem interchange (a : Tests T U J K) (b : Tests U T K J)
    (C : (Option X → Prop) → Prop) :
    (∃ m, Fits T J E m ∧ C m) ↔ ∃ m, Fits U K E m ∧ C m :=
  ⟨fun ⟨m,h,v⟩ => ⟨m,tests_iff.mp a E m h,v⟩,
   fun ⟨m,h,v⟩ => ⟨m,tests_iff.mp b E m h,v⟩⟩


namespace Tastes
open MedicalHarness.Studies Columns

/-- 按肝心脾肺肾排位。列次是本位、脏病所禁、脏色所宜、所苦急食、补、泻。
“五色所宜”和“所欲急食”仅在五项取值上分别与第零和第四列相同。 -/
def five {A : Type} (a b c d e : A) : Fin 5 → A
  | 0 => a | 1 => b | 2 => c | 3 => d | _ => e

def organ := five "肝" "心" "脾" "肺" "腎"
def taste := five "酸" "苦" "甘" "辛" "鹹"
def nameO := five "肝" "心" "脾" "肺" "肾"
def nameT := five "酸" "苦" "甘" "辛" "咸"

def row : Fin 6 → Fin 5 → Fin 5
  | 0 => id
  | 1 => five 3 4 0 1 2
  | 2 => five 2 0 4 1 3
  | 3 => five 2 0 1 1 3
  | 4 => five 3 4 2 0 1
  | _ => five 0 2 1 3 4

def sites : List (Fin 5) := [0,1,2,3,4]
def pairs (i : Fin 6) := sites.map fun o => (organ o,taste (row i o))

/- 回读旧表的逐项取值。不把同列的不同条件、主语和语气认作同义。 -/
set_option maxHeartbeats 1000000 in
theorem existing :
    pairs 0 = LS56.first ∧ (pairs 1).Perm LS56.forbidden ∧ pairs 2 = LS56.byColor ∧
    (∀ p ∈ pairs 0, (p.2,p.1) ∈ LS78.enters) ∧ ("淡","胃") ∈ LS78.enters ∧
    NJ48.attributes[2]? = some ("脾主味" :: sites.map (fun o => nameT (row 0 o))) ∧
    ((NJ30.features.take 5).map (fun p => p.2[2]?)) =
      [some "酸",some "苦",some "甘",some "辛",some "碱"] ∧
    ((JG24.branches.drop 4).take 5).map (fun b => (b.needs,b.conclusion)) =
      sites.map (fun o => ([nameO o ++ "病"],"禁" ++ nameT (row 1 o))) ∧
    (∀ o : Fin 5, ⟨486 + o.val,[⟨.subject,nameO o⟩],
        ⟨.advice,nameT (row 4 o) ++ "补"⟩⟩ ∈ SW21.rules) := by decide

/-- 仅对表中关系试验，脏病所禁恰是传所胜的前一传者对应的味。 -/
theorem recover_forbidden :
    (∀ o k, (nameO k,nameO o) ∈ NJ53.overcomes ↔ row 1 o = k) ∧
    (∀ o k, (nameO k,nameO o) ∈ NJ53.nourishes ↔ k + 1 = o) ∧
    (∀ i : Fin 6, (∃ d, ∀ o, row i o = o + d) ↔ i = 0 ∨ i = 1) := by decide

theorem separating :
    (∀ i j, (∀ o, row i o = row j o) ↔ i = j) ∧
    (∀ o, (row 2 o = row 3 o ↔ o ≠ 2)) ∧
    (∀ i j o, o ≠ 2 → row i 2 = row j 2 → row i o = row j o → i = j) := by decide

/-- 如要识别六列中的任意一列，预选的检查位置必须含脾及至少一个别脏。 -/
theorem recognition (s : Fin 5 → Prop) :
    (∀ i j, (∀ o, s o → row i o = row j o) → i = j) ↔
      s 2 ∧ ∃ o, s o ∧ o ≠ 2 := by
  constructor
  · intro h
    constructor
    · apply Classical.byContradiction
      intro n
      exact (by decide : (2 : Fin 6) ≠ 3)
        (h 2 3 (fun o m => (separating.2.1 o).mpr (fun e => n (e ▸ m))))
    · apply Classical.byContradiction
      intro n
      apply (by decide : (0 : Fin 6) ≠ 4)
      apply h
      intro o m
      have e : o = 2 := Classical.byContradiction fun z => n ⟨o,m,z⟩
      rw [e]
      decide
  · rintro ⟨h,⟨o,m,n⟩⟩ i j eq
    exact separating.2.2 i j o n (eq 2 h) (eq o m)

/-- 不限中间编码类型。若只凭编码与脏名就能完整恢复，每列必须有不同编码。 -/
theorem code_needed (code : Fin 6 → X) (read : X → Fin 5 → Fin 5)
    (ok : ∀ i o, read (code i) o = row i o) :
    ∀ i j, code i = code j → i = j := by
  have same := (Core.recover_iff (fun _ => True) code row).mp
    ⟨read,fun i _ => funext (ok i)⟩
  exact fun i j e => (separating.1 i j).mp (congrFun (same i j trivial trivial e))

def family := rules (graph row)

theorem boundary (l r : Fin 6 → Prop) :
    Feasible family (select l r) (fun _ => False) ↔
    ∀ i, l i → ∀ j, r j → i = j := by
  rw [family,← compile,same_table]
  exact ⟨fun h i a j b => (separating.1 _ _).mp (h i a j b),
         fun h i a j b => (separating.1 _ _).mpr (h i a j b)⟩

theorem forward_only :
    (∃ q, Links (graph row) (fun _ => True) (fun _ => False) q ∧ ¬q (0,1)) ∧
    (∃ q, Links (graph row) (fun _ => True) (fun _ => False) q ∧ q (0,1)) := by
  have miss : ∀ i, row i 0 ≠ 1 := by decide
  refine ⟨⟨Join (graph row) (fun _ => True),⟨fun i h x y => ⟨i,h,y⟩,
      fun _ h => h.elim⟩,?_⟩,⟨fun _ => True,⟨fun _ _ _ _ => trivial,fun _ h => h.elim⟩,trivial⟩⟩
  rintro ⟨i,_,e⟩
  exact miss i e


abbrev Pick := Bool × Fin 6 → Prop
def side (d : Bool) : Pick := fun p => p.1 = d
def both (i : Fin 6) : Pick := fun p => p.2 = i

theorem diag (L : Pick) : Feasible family L (fun _ => False) ↔
    ∀ i, L (true,i) → ∀ j, L (false,j) → i = j := by
  have eq : select (fun i => L (true,i)) (fun i => L (false,i)) = L := by
    funext p
    rcases p with ⟨(_|_),i⟩ <;> rfl
  exact eq ▸ boundary (fun i => L (true,i)) (fun i => L (false,i))

theorem one_direction (d : Bool) : Maximal family (side d) (fun _ => False) := by
  cases d
  · refine ⟨(diag _).mpr (by simp [side]),?_⟩
    rintro K sub v ⟨(_|_),k⟩ h
    · rfl
    · have a := (diag K).mp v k h 0 (sub _ rfl)
      have b := (diag K).mp v k h 1 (sub _ rfl)
      exact ((by decide : (0 : Fin 6) ≠ 1) (a.symm.trans b)).elim
  · refine ⟨(diag _).mpr (by simp [side]),?_⟩
    rintro K sub v ⟨(_|_),k⟩ h
    · have a := (diag K).mp v 0 (sub _ rfl) k h
      have b := (diag K).mp v 1 (sub _ rfl) k h
      exact ((by decide : (0 : Fin 6) ≠ 1) (a.trans b.symm)).elim
    · rfl

theorem one_column (i : Fin 6) : Maximal family (both i) (fun _ => False) := by
  refine ⟨(diag _).mpr (by simp [both]),?_⟩
  rintro K sub v ⟨(_|_),k⟩ h
  · exact ((diag K).mp v i (sub _ rfl) k h).symm
  · exact (diag K).mp v k h i (sub _ rfl)

/-- 六个双向单列与两个同向全列恰好是全部极大方案。 -/
theorem frontier (L : Pick) : Maximal family L (fun _ => False) ↔
    (∃ d, L = side d) ∨ ∃ i, L = both i := by
  constructor
  · rintro ⟨v,h⟩
    have capture : ∀ K, Tower.Sub L K → Maximal family K (fun _ => False) → L = K :=
      fun K sub ok => Tower.antisymm sub (h K sub ok.1)
    by_cases a : ∃ i, L (true,i)
    · by_cases b : ∃ j, L (false,j)
      · obtain ⟨i,li⟩ := a
        obtain ⟨j,lj⟩ := b
        obtain rfl := (diag L).mp v i li j lj
        refine .inr ⟨i,capture _ ?_ (one_column i)⟩
        rintro ⟨(_|_),k⟩ m
        · exact ((diag L).mp v i li k m).symm
        · exact (diag L).mp v k m i lj
      · refine .inl ⟨true,capture _ ?_ (one_direction true)⟩
        rintro ⟨(_|_),k⟩ m
        · exact (b ⟨_,m⟩).elim
        · rfl
    · refine .inl ⟨false,capture _ ?_ (one_direction false)⟩
      rintro ⟨(_|_),k⟩ m
      · rfl
      · exact (a ⟨_,m⟩).elim
  · rintro (⟨d,rfl⟩|⟨i,rfl⟩)
    · exact one_direction d
    · exact one_column i

/-- 同一处只选脏色所宜、所苦急食二者之一作新定义。各自能精确恢复。
若跨两个选择也只看脏名而不带问题种类，两个定义无一共同解。 -/
def exactColumn (i : Fin 6) : Rules Unit (Fin 5 × Fin 5) :=
  fun _ b a => ∃ p, both i p ∧ family p b a

theorem exact_reading (i : Fin 6) (m : Option (Fin 5 × Fin 5) → Prop) :
    Fits (exactColumn i) (fun _ => True) (fun _ => False) m ↔
    Fits family (both i) (fun _ => False) m := by
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨a,b,fun p s c d r => h () trivial c d ⟨p,s,r⟩⟩
  · rintro ⟨a,b,h⟩
    refine ⟨a,b,?_⟩
    rintro _ _ c d ⟨p,s,r⟩
    exact h p s c d r

theorem different_questions :
    Preserves (fun b : Bool => exactColumn (if b then 2 else 3)) (fun _ => True)
      (fun _ => False) ∧
    Derives (pool (fun b : Bool => exactColumn (if b then 2 else 3)))
      (fun _ => True) (fun _ => False) none := by
  constructor
  · intro b
    obtain ⟨m,h⟩ := (one_column (if b then 2 else 3)).1
    exact ⟨m,(exact_reading _ _).mpr h⟩
  · apply Derives.step () [(2,4)] none trivial
    · exact ⟨false,(false,3),rfl,(2,4),by change (1 : Fin 5) ≠ 4; decide,rfl,rfl⟩
    · intro x m
      obtain rfl := List.mem_singleton.mp m
      exact .step () [] _ trivial ⟨true,(true,2),rfl,(2,4),rfl,rfl,rfl⟩ (by simp)


/-- 接入五色、脏色、所苦、所欲四组食味建议及脏病禁味。
同义列可有不同出处和前件，故由实际各分项作指标。 -/
abbrev Requests := Fin 7 × Fin 5

def role : Fin 7 → Fin 6
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 2 | _ => 1

def advice (p : Requests) := role p.1 ≠ 1
def flavor (p : Requests) := row (role p.1) p.2
def byOrgan (p : Requests) := (p.2,flavor p)

def Response (k : Requests → X) (yes : Requests → Prop) (q : X → Prop) :=
  ∀ p, yes p → (q (k p) ↔ advice p)

def Clear (k : Requests → X) (yes : Requests → Prop) :=
  ∀ p, yes p → advice p → ∀ b, yes b → ¬advice b → k p ≠ k b

theorem response_iff (k : Requests → X) (yes : Requests → Prop) :
    (∃ q, Response k yes q) ↔ Clear k yes := by
  unfold Response
  rw [Core.predicate]
  unfold Clear
  grind

/-- 同脏的五条正面路径恰好是灵枢脏色肺、素问脏色肺、肺苦上逆、
肝欲散、心欲耎。各路径均能遇到两处同一前件的禁令。 -/
theorem same_organ_pairs :
    ∀ i j : Fin 7, ∀ o v : Fin 5,
    (role i ≠ 1 ∧ role j = 1 ∧ (o,row (role i) o) = (v,row (role j) v)) ↔
    (j = 1 ∨ j = 6) ∧ o = v ∧
      (((i = 2 ∨ i = 3 ∨ i = 5) ∧ o = 3) ∨ (i = 4 ∧ (o = 0 ∨ o = 1))) := by
  decide

/-- 用同一食味行动时，每一条正面路径都有唯一的脏病禁味前件。
两处禁令的脏序按同名整理。 -/
theorem one_opponent :
    ∀ i : Fin 7, ∀ o : Fin 5, ∃ v : Fin 5, ∀ u : Fin 5,
      row (role i) o = row 1 u ↔ u = v := by decide

theorem crossing :
    let yes := fun p : Requests => p = (2,1) ∨ p = (6,2)
    (∃ q, Response byOrgan yes q) ∧ ¬∃ q, Response flavor yes q := by
  intro yes
  constructor
  · refine ⟨fun p => p.1 = 1,?_⟩
    rintro p (rfl|rfl) <;> unfold byOrgan advice <;> decide
  · intro h
    exact (response_iff _ _).mp h (2,1) (.inl rfl) (by unfold advice; decide)
      (6,2) (.inr rfl) (by unfold advice; decide) rfl

end Tastes

namespace Guards
open MedicalHarness.Global MedicalHarness.Global.Joint MedicalHarness.Global.Solver.Options
open Tastes

abbrev State := Int → Prop

def touches (D : State) (a : Int) := D a ∨ D (-a)
def replace (D data m : State) (a : Int) :=
  (touches D a ∧ data a) ∨ (¬touches D a ∧ m a)

def Base (laws : Law Int → Prop) (ops : Choice → Prop) (fixed m : State) :=
  fits laws fixed m ∧ Replay.consistent m ∧ ∀ o, ops o → realizes m o

/-- D 的正面只能用作原理论的前件。两面均不进入选择、共用值及结论。 -/
structure InputsOnly (D : State) (laws : Law Int → Prop) (ops : Choice → Prop)
    (fixed : State) : Prop where
  anchor : ∀ a, fixed a → ¬touches D a
  body : ∀ r, laws r → ∀ a ∈ r.needs, ¬D (-a)
  head : ∀ r, laws r → ∀ a, r.gives = some a → ¬touches D a
  pick : ∀ o, ops o → ¬touches D o.trigger ∧
      ∀ p ∈ o.members, ¬touches D p.1 ∧ ¬touches D p.2

variable {D data m fixed : State} {laws : Law Int → Prop} {ops : Choice → Prop}

theorem untouched {a} (h : ¬touches D a) : replace D data m a ↔ m a := by
  simp [replace,h]

theorem changed {a} (h : touches D a) : replace D data m a ↔ data a := by
  simp [replace,h]

/-- 全给的一份见证足以重建每一种不自相矛盾的肯定、明否和未记组合。
见证中的多余旧结论允许保留，任意未记项仍可另有其他解释。 -/
theorem vary (free : InputsOnly D laws ops fixed)
    (old : Base laws ops fixed m) (full : ∀ a, D a → m a)
    (consistent : Replay.consistent data) :
    Base laws ops fixed (replace D data m) := by
  refine ⟨⟨fun a h => (untouched (free.anchor a h)).mpr (old.1.1 a h),?_⟩,?_,?_⟩
  · intro r hr ready
    have enabled : contains m r.needs := by
      intro a k
      rcases ready a k with h|h
      · exact full a (h.1.resolve_right (free.body r hr a k))
      · exact h.2
    obtain ⟨a,ha,f⟩ := old.1.2 r hr enabled
    exact ⟨a,ha,(untouched (free.head r hr a ha)).mpr f⟩
  · intro a u v
    have eq : touches D (-a) ↔ touches D a := by simp [touches,or_comm]
    by_cases h : touches D a
    · exact consistent a ((changed h).mp u) ((changed (eq.mpr h)).mp v)
    · exact old.2.1 a ((untouched h).mp u) ((untouched (mt eq.mp h)).mp v)
  · intro o ho trig
    obtain ⟨same,members⟩ := free.pick o ho
    obtain ⟨p,k,y,n⟩ := old.2.2 o ho ((untouched same).mp trig)
    exact ⟨p,k,(untouched (members p k).1).mpr y,n ∘ (untouched (members p k).2).mp⟩

end Guards


/-- 不增加旧表的规则种类。加入分组开关后压回项目既有有向律。
只有可表达为该片段的部分才作此转换。 -/
def asLaws {A : Type} (T : Rules I A) (J : I → Prop) (r : Global.Joint.Law A) :=
  ∃ i, J i ∧ T i r.needs r.gives

theorem original_language {A : Type} (T : Rules I A) (J : I → Prop)
    (E : A → Prop) (m : Option A → Prop) :
    Fits T J E m ↔ ¬m none ∧
      Global.Joint.fits (asLaws T J) E (fun x => m (some x)) := by
  constructor
  · rintro ⟨n,g,h⟩
    refine ⟨n,g,?_⟩
    rintro ⟨b,a⟩ ⟨i,j,r⟩ ready
    have y := h i j b a r ready
    cases a with
    | none => exact (n y).elim
    | some x => exact ⟨x,rfl,y⟩
  · rintro ⟨n,g,h⟩
    refine ⟨n,g,fun i j b a r active => ?_⟩
    obtain ⟨x,eq,e⟩ := h ⟨b,a⟩ ⟨i,j,r⟩ active
    change a = some x at eq
    exact eq.symm ▸ e

/- 以同一行动上的全部食味判断为例，每条源律可独立选作最终许可或禁令。
全给时每条前件能与其他前件同立。极大保留方案在每个行动上恰保留一侧全部。
每条建议或禁令只谈一次行动，不跨不同患者或不同疗程。 -/
namespace Decisions

variable {A : Type u} {Y : Type v}
def Possible (k : A → Y) (sign keep : A → Prop) :=
  ∃ q : Y → Prop, ∀ i, keep i → (q (k i) ↔ sign i)

def FullSide (k : A → Y) (sign keep : A → Prop) :=
  ∀ i, ¬keep i → ∃ j, keep j ∧ k i = k j ∧ ¬(sign i ↔ sign j)

theorem maximal_sides (k : A → Y) (sign keep : A → Prop) :
    (Possible k sign keep ∧
      ∀ more, (∀ i, keep i → more i) → Possible k sign more → ∀ i, more i → keep i) ↔
    Possible k sign keep ∧ FullSide k sign keep := by
  unfold Possible FullSide
  simp only [← eq_iff_iff,Core.recover_iff]
  rw [Core.maximal_iff (fun s => Core.Determines s k sign)
    (fun _ _ sub h i j a b => h i j (sub i a) (sub j b))]
  apply propext
  apply and_congr_right
  intro ok
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  unfold Core.Determines at *
  grind

end Decisions


/- 过度灵活的换算会失去反例。下列演算只作用于五个编号，
不表示同一病人可以按词中次序连续施治。 -/
namespace Tastes
open MedicalHarness.Studies

abbrev Place := Fin 5
def applyWord (w : List (Fin 6)) (x : Place) := w.foldl (fun i r => row r i) x

def Made (f : Place → Place) :=
  ∃ w, (∀ r ∈ w, r = 1 ∨ r = 5 ∨ r = 3) ∧ ∀ x, applyWord w x = f x

theorem compose {f g : Place → Place} (hf : Made f) (hg : Made g) :
    Made (fun x => g (f x)) := by
  obtain ⟨u,p,e⟩ := hf
  obtain ⟨v,q,d⟩ := hg
  refine ⟨u ++ v,fun r h => (List.mem_append.mp h).elim (p r) (q r), fun x => ?_⟩
  rw [applyWord,List.foldl_append]
  exact (congrArg (applyWord v) (e x)).trans (d _)

def swap (a b x : Place) := if x = a then b else if x = b then a else x
def move (a b x : Place) := if x = a then b else x

def word : Place → List (Fin 6)
  | 0 => []
  | 1 => [1,1,5,1,1,1]
  | 2 => [5,1,1,5,1,1,1,5]
  | 3 => [1,1,5,1,1,1,5,1,5,1]
  | _ => [1,1,1,1,5,1]

theorem switch_first (a : Place) : Made (swap 0 a) := by
  have check : ∀ i, (∀ r ∈ word i, r = 1 ∨ r = 5 ∨ r = 3) ∧
      ∀ x, applyWord (word i) x = swap 0 i x := by decide
  exact ⟨_,check a⟩

theorem moves_first : Made (move 0 1) :=
  ⟨[5,1,5,1,5,3,1,1,5],by decide⟩

theorem swaps (a b : Place) : Made (swap a b) := by
  by_cases eq : a = b
  · have e : ∀ x, swap a b x = x := by rw [eq]; exact (show ∀ i x, swap i i x = x from by decide) b
    exact ⟨[],by simp,fun x => (e x).symm⟩
  by_cases z : b = 0
  · have e : ∀ i x, swap i 0 x = swap 0 i x := by decide
    rw [z,funext (e a)]
    exact switch_first a
  have e : ∀ i j : Place, i ≠ j → j ≠ 0 →
      ∀ x, swap i j x = swap 0 i (swap 0 j (swap 0 i x)) := by decide
  rw [funext (e a b eq z)]
  exact compose (compose (switch_first _) (switch_first _)) (switch_first _)

theorem moves (a b : Place) : Made (move a b) := by
  by_cases eq : a = b
  · have e : ∀ x, move a b x = x := by simp [move,eq]
    exact ⟨[],by simp,fun x => (e x).symm⟩
  have e : ∀ i j : Place, i ≠ j → ∀ x,
      move i j x = swap (swap 0 i 1) j
        (swap 0 i (move 0 1 (swap 0 i (swap (swap 0 i 1) j x)))) := by decide
  rw [funext (e a b eq)]
  have h := swaps (swap 0 a 1) b
  have k := switch_first a
  exact compose (compose (compose (compose h k) moves_first) k) h

/-- 部分表不重值时，每次交换一个尚未固定的像。 -/
theorem injective_part (f : Place → Place) (xs : List Place)
    (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    ∃ g, Made g ∧ (∀ x y, g x = g y → x = y) ∧ ∀ x ∈ xs, g x = f x := by
  induction xs with
  | nil => exact ⟨id,⟨[],by simp,fun _ => rfl⟩,fun _ _ => id,by simp⟩
  | cons a xs ih =>
    obtain ⟨g,h,e,k⟩ := ih fun x hx y hy =>
      inj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    have back : ∀ i j x, swap i j (swap i j x) = x := by decide
    refine ⟨_,compose h (swaps (g a) (f a)),?_,?_⟩
    · intro x y eq
      have t := congrArg (swap (g a) (f a)) eq
      exact e x y (by simpa only [back] using t)
    · intro x mem
      by_cases p : x = a
      · rw [p]; simp [swap]
      · have m := (List.mem_cons.mp mem).resolve_left p
        have ne : g x ≠ g a := fun eq => p (e x a eq)
        have diff : g x ≠ f a := fun eq => p (inj x mem a (by simp) ((k x m).symm.trans eq))
        rw [swap,if_neg ne,if_neg diff,k x m]




/-- 有重值时，删去其中一行算余表，再在最先一步将该行送到保留的同行。 -/
theorem any_part (f : Place → Place) (xs : List Place) :
    ∃ g, Made g ∧ ∀ x ∈ xs, g x = f x := by
  by_cases inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y
  · obtain ⟨g,h,_,k⟩ := injective_part f xs inj
    exact ⟨g,h,k⟩
  have repeatValue : ∃ x ∈ xs, ∃ y ∈ xs, f x = f y ∧ x ≠ y := by
    apply Classical.byContradiction
    intro n
    exact inj fun x m y v e => Classical.byContradiction fun ne => n ⟨x,m,y,v,e,ne⟩
  obtain ⟨x,hx,y,hy,e,ne⟩ := repeatValue
  let ys := xs.filter (· != x)
  have shorter : ys.length < xs.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨x,hx,by simp⟩
  obtain ⟨g,h,k⟩ := any_part f ys
  refine ⟨_,compose (moves x y) h,?_⟩
  intro z v
  by_cases r : z = x
  · rw [r,move,if_pos rfl,e]
    exact k y (List.mem_filter.mpr ⟨hy,bne_iff_ne.mpr ne.symm⟩)
  · rw [move,if_neg r]
    exact k z (List.mem_filter.mpr ⟨v,bne_iff_ne.mpr r⟩)
termination_by xs.length

theorem saturation (f : Place → Place) : Made f := by
  obtain ⟨g,h,k⟩ := any_part f sites
  have all : ∀ x : Place, x ∈ sites := by decide
  have e : g = f := funext fun x => k x (all x)
  exact e ▸ h

/-- 对读三十四难、四十九难。第三十四难保留底本“鹼”，校读“咸”另算一次。 -/
theorem reading :
    let alternate := five "酸" "苦" "甘" "辛" "碱"
    ((NJ30.features.take 5).map (fun p => p.2[2]?)) =
       sites.map (fun x => some (alternate x)) ∧
    (∀ x, alternate x = nameT (row 0 x) ↔ x ≠ 4) ∧
    (∀ x, (if x = 4 then "咸" else alternate x) = nameT (row 0 x)) := by decide




def Exact (f : Place → Place) := ∀ a b, f a = f b → a = b

theorem no_loss (w : List (Fin 6)) (allow : ∀ r ∈ w, r = 1 ∨ r = 5) :
    Exact (applyWord w) := by
  induction w with
  | nil => exact fun _ _ => id
  | cons i w ih =>
    have e : ∀ r, r = 1 ∨ r = 5 → ∀ x y, row r x = row r y → x = y := by decide
    intro a b p
    exact e i (allow i (by simp)) a b
      (ih (fun r m => allow r (List.mem_cons_of_mem i m)) _ _ p)

/-- 含第三列所苦急食的换算一定并掉两种编号。 -/
theorem reversible_letters (w : List (Fin 6)) (allow : ∀ r ∈ w, r = 1 ∨ r = 5 ∨ r = 3)
    (ok : Exact (applyWord w)) : ∀ r ∈ w, r = 1 ∨ r = 5 := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have h : i = 1 ∨ i = 5 := by
      rcases allow i (by simp) with a|a|a
      · exact .inl a
      · exact .inr a
      · subst i
        exact ((by decide : (2 : Place) ≠ 3) (ok 2 3 rfl)).elim
    have onto : ∀ r, r = 1 ∨ r = 5 → ∀ y, ∃ x, row r x = y := by decide
    have v : Exact (applyWord w) := by
      intro a b p
      obtain ⟨x,rfl⟩ := onto i h a
      obtain ⟨y,rfl⟩ := onto i h b
      exact congrArg (row i) (ok x y p)
    intro r m
    rcases List.mem_cons.mp m with t|t
    · exact t.symm ▸ h
    · exact ih (fun j u => allow j (List.mem_cons_of_mem i u)) v _ t

theorem shifts (w : List (Fin 6)) (h : ∀ i ∈ w, i = 1) :
    ∃ d, ∀ x, applyWord w x = x + d := by
  induction w with
  | nil => exact ⟨0,by simp [applyWord]⟩
  | cons r w ih =>
    obtain ⟨d,k⟩ := ih (fun x m => h x (List.mem_cons_of_mem _ m))
    have next : ∀ x, row 1 x = x + 3 := by decide
    obtain rfl := h r (by simp)
    refine ⟨3 + d,fun x => ?_⟩
    change applyWord w (row 1 x) = _
    rw [k,next]
    exact (show ∀ a b : Fin 5, a + 3 + b = a + (3 + b) from by decide) _ _

theorem indispensable (w : List (Fin 6)) (h : ∀ i ∈ w, i = 1 ∨ i = 5 ∨ i = 3) :
    ∀ i, i = 1 ∨ i = 5 ∨ i = 3 → (∀ x, applyWord w x = row i x) → i ∈ w := by
  intro i hi f
  have rwf : applyWord w = row i := funext f
  apply Classical.byContradiction
  intro absent
  by_cases c : i = 3
  · subst i
    have no := no_loss w (fun r m => by
      rcases h r m with a|a|a
      · exact .inl a
      · exact .inr a
      · exact (absent (a ▸ m)).elim)
    rw [rwf] at no
    exact (by decide : (2 : Place) ≠ 3) (no 2 3 rfl)
  have v : Exact (applyWord w) := by
    rw [rwf]
    rcases hi with a|a|a
    · subst i; unfold Exact; decide
    · subst i; unfold Exact; decide
    · exact (c a).elim
  have good := reversible_letters w h v
  rcases hi with a|a|a
  · subst i
    have all : ∀ r ∈ w, r = 5 := fun r m =>
      (good r m).resolve_left (fun e => absent (e ▸ m))
    have only : ∀ u : List (Fin 6), (∀ r ∈ u, r = 5) → applyWord u 0 = 0 := by
      intro u
      induction u with
      | nil => exact fun _ => rfl
      | cons r u ih =>
        intro p
        obtain rfl := p r (by simp)
        exact ih (fun j m => p j (List.mem_cons_of_mem _ m))
    exact (by decide : row 1 0 ≠ 0) ((f 0).symm.trans (only w all))
  · subst i
    have all : ∀ r ∈ w, r = 1 := fun r m =>
      (good r m).resolve_right (fun e => absent (e ▸ m))
    have e := shifts w all
    rw [rwf] at e
    exact (by decide : ¬((5 : Fin 6) = 0 ∨ (5 : Fin 6) = 1))
      ((recover_forbidden.2.2 5).mp e)
  · exact c a

end Tastes


namespace Guards
open MedicalHarness.Global MedicalHarness.Global.Joint MedicalHarness.Global.Solver.Options
open Tastes

/-- 复合记录与分写的两个条件能否汇入同一可回读的分类。
a 是已有合称，b 是所指脏，c 是对应的颜色观察。 -/
def Align (left right a b c q : Prop) :=
  (a → q) ∧ (b → c → q) ∧ (left → q → a) ∧ (right → q → b ∧ c)

theorem align_iff (l r a b c : Prop) :
    (∃ q, Align l r a b c q) ↔ (l → b → c → a) ∧ (r → a → b ∧ c) := by
  constructor
  · rintro ⟨_,w,x,y,z⟩
    exact ⟨fun v i j => y v (x i j),fun v h => z v (w h)⟩
  · rintro ⟨u,v⟩
    refine ⟨a ∨ (b ∧ c),Or.inl,fun p t => .inr ⟨p,t⟩,?_,?_⟩
    · rintro h (t|⟨p,q⟩)
      · exact t
      · exact u h p q
    · rintro h (t|t)
      · exact v h t
      · exact t

theorem close_color (l r a b c : Prop) :
    let A := a ∨ (l ∧ b ∧ c)
    let B := b ∨ (r ∧ a)
    let C := c ∨ (r ∧ a)
    (∃ q, Align l r A B C q) ∧
    ∀ u v w q, (a → u) → (b → v) → (c → w) → Align l r u v w q →
      (A → u) ∧ (B → v) ∧ (C → w) := by
  intro A B C
  constructor
  · rw [align_iff]
    unfold A B C
    grind
  · intro u v w q ua vb wc h
    have f := (align_iff l r u v w).mp ⟨q,h⟩
    unfold A B C
    grind

/-- 原三项各允许正反两值，若旧模型要求原样保留，每个脏可扩充的形状数。 -/
def allowed (left right : Bool) :=
  let bits := [false,true]
  (bits.flatMap fun a => bits.flatMap fun b => bits.map fun c => (a,b,c)).filter
    fun (a,b,c) => (!left || !b || !c || a) && (!right || !a || (b && c))

theorem color_counts :
    (allowed false false).length = 8 ∧ (allowed true false).length = 7 ∧
    (allowed false true).length = 5 ∧ (allowed true true).length = 4 ∧
    (∀ l r a b c : Bool, (a,b,c) ∈ allowed l r ↔
      ((l → b → c → a) ∧ (r → a → b ∧ c))) := by decide

/-- 可在旧观察上先加入带回读方向的定义。closed 要求只在这组坐标上作
单调闭包，保留所有旧给证。给定最小闭包封住了哪两种障碍，就得到充要条件。 -/
theorem with_closure {D data m fixed : State}
    {laws : Law Int → Prop} {ops : Choice → Prop}
    (free : InputsOnly D laws ops fixed)
    (old : Base laws ops fixed m) (full : ∀ a, D a → m a)
    (closed : State) (extra : State → Prop)
    (given : ∀ a, closed a → touches D a)
    (inc : ∀ a, data a → closed a)
    (leastClosed : ∀ s, extra s → (∀ a, data a → s a) → ∀ a, closed a → s a)
    (realize : ∀ s, (∀ a, touches D a → (s a ↔ closed a)) → extra s)
    (body : Requests → List Int) (scope : ∀ p, ∀ a ∈ body p, D a)
    (key : Requests → X) :
    (∃ s q, Base laws ops fixed s ∧ (∀ a, data a → s a) ∧ extra s ∧
      Response key (fun p => contains s (body p)) q) ↔
      Replay.consistent closed ∧ Clear key (fun p => contains closed (body p)) := by
  constructor
  · rintro ⟨s,q,v,h,y,z⟩
    have sub := leastClosed s y h
    exact ⟨fun x a b => v.2.1 x (sub x a) (sub _ b),
      (response_iff _ _).mp ⟨q,fun p b => z p (fun u k => sub u (b u k))⟩⟩
  · rintro ⟨valid,h⟩
    obtain ⟨q,v⟩ := (response_iff _ _).mpr h
    refine ⟨_,q,vary free old full valid,fun a u =>
      (changed (given a (inc a u))).mpr (inc a u),realize _ (fun _ => changed),?_⟩
    intro p y
    exact v p (fun a u => (changed (.inl (scope p a u))).mp (y a u))

variable {D data m fixed : State} {laws : Law Int → Prop} {ops : Choice → Prop}

/-- 该组扩展只在原前件具足时接入新判断。对应旧后件由原律保证。
固定同一次受诊者以及完整表的共同取值。 -/
theorem all_inputs (free : InputsOnly D laws ops fixed)
    (old : Base laws ops fixed m) (full : ∀ a, D a → m a)
    (consistent : Replay.consistent data) (given : ∀ a, data a → touches D a)
    (body : Requests → List Int) (scope : ∀ p, ∀ a ∈ body p, D a)
    (key : Requests → X) :
    (∃ s q, Base laws ops fixed s ∧ (∀ a, data a → s a) ∧
      Response key (fun p => contains s (body p)) q) ↔
      Clear key (fun p => contains data (body p)) := by
  have h := with_closure (data := data) free old full data (fun _ => True)
    given (fun _ => id) (fun _ _ => id) (fun _ _ => trivial) body scope key
  simpa only [true_and,consistent] using h

end Guards


namespace Limits

/-- 第一对的左项必真，第二对的右项必假。另有第一对右项推出第二对左项。 -/
def test : Rules Unit (Bool × Bool) :=
  fun _ b a =>
    (b = [] ∧ a = some (false,false)) ∨
    (b = [(true,true)] ∧ a = none) ∨
    (b = [(false,true)] ∧ a = some (true,false))

def state (t : Prop) (x : Option (Bool × Bool)) :=
  x = some (false,false) ∨ ((x = some (true,false) ∨ x = some (false,true)) ∧ t)

theorem trial (t : Prop) : Fits test (fun _ => True) (fun _ => False) (state t) := by
  refine ⟨by simp [state],fun _ h => h.elim,?_⟩
  rintro _ _ b a (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) h
  · exact .inl rfl
  · simpa [state] using h (true,true) (by simp)
  · exact .inr ⟨.inl rfl,(h (false,true) (by simp)).resolve_left (by decide) |>.2⟩

/-- 没有强制分开的同码对，仍可能无法一次合并所有同码对。 -/
theorem pairwise_gap :
    (∀ x y : Bool × Bool, x.1 = y.1 →
      ∃ m, Fits test (fun _ => True) (fun _ => False) m ∧ (m (some x) ↔ m (some y))) ∧
    ¬∃ q : Option Bool → Prop,
      Fits test (fun _ => True) (fun _ => False) (fun x => q (x.map Prod.fst)) := by
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ e
    change a = c at e
    subst c
    refine ⟨_,trial (a = false),?_⟩
    cases a <;> cases b <;> cases d <;> simp [state]
  · rintro ⟨q,n,_,h⟩
    have pos : q (some false) := h () trivial [] (some (false,false)) (.inl ⟨rfl,rfl⟩) (by simp)
    have endpos : q (some true) := h () trivial [(false,true)] (some (true,false))
      (.inr (.inr ⟨rfl,rfl⟩)) (by simpa using pos)
    exact n (h () trivial [(true,true)] none (.inr (.inl ⟨rfl,rfl⟩)) (by simpa using endpos))

/-- 新谓词用真析取强制恰选其一时，任何模型都给出不同值，
但没有一个固定方向。不能沿用正前件单结论的区分定理。 -/
theorem disjunction :
    let exclusive := fun a b : Prop => (a ∨ b) ∧ ¬(a ∧ b)
    (∀ a b, exclusive a b → ¬(a ↔ b)) ∧
    exclusive True False ∧ exclusive False True := by
  intro exclusive
  unfold exclusive
  grind

end Limits


namespace Tastes
open MedicalHarness.Global.Correspondence

/-- 所走表另以筋血肉气骨编码。原字只在这里与既有逐条表对齐。 -/
def part := five "筋" "血" "肉" "氣" "骨"

/-- 布尔值为真取《九针论》，为假取《五味论》及《宣明五气》。
两项开关分别指苦、咸，未预设一定一起改变。 -/
def go (b s : Bool) := five (0 : Place) (if b then 1 else 4) 2 3 (if s then 4 else 1)

theorem go_sources :
    (sites.map fun i => (taste i,part (go false false i))).Perm first ∧
    (sites.map fun i => (taste i,part (go true true i))).Perm last ∧
    (∀ i, go false false i ≠ go true true i ↔ i = 1 ∨ i = 4) := by decide

/-- “所走”给出受者。这里取各篇禁味句中相配的受者和味，另存其食量条件。 -/
def affected (nine : Bool) :=
  if nine then five (0 : Place) 1 2 3 4 else five (0 : Place) 4 2 3 1

theorem route_choices :
    (∀ b s, (∀ i j, go b s i = go b s j → i = j) ↔ b = s) ∧
    (∀ b s n, (∀ i, go b s i = affected n i) ↔ b = n ∧ s = n) := by decide

/-- 任一异项可识别是哪套完整配对。只看共同的三味则不能。 -/
theorem recognize_walk (keep : Place → Prop) :
    (∀ b s, (∀ i, keep i → go b b i = go s s i) → b = s) ↔ keep 1 ∨ keep 4 := by
  have bit : ∀ b s i, go b b i = go s s i ↔ b = s ∨ (i ≠ 1 ∧ i ≠ 4) := by decide
  constructor
  · intro h
    apply Classical.byContradiction
    intro n
    exact Bool.noConfusion (h true false (fun i hi => (bit _ _ _).mpr (.inr
      ⟨fun e => n (.inl (e ▸ hi)),fun e => n (.inr (e ▸ hi))⟩)))
  · rintro (k|k) b s e
    · exact ((bit b s 1).mp (e _ k)).resolve_right (fun n => n.1 rfl)
    · exact ((bit b s 4).mp (e _ k)).resolve_right (fun n => n.2 rfl)

end Tastes
end MedicalHarness.Unified.Expansion

namespace MedicalHarness.Unified.Expansion.Tastes

/-! 仅对齐“走”的受者，保留各篇原味。按五入，将味号读作其所入的脏位，
    分别问《藏气法时论》的补味、泻味会落在哪一类。不从配位推断实际用药。 -/

def sameRecipient (i j : Fin 5) := go false false i = go true true j

def adjustment (supplement : Bool) := if supplement then row 4 else row 5

/-- 酸、苦甘咸、辛。取值不改五味的原编号。 -/
def tasteClass := five (0 : Fin 3) 1 1 2 1

theorem three_classes :
    (∀ i j, sameRecipient i j → tasteClass i = tasteClass j) ∧
    Core.stable adjustment tasteClass ∧
    (∀ c, ∃ i, tasteClass i = c) ∧
    (∀ i, tasteClass (row 4 i) = 2 - tasteClass i) ∧
    (∀ i, tasteClass (row 5 i) = tasteClass i) := by
  unfold Core.stable sameRecipient
  decide

/-- 苦与咸走到同一受者的两种记录，迫使两味同类。
    对它们同时取泻味，心取甘，肾取咸，所以甘也须同类。 -/
theorem three_finest {Y : Type _} (k : Fin 5 → Y)
    (same : ∀ i j, sameRecipient i j → k i = k j)
    (act : Core.stable adjustment k) :
    ∃ f : Fin 3 → Y, ∀ i, f (tasteClass i) = k i := by
  have bitter : k 1 = k 4 := same 1 4 rfl
  have sweet : k 2 = k 4 := act false 1 4 bitter
  let f : Fin 3 → Y := fun c => if c = 0 then k 0 else if c = 2 then k 3 else k 4
  refine ⟨f, fun i => ?_⟩
  have cases5 : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
  rcases cases5 i with rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact bitter.symm
  · exact sweet.symm
  · rfl
  · rfl

/-- 具体三类和同答关系沿补、泻生成的商，对所有输入作相同的区分。 -/
theorem taste_quotient (i j : Fin 5) :
    tasteClass i = tasteClass j ↔
      Quot.mk (Core.along sameRecipient adjustment) i = Quot.mk _ j := by
  obtain ⟨same,⟨move,hm⟩,lift⟩ := Core.stable_quotient (C := Fin 3) sameRecipient adjustment
  constructor
  · intro e
    obtain ⟨f,h⟩ := three_finest (Quot.mk (Core.along sameRecipient adjustment)) same
      (fun b x y eq => (hm b x).symm.trans ((congrArg (move b) eq).trans (hm b y)))
    exact (h i).symm.trans ((congrArg f e).trans (h j))
  · intro e
    obtain ⟨f,h⟩ := lift tasteClass three_classes.1 three_classes.2.1
    exact (h i).symm.trans ((congrArg f e).trans (h j))

/-- 若还要求从同一分类继承脏病所禁、脏色宜味、所苦急食中的任一列，
    对任意标签类型，原来能区分的酸、辛也都必须并入苦甘咸。 -/
theorem extra_constant {Y : Type _} (k : Fin 5 → Y)
    (same : ∀ i j, sameRecipient i j → k i = k j)
    (act : Core.stable adjustment k)
    (r : Fin 6) (roleSet : r = 1 ∨ r = 2 ∨ r = 3)
    (next : ∀ i j, k i = k j → k (row r i) = k (row r j)) :
    ∀ i j, k i = k j := by
  have bitter : k 1 = k 4 := same 1 4 rfl
  have sweet : k 2 = k 4 := act false 1 4 bitter
  have together : k 0 = k 4 ∧ k 3 = k 4 := by
    rcases roleSet with rfl | rfl | rfl
    · have a : k 0 = k 4 := next 2 1 (sweet.trans bitter.symm)
      exact ⟨a,(show k 3 = k 4 from next 0 1 (a.trans bitter.symm))⟩
    · exact ⟨next 1 2 (bitter.trans sweet.symm), next 4 2 sweet.symm⟩
    · exact ⟨(show k 0 = k 1 from next 1 2 (bitter.trans sweet.symm)).trans bitter,
             (show k 3 = k 1 from next 4 2 sweet.symm).trans bitter⟩
  have all : ∀ i, k i = k 4 := by
    intro i
    have cases5 : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
    rcases cases5 i with rfl | rfl | rfl | rfl | rfl
    · exact together.1
    · exact bitter
    · exact sweet
    · exact together.2
    · rfl
  exact fun i j => (all i).trans (all j).symm

/-- 试设同一人同次具备肾欲坚、肾病，急食苦须有许可，禁甘排除此许可。
    仅开这三条原请求。两处禁味同据，不另计一次临床观察。 -/
def renal (p : Requests) := p = (4,4) ∨ p = (1,4) ∨ p = (6,4)

theorem renal_iff {Y : Type _} (k : Fin 5 → Y) :
    (∃ q, Response (fun p => (p.2,k (flavor p))) renal q) ↔ k 1 ≠ k 2 := by
  constructor
  · intro answer e
    exact (response_iff _ _).mp answer (4,4) (.inl rfl) (by unfold advice; decide)
      (1,4) (.inr (.inl rfl)) (by unfold advice; decide)
      (congrArg (fun y => ((4 : Fin 5),y)) e)
  · intro ne
    refine ⟨fun p => p.2 = k 1,?_⟩
    rintro p (rfl|rfl|rfl)
    · exact iff_of_true rfl (by unfold advice; decide)
    · exact iff_of_false (Ne.symm ne) (by unfold advice; decide)
    · exact iff_of_false (Ne.symm ne) (by unfold advice; decide)

/-- 精确味名可同答；任何同时保留五走同标与补泻运算的分类都不够。 -/
theorem renal_loss {Y : Type _} (k : Fin 5 → Y)
    (same : ∀ i j, sameRecipient i j → k i = k j)
    (act : Core.stable adjustment k) :
    (∃ q, Response byOrgan renal q) ∧ ¬∃ q, Response (fun p => (p.2,k (flavor p))) renal q := by
  obtain ⟨f,h⟩ := three_finest k same act
  exact ⟨(renal_iff id).mpr (by decide), fun converted =>
    (renal_iff k).mp converted ((h 1).symm.trans (h 2))⟩

end MedicalHarness.Unified.Expansion.Tastes
