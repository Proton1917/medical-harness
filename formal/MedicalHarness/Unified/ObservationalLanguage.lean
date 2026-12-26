import MedicalHarness.Unified.Language
import MedicalHarness.Unified.Trajectories
import MedicalHarness.Studies.SH08B

/-! 用开放问句比较带赋值的病史。选择对象和沿病程走一步是两种不同的分支。
    原子读数不含复合问题的答案。 -/
namespace MedicalHarness.Unified.ObservationalLanguage
open MedicalHarness.Global Language Trajectories

variable {S X A : Type} {P : List S → Type} {D : S → Type} {Γ : List S}

structure Point (X : Type) (D : S → Type) where
  ctx : List S
  state : X
  env : Tuple D ctx

inductive Basic : {Γ : List S} → Query P A Γ → Prop
  | atom {Γ Δ : List S} (p : P Δ) (t : Tuple (Var Γ) Δ) : Basic (.atom p t)
  | same {Γ : List S} {s : S} (i j : Var Γ s) : Basic (.same i j)
  | listed {Γ : List S} (a : A) : Basic (Γ := Γ) (.listed a)

abbrev Reading (P : List S → Type) (A : Type) :=
  Σ Γ, {q : Query P A Γ // Basic q} → Prop

variable (M : Model P A X D)

def advance (x : Point X D) : S ⊕ A → Point X D → Prop
  | .inl s, y => ∃ v, M.domain x.state s v ∧ y = ⟨s :: x.ctx,x.state,(v,x.env)⟩
  | .inr a, y => ∃ z, M.flow.step x.state a z ∧ y = ⟨x.ctx,z,x.env⟩

def process : System (Point X D) (S ⊕ A) (Reading P A) where
  read x := ⟨x.ctx,fun p => sat M x.state x.env p.val⟩
  menu x := Sum.elim (fun _ => True) (M.flow.menu x.state)
  step := advance M
  legal := by
    intro x a y h
    cases a with
    | inl => trivial
    | inr a =>
      obtain ⟨z,e,_⟩ := h
      exact M.flow.legal _ _ z e

def equivalent : Link D D X X :=
  fun Γ x r y t => (branching (process M)).r ⟨Γ,x,r⟩ ⟨Γ,y,t⟩

def finite : Link D D X X :=
  fun Γ x r y t => ∀ p : Query P A Γ, sat M x r p ↔ sat M y t p

structure Extends (R : Link D D X X) : Prop where
  bind : ∀ ⦃Γ x r y t⦄, R Γ x r y t → ∀ s v, M.domain x s v →
    ∃ w, M.domain y s w ∧ R (s :: Γ) x (v,r) y (w,t)
  step : ∀ ⦃Γ x r y t⦄, R Γ x r y t → ∀ a z, M.flow.step x a z →
    ∃ u, M.flow.step y a u ∧ R Γ z r u t

variable {M} {x y : X} {r t : Tuple D Γ}

theorem reverse (e : equivalent M Γ x r y t) : equivalent M Γ y t x r :=
  (branching (process M)).symm e

theorem continueBranches (M : Model P A X D) : Extends M (equivalent M) := by
  constructor
  · intro Γ x r y t e s v h
    obtain ⟨u,p,g⟩ := (greatest (process M)).forth e
      (a := .inl s) (x' := ⟨s::Γ,x,(v,r)⟩) ⟨v,h,rfl⟩
    obtain ⟨w,k,rfl⟩ := p
    exact ⟨w,k,g⟩
  · intro Γ x r y t e a z h
    obtain ⟨u,p,g⟩ := (greatest (process M)).forth e
      (a := .inr a) (x' := ⟨Γ,z,r⟩) ⟨z,h,rfl⟩
    obtain ⟨v,k,rfl⟩ := p
    exact ⟨v,k,g⟩

theorem primitive (e : equivalent M Γ x r y t) (q : Query P A Γ) (b : Basic q) :
    sat M x r q ↔ sat M y t q := by
  have h : (Sigma.mk Γ (fun p : {q : Query P A Γ // Basic q} => sat M x r p.val) : Reading P A) =
      Sigma.mk Γ (fun p : {q : Query P A Γ // Basic q} => sat M y t p.val) :=
    congrArg Prod.fst ((greatest (process M)).same e)
  exact Iff.of_eq (congrFun (eq_of_heq (Sigma.mk.inj h).2) ⟨q,b⟩)

theorem sound (e : equivalent M Γ x r y t) : finite M Γ x r y t := by
  intro p
  induction p generalizing x y with
  | top => exact .rfl
  | atom p a => exact primitive e _ (.atom p a)
  | same i j => exact primitive e _ (.same i j)
  | listed a => exact primitive e _ (.listed a)
  | neg _ ih => exact not_congr (ih e)
  | conj _ _ i j => exact and_congr (i e) (j e)
  | disj _ _ i j => exact or_congr (i e) (j e)
  | implies _ _ i j => exact imp_congr (i e) (j e)
  | someOf s _ ih =>
    constructor
    · rintro ⟨v,h,b⟩
      obtain ⟨w,k,g⟩ := (continueBranches M).bind e s v h
      exact ⟨w,k,(ih g).mp b⟩
    · rintro ⟨w,h,b⟩
      obtain ⟨v,k,g⟩ := (continueBranches M).bind (reverse e) s w h
      exact ⟨v,k,(ih g).mp b⟩
  | all s _ ih =>
    constructor
    · intro a w h
      obtain ⟨v,k,g⟩ := (continueBranches M).bind (reverse e) s w h
      exact (ih g).mpr (a v k)
    · intro a v h
      obtain ⟨w,k,g⟩ := (continueBranches M).bind e s v h
      exact (ih g).mpr (a w k)
  | may a _ ih =>
    constructor
    · rintro ⟨v,h,b⟩
      obtain ⟨w,k,g⟩ := (continueBranches M).step e a v h
      exact ⟨w,k,(ih g).mp b⟩
    · rintro ⟨w,h,b⟩
      obtain ⟨v,k,g⟩ := (continueBranches M).step (reverse e) a w h
      exact ⟨v,k,(ih g).mp b⟩
  | must a _ ih =>
    constructor
    · intro p w h
      obtain ⟨v,k,g⟩ := (continueBranches M).step (reverse e) a w h
      exact (ih g).mpr (p v k)
    · intro p v h
      obtain ⟨w,k,g⟩ := (continueBranches M).step e a v h
      exact (ih g).mpr (p w k)

def paired (R : Link D D X X) (i j : Point X D) :=
  ∃ Γ x r y t, i = ⟨Γ,x,r⟩ ∧ j = ⟨Γ,y,t⟩ ∧ R Γ x r y t

theorem bisimulation {R : Link D D X X}
    (pres : ∀ ⦃Γ x r y t⦄, R Γ x r y t → finite M Γ x r y t)
    (flip : ∀ ⦃Γ x r y t⦄, R Γ x r y t → R Γ y t x r)
    (h : Extends M R) : Bisim (process M) (process M) (paired R) := by
  have sym : ∀ ⦃i j⦄, paired R i j → paired R j i := by
    rintro i j ⟨Γ,x,r,y,t,rfl,rfl,g⟩
    exact ⟨Γ,y,t,x,r,rfl,rfl,flip g⟩
  have f : Matches (process M) (process M) (paired R) := by
    rintro i j ⟨Γ,x,r,y,t,rfl,rfl,g⟩ a z p
    cases a with
    | inl s =>
      obtain ⟨v,m,rfl⟩ := p
      obtain ⟨w,k,b⟩ := h.bind g s v m
      exact ⟨_,⟨w,k,rfl⟩,s::Γ,x,(v,r),y,(w,t),rfl,rfl,b⟩
    | inr a =>
      obtain ⟨u,m,rfl⟩ := p
      obtain ⟨v,k,b⟩ := h.step g a u m
      exact ⟨_,⟨v,k,rfl⟩,Γ,u,r,v,t,rfl,rfl,b⟩
  refine ⟨?_,f,?_⟩
  · rintro i j ⟨Γ,x,r,y,t,rfl,rfl,g⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact congrArg (fun f => (⟨Γ,f⟩ : Reading P A))
        (funext fun q => propext (pres g q.val))
    · funext a
      cases a with
      | inl => rfl
      | inr a => exact propext (pres g (.listed a))
    · funext a
      apply propext
      have lift (i j : Point X D) (r : paired R i j) :
          (∃ z, (process M).step i a z) → ∃ z, (process M).step j a z := by
        rintro ⟨z,k⟩
        obtain ⟨w,p,_⟩ := f r k
        exact ⟨w,p⟩
      have p : paired R ⟨Γ,x,r⟩ ⟨Γ,y,t⟩ := ⟨Γ,x,r,y,t,rfl,rfl,g⟩
      exact ⟨lift _ _ p,lift _ _ (sym p)⟩
  · intro i j p a z k
    obtain ⟨w,b,q⟩ := f (sym p) k
    exact ⟨w,b,sym q⟩

theorem stability_iff (M : Model P A X D) :
    Extends M (finite M) ↔ finite M = equivalent M := by
  constructor
  · intro h
    funext Γ x r y t
    apply propext
    exact ⟨fun e => ⟨_,bisimulation (fun _ _ _ _ _ b => b)
      (fun _ _ _ _ _ b p => (b p).symm) h,Γ,x,r,y,t,rfl,rfl,e⟩,sound⟩
  · intro h
    rw [h]
    exact continueBranches M

/-- 紧致性只检验每次实际选择的回答，允许对象和状态总域均无限。 -/
structure ClosedChoices (M : Model P A X D) : Prop where
  objects : ∀ ⦃Γ⦄ x (r : Tuple D Γ) s, CompactAnswers (M.domain x s)
    (fun v => sat (Γ := s::Γ) M x (v,r))
  steps : ∀ ⦃Γ⦄ x (r : Tuple D Γ) a, CompactAnswers (M.flow.step x a)
    (fun z => sat M z r)

theorem compact_exact (h : ClosedChoices M) : finite M = equivalent M := by
  have truth {Γ} (x) (r : Tuple D Γ) : BooleanAnswers (sat M x r) :=
    ⟨trivial,fun _ => .rfl,fun _ _ => .rfl⟩
  apply (stability_iff M).mp
  constructor
  · intro Γ x r y t e s v h₁
    exact realize (truth (Γ := s::Γ) x (v,r)) (fun _ => truth _ _) (h.objects y t s)
      (fun q g => (e (.someOf s q)).mp ⟨v,h₁,g⟩)
  · intro Γ x r y t e a z h₁
    exact realize (truth z r) (fun _ => truth _ _) (h.steps y t a)
      (fun q g => (e (.may a q)).mp ⟨z,h₁,g⟩)

theorem finite_choices_exact (M : Model P A X D)
    (objects : ∀ x s, FiniteChoices (M.domain x s))
    (steps : ∀ x a, FiniteChoices (M.flow.step x a)) : finite M = equivalent M :=
  compact_exact ⟨fun _ x _ s => finite_compact (objects x s) _,
    fun _ x _ a => finite_compact (steps x a) _⟩

/-- 允许在同一个对象或同一个末点同时问一族问题。
    I 只能取满足 W 的索引类型，问句本身按良基树生成。 -/
inductive Wide (W : Type → Prop) (P : List S → Type) (A : Type) : List S → Type 1
  | small {Γ} (q : Query P A Γ) : Wide W P A Γ
  | neg {Γ} (q : Wide W P A Γ) : Wide W P A Γ
  | meet {Γ} {I : Type} (allowed : W I) (q : I → Wide W P A Γ) : Wide W P A Γ
  | bind {Γ} (s : S) (q : Wide W P A (s::Γ)) : Wide W P A Γ
  | move {Γ} (a : A) (q : Wide W P A Γ) : Wide W P A Γ

variable {W : Type → Prop}

def answer (M : Model P A X D) {Γ : List S} (x : X) (r : Tuple D Γ) :
    Wide W P A Γ → Prop
  | .small q => sat M x r q
  | .neg q => ¬answer M x r q
  | .meet _ q => ∀ i, answer M x r (q i)
  | .bind s q => ∃ v, M.domain x s v ∧ answer M (Γ := s::Γ) x (v,r) q
  | .move a q => ∃ z, M.flow.step x a z ∧ answer M z r q

def together (W : Type → Prop) (M : Model P A X D) : Link D D X X :=
  fun Γ x r y t => ∀ p : Wide W P A Γ, answer M x r p ↔ answer M y t p

theorem invariant (e : equivalent M Γ x r y t) : together W M Γ x r y t := by
  intro p
  induction p generalizing x y with
  | small q => exact sound e q
  | neg _ ih => exact not_congr (ih e)
  | meet _ _ ih => exact forall_congr' (fun i => ih i e)
  | bind s _ ih =>
    constructor
    · rintro ⟨v,h,b⟩
      obtain ⟨w,k,g⟩ := (continueBranches M).bind e s v h
      exact ⟨w,k,(ih g).mp b⟩
    · rintro ⟨w,h,b⟩
      obtain ⟨v,k,g⟩ := (continueBranches M).bind (reverse e) s w h
      exact ⟨v,k,(ih g).mp b⟩
  | move a _ ih =>
    constructor
    · rintro ⟨v,h,b⟩
      obtain ⟨w,k,g⟩ := (continueBranches M).step e a v h
      exact ⟨w,k,(ih g).mp b⟩
    · rintro ⟨w,h,b⟩
      obtain ⟨v,k,g⟩ := (continueBranches M).step (reverse e) a w h
      exact ⟨v,k,(ih g).mp b⟩

theorem separates (n : ¬together W M Γ x r y t) :
    ∃ q : Wide W P A Γ, answer M x r q ∧ ¬answer M y t q := by
  apply Classical.byContradiction
  intro no
  apply n
  intro q
  exact ⟨fun h => Classical.byContradiction fun b => no ⟨q,h,b⟩,
    fun h => Classical.byContradiction fun b => no ⟨.neg q,b,fun z => z h⟩⟩

theorem realizeTogether {I : Type} (w : W I) (z : I → X) (u : I → Tuple D Γ)
    (h : ∀ q : Wide W P A Γ, answer M x r q → ∃ i, answer M (z i) (u i) q) :
    ∃ i, together W M Γ x r (z i) (u i) := by
  apply Classical.byContradiction
  intro no
  have apart (i) := separates (M := M) (W := W) (Γ := Γ) (x := x) (r := r)
    (y := z i) (t := u i) (fun e => no ⟨i,e⟩)
  let q := fun i => Classical.choose (apart i)
  have diff (i) : answer M x r (q i) ∧ ¬answer M (z i) (u i) (q i) :=
    Classical.choose_spec (apart i)
  obtain ⟨i,g⟩ := h (.meet w q) (fun i => (diff i).1)
  exact (diff i).2 (g i)

/-- 上界只需逐次覆盖可供选择的分支，无须点名状态或给出全局基数上界。 -/
structure Allowed (W : Type → Prop) (M : Model P A X D) : Prop where
  objects : ∀ x s, W {v // M.domain x s v}
  steps : ∀ x a, W {z // M.flow.step x a z}

theorem complete (w : Allowed W M) : together W M = equivalent M := by
  have f : Extends M (together W M) := by
    constructor
    · intro Γ x r y t e s v h
      have a := realizeTogether (M := M) (x := x) (Γ := s::Γ) (r := (v,r))
        (w.objects y s) (fun _ => y) (fun i => (i.val,t)) (by
          intro q g
          obtain ⟨u,p,b⟩ := (e (.bind s q)).mp ⟨v,h,g⟩
          exact ⟨⟨u,p⟩,b⟩)
      obtain ⟨i,k⟩ := a
      exact ⟨i.val,i.property,k⟩
    · intro Γ x r y t e a z h
      have b := realizeTogether (M := M) (x := z) (r := r)
        (w.steps y a) Subtype.val (fun _ => t) (by
          intro q g
          obtain ⟨u,p,b⟩ := (e (.move a q)).mp ⟨z,h,g⟩
          exact ⟨⟨u,p⟩,b⟩)
      obtain ⟨i,k⟩ := b
      exact ⟨i.val,i.property,k⟩
  funext Γ x r y t
  apply propext
  exact ⟨fun e => ⟨_,bisimulation (fun _ _ _ _ _ b p => b (.small p))
    (fun _ _ _ _ _ b p => (b p).symm) f,Γ,x,r,y,t,rfl,rfl,e⟩,invariant⟩

def unlimited (_ : Type) := True

theorem unrestricted (M : Model P A X D) : together unlimited M = equivalent M :=
  complete ⟨fun _ _ => trivial,fun _ _ => trivial⟩

/-- 每个分支等价类本身可由一个问题挑出。这里额外允许按所有配置列问题。 -/
theorem characteristic (M : Model P A X D) (x : X) (r : Tuple D Γ) :
    ∃ p : Wide unlimited P A Γ, ∀ y t, answer M y t p ↔ equivalent M Γ x r y t := by
  let I := {i : X × Tuple D Γ // ¬equivalent M Γ x r i.1 i.2}
  have sep (i : I) := separates (W := unlimited) (M := M) (x := x) (r := r)
    (y := i.val.1) (t := i.val.2) (by rw [unrestricted]; exact i.property)
  let q (i : I) := Classical.choose (sep i)
  have yes (i : I) : answer M x r (q i) := (Classical.choose_spec (sep i)).1
  refine ⟨.meet trivial q,fun y t => ⟨?_,?_⟩⟩
  · intro h
    apply Classical.byContradiction
    intro n
    let i : I := ⟨(y,t),n⟩
    exact (Classical.choose_spec (sep i)).2 (h i)
  · intro e
    exact fun i => (invariant e (q i)).mp (yes i)

theorem definable_iff (M : Model P A X D) (goal : X → Tuple D Γ → Prop) :
    (∃ q : Wide unlimited P A Γ, ∀ x r, answer M x r q ↔ goal x r) ↔
    (∀ x r y t, equivalent M Γ x r y t → (goal x r ↔ goal y t)) := by
  constructor
  · rintro ⟨q,h⟩ x r y t e
    exact (h x r).symm.trans ((invariant e q).trans (h y t))
  · intro h
    let I := {i : X × Tuple D Γ // ¬goal i.1 i.2}
    let pick (i : I) := characteristic M i.val.1 i.val.2
    let q (i : I) := Classical.choose (pick i)
    have spec (i : I) (x r) : answer M x r (q i) ↔ equivalent M Γ i.val.1 i.val.2 x r :=
      Classical.choose_spec (pick i) x r
    refine ⟨.meet trivial (fun i => .neg (q i)),fun x r => ⟨?_,?_⟩⟩
    · intro a
      apply Classical.byContradiction
      intro n
      let i : I := ⟨(x,r),n⟩
      exact a i ((spec i x r).mpr ((branching (process M)).refl _))
    · intro a i b
      exact i.property ((h _ _ _ _ ((spec i x r).mp b)).mpr a)

/-- 量词绑定可交替出现在任意两步之间。商中连成的任意无限链
    从指定原始代表起也能由同一条连续病程及赋值选择来实现。 -/
theorem representative_stream (M : Model P A X D)
    (q : Nat → Quotient (branching (process M))) (u : Nat → S ⊕ A)
    (h : ∀ n, (contract (process M)).step (q n) (u n) (q (n+1)))
    (p : Point X D) (hp : Quotient.mk (branching (process M)) p = q 0) :
    ∃ z : Nat → Point X D, z 0 = p ∧ ∀ n, Quotient.mk (branching (process M)) (z n) = q n ∧
        advance M (z n) (u n) (z (n+1)) :=
  lift_stream (contract_exact (process M)).back q u h hp


namespace Visits
open Timed

/-- 只在可见事件处读取量词域。原记录的若干省略项可以耗时，
    菜单仍由独立读数指定，不能用实际有边代替可列入菜单。 -/
def visible (N : Model P (Option A × Nat) X D) (menu : X → A × Nat → Prop)
    (ok : ∀ x a z, coarse N.flow.step x a z → menu x a) : Model P (A × Nat) X D where
  domain := N.domain
  flow := ⟨N.flow.read,menu,coarse N.flow.step,ok⟩

variable (N : Model P (Option A × Nat) X D) (menu : X → A × Nat → Prop)
  (ok : ∀ x a z, coarse N.flow.step x a z → menu x a)

theorem path_answers (x : X) (r : Tuple D Γ) (l : List (A × Nat)) (p : Query P (A × Nat) Γ) :
    sat (visible N menu ok) x r (possible l p) ↔
      ∃ z bs, (bs : List (Block A)).map pack = l ∧
        walk N.flow.step x (bs.flatMap raw) z ∧ sat (visible N menu ok) z r p := by
  rw [possible_iff]
  constructor
  · rintro ⟨z,h,g⟩
    obtain ⟨bs,b,c⟩ := (pack_iff N.flow.step x l z).mp h
    exact ⟨z,bs,b,c,g⟩
  · rintro ⟨z,bs,b,c,g⟩
    exact ⟨z,(pack_iff N.flow.step x l z).mpr ⟨bs,b,c⟩,g⟩

theorem finite_union {I B : Type} (l : List I) {p : I → B → Prop}
    (h : ∀ i ∈ l, FiniteChoices (p i)) : FiniteChoices (fun y => ∃ i ∈ l, p i y) := by
  induction l with
  | nil => exact ⟨[],by simp⟩
  | cons i l ih =>
    obtain ⟨s,f⟩ := h i (by simp)
    obtain ⟨t,g⟩ := ih (fun j k => h j (by simp [k]))
    refine ⟨s ++ t,?_⟩
    rintro y ⟨j,b,w⟩
    rw [List.mem_append]
    rcases List.mem_cons.mp b with rfl|a
    · exact .inl (f y w)
    · exact .inr (g y ⟨j,a,w⟩)

theorem positive_bound (r : X → Option A × Nat → X → Prop)
    (pos : ∀ x d y, r x (none,d) y → 0 < d)
    (single : ∀ x a, FiniteChoices (r x a)) (x : X) (a : A) (n : Nat) :
    FiniteChoices (coarse r x (a,n)) := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    obtain ⟨s,f⟩ := single x (some a,n)
    let choices := fun d y => ∃ z, r x (none,d) z ∧ coarse r z (a,n-d) y
    have rest (d) (k : d ∈ List.range (n+1)) : FiniteChoices (choices d) := by
      by_cases hd : 0 < d
      · obtain ⟨l,cover⟩ := single x (none,d)
        have lt := List.mem_range.mp k
        obtain ⟨t,g⟩ := finite_union l (p := fun z => coarse r z (a,n-d))
          (fun z _ => ih (n-d) (by omega) z)
        exact ⟨t,fun y ⟨z,e,b⟩ => g y ⟨z,cover _ e,b⟩⟩
      · exact ⟨[],fun _ ⟨z,e,_⟩ => False.elim (hd (pos x d z e))⟩
    obtain ⟨t,g⟩ := finite_union _ rest
    refine ⟨s ++ t,?_⟩
    rintro y ⟨⟨l,v,m⟩,e,b⟩
    rw [List.mem_append]
    cases l with
    | nil =>
      simp only [pack,List.sum_nil,Nat.zero_add,Prod.mk.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      exact .inl (f y (by simpa [raw,walk] using b))
    | cons d l =>
      simp only [pack,List.sum_cons,Prod.mk.injEq] at e
      obtain ⟨rfl,k⟩ := e
      obtain ⟨z,h,w⟩ := b
      exact .inr (g y ⟨d,List.mem_range.mpr (by omega),z,h,
        ⟨l,v,m⟩,Prod.ext rfl (show l.sum + m = n-d by omega),w⟩)

theorem finite_visible
    (pos : ∀ x d y, N.flow.step x (none,d) y → 0 < d)
    (single : ∀ x a, FiniteChoices (N.flow.step x a))
    (objects : ∀ x s, FiniteChoices (N.domain x s)) :
    finite (visible N menu ok) = equivalent (visible N menu ok) :=
  finite_choices_exact _ objects (fun x (a,n) => positive_bound _ pos single x a n)

end Visits


namespace Relapse
open Language.Journal Language.Journal.Kind Trajectories.EpisodeLog MedicalHarness.Global.Books

variable (T V : Event → Prop) (l k : List Event)

theorem finite_branch : finite (chapter T V) = equivalent (chapter T V) :=
  compact_exact ⟨(Journal.compact T V).leftObjects,(Journal.compact T V).leftSteps⟩

/-- 发作和事件分别比较，已有事件可被重登。只看已给证、同一发作的渴呕对。 -/
structure Profile : Prop where
  members : ∀ e, e ∈ l ↔ e ∈ k
  order : ∀ a b, T a → V b → a.episode = b.episode → a ∈ l → b ∈ l →
    (l.idxOf a < l.idxOf b ↔ k.idxOf a < k.idxOf b)

theorem idx_ne (a b : Event) (h : a ∈ l) (n : a ≠ b) : l.idxOf a ≠ l.idxOf b := by
  induction l with
  | nil => contradiction
  | cons e l ih =>
    by_cases e₁ : e = a
    · simp [List.idxOf_cons,cond_eq_ite,e₁,n]
    by_cases e₂ : e = b
    · simp [List.idxOf_cons,cond_eq_ite,e₂,Ne.symm n]
    simp only [List.idxOf_cons,cond_eq_ite,beq_iff_eq,e₁,e₂,↓reduceIte]
    exact fun e => ih (by simpa [Ne.symm e₁] using h) (Nat.add_right_cancel e)

theorem Profile.append {l k : List Event} (h : Profile T V l k) (s : List Event) :
    Profile T V (l ++ s) (k ++ s) := by
  constructor
  · intro e
    simp [h.members e]
  · intro a b t v same _ _
    simp only [List.idxOf_append,← h.members]
    by_cases ha : a ∈ l
    · have al := List.idxOf_lt_length_iff.mpr ha
      have ak := List.idxOf_lt_length_iff.mpr ((h.members a).mp ha)
      by_cases hb : b ∈ l
      · simpa only [ha,hb,↓reduceIte] using h.order a b t v same ha hb
      · simp only [ha,hb,↓reduceIte]
        omega
    · by_cases hb : b ∈ l
      · have bl := List.idxOf_lt_length_iff.mpr hb
        have bk := List.idxOf_lt_length_iff.mpr ((h.members b).mp hb)
        simp only [ha,hb,↓reduceIte]
        omega
      · simp [ha,hb]

theorem forward_iff (a b : Event) :
    asks T V l .triple (a,b,()) ↔ JG.forward (least T V l) a b :=
  (forced T V l a b).1

theorem backward_iff (a b : Event) :
    asks T V l .forecast (a,b,()) ↔ JG.reverseOrder (least T V l) a b :=
  (forced T V l a b).2

variable {T V l k}

theorem Profile.direction (h : Profile T V l k) (a b : Event) :
    (JG.forward (least T V l) a b ↔ JG.forward (least T V k) a b) ∧
    (JG.reverseOrder (least T V l) a b ↔ JG.reverseOrder (least T V k) a b) := by
  by_cases g : (a ∈ l ∧ T a) ∧ (b ∈ l ∧ V b) ∧ a.episode = b.episode
  · obtain ⟨⟨ma,t⟩,⟨mb,v⟩,s⟩ := g
    have f := h.order a b t v s ma mb
    simp only [JG.forward,JG.reverseOrder,least,JG.extend,Event.Before,← h.members,ma,mb,t,v,s,
      true_and]
    by_cases n : a = b
    · subst b
      simp
    · have p := idx_ne l a b ma n
      have q := idx_ne k a b ((h.members _).mp ma) n
      omega
  · simp only [JG.forward,JG.reverseOrder,least,JG.extend,Event.Before,← h.members]
    exact ⟨⟨fun e => False.elim (g ⟨e.1,e.2.1,e.2.2.1⟩),
      fun e => False.elim (g ⟨e.1,e.2.1,e.2.2.1⟩)⟩,
      ⟨fun e => False.elim (g ⟨e.1,e.2.1,e.2.2.1.symm⟩),
      fun e => False.elim (g ⟨e.1,e.2.1,e.2.2.1.symm⟩)⟩⟩

theorem Profile.answers (h : Profile T V l k) :
    joint T V allEvents l = joint T V allEvents k := by
  funext a
  apply propext
  rw [joint_iff,joint_iff]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro j
  rw [(h.direction i j).1,(h.direction i j).2]

/-- 下述重命名只用于比较匿名问句。每一条后续登记仍用同一个事件标号。 -/
structure Change (T V : Event → Prop) (l k : List Event)
    (f : ∀ s, Object s → Object s) : Prop where
  inv : ∀ s u, f s (f s u) = u
  domain : ∀ z s u, present (l ++ z) s u ↔ present (k ++ z) s (f s u)
  read : ∀ z ⦃Δ⦄ (p : Claim Δ) (u : Tuple Object Δ),
    asks T V (l ++ z) p u ↔ asks T V (k ++ z) p (applyTuple f u)

theorem Change.transfer {f : ∀ s, Object s → Object s}
    (h : Change T V l k f) {Γ} (r : Tuple Object Γ) :
    finite (chapter T V) Γ l r k (applyTuple f r) := by
  suffices ∀ p : Query Claim Event Γ, ∀ z, sat (chapter T V) (l ++ z) r p ↔
      sat (chapter T V) (k ++ z) (applyTuple f r) p from
    fun p => by simpa using this p []
  intro p
  induction p with
  | top => exact fun _ => .rfl
  | listed => exact fun _ => .rfl
  | atom p t =>
    intro z
    simp only [sat,chapter,args_apply]
    exact h.read z p _
  | @same _ s i j =>
    intro z
    simp only [sat,get_apply]
    exact ⟨congrArg _,fun b => by simpa only [h.inv] using congrArg (f s) b⟩
  | neg _ ih => exact fun z => not_congr (ih r z)
  | conj _ _ i j => exact fun z => and_congr (i r z) (j r z)
  | disj _ _ i j => exact fun z => or_congr (i r z) (j r z)
  | implies _ _ i j => exact fun z => imp_congr (i r z) (j r z)
  | someOf s _ ih =>
    intro z
    constructor
    · rintro ⟨v,m,b⟩
      exact ⟨f s v,(h.domain z s v).mp m,(ih (v,r) z).mp b⟩
    · rintro ⟨v,m,b⟩
      refine ⟨f s v,(h.domain z s _).mpr ?_,(ih (f s v,r) z).mpr ?_⟩
      · rw [h.inv]
        exact m
      · rw [applyTuple,h.inv]
        exact b
  | all s _ ih =>
    intro z
    constructor
    · intro a v m
      have b := (ih (f s v,r) z).mp (a (f s v) ((h.domain z s _).mpr (by rw [h.inv]; exact m)))
      rw [applyTuple,h.inv] at b
      exact b
    · intro a v m
      exact (ih (v,r) z).mpr (a _ ((h.domain z s _).mp m))
  | may a _ ih =>
    intro z
    simpa only [sat,chapter,ledger,exists_eq_left,List.append_assoc] using ih r (z ++ [a])
  | must a _ ih =>
    intro z
    simpa only [sat,chapter,ledger,forall_eq,List.append_assoc] using ih r (z ++ [a])

theorem Profile.corresponds (h : Profile T V l k) : Change T V l k (fun _ => id) := by
  constructor
  · exact fun _ _ => rfl
  · intro z s u
    cases s with
    | occurrence => exact (h.append T V z).members u
    | episode => simp only [present,id,(h.append T V z).members]
  · intro z Δ p u
    cases p with
    | belongs => rfl
    | triple =>
      exact (forward_iff T V (l ++ z) u.1 u.2.1).trans
        (((h.append T V z).direction u.1 u.2.1).1.trans (forward_iff T V (k ++ z) _ _).symm)
    | forecast =>
      exact (backward_iff T V (l ++ z) u.1 u.2.1).trans
        (((h.append T V z).direction u.1 u.2.1).2.trans (backward_iff T V (k ++ z) _ _).symm)

def filed : Query Claim Event [occurrence] :=
  .someOf occurrence (.same .here (.there .here))

def earlier : Query Claim Event [occurrence,occurrence] :=
  .atom .triple (.here,.there .here,())

theorem filed_iff (T V : Event → Prop) (l : List Event) (a : Event) :
    sat (Γ := [occurrence]) (chapter T V) l (a,()) filed ↔ a ∈ l := by
  simp [sat,filed,chapter,present,Language.get]

theorem named_iff :
    (∀ Γ r, equivalent (chapter T V) Γ l r k r) ↔ Profile T V l k := by
  constructor
  · intro h
    constructor
    · intro a
      exact (filed_iff T V l a).symm.trans ((sound (h [occurrence] (a,())) filed).trans
        (filed_iff T V k a))
    · intro a b t v e ma mb
      have p := sound (h [occurrence,occurrence] (a,b,())) earlier
      have q := (forward_iff T V l a b).symm.trans (p.trans (forward_iff T V k a b))
      have ak := (filed_iff T V k a).mp ((sound (h [occurrence] (a,())) filed).mp
        ((filed_iff T V l a).mpr ma))
      have bk := (filed_iff T V k b).mp ((sound (h [occurrence] (b,())) filed).mp
        ((filed_iff T V l b).mpr mb))
      simpa [JG.forward,least,JG.extend,Event.Before,t,v,e,ma,mb,ak,bk] using q
  · intro h Γ r
    have d : applyTuple (fun s => id (α := Object s)) r = r := by
      induction Γ with
      | nil => cases r; rfl
      | cons s Γ ih => simp [applyTuple,ih]; rfl
    rw [← finite_branch]
    have b := h.corresponds.transfer r
    rwa [d] at b


/-- 在给证表固定时，保留事件名册和四项后件的全部联合可行取值
    恰够恢复所有带指定参数的病程问题。 -/
theorem joint_iff_profile :
    ((∀ e, e ∈ l ↔ e ∈ k) ∧ joint T V allEvents l = joint T V allEvents k) ↔
      Profile T V l k := by
  refine ⟨?_,fun h => ⟨h.members,h.answers⟩⟩
  rintro ⟨m,j⟩
  have reflect {L K : List Event} (g : joint T V allEvents L = joint T V allEvents K)
      (a b : Event) (e : JG.forward (least T V L) a b) : JG.forward (least T V K) a b := by
    have p : joint T V allEvents K (value (least T V K)) :=
      ⟨_,consistent _ _ _,fun _ _ _ _ => rfl⟩
    rw [← g] at p
    exact (((joint_iff _ _ _ _ _).mp p a b rfl rfl).1 e).1
  refine ⟨m,?_⟩
  intro a b t v e ma mb
  exact ⟨fun q => (reflect j a b ⟨⟨ma,t⟩,⟨mb,v⟩,e,q⟩).2.2.2,
    fun q => (reflect j.symm a b ⟨⟨(m a).mp ma,t⟩,⟨(m b).mp mb,v⟩,e,q⟩).2.2.2⟩

theorem register_iff (i j : Option Event) :
    (∀ Γ (r : Tuple Copy Γ) (q : Query Claim Event Γ),
      sat (register T V) (l,i) r (translate code q) ↔
      sat (register T V) (k,j) r (translate code q)) ↔ Profile T V l k := by
  have lift {Γ : List Kind} (r : Tuple Object Γ) :
      ∃ t : Tuple Copy Γ, applyTuple (project.k (l,i)) t = r := by
    induction Γ with
    | nil => exact ⟨(),by cases r; rfl⟩
    | cons s Γ ih =>
      obtain ⟨u,g⟩ := ih r.2
      exact ⟨((r.1,0),u),Prod.ext rfl g⟩
  rw [← named_iff,← finite_branch]
  constructor
  · intro h Γ r
    obtain ⟨t,rfl⟩ := lift r
    intro q
    exact ((full T V l i).2 t q).trans ((h Γ t q).trans ((full T V k j).2 t q).symm)
  · intro h Γ t q
    exact ((full T V l i).2 t q).symm.trans
      ((h Γ (applyTuple (project.k (l,i)) t) q).trans ((full T V k j).2 t q))

/- 固定一个呕事件 v 和一组同发作的渴事件。候选 a 单独在呕前，
    其余在呕后。这些是待比较的设例，不按条文补造实际病例。 -/
variable (N : List Event) (v : Event)

structure Sample : Prop where
  outside : v ∉ N
  same : ∀ i ∈ N, i.episode = v.episode

def record (a : Event) := a :: v :: N.erase a

theorem recorded {a : Event} (ha : a ∈ N) (z : List Event) (e : Event) :
    e ∈ record N v a ++ z ↔ e ∈ N ∨ e = v ∨ e ∈ z := by
  by_cases h : e = a
  · simp [h,record,ha]
  · simp [record,h,List.mem_erase_of_ne h,or_left_comm]

variable {N v}

theorem Sample.ne (h : Sample N v) {a : Event} (ha : a ∈ N) : a ≠ v :=
  fun e => h.outside (e ▸ ha)

theorem Sample.readings (h : Sample N v) {a : Event} (ha : a ∈ N) (z : List Event) (i j : Event) :
    (asks (· ∈ N) (· = v) (record N v a ++ z) .triple (i,j,()) ↔ i = a ∧ j = v) ∧
    (asks (· ∈ N) (· = v) (record N v a ++ z) .forecast (i,j,()) ↔
      i ∈ N ∧ i ≠ a ∧ j = v) := by
  rw [forward_iff,backward_iff]
  simp only [JG.forward,JG.reverseOrder,least,JG.extend,Event.Before,recorded N v ha]
  by_cases n : i ∈ N
  · by_cases b : j = v
    · subst j
      have p := h.same i n
      have av := h.ne ha
      by_cases e : i = a
      · subst i
        simp [n,p,record,List.idxOf_cons,cond_eq_ite,av]
      · simp [n,p,e,record,List.idxOf_cons,cond_eq_ite,Ne.symm e,av,Ne.symm (h.ne n)]
    · simp [b]
  · have e : i ≠ a := fun e => n (e.symm ▸ ha)
    simp [n,e]

def swap (a b : Event) : ∀ s, Object s → Object s
  | .occurrence => exchange a b
  | .episode => id

theorem Sample.anonymous {a b : Event} (h : Sample N v) (ha : a ∈ N) (hb : b ∈ N) :
    Change (· ∈ N) (· = v) (record N v a) (record N v b) (swap a b) := by
  have ab := (h.same a ha).trans (h.same b hb).symm
  have fixed (i : Event) : (exchange a b i).episode = i.episode := by
    unfold exchange
    split <;> grind
  have mem (i) : exchange a b i ∈ N ↔ i ∈ N := by
    unfold exchange
    split <;> grind
  have idv (i) : exchange a b i = v ↔ i = v := by
    have av := h.ne ha
    have bv := h.ne hb
    unfold exchange
    split <;> grind
  have ida (i) : exchange a b i = b ↔ i = a := by
    unfold exchange
    split <;> grind
  constructor
  · intro s u
    cases s with
    | occurrence => exact involutive a b u
    | episode => rfl
  · intro z s u
    cases s with
    | occurrence =>
      change u ∈ record N v a ++ z ↔ exchange a b u ∈ record N v b ++ z
      rw [recorded N v ha,recorded N v hb,mem,idv]
      by_cases n : u ∈ N
      · simp [n]
      · have na : u ≠ a := fun e => n (e.symm ▸ ha)
        have nb : u ≠ b := fun e => n (e.symm ▸ hb)
        simp [exchange,na,nb]
    | episode => simp only [present,recorded N v ha,recorded N v hb,swap,id]
  · intro z Δ p u
    cases p with
    | belongs => exact iff_of_eq (congrArg (· = u.2.1) (fixed u.1).symm)
    | triple =>
      exact (h.readings ha z u.1 u.2.1).1.trans ((and_congr (ida u.1).symm
        (idv u.2.1).symm).trans (h.readings hb z _ _).1.symm)
    | forecast =>
      exact (h.readings ha z u.1 u.2.1).2.trans ((and_congr (mem u.1).symm
        (and_congr (not_congr (ida u.1).symm) (idv u.2.1).symm)).trans
        (h.readings hb z _ _).2.symm)

def indexed (N : List Event) (v a i : Event) :=
  sat (Γ := [occurrence,occurrence]) (chapter (· ∈ N) (· = v)) (record N v a) (i,v,()) earlier

theorem Sample.indexed_iff (h : Sample N v) {a : Event} (ha : a ∈ N) (i : Event) :
    indexed N v a i ↔ i = a := by
  have e := (h.readings ha [] i v).1
  rw [List.append_nil,and_iff_left rfl] at e
  exact e

/-- 同一组闭句甚至任意宽合取都同答，而指向某两次的结论、全部可行联合答案可分。 -/
theorem Sample.gap {a b : Event} (h : Sample N v) (ha : a ∈ N) (hb : b ∈ N) (ne : a ≠ b) :
    together unlimited (chapter (· ∈ N) (· = v)) [] (record N v a) () (record N v b) () ∧
    indexed N v a a ∧ ¬indexed N v b a ∧
    joint (· ∈ N) (· = v) allEvents (record N v a) ≠
      joint (· ∈ N) (· = v) allEvents (record N v b) := by
  have pos := (h.indexed_iff ha a).mpr rfl
  have neg := mt (h.indexed_iff hb a).mp ne
  refine ⟨?_,pos,neg,?_⟩
  · rw [unrestricted,← finite_branch]
    exact (h.anonymous ha hb).transfer (Γ := []) ()
  · intro j
    let m := least (· ∈ N) (· = v) (record N v b)
    have p : joint (· ∈ N) (· = v) allEvents (record N v b) (value m) :=
      ⟨m,consistent _ _ _,fun _ _ _ _ => rfl⟩
    rw [← j] at p
    obtain ⟨u,fit,same⟩ := p
    have forward : u.water a v ∧ u.drink a v ∧ u.indicated a v := pos u fit
    have w := congrArg Prod.fst (same a v rfl rfl)
    exact neg ((forward_iff _ _ _ a v).mpr (show m.water a v from Eq.mp w forward.1))

/-- 补问直接复查两个事件的原始先后记录，不询问水停等判断。 -/
def before (N : List Event) (v a i : Event) :=
  Event.Before (record N v a).idxOf i v ∧ i ∈ N

theorem Sample.before_iff (h : Sample N v) {a : Event} (ha : a ∈ N) (i : Event) :
    before N v a i ↔ i = a := by
  rw [← h.indexed_iff ha i]
  change _ ↔ asks _ _ _ .triple (i,v,())
  rw [forward_iff]
  constructor
  · rintro ⟨time,n⟩
    have m := (recorded N v ha [] i).mpr (.inl n)
    rw [List.append_nil] at m
    exact ⟨⟨m,n⟩,⟨by simp [record],rfl⟩,time⟩
  · exact fun e => ⟨e.2.2,e.1.2⟩

def sufficient (N : List Event) (v : Event) (L : List Event) :=
  ∀ a ∈ N, ∀ b ∈ N, (∀ i ∈ L, before N v a i ↔ before N v b i) → a = b

theorem Sample.sufficient_iff (h : Sample N v) (L : List Event) :
    sufficient N v L ↔ ∀ a ∈ N, a ∉ L → ∀ b ∈ N, b ∉ L → a = b := by
  constructor
  · intro s a ha na b hb nb
    apply s a ha b hb
    intro i hi
    rw [h.before_iff ha,h.before_iff hb]
    exact ⟨fun e => False.elim (na (e ▸ hi)),fun e => False.elim (nb (e ▸ hi))⟩
  · intro s a ha b hb e
    by_cases pa : a ∈ L
    · exact (h.before_iff hb a).mp ((e a pa).mp ((h.before_iff ha a).mpr rfl))
    by_cases pb : b ∈ L
    · exact ((h.before_iff ha b).mp ((e b pb).mpr ((h.before_iff hb b).mpr rfl))).symm
    exact s a ha pa b hb pb

theorem count_cover {I : Type} [DecidableEq I] {s t : List I} (d : s.Nodup)
    (f : ∀ x ∈ s, x ∈ t) : s.length ≤ t.length := by
  induction s generalizing t with
  | nil => exact Nat.zero_le _
  | cons a s ih =>
    obtain ⟨n,m⟩ := List.nodup_cons.mp d
    have k := ih (t := t.erase a) m (by
      intro i hi
      have r : i ≠ a := fun e => n (e ▸ hi)
      exact (List.mem_erase_of_ne r).mpr (f i (by simp [hi])))
    have b := f a (by simp)
    rw [List.length_erase_of_mem b] at k
    have p := List.idxOf_lt_length_of_mem b
    simp only [List.length_cons]
    omega

theorem Sample.minimum (h : Sample N v) (nd : N.Nodup) {a : Event} (ha : a ∈ N) :
    sufficient N v (N.erase a) ∧ (N.erase a).length = N.length - 1 ∧
      ∀ L, sufficient N v L → N.length - 1 ≤ L.length := by
  refine ⟨(h.sufficient_iff _).mpr ?_,List.length_erase_of_mem ha,?_⟩
  · intro i hi ni j hj nj
    have e : i = a := Classical.byContradiction fun n => ni ((List.mem_erase_of_ne n).mpr hi)
    have f : j = a := Classical.byContradiction fun n => nj ((List.mem_erase_of_ne n).mpr hj)
    exact e.trans f.symm
  · intro L s
    by_cases p : ∃ i ∈ N, i ∉ L
    · obtain ⟨i,hi,ni⟩ := p
      have b := count_cover (t := i :: L) nd (by
        intro j hj
        by_cases b : j ∈ L
        · exact .tail _ b
        · exact List.mem_cons.mpr (.inl ((h.sufficient_iff L).mp s j hj b i hi ni)))
      simp only [List.length_cons] at b
      omega
    · have b := count_cover (t := L) nd (fun i hi => Classical.byContradiction fun n => p ⟨i,hi,n⟩)
      omega

theorem arbitrary_size (u : Episode) (n : Nat) :
    ∃ N v, Sample N v ∧ N.Nodup ∧ N.length = n := by
  let e (i : Nat) : Event := ⟨u,i⟩
  have inj (a b) (h : e a = e b) : a = b := congrArg Event.occurrence h
  have distinct (l : List Nat) (d : l.Nodup) : (l.map e).Nodup := by
    induction l with
    | nil => exact .nil
    | cons a l ih =>
      obtain ⟨p,q⟩ := List.nodup_cons.mp d
      refine List.nodup_cons.mpr ⟨?_,ih q⟩
      intro g
      obtain ⟨b,w,t⟩ := List.mem_map.mp g
      exact p (inj _ _ t ▸ w)
  refine ⟨(List.range n).map e,e n,⟨?_,?_⟩,distinct _ List.nodup_range,by simp⟩
  · intro h
    obtain ⟨a,w,k⟩ := List.mem_map.mp h
    exact (Nat.ne_of_lt (List.mem_range.mp w)) (inj a n k)
  · intro i m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    rfl

theorem nonempty (u : Episode) :
    let a : Event := ⟨u,0⟩
    let b : Event := ⟨u,2⟩
    let v : Event := ⟨u,1⟩
    let N := [a,b]
    Sample N v ∧ N.Nodup ∧ record N v a = [a,v,b] ∧ record N v b = [b,v,a] ∧
    sufficient N v [a] ∧ ¬sufficient N v [] := by
  intro a b v N
  have h : Sample N v := by
    constructor
    · simp [N,a,b,v]
    · simp [N,a,b,v]
  have nd : N.Nodup := by simp [N,a,b]
  have s := h.minimum nd (a := b) (by simp [N])
  refine ⟨h,nd,?_,?_,?_,fun p => (by decide : ¬1 ≤ 0) (s.2.2 [] p)⟩
  · simp [record,N,a,b]
  · simp [record,N,a,b]
  · simpa [N,a,b] using s.1

/-- 另有独立登记 W 时，复查“呕前是否有带 W 的渴事件”。
    W 不从水停、饮家或主方反推。 -/
def linked (N : List Event) (v : Event) (W : Event → Prop) (a : Event) :=
  ∃ i, W i ∧ before N v a i

theorem Sample.linked_iff (h : Sample N v) (W : Event → Prop) {a} (ha : a ∈ N) :
    linked N v W a ↔ W a := by
  simp [linked,h.before_iff ha]

def assisted (N : List Event) (v : Event) (W : Event → Prop) (L : List Event) :=
  ∀ a ∈ N, ∀ b ∈ N, (linked N v W a ↔ linked N v W b) →
    (∀ i ∈ L, before N v a i ↔ before N v b i) → a = b

theorem Sample.assisted_iff (h : Sample N v) (W : Event → Prop) (L : List Event) :
    assisted N v W L ↔ ∀ a ∈ N, a ∉ L → ∀ b ∈ N, b ∉ L → (W a ↔ W b) → a = b := by
  constructor
  · intro s a ha na b hb nb q
    apply s a ha b hb ((h.linked_iff W ha).trans (q.trans (h.linked_iff W hb).symm))
    intro i hi
    rw [h.before_iff ha,h.before_iff hb]
    exact ⟨fun e => False.elim (na (e ▸ hi)),fun e => False.elim (nb (e ▸ hi))⟩
  · intro s a ha b hb q e
    by_cases pa : a ∈ L
    · exact (h.before_iff hb a).mp ((e a pa).mp ((h.before_iff ha a).mpr rfl))
    by_cases pb : b ∈ L
    · exact ((h.before_iff ha b).mp ((e b pb).mpr ((h.before_iff hb b).mpr rfl))).symm
    exact s a ha pa b hb pb ((h.linked_iff W ha).symm.trans (q.trans (h.linked_iff W hb)))

theorem Sample.split_minimum (h : Sample N v) (nd : N.Nodup) (W : Event → Prop)
    {a b} (ha : a ∈ N) (hb : b ∈ N) (wa : W a) (wb : ¬W b) :
    assisted N v W ((N.erase a).erase b) ∧ ((N.erase a).erase b).length = N.length - 2 ∧
      ∀ L, assisted N v W L → N.length - 2 ≤ L.length := by
  have ne : b ≠ a := fun e => wb (e.symm ▸ wa)
  refine ⟨(h.assisted_iff W _).mpr ?_,?_,?_⟩
  · have pair (i) (hi : i ∈ N) (n : i ∉ (N.erase a).erase b) : i = a ∨ i = b := by
      by_cases x : i = a
      · exact .inl x
      · exact .inr (Classical.byContradiction fun y =>
          n ((List.mem_erase_of_ne y).mpr ((List.mem_erase_of_ne x).mpr hi)))
    intro i hi ni j hj nj e
    rcases pair i hi ni with rfl|rfl <;> rcases pair j hj nj with rfl|rfl <;> grind
  · rw [List.length_erase_of_mem ((List.mem_erase_of_ne ne).mpr hb),
      List.length_erase_of_mem ha]
    omega
  · intro L s
    have representative (P : Event → Prop) :
        ∃ t, ∀ i ∈ N, i ∉ L → P i → P t ∧ t ∈ N ∧ t ∉ L := by
      by_cases e : ∃ i ∈ N, i ∉ L ∧ P i
      · obtain ⟨i,hi,ni,q⟩ := e
        exact ⟨i,fun _ _ _ _ => ⟨q,hi,ni⟩⟩
      · exact ⟨a,fun i hi ni q => False.elim (e ⟨i,hi,ni,q⟩)⟩
    obtain ⟨i,x⟩ := representative W
    obtain ⟨j,y⟩ := representative (fun z => ¬W z)
    have c := count_cover (t := i::j::L) nd (by
      intro z hz
      by_cases q : z ∈ L
      · exact .tail _ (.tail _ q)
      by_cases w : W z
      · obtain ⟨p,hi,n⟩ := x z hz q w
        exact List.mem_cons.mpr (.inl ((h.assisted_iff W L).mp s z hz q i hi n (iff_of_true w p)))
      · obtain ⟨p,hj,n⟩ := y z hz q w
        exact .tail _ (List.mem_cons.mpr (.inl
          ((h.assisted_iff W L).mp s z hz q j hj n (iff_of_false w p)))))
    simp only [List.length_cons] at c
    omega

theorem Sample.constant (h : Sample N v) (W : Event → Prop)
    (same : ∀ a ∈ N, ∀ b ∈ N, W a ↔ W b) (L : List Event) :
    assisted N v W L ↔ sufficient N v L := by
  rw [h.assisted_iff,h.sufficient_iff]
  exact ⟨fun s a ha na b hb nb => s a ha na b hb nb (same a ha b hb),
    fun s a ha na b hb nb _ => s a ha na b hb nb⟩

end Relapse


namespace Count
open Timed

/- 唯一的类表示可回查的事件。每次可见复查前允许零时长的若干条内部登记。
   none 是数学上无界的候选域，不能解释为某日真实发生无穷次。 -/
inductive State where
  | pending (extra : Bool) (n : Nat)
  | done (cap : Option Nat)
open State

abbrev Obj (_ : Unit) := Nat
abbrev Mark (_ : List Unit) := Empty
abbrev Sentence (Γ : List Unit) := Query Mark (Unit × Nat) Γ
abbrev Order (Γ : List Unit) := Tuple Obj Γ

def rawStep : State → Option Unit × Nat → State → Prop
  | pending b n, (none,d), y => d = 0 ∧ y = pending b (n+1)
  | pending b n, (some _,d), y => d = 0 ∧ (y = done (some n) ∨ b = true ∧ y = done none)
  | done _, _, _ => False

def member : Option Nat → Nat → Prop
  | none, _ => True
  | some n, i => i < n

def rawModel : Model Mark (Option Unit × Nat) State Obj where
  domain x _ i := match x with
    | pending _ _ => False
    | done c => member c i
  flow := {
    read := fun _ {_} p _ => nomatch p
    menu := fun _ _ => True
    step := rawStep
    legal := fun _ _ _ _ => trivial }

def visible := Visits.visible rawModel (fun _ _ => True) (fun _ _ _ _ => trivial)

theorem binary (x : State) (a : Option Unit × Nat) :
    ∃ l : List State, l.length ≤ 2 ∧ ∀ y, rawStep x a y → y ∈ l := by
  cases x with
  | done c => exact ⟨[],by decide,by simp [rawStep]⟩
  | pending b n =>
    rcases a with ⟨_|u,d⟩
    · exact ⟨[pending b (n+1)],by simp,fun _ e => by simp [e.2]⟩
    · refine ⟨[done (some n),done none],by simp,?_⟩
      rintro _ ⟨_,rfl|⟨_,rfl⟩⟩ <;> simp

theorem hidden (b : Bool) (n : Nat) (l : List Nat) (z : State) :
    walk rawStep (pending b n) (l.map fun d => (none,d)) z ↔
      (∀ d ∈ l, d = 0) ∧ z = pending b (n+l.length) := by
  induction l generalizing n with
  | nil => simp [walk,eq_comm]
  | cons d l ih =>
    simp only [List.map_cons,walk,rawStep,List.forall_mem_cons,List.length_cons]
    constructor
    · rintro ⟨y,⟨e,rfl⟩,h⟩
      obtain ⟨p,rfl⟩ := (ih (n+1)).mp h
      exact ⟨⟨e,p⟩,by rw [show n+1+l.length = n+(l.length+1) by omega]⟩
    · rintro ⟨⟨e,p⟩,rfl⟩
      exact ⟨_,⟨e,rfl⟩,(ih (n+1)).mpr ⟨p,by rw [show n+1+l.length = n+(l.length+1) by omega]⟩⟩

theorem packed (b : Bool) (a : Unit × Nat) (z : State) :
    visible.flow.step (pending b 0) a z ↔
      a.2 = 0 ∧ ((∃ n, z = done (some n)) ∨ b = true ∧ z = done none) := by
  have sum (l : List Nat) (e : ∀ d ∈ l, d = 0) : l.sum = 0 := by
    induction l with
    | nil => rfl
    | cons d l ih =>
      obtain ⟨p,q⟩ := List.forall_mem_cons.mp e
      simp [p,ih q]
  constructor
  · rintro ⟨⟨l,u,d⟩,rfl,h⟩
    obtain ⟨y,g,j⟩ := (walk_append rawStep _ _ _ _).mp h
    obtain ⟨e,rfl⟩ := (hidden _ _ _ _).mp g
    simp only [walk,rawStep,exists_eq_right,Nat.zero_add] at j
    exact ⟨by simp [pack,sum l e,j.1],j.2.imp (fun e => ⟨_,e⟩) id⟩
  · rintro ⟨d,e⟩
    obtain ⟨n,r⟩ : ∃ n, z = done (some n) ∨ b = true ∧ z = done none := by
      rcases e with ⟨n,h⟩ | h
      · exact ⟨n,.inl h⟩
      · exact ⟨0,.inr h⟩
    let l := List.replicate n 0
    have all : ∀ v ∈ l, v = 0 := by simp [l]
    refine ⟨⟨l,a.1,0⟩,Prod.ext rfl (by simp [pack,sum l all,d]),?_⟩
    apply (walk_append rawStep _ _ _ _).mpr
    exact ⟨pending b n,(hidden _ _ _ _).mpr ⟨all,by simp [l]⟩,z,⟨rfl,r⟩,rfl⟩

theorem terminal (c : Option Nat) (a : Unit × Nat) (z : State) :
    ¬visible.flow.step (done c) a z := by
  rintro ⟨⟨l,u,d⟩,rfl,h⟩
  cases l <;> simp [raw,rawModel,rawStep,walk] at h

def depth : {Γ : List Unit} → Sentence Γ → Nat
  | _, .top | _, .atom _ _ | _, .listed _ | _, .same _ _ => 0
  | _, .neg p | _, .may _ p | _, .must _ p => depth p
  | _, .all _ p | _, .someOf _ p => depth p + 1
  | _, .conj p q | _, .disj p q | _, .implies p q => max (depth p) (depth q)

def indices : (Γ : List Unit) → List (Var Γ ())
  | [] => []
  | ()::Γ => .here :: (indices Γ).map Var.there

variable {Γ : List Unit} {c d : Option Nat}

def seen (r : Order Γ) := (indices Γ).map fun i => Language.get i r

theorem seen_cons (r : Order Γ) (a : Nat) :
    seen (Γ := ()::Γ) (a,r) = a :: seen r := by
  simp [seen,indices,List.map_map,Function.comp_def,Language.get]

theorem seen_length (r : Order Γ) : (seen r).length = Γ.length := by
  induction Γ with
  | nil => rfl
  | cons s Γ ih =>
    cases s
    rw [show r = (r.1,r.2) from rfl,seen_cons,List.length_cons,ih]
    rfl

theorem complete_indices (i : Var Γ ()) : i ∈ indices Γ := by
  induction Γ with
  | nil => cases i
  | cons s Γ ih =>
    cases s
    cases i with
    | here => simp [indices]
    | there i => exact .tail _ (List.mem_map.mpr ⟨i,ih i,rfl⟩)

def Legal (c : Option Nat) (r : Order Γ) := ∀ i : Var Γ (), member c (Language.get i r)
def Room (c : Option Nat) (n : Nat) := ∀ i, i < n → member c i
def Same (r t : Order Γ) :=
  ∀ i j : Var Γ (), Language.get i r = Language.get j r ↔ Language.get i t = Language.get j t

theorem shrink {n m} (b : Room c n) (le : m ≤ n) : Room c m :=
  fun i h => b i (Nat.lt_of_lt_of_le h le)

theorem fresh (r : Order Γ) (b : Room c (Γ.length+1)) :
    ∃ a, member c a ∧ a ∉ seen r := by
  apply Classical.byContradiction
  intro n
  have h := Relapse.count_cover (t := seen r) (List.nodup_range (n := Γ.length+1))
    (fun i k => Classical.byContradiction fun z => n ⟨i,b i (List.mem_range.mp k),z⟩)
  rw [List.length_range,seen_length] at h
  omega

theorem legal_cons {r : Order Γ} (k : Legal c r) {a} (h : member c a) :
    Legal (Γ := ()::Γ) c (a,r) := by
  intro i
  cases i with
  | here => exact h
  | there i => exact k i

theorem switch {r t : Order Γ} (h : Same r t) : Same t r :=
  fun i j => (h i j).symm

theorem match_more {r t : Order Γ} (h : Same r t) (k : Legal d t)
    (b : Room d (Γ.length + 1)) (a : Nat) :
    ∃ v, member d v ∧ Same (Γ := ()::Γ) (a,r) (v,t) := by
  have key : ∃ v, member d v ∧
      ∀ i : Var Γ (), a = Language.get i r ↔ v = Language.get i t := by
    by_cases e : ∃ i : Var Γ (), a = Language.get i r
    · obtain ⟨i,rfl⟩ := e
      exact ⟨_,k i,h i⟩
    · obtain ⟨v,w,p⟩ := fresh t b
      exact ⟨v,w,fun i => ⟨fun g => False.elim (e ⟨i,g⟩),
        fun g => False.elim (p (List.mem_map.mpr ⟨i,complete_indices i,g.symm⟩))⟩⟩
  obtain ⟨v,w,g⟩ := key
  refine ⟨v,w,?_⟩
  intro i j
  cases i <;> cases j
  · exact iff_of_true rfl rfl
  · exact g _
  · exact eq_comm.trans ((g _).trans eq_comm)
  · exact h _ _


theorem bounded (p : Sentence Γ) (r t : Order Γ) (k : Legal c r) (l : Legal d t)
    (h : Same r t) (u : Room c (Γ.length + depth p)) (v : Room d (Γ.length + depth p)) :
    sat visible (done c) r p ↔ sat visible (done d) t p := by
  induction p with
  | top => exact .rfl
  | atom p _ => cases p
  | listed => exact .rfl
  | @same _ s i j => cases s; exact h i j
  | neg _ ih => exact not_congr (ih r t k l h u v)
  | conj _ _ i j =>
    simp only [depth] at u v
    exact and_congr (i r t k l h (shrink u (by omega)) (shrink v (by omega)))
      (j r t k l h (shrink u (by omega)) (shrink v (by omega)))
  | disj _ _ i j =>
    simp only [depth] at u v
    exact or_congr (i r t k l h (shrink u (by omega)) (shrink v (by omega)))
      (j r t k l h (shrink u (by omega)) (shrink v (by omega)))
  | implies _ _ i j =>
    simp only [depth] at u v
    exact imp_congr (i r t k l h (shrink u (by omega)) (shrink v (by omega)))
      (j r t k l h (shrink u (by omega)) (shrink v (by omega)))
  | someOf s _ ih =>
    cases s
    simp only [depth] at u v
    constructor
    · rintro ⟨a,m,b⟩
      obtain ⟨w,e,g⟩ := match_more h l (shrink v (by omega)) a
      exact ⟨w,e,(ih _ _ (legal_cons k m) (legal_cons l e) g
        (shrink u (by simp; omega)) (shrink v (by simp; omega))).mp b⟩
    · rintro ⟨w,m,b⟩
      obtain ⟨a,e,g⟩ := match_more (switch h) k (shrink u (by omega)) w
      exact ⟨a,e,(ih _ _ (legal_cons k e) (legal_cons l m) (switch g)
        (shrink u (by simp; omega)) (shrink v (by simp; omega))).mpr b⟩
  | all s _ ih =>
    cases s
    simp only [depth] at u v
    constructor
    · intro b w m
      obtain ⟨a,e,g⟩ := match_more (switch h) k (shrink u (by omega)) w
      exact (ih _ _ (legal_cons k e) (legal_cons l m) (switch g)
        (shrink u (by simp; omega)) (shrink v (by simp; omega))).mp (b a e)
    · intro b a m
      obtain ⟨w,e,g⟩ := match_more h l (shrink v (by omega)) a
      exact (ih _ _ (legal_cons k m) (legal_cons l e) g
        (shrink u (by simp; omega)) (shrink v (by simp; omega))).mpr (b w e)
  | may a _ _ =>
    exact ⟨fun ⟨z,b,_⟩ => False.elim (terminal c a z b),
      fun ⟨z,b,_⟩ => False.elim (terminal d a z b)⟩
  | must a _ _ =>
    exact ⟨fun _ z b => False.elim (terminal d a z b),fun _ z b => False.elim (terminal c a z b)⟩

def closed (c : Option Nat) (p : Sentence []) := sat (Γ := []) visible (done c) () p

theorem below (n : Nat) (p : Sentence []) (h : depth p ≤ n) :
    closed (some n) p ↔ closed none p :=
  bounded p () () (by intro i; cases i) (by intro i; cases i) (by intro i; cases i)
    (fun _ k => Nat.lt_of_lt_of_le k (by simpa using h)) (fun _ _ => trivial)

def avoid : List (Var Γ ()) → Sentence (()::Γ)
  | [] => .top
  | i::l => .conj (.neg (.same .here (.there i))) (avoid l)

theorem avoid_iff (r : Order Γ) (a : Nat) (l : List (Var Γ ())) :
    sat (Γ := ()::Γ) visible (done c) (a,r) (avoid l) ↔
      a ∉ l.map (fun i => Language.get i r) := by
  induction l with
  | nil => simp [sat,avoid]
  | cons i l ih => simp [avoid,sat,Language.get,ih]

def ask : (n : Nat) → (Γ : List Unit) → Sentence Γ
  | 0, _ => .top
  | n+1, Γ => .someOf () (.conj (avoid (indices Γ)) (ask n (()::Γ)))

theorem ask_depth (n : Nat) (Γ : List Unit) : depth (ask n Γ) = n := by
  have low {Γ} (l : List (Var Γ ())) : depth (avoid l) = 0 := by
    induction l <;> simp_all [avoid,depth]
  induction n generalizing Γ with
  | zero => rfl
  | succ n ih => simp [ask,depth,ih,low]

theorem enough (n : Nat) (r : Order Γ) (h : Room c (Γ.length+n)) :
    sat visible (done c) r (ask n Γ) := by
  induction n generalizing Γ with
  | zero => exact trivial
  | succ n ih =>
    obtain ⟨a,m,w⟩ := fresh r (shrink h (by omega))
    exact ⟨a,m,(avoid_iff r a _).mpr w,
      ih (Γ := ()::Γ) (a,r) (shrink h (by simp; omega))⟩

theorem required (n m : Nat) (r : Order Γ) (k : Legal (some m) r) (nd : (seen r).Nodup)
    (h : sat visible (done (some m)) r (ask n Γ)) : Γ.length + n ≤ m := by
  induction n generalizing Γ with
  | zero =>
    have sub : ∀ i ∈ seen r, i ∈ List.range m := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      exact List.mem_range.mpr (k j)
    have a := Relapse.count_cover nd sub
    simpa only [seen_length,List.length_range,Nat.add_zero] using a
  | succ n ih =>
    obtain ⟨a,g,e,w⟩ := h
    have p := ih (Γ := ()::Γ) (a,r) (legal_cons k g)
      (by rw [seen_cons]; exact List.nodup_cons.mpr ⟨(avoid_iff _ _ _).mp e,nd⟩) w
    rw [List.length_cons] at p
    omega

theorem count_iff (m n : Nat) : closed (some m) (ask n []) ↔ n ≤ m :=
  ⟨fun h => by simpa using required n m (Γ := []) () (by intro i; cases i) (by simp [seen,indices]) h,
    fun h => enough n (Γ := []) () (fun i k => Nat.lt_of_lt_of_le k (by simpa using h))⟩

theorem sharp (n : Nat) :
    (∀ p : Sentence [], depth p ≤ n → (closed (some n) p ↔ closed none p)) ∧
    depth (ask (n+1) []) = n+1 ∧ closed none (ask (n+1) []) ∧ ¬closed (some n) (ask (n+1) []) :=
  ⟨below n,ask_depth _ _,enough _ (Γ := []) () (fun _ _ => trivial),
    fun b => Nat.not_succ_le_self n ((count_iff n _).mp b)⟩

theorem starting {Γ} (p : Sentence Γ) (e : Γ = []) (r : Order Γ) :
    sat visible (pending true 0) r p ↔ sat visible (pending false 0) r p := by
  induction p with
  | top => exact .rfl
  | atom p _ => cases p
  | listed => exact .rfl
  | same _ _ => exact .rfl
  | neg _ ih => exact not_congr (ih e r)
  | conj _ _ i j => exact and_congr (i e r) (j e r)
  | disj _ _ i j => exact or_congr (i e r) (j e r)
  | implies _ _ i j => exact imp_congr (i e r) (j e r)
  | someOf _ _ _ => exact ⟨fun ⟨_,k,_⟩ => k.elim,fun ⟨_,k,_⟩ => k.elim⟩
  | all _ _ _ => exact ⟨fun _ _ k => k.elim,fun _ _ k => k.elim⟩
  | may a q _ =>
    subst_vars
    cases r
    simp only [sat,packed,Bool.false_eq_true,false_and,or_false,true_and]
    constructor
    · rintro ⟨y,⟨u,⟨n,rfl⟩|rfl⟩,b⟩
      · exact ⟨_,⟨u,_,rfl⟩,b⟩
      · exact ⟨_,⟨u,depth q,rfl⟩,(below (depth q) q (Nat.le_refl _)).mpr b⟩
    · rintro ⟨y,⟨u,k⟩,b⟩
      exact ⟨y,⟨u,.inl k⟩,b⟩
  | must a q _ =>
    subst_vars
    cases r
    simp only [sat,packed,Bool.false_eq_true,false_and,or_false,true_and]
    constructor
    · exact fun b y ⟨u,k⟩ => b y ⟨u,.inl k⟩
    · rintro b y ⟨u,k|rfl⟩
      · exact b y ⟨u,k⟩
      · exact (below _ q (Nat.le_refl _)).mp (b _ ⟨u,depth q,rfl⟩)

theorem same_answers : finite visible [] (pending true 0) () (pending false 0) () :=
  fun p => starting p rfl ()

def infinite : Wide unlimited Mark (Unit × Nat) [] :=
  .move ((),0) (.meet (I := Nat) trivial (fun n => .small (ask n [])))

theorem separates_limit (b : Bool) :
    answer (Γ := []) visible (pending b 0) () infinite ↔ b = true := by
  constructor
  · rintro ⟨z,h,k⟩
    rcases (packed b _ z).mp h with ⟨_,⟨n,rfl⟩|⟨e,_⟩⟩
    · have g := k (n+1)
      simp only [answer] at g
      exact False.elim ((sharp n).2.2.2 g)
    · exact e
  · intro e
    exact ⟨done none,(packed _ _ _).mpr ⟨rfl,.inr ⟨e,rfl⟩⟩,fun n =>
      enough n (Γ := []) () (fun _ _ => trivial)⟩

theorem loss :
    finite visible [] (pending true 0) () (pending false 0) () ∧
    ¬ equivalent visible [] (pending true 0) () (pending false 0) () ∧
    ¬ ClosedChoices visible := by
  have ne : ¬equivalent visible [] (pending true 0) () (pending false 0) () := by
    intro e
    exact Bool.false_ne_true ((separates_limit false).mp
      ((invariant e infinite).mp ((separates_limit true).mpr rfl)))
  exact ⟨same_answers,ne,fun c => ne (by rw [← compact_exact c]; exact same_answers)⟩

/-- 量词深度 d 可恢复且仅可恢复把当日次数截到 d 后仍不变的判断。 -/
def bit (b : Bool) : Sentence [] := if b then .top else .neg .top

def encode (f : Nat → Bool) : Nat → Sentence []
  | 0 => bit (f 0)
  | d+1 => .disj (.conj (.neg (ask (d+1) [])) (encode f d))
      (.conj (ask (d+1) []) (bit (f (d+1))))

theorem bit_iff (b : Bool) (m : Nat) : closed (some m) (bit b) ↔ b := by
  cases b <;> simp [bit,closed,sat]

theorem encoding (f : Nat → Bool) (d : Nat) :
    depth (encode f d) = d ∧ ∀ m, closed (some m) (encode f d) ↔ f (min m d) := by
  have b (a : Bool) : depth (bit a) = 0 := by cases a <;> rfl
  induction d with
  | zero => exact ⟨b _,fun m => by simpa [encode] using bit_iff (f 0) m⟩
  | succ d ih =>
    constructor
    · simp [encode,depth,ask_depth,ih.1,b]
    · intro m
      change ((¬closed (some m) (ask (d+1) [])) ∧ closed (some m) (encode f d)) ∨
        (closed (some m) (ask (d+1) []) ∧ closed (some m) (bit (f (d+1)))) ↔ _
      rw [count_iff,ih.2,bit_iff]
      by_cases h : d + 1 ≤ m
      · simp [h,Nat.min_eq_right h]
      · simp [h,Nat.min_eq_left (show m ≤ d from by omega),
          Nat.min_eq_left (show m ≤ d+1 from by omega)]

def express (f : Nat → Bool) (d : Nat) :=
  ∃ q : Sentence [], depth q ≤ d ∧ ∀ m, closed (some m) q ↔ f m

theorem express_iff (f : Nat → Bool) (d : Nat) :
    express f d ↔ ∀ m, d ≤ m → f m = f d := by
  constructor
  · rintro ⟨q,b,h⟩ m hm
    exact Bool.eq_iff_iff.mpr ((h m).symm.trans
      ((below m q (Nat.le_trans b hm)).trans ((below d q b).symm.trans (h d))))
  · intro tail
    obtain ⟨k,u⟩ := encoding f d
    refine ⟨encode f d,by rw [k]; exact Nat.le_refl _,fun m => (u m).trans ?_⟩
    by_cases h : d ≤ m
    · rw [Nat.min_eq_right h,tail m h]
    · rw [Nat.min_eq_left (by omega)]

theorem depth_classes (m n k : Nat) :
    (∀ p : Sentence [], depth p ≤ k → (closed (some m) p ↔ closed (some n) p)) ↔
      min m k = min n k := by
  constructor
  · intro h
    have incl (u v) (g : ∀ p : Sentence [], depth p ≤ k →
        (closed (some u) p ↔ closed (some v) p)) : min u k ≤ v :=
      (count_iff v _).mp ((g (ask (min u k) []) (by rw [ask_depth]; omega)).mp
        ((count_iff u _).mpr (by omega)))
    have a := incl m n h
    have b := incl n m (fun p c => (h p c).symm)
    omega
  · intro e p b
    by_cases h : m = n
    · rw [h]
    exact (below m p (by omega)).trans (below n p (by omega)).symm

namespace Selection
/- 任意限制复查后允许的终端域。限制施加在可见步到达时，隐步仍逐个添加。 -/

abbrev Policy := Option Nat → Prop

def keep (R : Policy) : State → Prop
  | pending _ _ => True
  | done c => R c

def restricted (R : Policy) : Model Mark (Unit × Nat) State Obj where
  domain := visible.domain
  flow := {
    read := visible.flow.read
    menu := visible.flow.menu
    step := fun x a z => visible.flow.step x a z ∧ keep R z
    legal := fun _ _ _ b => visible.flow.legal _ _ _ b.1 }

variable (R S : Policy)

theorem endpoint (c : Option Nat) (r : Order Γ) (q : Sentence Γ) :
    sat (restricted R) (done c) r q ↔ sat visible (done c) r q := by
  induction q with
  | top | atom | same | listed => exact .rfl
  | neg _ ih => exact not_congr (ih r)
  | conj _ _ i j => exact and_congr (i r) (j r)
  | disj _ _ i j => exact or_congr (i r) (j r)
  | implies _ _ i j => exact imp_congr (i r) (j r)
  | someOf _ _ ih => exact exists_congr fun v => and_congr .rfl (ih (v,r))
  | all _ _ ih => exact forall_congr' fun v => imp_congr .rfl (ih (v,r))
  | may a _ _ => exact ⟨fun ⟨z,b,_⟩ => False.elim (terminal c a z b.1),
      fun ⟨z,b,_⟩ => False.elim (terminal c a z b)⟩
  | must a _ _ => exact ⟨fun _ z b => False.elim (terminal c a z b),
      fun _ z b => False.elim (terminal c a z b.1)⟩

def response (q : Sentence []) :=
  sat (Γ := []) (restricted R) (pending true 0) () q

def can (q : Sentence []) := ∃ c, R c ∧ closed c q

theorem visit (a : Unit × Nat) (q : Sentence []) :
    response R (.may a q) ↔ a.2 = 0 ∧ can R q := by
  constructor
  · rintro ⟨z,⟨step,ok⟩,ans⟩
    rcases (packed _ _ _).mp step with ⟨t,⟨n,rfl⟩|⟨_,rfl⟩⟩
    · exact ⟨t,some n,ok,(endpoint R _ _ q).mp ans⟩
    · exact ⟨t,none,ok,(endpoint R _ _ q).mp ans⟩
  · rintro ⟨t,c,ok,ans⟩
    exact ⟨done c,⟨(packed _ _ _).mpr ⟨t,by cases c <;> simp⟩,ok⟩,(endpoint R _ _ q).mpr ans⟩

theorem all_visit (a : Unit × Nat) (q : Sentence []) :
    response R (.must a q) ↔ ¬response R (.may a (.neg q)) := by
  exact ⟨fun b ⟨z,e,p⟩ => p (b z e),fun n z e => Classical.byContradiction fun p => n ⟨z,e,p⟩⟩

theorem compare (h : ∀ q, can R q ↔ can S q) (p : Sentence Γ) (e : Γ = []) (r : Order Γ) :
    sat (restricted R) (pending true 0) r p ↔ sat (restricted S) (pending true 0) r p := by
  induction p with
  | top | same | listed => exact .rfl
  | atom p _ => cases p
  | neg _ ih => exact not_congr (ih e r)
  | conj _ _ i j => exact and_congr (i e r) (j e r)
  | disj _ _ i j => exact or_congr (i e r) (j e r)
  | implies _ _ i j => exact imp_congr (i e r) (j e r)
  | someOf _ _ _ => exact ⟨fun ⟨_,k,_⟩ => k.elim,fun ⟨_,k,_⟩ => k.elim⟩
  | all _ _ _ => exact ⟨fun _ _ k => k.elim,fun _ _ k => k.elim⟩
  | may a q _ =>
    subst_vars
    cases r
    exact (visit R a q).trans ((and_congr .rfl (h q)).trans (visit S a q).symm)
  | must a q _ =>
    subst_vars
    cases r
    exact (all_visit R a q).trans ((not_congr ((visit R a _).trans
      ((and_congr .rfl (h _)).trans (visit S a _).symm))).trans (all_visit S a q).symm)

def unbounded := ∀ k, ∃ n, k ≤ n ∧ R (some n)

def shadow : Policy
  | some n => R (some n)
  | none => R none ∨ unbounded R

theorem cover (p : Sentence []) : can R p ↔ can (shadow R) p := by
  constructor
  · rintro ⟨c,e,b⟩
    exact ⟨c,by cases c with | none => exact .inl e | some => exact e,b⟩
  · rintro ⟨_|n,e,b⟩
    · rcases e with h | h
      · exact ⟨none,h,b⟩
      obtain ⟨m,d,t⟩ := h (depth p)
      exact ⟨some m,t,(below m p d).mpr b⟩
    · exact ⟨some n,e,b⟩

theorem exact_count (n : Nat) :
    can R (.conj (ask n []) (.neg (ask (n+1) []))) ↔ R (some n) := by
  constructor
  · rintro ⟨_|m,h,a,b⟩
    · exact False.elim (b (enough (n+1) (Γ := []) () (fun _ _ => trivial)))
    have mn := (count_iff m n).mp a
    have nm := mt (count_iff m (n+1)).mpr b
    rwa [show n = m by omega]
  · intro h
    exact ⟨some n,h,(count_iff _ _).mpr (Nat.le_refl _),
      mt (count_iff _ _).mp (Nat.not_succ_le_self n)⟩

theorem all_sizes : (∀ n, can R (ask n [])) ↔ shadow R none := by
  constructor
  · intro h
    by_cases p : R none
    · exact .inl p
    refine .inr (fun n => ?_)
    obtain ⟨_|m,k,b⟩ := h n
    · contradiction
    · exact ⟨m,(count_iff _ _).mp b,k⟩
  · intro h n
    exact (cover R _).mpr ⟨none,h,enough n (Γ := []) () (fun _ _ => trivial)⟩

/-- 有限问句对应的恰是补全有限次数的极限后得到的集合。 -/
theorem finite_iff :
    (∀ p, response R p ↔ response S p) ↔ shadow R = shadow S := by
  constructor
  · intro h
    have g (q) : can R q ↔ can S q := by
      simpa only [visit,true_and] using h (.may ((),0) q)
    funext c
    apply propext
    cases c with
    | none => exact (all_sizes R).symm.trans ((forall_congr' (fun _ => g _)).trans (all_sizes S))
    | some n => exact (exact_count R n).symm.trans ((g _).trans (exact_count S n))
  · intro h p
    refine compare R S (fun q => ?_) p rfl ()
    rw [cover R,cover S,h]

def jointly := answer (Γ := []) (restricted R) (pending true 0) () infinite

theorem jointly_iff : jointly R ↔ R none := by
  constructor
  · rintro ⟨z,⟨b,e⟩,g⟩
    rcases (packed _ _ _).mp b with ⟨_,⟨n,rfl⟩|⟨_,rfl⟩⟩
    · have a := g (n+1)
      simp only [answer] at a
      exact False.elim ((sharp n).2.2.2 ((endpoint R _ _ _).mp a))
    · exact e
  · intro h
    refine ⟨done none,⟨(packed _ _ _).mpr ⟨rfl,.inr ⟨rfl,rfl⟩⟩,h⟩,?_⟩
    intro n
    simp only [answer]
    exact (endpoint R _ _ _).mpr (enough n (Γ := []) () (fun _ _ => trivial))

theorem one_extra :
    ((∀ p, response R p ↔ response S p) ∧ (jointly R ↔ jointly S)) ↔ R = S := by
  rw [finite_iff,jointly_iff,jointly_iff]
  constructor
  · rintro ⟨h,g⟩
    funext c
    cases c with
    | none => exact propext g
    | some n => exact congrFun h (some n)
  · rintro rfl
    exact ⟨rfl,.rfl⟩

theorem strict :
    let all : Policy := fun _ => True
    let fin : Policy := fun c => ∃ n, c = some n
    (∀ p, response all p ↔ response fin p) ∧ jointly all ∧ ¬jointly fin := by
  intro all fin
  rw [finite_iff,jointly_iff,jointly_iff]
  refine ⟨?_,trivial,?_⟩
  · funext c
    apply propext
    cases c with
    | none => exact iff_of_true (.inl trivial) (.inr (fun k => ⟨k,Nat.le_refl _,k,rfl⟩))
    | some n => exact iff_of_true trivial ⟨n,rfl⟩
  · rintro ⟨_,h⟩
    contradiction

end Selection

namespace Daily
open MedicalHarness.Studies SHCore

/-- 第203条的原有判据，六组前提依原表的次序输入。 -/
def rule : Branch := SH08B.readings[24]

theorem source :
    rule.line = 813 ∧ rule.groups =
      [["阳明"],["自汗"],["重汗后病差"],["微烦"],["旧日小便三四行"],["今二行"]] ∧
    rule.claim = "不久大便" := ⟨rfl,rfl,rfl⟩

def old (m : Nat) : Bool := m == 3 || m == 4
def today (m : Nat) : Bool := m == 2

theorem thresholds (d : Nat) :
    (express old d ↔ 5 ≤ d) ∧ (express today d ↔ 3 ≤ d) := by
  rw [express_iff,express_iff]
  constructor
  · constructor
    · intro h
      apply Classical.byContradiction
      intro n
      have x := (h 4 (by omega)).trans (h 5 (by omega)).symm
      contradiction
    · intro h m hm
      apply Bool.eq_iff_iff.mpr
      simp [old]
      omega
  · constructor
    · intro h
      apply Classical.byContradiction
      intro n
      have x := (h 2 (by omega)).trans (h 3 (by omega)).symm
      contradiction
    · intro h m hm
      apply Bool.eq_iff_iff.mpr
      simp [today]
      omega

def evidence (a b c d : Bool) (u v : Nat) : Supply
  | 0,0 => a
  | 1,0 => b
  | 2,0 => c
  | 3,0 => d
  | 4,0 => old (min u 5)
  | 5,0 => today (min v 3)
  | _,_ => false

theorem trigger (a b c d : Bool) (u v : Nat) :
    (fires rule (evidence a b c d u v) ↔ a ∧ b ∧ c ∧ d ∧
      closed (some u) (encode old 5) ∧ closed (some v) (encode today 3)) ∧
    (fires rule (evidence a b c d u v) ↔ a ∧ b ∧ c ∧ d ∧ (u = 3 ∨ u = 4) ∧ v = 2) := by
  have f : fires rule (evidence a b c d u v) ↔ a ∧ b ∧ c ∧ d ∧
      old (min u 5) ∧ today (min v 3) := by
    simp [fires,source.2.1,List.range_succ,evidence]
  exact ⟨by rw [(encoding old 5).2,(encoding today 3).2]; exact f,
    f.trans (by simp [old,today]; omega)⟩

def follows (u v : Nat) := fires rule (evidence true true true true u v)

theorem missing :
    follows 3 2 ∧ ¬follows 3 3 ∧ follows 4 2 ∧ 4 + 2 = 3 + 3 ∧
    (∀ p : Sentence [], depth p ≤ 2 → (closed (some 2) p ↔ closed (some 3) p)) ∧
    (∀ p : Sentence [], depth p ≤ 4 → (closed (some 4) p ↔ closed (some 5) p)) := by
  refine ⟨rfl,by decide,rfl,rfl,?_,?_⟩
  · exact fun p h => (below 2 p h).trans (below 3 p (by omega)).symm
  · exact fun p h => (below 4 p h).trans (below 5 p (by omega)).symm

/-- 《金匮玉函经》卷六“三兩”另作二或三次试算。减次数另设为独立条件。 -/
def alternative (m : Nat) : Bool := m == 2 || m == 3

def tryReading (u v : Nat) (drop : Bool) :=
  alternative u ∧ today v ∧ (drop → v < u)

theorem variant_depth (d : Nat) : express alternative d ↔ 4 ≤ d := by
  rw [express_iff]
  constructor
  · intro h
    apply Classical.byContradiction
    intro n
    have x := (h 3 (by omega)).trans (h 4 (by omega)).symm
    contradiction
  · intro h m hm
    apply Bool.eq_iff_iff.mpr
    simp [alternative]
    omega

theorem readings (u v : Nat) :
    (follows u v ∧ tryReading u v false ↔ u = 3 ∧ v = 2) ∧
    (follows u v ∧ ¬tryReading u v false ↔ u = 4 ∧ v = 2) ∧
    (tryReading u v false ∧ ¬follows u v ↔ u = 2 ∧ v = 2) ∧
    (tryReading u v true ↔ u = 3 ∧ v = 2) := by
  unfold follows
  rw [(trigger _ _ _ _ _ _).2]
  simp [tryReading,alternative,today]
  omega

end Daily
end Count

end MedicalHarness.Unified.ObservationalLanguage
