import MedicalHarness.Unified.Modality
import MedicalHarness.Unified.Trajectories
import MedicalHarness.Global.Semantics.Formula

/-! 按类绑定的开放公式。量词遍历当前病史的适用域；跨步后保留变量所指，
    重新读取适用域和判断。实际动作边、可列入的动作和规范命题分别解释。 -/
namespace MedicalHarness.Unified.Language
open MedicalHarness.Global MedicalHarness.Unified.Trajectories

variable {S X Y A B : Type} {D C : S → Type} {Γ Δ : List S} {s : S}
  {P Q : List S → Type}

/-- 有序、可重复的变量类表。空表对应闭句。 -/
def Tuple (D : S → Type) : List S → Type
  | [] => Unit
  | s :: rest => D s × Tuple D rest

inductive Var : List S → S → Type
  | here {Γ : List S} {s : S} : Var (s :: Γ) s
  | there {Γ : List S} {s t : S} : Var Γ s → Var (t :: Γ) s

def get {Γ : List S} {s : S} : Var Γ s → Tuple D Γ → D s
  | .here, r => r.1
  | .there v, r => get v r.2

def applyTuple (f : ∀ s, C s → D s) : {Γ : List S} → Tuple C Γ → Tuple D Γ
  | [], _ => ()
  | _ :: _, r => (f _ r.1, applyTuple f r.2)

def args (r : Tuple D Γ) (t : Tuple (Var Γ) Δ) : Tuple D Δ :=
  applyTuple (fun _ v => get v r) t

def vars : (Γ : List S) → Tuple (Var Γ) Γ
  | [] => ()
  | _ :: Γ => (.here,applyTuple (fun _ v => Var.there v) (vars Γ))

theorem compose (f : ∀ s, C s → D s) {E : S → Type} (g : ∀ s, E s → C s) (r : Tuple E Γ) :
    applyTuple f (applyTuple g r) = applyTuple (fun s v => f s (g s v)) r := by
  induction Γ with
  | nil => rfl
  | cons s Γ ih => simp only [applyTuple,ih]

theorem get_apply (f : ∀ s, C s → D s) (v : Var Γ s) (r : Tuple C Γ) :
    get v (applyTuple f r) = f s (get v r) := by
  induction v with
  | here => rfl
  | there _ ih => exact ih r.2

theorem args_apply (f : ∀ s, C s → D s) (r : Tuple C Γ) (t : Tuple (Var Γ) Δ) :
    args (applyTuple f r) t = applyTuple f (args r t) := by
  unfold args
  rw [compose]
  simp only [get_apply]

theorem args_vars (r : Tuple D Γ) : args r (vars Γ) = r := by
  induction Γ with
  | nil => exact by cases r; rfl
  | cons s Γ ih =>
    unfold args at *
    simp only [vars,applyTuple,get,compose,ih]
    rfl

inductive Query (P : List S → Type) (A : Type) : List S → Type
  | top {Γ : List S} : Query P A Γ
  | atom {Γ Δ : List S} (p : P Δ) (t : Tuple (Var Γ) Δ) : Query P A Γ
  | same {Γ : List S} {s : S} (i j : Var Γ s) : Query P A Γ
  | neg {Γ : List S} (p : Query P A Γ) : Query P A Γ
  | conj {Γ : List S} (p q : Query P A Γ) : Query P A Γ
  | disj {Γ : List S} (p q : Query P A Γ) : Query P A Γ
  | implies {Γ : List S} (p q : Query P A Γ) : Query P A Γ
  | all {Γ : List S} (s : S) (p : Query P A (s :: Γ)) : Query P A Γ
  | someOf {Γ : List S} (s : S) (p : Query P A (s :: Γ)) : Query P A Γ
  | listed {Γ : List S} (a : A) : Query P A Γ
  | may {Γ : List S} (a : A) (p : Query P A Γ) : Query P A Γ
  | must {Γ : List S} (a : A) (p : Query P A Γ) : Query P A Γ

structure Model (P : List S → Type) (A X : Type) (D : S → Type) where
  domain : X → ∀ s, D s → Prop
  flow : System X A (∀ {Δ}, P Δ → Tuple D Δ → Prop)

variable (M : Model P A X D) (N : Model Q B Y C)

def sat {Γ : List S} (x : X) (r : Tuple D Γ) : Query P A Γ → Prop
  | .top => True
  | .atom p t => M.flow.read x p (args r t)
  | .same i j => get i r = get j r
  | .neg p => ¬sat x r p
  | .conj p q => sat x r p ∧ sat x r q
  | .disj p q => sat x r p ∨ sat x r q
  | .implies p q => sat x r p → sat x r q
  | .all s p => ∀ v, M.domain x s v → sat (Γ := s :: Γ) x (v,r) p
  | .someOf s p => ∃ v, M.domain x s v ∧ sat (Γ := s :: Γ) x (v,r) p
  | .listed a => M.flow.menu x a
  | .may a p => ∃ z, M.flow.step x a z ∧ sat z r p
  | .must a p => ∀ z, M.flow.step x a z → sat z r p

/-- 旧语言的有限量词按原列表展开；这一步不改变开放量词遍历的域。 -/
def embed {α : Type} (f : α → Query P A Γ) : Formula α → Query P A Γ
  | .atom a => f a
  | .neg p => .neg (embed f p)
  | .conj p q => .conj (embed f p) (embed f q)
  | .disj p q => .disj (embed f p) (embed f q)
  | .implies p q => .implies (embed f p) (embed f q)
  | .all l g => l.foldr (fun a r => .conj (embed f (g a)) r) .top
  | .someOf l g => l.foldr (fun a r => .disj (embed f (g a)) r) (.neg .top)

theorem embed_iff {α : Type} (x : X) (r : Tuple D Γ) (f : α → Query P A Γ) (p : Formula α) :
    sat M x r (embed f p) ↔ p.Holds (fun a => sat M x r (f a)) := by
  induction p with
  | all l g ih =>
    induction l with
    | nil => simp [embed,sat,Formula.Holds]
    | cons a l hl =>
      simp only [embed] at hl
      simp [embed,sat,ih,hl,Formula.Holds]
  | someOf l g ih =>
    induction l with
    | nil => simp [embed,sat,Formula.Holds]
    | cons a l hl =>
      simp only [embed] at hl
      simp [embed,sat,ih,hl,Formula.Holds]
  | _ => simp_all only [embed,sat,Formula.Holds]

def possible (l : List A) (p : Query P A Γ) := l.foldr Query.may p

def necessary (l : List A) (p : Query P A Γ) := l.foldr Query.must p

theorem possible_iff (x : X) (r : Tuple D Γ) (l : List A) (p : Query P A Γ) :
    sat M x r (possible l p) ↔ ∃ z, walk M.flow.step x l z ∧ sat M z r p := by
  induction l generalizing x with
  | nil => simp [possible,walk]
  | cons a l ih =>
    change sat M x r (.may a (possible l p)) ↔ _
    simp only [sat,ih,walk]
    constructor
    · rintro ⟨z,h,t,u,w⟩
      exact ⟨t,⟨z,h,u⟩,w⟩
    · rintro ⟨t,⟨z,h,u⟩,w⟩
      exact ⟨z,h,t,u,w⟩

theorem necessary_iff (x : X) (r : Tuple D Γ) (l : List A) (p : Query P A Γ) :
    sat M x r (necessary l p) ↔ ∀ z, walk M.flow.step x l z → sat M z r p := by
  induction l generalizing x with
  | nil => simp [necessary,walk]
  | cons a l ih =>
    change sat M x r (.must a (necessary l p)) ↔ _
    simp only [sat,ih,walk]
    exact ⟨fun h z ⟨t,u,v⟩ => h t u z v, fun h t u z v => h z ⟨t,u,v⟩⟩

/-- 字典只给出原子分解、适用域、同指标记、可列入的动作及各动作的实现顺序。 -/
structure Dictionary (P Q : List S → Type) (A B : Type) where
  test : ∀ {Δ}, P Δ → Formula (Q Δ)
  guard : ∀ s, Q [s]
  coref : ∀ s, Q [s,s]
  menu : A → Q []
  word : A → List B
  nonempty : ∀ a, word a ≠ []

variable (d : Dictionary P Q A B)

def translate {Γ : List S} : Query P A Γ → Query Q B Γ
  | .top => .top
  | .atom p t => embed (fun q => .atom q t) (d.test p)
  | .same (s := s) i j => .atom (d.coref s) (i,j,())
  | .neg p => .neg (translate p)
  | .conj p q => .conj (translate p) (translate q)
  | .disj p q => .disj (translate p) (translate q)
  | .implies p q => .implies (translate p) (translate q)
  | .all s p => .all s (.implies (.atom (d.guard s) (.here,())) (translate p))
  | .someOf s p => .someOf s (.conj (.atom (d.guard s) (.here,())) (translate p))
  | .listed a => .atom (d.menu a) ()
  | .may a p => possible (d.word a) (translate p)
  | .must a p => necessary (d.word a) (translate p)

def eligible (y : Y) (s : S) (v : C s) := N.domain y s v ∧ N.flow.read y (d.guard s) (v,())

def path (y : Y) (a : A) (z : Y) := walk N.flow.step y (d.word a) z

/-- 字典中每个原子在共同模型上的实际检验。 -/
def testAt (y : Y) (p : P Δ) (t : Tuple C Δ) :=
  (d.test p).Holds (fun q => N.flow.read y q t)

theorem atom_iff (y : Y) (r : Tuple C Γ) (p : P Δ) (t : Tuple (Var Γ) Δ) :
    sat N y r (translate d (.atom p t)) ↔ testAt N d y p (args r t) := by
  rw [translate,embed_iff]
  rfl

theorem some_iff (y : Y) (r : Tuple C Γ) (s : S) (p : Query P A (s :: Γ)) :
    sat N y r (translate d (.someOf s p)) ↔
    ∃ v, eligible N d y s v ∧ sat (Γ := s :: Γ) N y (v,r) (translate d p) := by
  simp only [translate,sat,eligible,args,applyTuple,get,and_assoc]

theorem all_iff (y : Y) (r : Tuple C Γ) (s : S) (p : Query P A (s :: Γ)) :
    sat N y r (translate d (.all s p)) ↔
    ∀ v, eligible N d y s v → sat (Γ := s :: Γ) N y (v,r) (translate d p) := by
  simp only [translate,sat,eligible,args,applyTuple,get,and_imp]

theorem may_iff (y : Y) (r : Tuple C Γ) (a : A) (p : Query P A Γ) :
    sat N y r (translate d (.may a p)) ↔
    ∃ z, path N d y a z ∧ sat N z r (translate d p) := by
  rw [translate,possible_iff]
  rfl

theorem must_iff (y : Y) (r : Tuple C Γ) (a : A) (p : Query P A Γ) :
    sat N y r (translate d (.must a p)) ↔
    ∀ z, path N d y a z → sat N z r (translate d p) := by
  rw [translate,necessary_iff]
  rfl

abbrev Link (D C : S → Type) (X Y : Type) :=
  ∀ Γ, X → Tuple D Γ → Y → Tuple C Γ → Prop

variable {M N d} {R : Link D C X Y}

/-- 只核对原子、同指及可列动作。量词绑定和后继延伸各需双向匹配。 -/
structure Aligned (M : Model P A X D) (N : Model Q B Y C) (d : Dictionary P Q A B)
    (R : Link D C X Y) : Prop where
  atom : ∀ ⦃Γ x r y t⦄, R Γ x r y t → ∀ ⦃Δ⦄ (p : P Δ) (v : Tuple (Var Γ) Δ),
    M.flow.read x p (args r v) ↔ testAt N d y p (args t v)
  same : ∀ ⦃Γ x r y t⦄, R Γ x r y t → ∀ ⦃s⦄ (i j : Var Γ s),
    get i r = get j r ↔ N.flow.read y (d.coref s) (get i t,get j t,())
  listed : ∀ ⦃Γ x r y t⦄, R Γ x r y t → ∀ a, M.flow.menu x a ↔ N.flow.read y (d.menu a) ()
  bindLeft : ∀ ⦃Γ x r y t⦄, R Γ x r y t → ∀ s v, M.domain x s v →
    ∃ w, eligible N d y s w ∧ R (s :: Γ) x (v,r) y (w,t)
  bindRight : ∀ ⦃Γ x r y t⦄, R Γ x r y t → ∀ s w, eligible N d y s w →
    ∃ v, M.domain x s v ∧ R (s :: Γ) x (v,r) y (w,t)
  stepLeft : ∀ ⦃Γ x r y t⦄, R Γ x r y t → ∀ a z, M.flow.step x a z →
    ∃ u, path N d y a u ∧ R Γ z r u t
  stepRight : ∀ ⦃Γ x r y t⦄, R Γ x r y t → ∀ a u, path N d y a u →
    ∃ z, M.flow.step x a z ∧ R Γ z r u t

/-- 翻译的逐式满足等价，覆盖任意嵌套、开放类域及非函数的多重表示。 -/
theorem satisfaction (h : Aligned M N d R) {x r y t} (hr : R Γ x r y t)
    (p : Query P A Γ) : sat M x r p ↔ sat N y t (translate d p) := by
  induction p generalizing x y with
  | top => rfl
  | atom p v => exact (h.atom hr p v).trans (atom_iff _ _ _ _ _ _).symm
  | same i j => exact h.same hr i j
  | listed a => exact h.listed hr a
  | neg p ih => exact not_congr (ih hr)
  | conj p q ip iq => exact and_congr (ip hr) (iq hr)
  | disj p q ip iq => exact or_congr (ip hr) (iq hr)
  | implies p q ip iq => exact imp_congr (ip hr) (iq hr)
  | all s p ih =>
    rw [sat,all_iff]
    constructor
    · intro ha w hw
      obtain ⟨v,hv,g⟩ := h.bindRight hr s w hw
      exact (ih g).mp (ha v hv)
    · intro ha v hv
      obtain ⟨w,hw,g⟩ := h.bindLeft hr s v hv
      exact (ih g).mpr (ha w hw)
  | someOf s p ih =>
    rw [sat,some_iff]
    constructor
    · rintro ⟨v,hv,e⟩
      obtain ⟨w,hw,g⟩ := h.bindLeft hr s v hv
      exact ⟨w,hw,(ih g).mp e⟩
    · rintro ⟨w,hw,e⟩
      obtain ⟨v,hv,g⟩ := h.bindRight hr s w hw
      exact ⟨v,hv,(ih g).mpr e⟩
  | may a p ih =>
    rw [sat,may_iff]
    constructor
    · rintro ⟨z,hz,e⟩
      obtain ⟨u,hu,g⟩ := h.stepLeft hr a z hz
      exact ⟨u,hu,(ih g).mp e⟩
    · rintro ⟨u,hu,e⟩
      obtain ⟨z,hz,g⟩ := h.stepRight hr a u hu
      exact ⟨z,hz,(ih g).mpr e⟩
  | must a p ih =>
    rw [sat,must_iff]
    constructor
    · intro ha u hu
      obtain ⟨z,hz,g⟩ := h.stepRight hr a u hu
      exact (ih g).mp (ha z hz)
    · intro ha z hz
      obtain ⟨u,hu,g⟩ := h.stepLeft hr a z hz
      exact (ih g).mpr (ha u hu)

theorem representative (h : Aligned M N d R) {x r y t y' t'}
    (a : R Γ x r y t) (b : R Γ x r y' t') (p : Query P A Γ) :
    sat N y t (translate d p) ↔ sat N y' t' (translate d p) :=
  (satisfaction h a p).symm.trans (satisfaction h b p)

/-- 任意有限原式可在开放语言内继续嵌套；沿用旧编译器时，二值解释须为该点实读。 -/
theorem legacy {α : Type} (h : Aligned M N d R) {x r y t} (hr : R Γ x r y t)
    (f : α → Query P A Γ) (p : Formula α) (v : α → Bool)
    (reads : ∀ a, v a = true ↔ sat M x r (f a)) :
    p.compile.eval v = true ↔ sat N y t (translate d (embed f p)) := by
  rw [Formula.compile_iff,← satisfaction h hr,embed_iff]
  have e : reflectVal v = fun a => sat M x r (f a) := funext fun a => propext (reads a)
  rw [e]

/-- 在共同病史 y 上，k y 逐类给出共同代表指向哪个局部对象。
    跨段保持已经绑定的对象；量词的适用域可以变动。 -/
structure Projection (X Y : Type) (D C : S → Type) where
  state : Y → X
  k : Y → ∀ s, C s → D s

variable (f : Projection X Y D C)

def graph : Link D C X Y :=
  fun _ x r y t => f.state y = x ∧ applyTuple (f.k y) t = r

structure Pointwise (M : Model P A X D) (N : Model Q B Y C) (d : Dictionary P Q A B)
    (f : Projection X Y D C) : Prop where
  atom : ∀ y ⦃Δ⦄ (p : P Δ) (t : Tuple C Δ),
    M.flow.read (f.state y) p (applyTuple (f.k y) t) ↔ testAt N d y p t
  same : ∀ y s v w, f.k y s v = f.k y s w ↔ N.flow.read y (d.coref s) (v,w,())
  listed : ∀ y a, M.flow.menu (f.state y) a ↔ N.flow.read y (d.menu a) ()
  domain : ∀ y s v, M.domain (f.state y) s v ↔ ∃ w, eligible N d y s w ∧ f.k y s w = v
  step : ∀ y a z, M.flow.step (f.state y) a z ↔ ∃ u, path N d y a u ∧ f.state u = z

structure Correct (M : Model P A X D) (N : Model Q B Y C) (d : Dictionary P Q A B)
    (f : Projection X Y D C) : Prop extends Pointwise M N d f where
  persistent : ∀ y a u, path N d y a u → f.k y = f.k u

variable {f}

theorem Correct.aligned (h : Correct M N d f) : Aligned M N d (graph f) := by
  constructor
  · rintro Γ _ _ y t ⟨rfl,rfl⟩ Δ p v
    rw [args_apply]
    exact h.atom y p _
  · rintro Γ _ _ y t ⟨rfl,rfl⟩ s i j
    rw [get_apply,get_apply]
    exact h.same y s _ _
  · rintro Γ _ _ y t ⟨rfl,rfl⟩ a
    exact h.listed y a
  · rintro Γ _ _ y t ⟨rfl,rfl⟩ s v hv
    obtain ⟨w,hw,rfl⟩ := (h.domain y s v).mp hv
    exact ⟨w,hw,rfl,rfl⟩
  · rintro Γ _ _ y t ⟨rfl,rfl⟩ s w hw
    exact ⟨_,(h.domain y s _).mpr ⟨w,hw,rfl⟩,rfl,rfl⟩
  · rintro Γ _ _ y t ⟨rfl,rfl⟩ a z hz
    obtain ⟨u,hu,rfl⟩ := (h.step y a z).mp hz
    exact ⟨u,hu,rfl,by rw [h.persistent y a u hu]⟩
  · rintro Γ _ _ y t ⟨rfl,rfl⟩ a u hu
    exact ⟨_,(h.step y a _).mpr ⟨u,hu,rfl⟩,rfl,by rw [h.persistent y a u hu]⟩

def Faithful (M : Model P A X D) (N : Model Q B Y C) (d : Dictionary P Q A B)
    (f : Projection X Y D C) :=
  ∀ ⦃Γ⦄ y (t : Tuple C Γ) (p : Query P A Γ),
    sat M (f.state y) (applyTuple (f.k y) t) p ↔ sat N y t (translate d p)

theorem Correct.faithful (h : Correct M N d f) : Faithful M N d f :=
  fun _ _ _ p => satisfaction h.aligned ⟨rfl,rfl⟩ p

def legal (D : S → Type) (u : ∀ s, D s → Prop) : {Γ : List S} → Tuple D Γ → Prop
  | [], _ => True
  | s :: _, r => u s r.1 ∧ legal D u r.2

/-- 对已给定的病史代表，任何局部合法赋值均有同时合法的共同表示。 -/
theorem lift_assignment (h : Correct M N d f) (y : Y) (r : Tuple D Γ)
    (l : legal D (M.domain (f.state y)) r) :
    ∃ t : Tuple C Γ, legal C (eligible N d y) t ∧ applyTuple (f.k y) t = r := by
  induction Γ with
  | nil => cases r; exact ⟨(),trivial,rfl⟩
  | cons s Γ ih =>
    obtain ⟨v,hv,e⟩ := (h.domain y s r.1).mp l.1
    obtain ⟨t,ht,g⟩ := ih r.2 l.2
    exact ⟨(v,t),⟨hv,ht⟩,Prod.ext e g⟩

/-- 点名条件独立于翻译，用于检查必要性。对象名可在任意病史中检验。 -/
structure Named (M : Model P A X D) : Prop where
  object : ∀ s (v : D s), ∃ p : P [s], ∀ x w, M.flow.read x p (w,()) ↔ w = v
  state : ∀ z, ∃ p : P [], ∀ x, M.flow.read x p () ↔ x = z

/-- 只从逐式等价反推字典和投影的全部条件。点名只用于恢复所指，
    不要求在共同语言中预先给出名字。 -/
theorem faithful_iff (names : Named M) : Faithful M N d f ↔ Correct M N d f := by
  refine ⟨fun h => ?_,Correct.faithful⟩
  have obj (s : S) (v : D s) : ∃ p : Query P A [s],
      (∀ x w, sat (Γ := [s]) M x (w,()) p ↔ w = v) ∧
      ∀ y w, sat (Γ := [s]) N y (w,()) (translate d p) ↔ f.k y s w = v := by
    obtain ⟨p,hp⟩ := names.object s v
    let q : Query P A [s] := .atom p (.here,())
    refine ⟨q,hp,fun y w => ?_⟩
    exact (h (Γ := [s]) y (w,()) q).symm.trans (hp _ _)
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro y Δ p t
    have a := h y t (.atom p (vars Δ))
    rw [sat,args_vars,atom_iff,args_vars] at a
    exact a
  · intro y s v w
    exact h (Γ := [s,s]) y (v,w,()) (.same .here (.there .here))
  · intro y a
    exact h (Γ := []) y () (.listed a)
  · intro y s v
    obtain ⟨q,hq,hh⟩ := obj s v
    have e := h (Γ := []) y () (.someOf s q)
    simp only [sat,applyTuple,some_iff,hq,hh,exists_eq_right] at e
    exact e
  · intro y a z
    obtain ⟨p,hp⟩ := names.state z
    let q : Query P A [] := .atom p ()
    have left (x : X) : sat (Γ := []) M x () q ↔ x = z := hp x
    have right (u : Y) : sat (Γ := []) N u () (translate d q) ↔ f.state u = z :=
      (h (Γ := []) u () q).symm.trans (hp _)
    have e := h (Γ := []) y () (.may a q)
    simp only [sat,applyTuple,may_iff,left,right,exists_eq_right] at e
    exact e
  · intro y a u step
    funext s w
    obtain ⟨q,hq,hh⟩ := obj s (f.k y s w)
    have all := (h (Γ := [s]) y (w,()) (.must a q)).mp
      (fun z _ => (hq z _).mpr rfl)
    exact ((hh u w).mp ((must_iff _ _ _ _ _ _).mp all u step)).symm

/-! 不给状态和对象预设名称时，逐式等价直接决定的是可相互延伸的关系。
    先在有限选择上证反向，再把只用到的紧致性条件单列出来。 -/

variable {U V : Type}

def FiniteChoices (p : U → Prop) := ∃ l : List U, ∀ u, p u → u ∈ l

def CompactAnswers (p : U → Prop) (e : U → V → Prop) :=
  ∀ J : V → Prop, (∀ l : List V, (∀ q ∈ l, J q) → ∃ u, p u ∧ ∀ q ∈ l, e u q) →
    ∃ u, p u ∧ ∀ q, J q → e u q

theorem finite_compact {p : U → Prop} (h : FiniteChoices p) (e : U → V → Prop) :
    CompactAnswers p e := by
  intro J fit
  apply Classical.byContradiction
  intro bad
  have reject (l : List U) : ∃ qs : List V, (∀ q ∈ qs, J q) ∧
      ∀ u ∈ l, p u → (∀ q ∈ qs, e u q) → False := by
    induction l with
    | nil => exact ⟨[],by simp,by simp⟩
    | cons u l ih =>
      obtain ⟨qs,a,b⟩ := ih
      by_cases hu : p u
      · have miss : ∃ q, J q ∧ ¬e u q := by
          apply Classical.byContradiction
          intro ok
          exact bad ⟨u,hu,fun q hq => Classical.byContradiction fun n => ok ⟨q,hq,n⟩⟩
        obtain ⟨q,hq,no⟩ := miss
        refine ⟨q::qs,List.forall_mem_cons.mpr ⟨hq,a⟩,?_⟩
        intro t ht hp he
        rcases List.mem_cons.mp ht with rfl|ht
        · exact no (he _ (by simp))
        · exact b t ht hp (List.forall_mem_cons.mp he).2
      · refine ⟨qs,a,?_⟩
        intro t ht hp he
        rcases List.mem_cons.mp ht with rfl|ht
        · exact hu hp
        · exact b t ht hp he
  obtain ⟨l,all⟩ := h
  obtain ⟨qs,a,b⟩ := reject l
  obtain ⟨u,hu,he⟩ := fit qs a
  exact b u (all u hu) hu he

def BooleanAnswers (e : Query P A Γ → Prop) :=
  e .top ∧ (∀ p, e (.neg p) ↔ ¬e p) ∧ ∀ p q, e (.conj p q) ↔ e p ∧ e q

theorem realize {p : U → Prop} {e : U → Query P A Γ → Prop} {b : Query P A Γ → Prop}
    (hb : BooleanAnswers b) (he : ∀ u, BooleanAnswers (e u))
    (c : CompactAnswers p e) (one : ∀ q, b q → ∃ u, p u ∧ e u q) :
    ∃ u, p u ∧ ∀ q, b q ↔ e u q := by
  have joint (l : List (Query P A Γ)) (ok : ∀ q ∈ l, b q) :
      ∃ u, p u ∧ ∀ q ∈ l, e u q := by
    have test (a : Query P A Γ → Prop) (ha : BooleanAnswers a) :
        a (l.foldr Query.conj .top) ↔ ∀ q ∈ l, a q := by
      clear ok
      induction l with
      | nil => simp [ha.1]
      | cons q l ih => simp [ha.2.2,ih]
    obtain ⟨u,hu,g⟩ := one _ ((test b hb).mpr ok)
    exact ⟨u,hu,(test _ (he u)).mp g⟩
  obtain ⟨u,hu,h⟩ := c b joint
  refine ⟨u,hu,fun q => ⟨h q,fun a => ?_⟩⟩
  exact Classical.byContradiction fun n => ((he u).2.1 q).mp (h _ ((hb.2.1 q).mpr n)) a

def common (N : Model Q B Y C) (d : Dictionary P Q A B) (y : Y) (t : Tuple C Γ)
    (p : Query P A Γ) := sat N y t (translate d p)

def agree (M : Model P A X D) (N : Model Q B Y C) (d : Dictionary P Q A B) :
    Link D C X Y := fun Γ x r y t => ∀ p : Query P A Γ, sat M x r p ↔ common N d y t p

structure Compact (M : Model P A X D) (N : Model Q B Y C) (d : Dictionary P Q A B) : Prop where
  leftObjects : ∀ ⦃Γ⦄ x (r : Tuple D Γ) s, CompactAnswers (M.domain x s)
    (fun v => sat (Γ := s :: Γ) M x (v,r))
  rightObjects : ∀ ⦃Γ⦄ y (t : Tuple C Γ) s, CompactAnswers (eligible N d y s)
    (fun w => common (Γ := s :: Γ) N d y (w,t))
  leftSteps : ∀ ⦃Γ⦄ x (r : Tuple D Γ) a, CompactAnswers (M.flow.step x a)
    (fun z => sat M z r)
  rightSteps : ∀ ⦃Γ⦄ y (t : Tuple C Γ) a, CompactAnswers (path N d y a)
    (fun u => common N d u t)

theorem finite_choices
    (lo : ∀ x s, FiniteChoices (M.domain x s))
    (ro : ∀ y s, FiniteChoices (eligible N d y s))
    (ls : ∀ x a, FiniteChoices (M.flow.step x a))
    (rs : ∀ y a, FiniteChoices (path N d y a)) : Compact M N d :=
  ⟨fun _ x _ s => finite_compact (lo x s) _,
   fun _ y _ s => finite_compact (ro y s) _,
   fun _ x _ a => finite_compact (ls x a) _,
   fun _ y _ a => finite_compact (rs y a) _⟩

theorem reverse_alignment (c : Compact M N d) : Aligned M N d (agree M N d) := by
  have left {Γ} (x) (r : Tuple D Γ) : BooleanAnswers (sat M x r) :=
    ⟨trivial,fun _ => .rfl,fun _ _ => .rfl⟩
  have right {Γ} (y) (t : Tuple C Γ) : BooleanAnswers (common N d y t) :=
    ⟨trivial,fun _ => .rfl,fun _ _ => .rfl⟩
  constructor
  · intro Γ x r y t h Δ p v
    exact (h (.atom p v)).trans (atom_iff _ _ _ _ _ _)
  · intro Γ x r y t h s i j
    exact h (.same i j)
  · intro Γ x r y t h a
    exact h (.listed a)
  · intro Γ x r y t h s v hv
    apply realize (left (Γ := s :: Γ) x (v,r)) (fun _ => right _ _) (c.rightObjects y t s)
    intro q e
    exact (some_iff _ _ _ _ _ _).mp ((h (.someOf s q)).mp ⟨v,hv,e⟩)
  · intro Γ x r y t h s w hw
    have test (q : Query P A (s :: Γ)) (e : common (Γ := s :: Γ) N d y (w,t) q) :
        ∃ v, M.domain x s v ∧ sat (Γ := s :: Γ) M x (v,r) q :=
      (h (.someOf s q)).mpr ((some_iff _ _ _ _ _ _).mpr ⟨w,hw,e⟩)
    obtain ⟨v,hv,e⟩ := realize (right (Γ := s :: Γ) y (w,t)) (fun _ => left _ _)
      (c.leftObjects x r s) test
    exact ⟨v,hv,fun q => (e q).symm⟩
  · intro Γ x r y t h a z hz
    apply realize (left z r) (fun _ => right _ _) (c.rightSteps y t a)
    intro q e
    exact (may_iff _ _ _ _ _ _).mp ((h (.may a q)).mp ⟨z,hz,e⟩)
  · intro Γ x r y t h a u hu
    have test (q : Query P A Γ) (e : common N d u t q) :
        ∃ z, M.flow.step x a z ∧ sat M z r q :=
      (h (.may a q)).mpr ((may_iff _ _ _ _ _ _).mpr ⟨u,hu,e⟩)
    obtain ⟨z,hz,e⟩ := realize (right u t) (fun _ => left _ _) (c.leftSteps x r a) test
    exact ⟨z,hz,fun q => (e q).symm⟩

theorem alignment_iff (c : Compact M N d) (x) (r : Tuple D Γ) (y) (t : Tuple C Γ) :
    (∀ p, sat M x r p ↔ sat N y t (translate d p)) ↔
    ∃ R, Aligned M N d R ∧ R Γ x r y t :=
  ⟨fun h => ⟨_,reverse_alignment c,h⟩,fun ⟨_,h,g⟩ => satisfaction h g⟩

namespace LimitExample

/-- 每个有限末点只肯定比其编号小的读数，另有一个肯定全部的极限点。
    两系统的唯一区别是起点能否到达该极限点。 -/
inductive Node where
  | start
  | finite (n : Nat)
  | limit
open Node

abbrev Tag (_ : List Empty) := Option Nat
abbrev Obj (_ : Empty) := Unit

def observe (x : Node) : Option Nat → Prop
  | none => True
  | some n => match x with
    | .finite m => n < m
    | .limit => True
    | .start => False

def edge (full : Bool) (x z : Node) :=
  x = start ∧ ((∃ m, z = finite m) ∨ (full = true ∧ z = limit))

def system (full : Bool) : Model Tag Unit Node Obj where
  domain _ _ _ := True
  flow := {
    read := fun x {_} p _ => observe x p
    menu := fun _ _ => True
    step := fun x _ z => edge full x z
    legal := fun _ _ _ _ => trivial }

def code : Dictionary Tag Tag Unit Unit where
  test p := .atom p
  guard _ := none
  coref _ := none
  menu _ := none
  word _ := [()]
  nonempty _ := by simp

def Tail (p : Node → Prop) := ∃ n : Nat, ∀ m, n ≤ m → (p limit ↔ p (finite m))

theorem stable {p q : Node → Prop} (a : Tail p) (b : Tail q) (op : Prop → Prop → Prop) :
    Tail (fun x => op (p x) (q x)) := by
  obtain ⟨n,e⟩ := a
  obtain ⟨k,f⟩ := b
  exact ⟨n+k,fun m h => by dsimp; rw [e m (by omega),f m (by omega)]⟩

theorem code_edge (x z : Node) (a : Unit) :
    path (system false) code x a z ↔ edge false x z := by
  simp [path,walk,system,code]

theorem may_limit {p q : Node → Prop} (x : Node) (e : ∀ z, p z ↔ q z) (h : Tail p) :
    (∃ z, edge true x z ∧ p z) ↔ ∃ z, edge false x z ∧ q z := by
  constructor
  · rintro ⟨z,⟨rfl,b⟩,a⟩
    rcases b with t | ⟨_,rfl⟩
    · exact ⟨z,⟨rfl,.inl t⟩,(e _).mp a⟩
    · obtain ⟨m,k⟩ := h
      exact ⟨_,⟨rfl,.inl ⟨m,rfl⟩⟩,(e _).mp ((k m (by omega)).mp a)⟩
  · rintro ⟨z,⟨rfl,t|⟨b,_⟩⟩,a⟩
    · exact ⟨z,⟨rfl,.inl t⟩,(e _).mpr a⟩
    · contradiction

theorem must_limit {p q : Node → Prop} (x : Node) (e : ∀ z, p z ↔ q z) (h : Tail p) :
    (∀ z, edge true x z → p z) ↔ ∀ z, edge false x z → q z := by
  constructor
  · rintro a z ⟨rfl,t|⟨b,_⟩⟩
    · exact (e _).mp (a z ⟨rfl,.inl t⟩)
    · contradiction
  · rintro a z ⟨rfl,t|⟨_,rfl⟩⟩
    · exact (e _).mpr (a z ⟨rfl,.inl t⟩)
    · obtain ⟨m,k⟩ := h
      exact (k m (by omega)).mpr ((e _).mpr (a _ ⟨rfl,.inl ⟨m,rfl⟩⟩))

theorem stable_queries {Γ : List Empty} (r : Tuple Obj Γ) (p : Query Tag Unit Γ) :
    (∀ x, sat (system true) x r p ↔ sat (system false) x r (translate code p)) ∧
    Tail (fun x => sat (system true) x r p) := by
  induction p with
  | top => exact ⟨fun _ => .rfl,0,fun _ _ => .rfl⟩
  | atom p t =>
    refine ⟨fun x => (atom_iff (system false) code x r p t).symm,?_⟩
    cases p with
    | none => exact ⟨0,fun _ _ => .rfl⟩
    | some n =>
      refine ⟨n+1,fun m h => ?_⟩
      exact (show True ↔ n < m from ⟨fun _ => h,fun _ => trivial⟩)
  | @same _ s i j => cases s
  | all s p ih => cases s
  | someOf s p ih => cases s
  | neg p ih =>
    obtain ⟨a,h⟩ := ih r
    exact ⟨fun x => not_congr (a x),stable h h (fun b _ => ¬b)⟩
  | conj p q ip iq =>
    exact ⟨fun x => and_congr ((ip r).1 x) ((iq r).1 x),stable (ip r).2 (iq r).2 And⟩
  | disj p q ip iq =>
    exact ⟨fun x => or_congr ((ip r).1 x) ((iq r).1 x),stable (ip r).2 (iq r).2 Or⟩
  | implies p q ip iq =>
    exact ⟨fun x => imp_congr ((ip r).1 x) ((iq r).1 x),
      stable (ip r).2 (iq r).2 (fun a b => a → b)⟩
  | listed a => exact ⟨fun _ => .rfl,0,fun _ _ => .rfl⟩
  | may a p ih =>
    constructor
    · intro x
      rw [may_iff]
      simp only [code_edge]
      exact may_limit x (ih r).1 (ih r).2
    · exact ⟨0,fun m _ => by simp [sat,system,edge]⟩
  | must a p ih =>
    constructor
    · intro x
      rw [must_iff]
      simp only [code_edge]
      exact must_limit x (ih r).1 (ih r).2
    · exact ⟨0,fun m _ => by simp [sat,system,edge]⟩

/-- 无穷分支不能直接去掉紧致条件。所有闭句同答，仍无关系能逐步对应。 -/
theorem limit_loss :
    agree (system true) (system false) code [] start () start () ∧
    ¬(∃ R, Aligned (system true) (system false) code R ∧ R [] start () start ()) ∧
    ¬Compact (system true) (system false) code := by
  have eq : agree (system true) (system false) code [] start () start () :=
    fun p => (stable_queries _ p).1 start
  have miss : ¬(∃ R, Aligned (system true) (system false) code R ∧ R [] start () start ()) := by
    rintro ⟨R,h,k⟩
    obtain ⟨u,e,r⟩ := h.stepLeft k () limit ⟨rfl,.inr ⟨rfl,rfl⟩⟩
    obtain ⟨_,⟨n,rfl⟩|⟨no,_⟩⟩ := (code_edge _ _ _).mp e
    · exact (Nat.lt_irrefl n) ((h.atom r (Δ := []) (some n) ()).mp trivial)
    · contradiction
  exact ⟨eq,miss,fun c => miss ⟨_,reverse_alignment c,eq⟩⟩

end LimitExample

namespace Journal
open MedicalHarness.Global.Books Trajectories.EpisodeLog

/-- 《金匮要略》12.41、17.2 的两种变量。不同登记号可指向同一事件或发作。 -/
inductive Kind where
  | occurrence
  | episode
open Kind

def Object : Kind → Type
  | .occurrence => Event
  | .episode => Episode

abbrev Copy (s : Kind) := Object s × Nat

def present (l : List Event) : ∀ s, Object s → Prop
  | .occurrence, e => e ∈ l
  | .episode, u => ∃ e ∈ l, e.episode = u

inductive Claim : List Kind → Type
  | belongs : Claim [occurrence,episode]
  | triple : Claim [occurrence,occurrence]
  | forecast : Claim [occurrence,occurrence]

variable (T V : Event → Prop)

/-- 局部直接按一切相容补全读出后件。主方和欲解都没有当作实际疗效。 -/
def asks (l : List Event) : {Δ : List Kind} → Claim Δ → Tuple Object Δ → Prop
  | _, .belongs, (e,u,_) => e.episode = u
  | _, .triple, (t,v,_) => ∀ m, fits T V l m → m.water t v ∧ m.drink t v ∧ m.indicated t v
  | _, .forecast, (t,v,_) => ∀ m, fits T V l m → m.easing t v

def chapter : Model Claim Event (List Event) Object where
  domain := present
  flow := {
    read := asks T V
    menu := (ledger T V allEvents).menu
    step := (ledger T V allEvents).step
    legal := (ledger T V allEvents).legal }

/-- 共同记录只读取登记、同指、次序和已有阳性资料，未设四个后件的真值栏。 -/
inductive Check : List Kind → Type
  | filed (s : Kind) : Check [s]
  | sameId (s : Kind) : Check [s,s]
  | accepts (e : Event) : Check []
  | inEpisode : Check [occurrence,episode]
  | thirst : Check [occurrence,occurrence]
  | vomit : Check [occurrence,occurrence]
  | first : Check [occurrence,occurrence]
  | second : Check [occurrence,occurrence]

abbrev History := List Event × Option Event

inductive Operation where
  | enter (e : Event)
  | confirm

def inspect (l : List Event) : {Δ : List Kind} → Check Δ → Tuple Copy Δ → Prop
  | _, .filed s, (v,_) => present l s v.1
  | _, .sameId _, (v,w,_) => v.1 = w.1
  | _, .accepts _, _ => True
  | _, .inEpisode, (e,u,_) => e.1.episode = u.1
  | _, .thirst, (t,_,_) => t.1 ∈ l ∧ T t.1
  | _, .vomit, (_,v,_) => v.1 ∈ l ∧ V v.1
  | _, .first, (t,v,_) => Event.Before l.idxOf t.1 v.1
  | _, .second, (t,v,_) => Event.Before l.idxOf v.1 t.1

/-- 填入待核栏可以替换草稿。只有确认才追加已登记记录。 -/
def run (y : History) : Operation → History → Prop
  | .enter e, u => u = (y.1,some e)
  | .confirm, u => ∃ e, y.2 = some e ∧ u = (y.1 ++ [e],none)

def register : Model Check Operation History Copy where
  domain _ _ _ := True
  flow := {
    read := fun y => inspect T V y.1
    menu := fun y op => ∃ u, run y op u
    step := run
    legal := fun _ _ _ h => ⟨_,h⟩ }

def code : Dictionary Claim Check Event Operation where
  test
    | .belongs => .atom .inEpisode
    | .triple => .conj (.atom .thirst) (.conj (.atom .vomit) (.atom .first))
    | .forecast => .conj (.atom .thirst) (.conj (.atom .vomit) (.atom .second))
  guard := Check.filed
  coref := Check.sameId
  menu := Check.accepts
  word e := [.enter e,.confirm]
  nonempty _ := by simp

def project : Projection (List Event) History Object Copy :=
  ⟨Prod.fst,fun _ _ => Prod.fst⟩

theorem path_iff (y : History) (e : Event) (u : History) :
    path (register T V) code y e u ↔ u = (y.1 ++ [e],none) := by
  simp [path,walk,register,code,run]

theorem correct : Correct (chapter T V) (register T V) code project := by
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro y Δ p t
    cases p with
    | belongs => rfl
    | triple => exact (forced T V y.1 t.1.1 t.2.1.1).1
    | forecast => exact (forced T V y.1 t.1.1 t.2.1.1).2
  · intro y s v w
    rfl
  · intro y a
    rfl
  · intro y s v
    constructor
    · intro a
      exact ⟨(v,0),⟨trivial,a⟩,rfl⟩
    · rintro ⟨w,⟨_,a⟩,rfl⟩
      exact a
  · intro y e z
    simp only [path_iff,exists_eq_left]
    exact eq_comm
  · intro y a u h
    rfl

theorem full (l : List Event) (pending : Option Event) :
    project.state (l,pending) = l ∧
    ∀ ⦃Γ⦄ (r : Tuple Copy Γ) (p : Query Claim Event Γ),
      sat (chapter T V) l (applyTuple (project.k (l,pending)) r) p ↔
      sat (register T V) (l,pending) r (translate code p) :=
  ⟨rfl,fun _ r p => (correct T V).faithful (l,pending) r p⟩

theorem copies (l : List Event) (e : Event) (h : e ∈ l) (i j : Nat) (u v : Option Event)
    (p : Query Claim Event [occurrence]) :
    eligible (register T V) code (l,u) occurrence (e,i) ∧
    eligible (register T V) code (l,v) occurrence (e,j) ∧
    (sat (Γ := [occurrence]) (register T V) (l,u) ((e,i),()) (translate code p) ↔
     sat (Γ := [occurrence]) (register T V) (l,v) ((e,j),()) (translate code p)) :=
  ⟨⟨trivial,h⟩,⟨trivial,h⟩,((full T V l u).2 (Γ := [occurrence]) ((e,i),()) p).symm.trans
    ((full T V l v).2 (Γ := [occurrence]) ((e,j),()) p)⟩

/-- 首次登记后绑定发作和事件，第二次登记后再找同一发作的另一个事件。
    两次登记的顺序固定，参数次序按问句要求选择。 -/
def chain (a b : Event) (swap : Bool) (p : Claim [occurrence,occurrence]) :
    Query Claim Event [] :=
  .may a (.someOf episode (.someOf occurrence
    (.conj (.atom .belongs (.here,.there .here,()))
      (.must b (.someOf occurrence
        (.conj (.atom .belongs (.here,.there (.there .here),()))
          (.conj (.neg (.same .here (.there .here)))
            (if swap then .atom p (.here,.there .here,())
             else .atom p (.there .here,.here,())))))))))

theorem chain_iff (a b : Event) (swap : Bool) (p : Claim [occurrence,occurrence])
    (draft : Option Event) :
    sat (Γ := []) (register T V) ([],draft) () (translate code (chain a b swap p)) ↔
    a.episode = b.episode ∧ a ≠ b ∧
      asks T V [a,b] p (if swap then (b,a,()) else (a,b,())) := by
  rw [← (full T V [] draft).2]
  cases swap <;>
    simp [chain,sat,chapter,ledger,applyTuple,args,get,asks,present]
  all_goals exact and_congr eq_comm (and_congr (not_congr eq_comm) .rfl)

/-- 对任意给证表求解这四个译后闭句。前两式同时给出同发作、异事件、
    两项给证和先后的必要性；另两式排除倒用时间方向。 -/
theorem orders (a b : Event) (draft : Option Event) :
    let ask := fun s p =>
      sat (Γ := []) (register T V) ([],draft) () (translate code (chain a b s p))
    (ask false .triple ↔ a.episode = b.episode ∧ a ≠ b ∧ T a ∧ V b) ∧
    (ask true .forecast ↔ a.episode = b.episode ∧ a ≠ b ∧ T b ∧ V a) ∧
    ¬ask false .forecast ∧ ¬ask true .triple := by
  have tr (t v : Event) : asks T V [a,b] .triple (t,v,()) ↔
      JG.forward (least T V [a,b]) t v := (forced T V [a,b] t v).1
  have fo (t v : Event) : asks T V [a,b] .forecast (t,v,()) ↔
      JG.reverseOrder (least T V [a,b]) t v := (forced T V [a,b] t v).2
  dsimp only
  simp only [chain_iff,Bool.false_eq_true,↓reduceIte,tr,fo]
  by_cases e : a.episode = b.episode
  · by_cases ne : a = b
    · simp [ne]
    · have ab : Event.Before (least T V [a,b]).time a b :=
        ⟨e,by simp [least,JG.extend,List.idxOf_cons,cond_eq_ite,ne]⟩
      have ba := (Event.before_scope ab).2.2.2
      simp [e,ne,JG.forward,JG.reverseOrder,least,JG.extend]
      exact ⟨fun _ _ => ab,fun _ _ => ab,fun _ _ => ba,fun _ _ => ba⟩
  · simp [e]

/-- 否认“所有补全都水停”与断言“所有补全都不水停”不同。 -/
theorem negation_scope (t v : Event) (same : t.episode = v.episode) (ne : t ≠ v) :
    let K := fits (· = t) (· = v) [v,t]
    Forced K (fun m => m.easing t v) ∧
    Underdetermined K (fun m => m.water t v) ∧
    ¬Forced K (fun m => m.water t v) ∧ ¬Forced K (fun m => ¬m.water t v) := by
  obtain ⟨_,_,e,⟨x,hx,n⟩,⟨y,hy,p⟩⟩ := reverse_loss t v same ne
  exact ⟨⟨⟨x,hx⟩,e⟩,⟨⟨y,hy,p⟩,⟨x,hx,n⟩⟩,fun h => n (h.2 x hx),fun h => h.2 y hy p⟩

end Journal

namespace Journal
open Kind

/-- 分别改变哪些事件可参与量词、确认是否能追加，以及是否能悄悄跳过。
    三张表事先按事件身份固定。读数和同指规则保持不变。 -/
structure Rules where
  keep : Event → Prop
  save : Event → Prop
  skip : Event → Prop

variable (T V : Event → Prop) (c : Rules)

def visible : ∀ s, Copy s → Prop
  | .occurrence, v => c.keep v.1
  | .episode, _ => True

def operation (y : History) : Operation → History → Prop
  | .enter e, u => u = (y.1,some e)
  | .confirm, u => ∃ e, y.2 = some e ∧
      ((c.save e ∧ u = (y.1 ++ [e],none)) ∨ (c.skip e ∧ u = (y.1,none)))

def variant : Model Check Operation History Copy where
  domain _ := visible c
  flow := {
    read := (register T V).flow.read
    menu := (register T V).flow.menu
    step := operation c
    legal := by
      intro y op u h
      cases op with
      | enter e => exact ⟨u,h⟩
      | confirm =>
        obtain ⟨e,t,_⟩ := h
        exact ⟨_,e,t,rfl⟩ }

theorem choice (y : History) (e : Event) (u : History) :
    path (variant T V c) code y e u ↔
    (c.save e ∧ u = (y.1 ++ [e],none)) ∨ (c.skip e ∧ u = (y.1,none)) := by
  simp [path,walk,variant,code,operation]

def anyEntry : Query Claim Event [] := .someOf occurrence .top

theorem entry (y : History) :
    sat (Γ := []) (variant T V c) y () (translate code anyEntry) ↔
    ∃ e ∈ y.1, c.keep e := by
  rw [anyEntry,some_iff]
  constructor
  · rintro ⟨w,⟨k,h⟩,_⟩
    exact ⟨w.1,h,k⟩
  · rintro ⟨e,h,k⟩
    exact ⟨(e,0),⟨k,h⟩,trivial⟩

/-- 同一个极短的闭句就能逐一查出漏登、漏报与新增空后继。 -/
theorem test_cases (e : Event) :
    let ask := fun q => sat (Γ := []) (variant T V c) ([],none) () (translate code q)
    (ask (.may e anyEntry) ↔ c.save e ∧ c.keep e) ∧
    (ask (.must e anyEntry) ↔ (c.save e → c.keep e) ∧ ¬c.skip e) := by
  dsimp only
  simp only [may_iff,must_iff,choice,entry]
  simp [or_and_right,exists_or,or_imp,forall_and,and_assoc]

theorem rules_iff :
    Faithful (chapter T V) (variant T V c) code project ↔
    ∀ e, c.keep e ∧ c.save e ∧ ¬c.skip e := by
  constructor
  · intro h e
    have hit : sat (Γ := []) (chapter T V) [] () (.may e anyEntry) :=
      ⟨[e],rfl,e,by simp [chapter,present],trivial⟩
    have all : sat (Γ := []) (chapter T V) [] () (.must e anyEntry) := by
      rintro _ rfl
      exact ⟨e,by simp [chapter,present],trivial⟩
    have a := (test_cases T V c e).1.mp
      ((h (Γ := []) ([],none) () (.may e anyEntry)).mp hit)
    have b := (test_cases T V c e).2.mp
      ((h (Γ := []) ([],none) () (.must e anyEntry)).mp all)
    exact ⟨a.2,a.1,b.2⟩
  · intro h
    apply Correct.faithful
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
    · exact (correct T V).atom
    · exact (correct T V).same
    · exact (correct T V).listed
    · intro y s v
      have all (w : Copy s) : visible c s w := by
        cases s with
        | occurrence => exact (h w.1).1
        | episode => trivial
      exact ⟨fun a => ⟨(v,0),⟨all _,a⟩,rfl⟩,by rintro ⟨w,⟨_,a⟩,rfl⟩; exact a⟩
    · intro y a z
      simp only [choice,(h a).2.1,(h a).2.2,true_and,false_and,or_false,exists_eq_left]
      exact eq_comm
    · intro y a u a'
      rfl

def two : Query Claim Event [] :=
  .someOf occurrence (.someOf occurrence (.neg (.same .here (.there .here))))

/-- 保留一条登记且它有无穷多个编号，仍不能补上漏掉的另一事件。 -/
theorem missed_object (a b : Event) (ne : a ≠ b) :
    let N := variant T V ⟨(· = a),fun _ => True,fun _ => False⟩
    let y : History := ([a,b],none)
    (∀ i, eligible N code y occurrence (a,i)) ∧
    (∀ z e u, path N code z e u ↔ path (register T V) code z e u) ∧
    sat (Γ := []) (chapter T V) [a,b] () two ∧
    ¬sat (Γ := []) N y () (translate code two) := by
  intro N y
  refine ⟨fun i => ⟨rfl,by change a ∈ [a,b]; simp⟩,?_,?_,?_⟩
  · intro z e u
    simp [N,choice,path_iff]
  · exact ⟨b,by change b ∈ [a,b]; simp,a,by change a ∈ [a,b]; simp,ne⟩
  · rw [two,some_iff]
    rintro ⟨u,⟨p,_⟩,h⟩
    obtain ⟨v,⟨q,_⟩,k⟩ := (some_iff _ _ _ _ _ _).mp h
    exact k ((show v.1 = a from q).trans (show u.1 = a from p).symm)

/-- 每个局部后继都能延伸，但多出的漏登路径改变了全称后果。 -/
theorem extra_path (e : Event) :
    let N := variant T V ⟨fun _ => True,fun _ => True,fun _ => True⟩
    (∀ y a z, (chapter T V).flow.step y.1 a z →
      ∃ u, path N code y a u ∧ project.state u = z) ∧
    sat (Γ := []) (chapter T V) [] () (.must e anyEntry) ∧
    sat (Γ := []) N ([],none) () (translate code (.may e anyEntry)) ∧
    ¬sat (Γ := []) N ([],none) () (translate code (.must e anyEntry)) := by
  intro N
  have t := test_cases T V ⟨fun _ => True,fun _ => True,fun _ => True⟩ e
  refine ⟨?_,?_,t.1.mpr ⟨trivial,trivial⟩,fun h => (t.2.mp h).2 trivial⟩
  · rintro y a _ rfl
    exact ⟨_,(choice _ _ _ _ _ _).mpr (.inl ⟨trivial,rfl⟩),rfl⟩
  · rintro _ rfl
    exact ⟨e,by change e ∈ [e]; simp,trivial⟩

/-- 删去所有确认路径，动作仍在菜单上，全称式会空真。 -/
theorem missing_path (e : Event) :
    let N := variant T V ⟨fun _ => True,fun _ => False,fun _ => False⟩
    (∀ y a u, path N code y a u → (chapter T V).flow.step y.1 a u.1) ∧
    sat (Γ := []) (chapter T V) [] () (.may e anyEntry) ∧
    sat (Γ := []) N ([],none) () (translate code (.listed e)) ∧
    ¬sat (Γ := []) N ([],none) () (translate code (.may e anyEntry)) ∧
    sat (Γ := []) N ([],none) () (translate code (.must e (.neg .top))) := by
  intro N
  have no (y : History) (a : Event) (u : History) : ¬path N code y a u := by
    simp [N,choice]
  refine ⟨fun y a u h => (no y a u h).elim,⟨[e],rfl,e,?_,trivial⟩,trivial,?_,?_⟩
  · change e ∈ [e]
    simp
  · rw [may_iff]
    exact fun ⟨u,h,_⟩ => no _ _ u h
  · rw [must_iff]
    exact fun u h => (no _ _ u h).elim

end Journal

/-- 用新的共同编号逐处读取旧记录，编号可以多对一。 -/
def reindex (N : Model Q B Y C) (g : Y → ∀ s, C s → C s) : Model Q B Y C where
  domain y s w := N.domain y s (g y s w)
  flow := {
    read := fun y {_} p t => N.flow.read y p (applyTuple (g y) t)
    menu := N.flow.menu
    step := N.flow.step
    legal := N.flow.legal }

def recode (f : Projection X Y D C) (g : Y → ∀ s, C s → C s) : Projection X Y D C where
  state := f.state
  k y s v := f.k y s (g y s v)

variable {g : Y → ∀ s, C s → C s}

theorem Pointwise.relabel (h : Pointwise M N d f)
    (onto : ∀ y s, Function.Surjective (g y s)) :
    Pointwise M (reindex N g) d (recode f g) := by
  constructor
  · intro y Δ p t
    have e := h.atom y p (applyTuple (g y) t)
    rw [compose] at e
    exact e
  · intro y s v w
    exact h.same y s (g y s v) (g y s w)
  · exact h.listed
  · intro y s v
    constructor
    · intro a
      obtain ⟨w,b,e⟩ := (h.domain y s v).mp a
      obtain ⟨u,rfl⟩ := onto y s w
      exact ⟨u,b,e⟩
    · rintro ⟨w,b,e⟩
      exact (h.domain y s v).mpr ⟨g y s w,b,e⟩
  · exact h.step

/-- 有点名检验时，逐处满射的换编号保持全部公式，恰好要求整段前后仍指同一对象。
    不要求登记号本身固定。 -/
theorem relabel_iff (h : Pointwise M N d f) (names : Named M)
    (onto : ∀ y s, Function.Surjective (g y s)) :
    Faithful M (reindex N g) d (recode f g) ↔
    ∀ y a u, path N d y a u → ∀ s v, f.k y s (g y s v) = f.k u s (g u s v) := by
  rw [faithful_iff names]
  refine ⟨fun b y a u e s v => ?_,fun k => ⟨h.relabel onto,fun y a u e => ?_⟩⟩
  · exact congrFun (congrFun (b.persistent y a u e) s) v
  · exact funext fun s => funext (k y a u e s)

namespace Journal
open Kind

/-- 同一个发作中可以有多个事件。此处只交换两项身份，不改变原有病史。 -/
def exchange (a b e : Event) := if e = a then b else if e = b then a else e

theorem involutive (a b e : Event) : exchange a b (exchange a b e) = e := by
  unfold exchange
  grind

def renumber (a b : Event) (y : History) : ∀ s, Copy s → Copy s
  | .occurrence, (e,n) =>
    (if y.1.length < 2 then e else exchange a b e,n)
  | .episode, w => w

theorem onto (a b : Event) (y : History) (s : Kind) : Function.Surjective (renumber a b y s) := by
  intro w
  refine ⟨renumber a b y s w,?_⟩
  cases s with
  | episode => rfl
  | occurrence =>
    obtain ⟨e,n⟩ := w
    by_cases h : y.1.length < 2 <;> simp [renumber,h,involutive]

def retain (e : Event) : Query Claim Event [] :=
  .someOf occurrence (.must e (.someOf occurrence (.same .here (.there .here))))

variable (T V : Event → Prop)

/-- 每个时点都容许双射重编，仍可能把刚绑定的对象换成别的对象。 -/
theorem drift (a b : Event) (ne : a ≠ b) :
    let N := reindex (register T V) (renumber a b)
    let f := recode project (renumber a b)
    Pointwise (chapter T V) N code f ∧
    sat (Γ := []) (chapter T V) [a] () (retain a) ∧
    ¬sat (Γ := []) N ([a],none) () (translate code (retain a)) := by
  intro N f
  refine ⟨(correct T V).toPointwise.relabel (onto a b),?_,?_⟩
  · refine ⟨a,by change a ∈ [a]; simp,?_⟩
    rintro _ rfl
    exact ⟨a,by change a ∈ [a,a]; simp,rfl⟩
  · rw [retain,some_iff]
    rintro ⟨w,⟨_,visible⟩,h⟩
    have initial : w.1 = a := by
      change w.1 ∈ [a] at visible
      simpa using visible
    have step : path N code ([a],none) a ([a,a],none) :=
      (path_iff T V _ _ _).mpr rfl
    have j := (must_iff _ _ _ _ _ _).mp h _ step
    obtain ⟨u,⟨_,inside⟩,same⟩ := (some_iff _ _ _ _ _ _).mp j
    change exchange a b u.1 ∈ [a,a] at inside
    change exchange a b u.1 = exchange a b w.1 at same
    have e : exchange a b u.1 = a := by simpa using inside
    rw [initial,e] at same
    exact ne (by simpa [exchange] using same)

/-- 直接把译后等号解释为登记号逐位相等，会将同一个事件误作两个。 -/
theorem wrong_identity (a : Event) :
    let N := register T V
    let y : History := ([a],none)
    let t : Tuple Copy [occurrence,occurrence] := ((a,0),(a,1),())
    sat N y t (translate code (.same .here (.there .here))) ∧
    ¬sat N y t (.same .here (.there .here)) :=
  ⟨rfl,fun h => Nat.zero_ne_one (congrArg Prod.snd h)⟩

end Journal

/-- 即使有无限多个登记号，只要它们所指的局部选择紧致且逐项同答，
    沿满射即可得到共同选择的紧致性。 -/
theorem compact_pullback {W : Type} {p : U → Prop} {q : V → Prop}
    {a : V → W → Prop} {b : U → W → Prop} (k : U → V)
    (image : ∀ v, q v ↔ ∃ u, p u ∧ k u = v)
    (same : ∀ u, p u → ∀ w, a (k u) w ↔ b u w)
    (c : CompactAnswers q a) : CompactAnswers p b := by
  intro J fit
  have joint (l : List W) (h : ∀ w ∈ l, J w) : ∃ v, q v ∧ ∀ w ∈ l, a v w := by
    obtain ⟨u,e,t⟩ := fit l h
    exact ⟨k u,(image _).mpr ⟨u,e,rfl⟩,fun w hw => (same u e w).mpr (t w hw)⟩
  obtain ⟨v,h,t⟩ := c J joint
  obtain ⟨u,e,rfl⟩ := (image v).mp h
  exact ⟨u,e,fun w hw => (same u e w).mp (t w hw)⟩

theorem Correct.compact (h : Correct M N d f)
    (obj : ∀ x s, FiniteChoices (M.domain x s))
    (succ : ∀ x a, FiniteChoices (M.flow.step x a)) : Compact M N d := by
  constructor
  · intro Γ x r s
    exact finite_compact (obj x s) _
  · intro Γ y t s
    apply compact_pullback (a := fun v =>
      sat (Γ := s :: Γ) M (f.state y) (v,applyTuple (f.k y) t)) (f.k y s) (h.domain y s)
    · exact fun w _ p => h.faithful (Γ := s :: Γ) y (w,t) p
    · exact finite_compact (obj _ _) _
  · intro Γ x r a
    exact finite_compact (succ x a) _
  · intro Γ y t a
    apply compact_pullback (a := fun z => sat M z (applyTuple (f.k y) t)) f.state (h.step y a)
    · intro u e p
      rw [h.persistent y a u e]
      exact h.faithful u t p
    · exact finite_compact (succ _ _) _

theorem Journal.compact (T V : Event → Prop) : Compact (Journal.chapter T V)
    (Journal.register T V) Journal.code := by
  apply (Journal.correct T V).compact
  · intro l s
    cases s with
    | occurrence => exact ⟨l,fun _ h => h⟩
    | episode =>
      refine ⟨l.map Event.episode,?_⟩
      rintro _ ⟨e,he,rfl⟩
      exact List.mem_map.mpr ⟨e,he,rfl⟩
  · intro l a
    exact ⟨[l ++ [a]],by rintro _ rfl; simp⟩

/-- 一个动作译成非空有限段。任意多次连用时，上一段末点就是下一段起点。 -/
theorem concatenate (N : Model Q B Y C) (d : Dictionary P Q A B)
    (y : Y) (l : List A) (u : Y) :
    walk (path N d) y l u ↔ walk N.flow.step y (l.flatMap d.word) u := by
  induction l generalizing y with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,walk_append,walk]
    simp only [ih,path]

def forget (r : X → A → X → Prop) : System X A Unit :=
  ⟨fun _ => (),fun _ _ => True,r,fun _ _ _ _ => trivial⟩

/-- 固定起点和赋值，任给一边已经存在的无限病程，构造另一边一条同答的延伸。
    此处在每个可见段的端点比较所有问题，无须预先选定一个问题。 -/
theorem streams (h : Aligned M N d R) {x y r t} (start : R Γ x r y t) (a : Nat → A) :
    (∀ xs : Nat → X, xs 0 = x → (∀ n, M.flow.step (xs n) (a n) (xs (n+1))) →
      ∃ ys : Nat → Y, ys 0 = y ∧ ∀ n, path N d (ys n) (a n) (ys (n+1)) ∧
        ∀ p, sat M (xs n) r p ↔ sat N (ys n) t (translate d p)) ∧
    (∀ ys : Nat → Y, ys 0 = y → (∀ n, path N d (ys n) (a n) (ys (n+1))) →
      ∃ xs : Nat → X, xs 0 = x ∧ ∀ n, M.flow.step (xs n) (a n) (xs (n+1)) ∧
        ∀ p, sat M (xs n) r p ↔ sat N (ys n) t (translate d p)) := by
  constructor
  · rintro xs rfl steps
    have forward : Matches (forget M.flow.step) (forget (path N d))
        (fun z u => R Γ z r u t) := fun _ _ j a z e => h.stepLeft j a z e
    obtain ⟨ys,b,k⟩ := lift_stream forward xs a steps start
    exact ⟨ys,b,fun n => ⟨(k n).2,satisfaction h (k n).1⟩⟩
  · rintro ys rfl steps
    have backward : Matches (forget (path N d)) (forget M.flow.step)
        (fun u z => R Γ z r u t) := fun _ _ j a u e => h.stepRight j a u e
    obtain ⟨xs,b,k⟩ := lift_stream backward ys a steps start
    exact ⟨xs,b,fun n => ⟨(k n).2,satisfaction h (k n).1⟩⟩

namespace Action
open Modality

/-- 两侧分别读禁令和许可，空位读取后续的一项二值标记。
    只给实施过的动作设置边；这项标记的两种补全都允许，不预设预后。 -/
abbrev Tag (X : Type) (_ : List Empty) := Option (X ⊕ X)
abbrev Sentence (X : Type) := Query (Tag X) X []

def trial (m : World X Y) : Model (Tag X) X (Option Bool) (fun _ => Unit) where
  domain _ _ _ := True
  flow := {
    read := fun x {_} p _ => match p with
      | some (.inl a) => m.ban a
      | some (.inr a) => m.permit a
      | none => x = some true
    menu := fun _ _ => True
    step := fun x a y => x = none ∧ m.done a ∧ ∃ b, y = some b
    legal := fun _ _ _ _ => trivial }

def ban (a : X) : Sentence X := .atom (Δ := []) (some (.inl a)) ()
def permit (a : X) : Sentence X := .atom (Δ := []) (some (.inr a)) ()
def mark : Sentence X := .atom (Δ := []) none ()
def ask (m : World X Y) (p : Sentence X) := sat (Γ := []) (trial m) none () p

theorem branches (m : World X Y) (a : X) :
    (ask m (.may a .top) ↔ m.done a) ∧
    (ask m (.may a mark) ↔ m.done a) ∧
    (ask m (.may a (.neg mark)) ↔ m.done a) ∧
    (ask m (.must a mark) ↔ ¬m.done a) := by
  simp [ask,sat,trial,mark]
  exact ⟨⟨fun ⟨_,⟨h,_⟩,_⟩ => h,fun h => ⟨_,⟨h,.inl rfl⟩,by decide⟩⟩,
    ⟨fun k h => (by decide : some false ≠ some true) (k _ h (.inl rfl)),
     fun n _ h _ => (n h).elim⟩⟩

/-- 第 51 条作指征、第 83 条作禁令，沿用两条的完整约束。
    既有禁令仍可有实施记录，沿同一动作也能分别找到两种后续。 -/
theorem prohibition (a f : X) (e : Y) :
    let K := Sweat ⟨False,False,True⟩ a a f e True True
    Forced K (fun m => ask m (ban a) ∧ ask m (.neg (permit a))) ∧
    Underdetermined K (fun m => ask m (.may a .top)) ∧
    (∃ m, K m ∧ ask m (.may a (.neg mark)) ∧ ¬ask m (.neg (.may a mark))) ∧
    (∃ m, K m ∧ ask m (.neg (.may a mark)) ∧ ¬ask m (.may a (.neg mark))) := by
  obtain ⟨⟨inh,all⟩,⟨x,hx,p⟩,⟨y,hy,n⟩⟩ := layered a f e
  obtain ⟨pa,pb,pc,_⟩ := branches x a
  obtain ⟨na,nb,nc,_⟩ := branches y a
  exact ⟨⟨inh,fun m h => (all m h).2.2.2⟩,
    ⟨⟨x,hx,pa.mpr p⟩,⟨y,hy,fun t => n (na.mp t)⟩⟩,
    ⟨x,hx,pc.mpr p,fun t => t (pb.mpr p)⟩,
    ⟨y,hy,fun t => n (nb.mp t),fun t => n (nc.mp t)⟩⟩

/-- 同一读法中另给脉浮且明定不干燥，反向的“无最终许可即禁止”仍不成立。 -/
theorem no_permission (a f : X) (e : Y) :
    ∃ m, Sweat ⟨False,False,True⟩ a a f e True False m ∧
      ask m (.neg (permit a)) ∧ ¬ask m (ban a) := by
  have clear : ¬Blocked ⟨False,False,True⟩ a a True False := by simp [Blocked]
  exact ⟨_,sweat_extension f e clear (fun _ => False),
    fun p => p.1.2.elim id id,fun p => p.1⟩

end Action

namespace Diagnostics

/-- 加入可独立追查的身份探针，只用于检验投影。原有关系不变。 -/
inductive Tag (P : List S → Type) (X : Type) (D : S → Type) : List S → Type
  | raw {Δ : List S} (p : P Δ) : Tag P X D Δ
  | object (s : S) (v : D s) : Tag P X D [s]
  | state (x : X) : Tag P X D []

def copy {α β : Type} (g : α → β) : Formula α → Formula β
  | .atom p => .atom (g p)
  | .neg p => .neg (copy g p)
  | .conj p q => .conj (copy g p) (copy g q)
  | .disj p q => .disj (copy g p) (copy g q)
  | .implies p q => .implies (copy g p) (copy g q)
  | .all l p => .all l (fun i => copy g (p i))
  | .someOf l p => .someOf l (fun i => copy g (p i))

theorem copy_iff {α β : Type} (g : α → β) (p : Formula α) (v : β → Prop) :
    (copy g p).Holds v ↔ p.Holds (fun a => v (g a)) := by
  induction p <;> simp_all only [copy,Formula.Holds]

def observe (N : Model Q B Y C) (f : Projection X Y D C) (y : Y) :
    {Δ : List S} → Tag Q X D Δ → Tuple C Δ → Prop
  | _, .raw p, t => N.flow.read y p t
  | _, .object s v, (w,_) => f.k y s w = v
  | _, .state x, _ => f.state y = x

def augment (N : Model Q B Y C) (f : Projection X Y D C) : Model (Tag Q X D) B Y C where
  domain := N.domain
  flow := ⟨observe N f,N.flow.menu,N.flow.step,N.flow.legal⟩

def ident (X : Type) (D : S → Type) : Projection X X D D := ⟨id,fun _ _ => id⟩

def code (X : Type) (D : S → Type) (d : Dictionary P Q A B) :
    Dictionary (Tag P X D) (Tag Q X D) A B where
  test
    | .raw p => copy Tag.raw (d.test p)
    | .state x => .atom (.state x)
    | .object s v => .atom (.object s v)
  guard s := .raw (d.guard s)
  coref s := .raw (d.coref s)
  menu a := .raw (d.menu a)
  word := d.word
  nonempty := d.nonempty

theorem named (M : Model P A X D) : Named (augment M (ident X D)) :=
  ⟨fun s v => ⟨.object s v,fun _ _ => .rfl⟩,fun x => ⟨.state x,fun _ => .rfl⟩⟩

/-- 任意字典均可加上身份诊断。所得完整语言的逐式等价恰好刻画原字典的六项条件。 -/
theorem diagnostic_iff :
    Faithful (augment M (ident X D)) (augment N f) (code X D d) f ↔ Correct M N d f := by
  rw [faithful_iff (named M)]
  have eq (y) {Δ} (p : P Δ) (t : Tuple C Δ) :
      testAt (augment N f) (code X D d) y (.raw p) t ↔ testAt N d y p t :=
    copy_iff Tag.raw (d.test p)
      (fun q : Tag Q X D Δ => (augment N f).flow.read y q t)
  constructor
  · intro h
    exact ⟨⟨fun y _ p t => (h.atom y (.raw p) t).trans (eq y p t),
      h.same,h.listed,h.domain,h.step⟩,h.persistent⟩
  · intro h
    refine ⟨⟨?_,h.same,h.listed,h.domain,h.step⟩,h.persistent⟩
    intro y Δ p t
    cases p with
    | raw p => exact (h.atom y p t).trans (eq y p t).symm
    | object s v => rfl
    | state x => rfl

/-- 极限点模型上的具体试验。旧语言处处同答，增加一个可点名的后继问题便可区分。 -/
theorem sharper :
    let L := LimitExample.system true
    let U := LimitExample.system false
    let d := LimitExample.code
    let f := ident LimitExample.Node LimitExample.Obj
    Faithful L U d f ∧ ¬Correct L U d f ∧
    ¬Faithful (augment L f) (augment U f) (code _ _ d) f := by
  intro L U d f
  have no : ¬Correct L U d f :=
    fun h => LimitExample.limit_loss.2.1 ⟨_,h.aligned,rfl,rfl⟩
  refine ⟨?_,no,fun h => no (diagnostic_iff.mp h)⟩
  intro Γ y t p
  have e : applyTuple (f.k y) t = t := by
    induction Γ with
    | nil => cases t; rfl
    | cons s _ _ => cases s
  rw [e]
  exact (LimitExample.stable_queries t p).1 y

end Diagnostics

namespace TwoStates

abbrev Tag (_ : List Empty) := Unit
abbrev Obj (_ : Empty) := Unit

def frame (next : Bool → Bool) : Model Tag Unit Bool Obj where
  domain _ _ _ := False
  flow := {
    read := fun _ {_} _ _ => True
    menu := fun _ _ => True
    step := fun x _ z => z = next x
    legal := fun _ _ _ _ => trivial }

def code : Dictionary Tag Tag Unit Unit where
  test p := .atom p
  guard _ := ()
  coref _ := ()
  menu _ := ()
  word _ := [()]
  nonempty _ := by simp

theorem step (y : Bool) (a : Unit) (u : Bool) : path (frame id) code y a u ↔ u = y := by
  simp [path,walk,frame,code,eq_comm]

/-- 两个状态中，一边只能切换，另一边只能原地不变。
    所有闭句都一样，也有相互延伸的关系，但没有任何合格的状态投影函数。 -/
theorem relation_only :
    Compact (frame Bool.not) (frame id) code ∧
    Aligned (frame Bool.not) (frame id) code (fun _ _ _ _ _ => True) ∧
    Faithful (frame Bool.not) (frame id) code (Diagnostics.ident Bool Obj) ∧
    ¬∃ f, Correct (frame Bool.not) (frame id) code f := by
  have h : Aligned (frame Bool.not) (frame id) code (fun _ _ _ _ _ => True) := by
    constructor
    · intro Γ x r y t e Δ p v
      rfl
    · intro Γ x r y t e s
      cases s
    · intro Γ x r y t e a
      rfl
    · intro Γ x r y t e s
      cases s
    · intro Γ x r y t e s
      cases s
    · exact fun _ _ _ y _ _ a _ _ => ⟨y,(step _ _ _).mpr rfl,trivial⟩
    · exact fun _ x _ _ _ _ _ _ _ => ⟨!x,rfl,trivial⟩
  refine ⟨finite_choices (by intro _ s; cases s) (by intro _ s; cases s) ?_ ?_,
    h,fun _ _ _ p => satisfaction h trivial p,?_⟩
  · intro x a
    exact ⟨[!x],by rintro _ rfl; simp⟩
  · intro y a
    exact ⟨[y],fun u e => List.mem_singleton.mpr ((step _ _ _).mp e)⟩
  · rintro ⟨f,k⟩
    have e := (k.step false () _).mpr ⟨false,(step _ _ _).mpr rfl,rfl⟩
    change f.state false = !(f.state false) at e
    cases f.state false <;> simp_all

end TwoStates

namespace Journal

/-- 同一组给证和同一部登记规则下，两个顺序都有非空的肯定实例。
    事件号只作身份，先后由实际列序给出。 -/
theorem sample (u : Episode) :
    let t : Event := ⟨u,0⟩
    let v : Event := ⟨u,1⟩
    let N := register (· = t) (· = v)
    let ask := fun a b s p =>
      sat (Γ := []) N ([],none) () (translate code (chain a b s p))
    ask t v false .triple ∧ ask v t true .forecast ∧
      ¬ask t v false .forecast ∧ ¬ask v t true .triple ∧ ¬ask t t false .triple := by
  intro t v N ask
  have ne : t ≠ v := fun h => Nat.zero_ne_one (congrArg Event.occurrence h)
  have f := orders (· = t) (· = v) t v none
  have r := orders (· = t) (· = v) v t none
  exact ⟨f.1.mpr ⟨rfl,ne,rfl,rfl⟩,r.2.1.mpr ⟨rfl,ne.symm,rfl,rfl⟩,f.2.2.1,r.2.2.2,
    fun h => ((orders (· = t) (· = v) t t none).1.mp h).2.1 rfl⟩

end Journal

end MedicalHarness.Unified.Language
