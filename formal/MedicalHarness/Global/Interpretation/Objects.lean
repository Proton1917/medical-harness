import MedicalHarness.Global.Interpretation.Instantiation

/-! 经选定读法固定处方和药物属性。对象表与患者解释同时保存，查阅对象不推出
    已选方、已经服用或已有某一病候。可重复的味、别名、处理步骤按成员记录。 -/
namespace MedicalHarness.Global.Interpretation.Objects
open MedicalHarness.Global.Joint

variable {I K V A : Type}

/-- 一个制本内按配方位置寻址。同一位置的等分关系和绝对量属于不同属性，
    代用材料另有条件。药条内部以主药、主体范围、实际承担者及限定寻址。 -/
inductive Subject where
  | component (recipe position : Nat) (role : String) (branch : Option String)
  | substance (material : Concept .material) (scope bearer : String)
  deriving DecidableEq

structure Entry (K V A : Type) where
  key : K
  value : V
  requires : List A
  result : A

def Entry.rule (e : Entry K V A) : Law A :=
  ⟨e.requires,some e.result⟩

def Functional (active : Entry K V A → Prop) :=
  ∀ x y, active x → active y → x.key = y.key → x.value = y.value

def Records (active : Entry K V A → Prop) (k : K) (v : V) :=
  ∃ e, active e ∧ e.key = k ∧ e.value = v

def Single (db : K → V → Prop) := ∀ k v w, db k v → db k w → v = w

theorem single_iff (active : Entry K V A → Prop) :
    Single (Records active) ↔ Functional active := by
  constructor
  · intro h x y px py eq
    exact h _ _ _ ⟨x,px,rfl,rfl⟩ ⟨y,py,eq.symm,rfl⟩
  · rintro h k v w ⟨x,px,ex,rfl⟩ ⟨y,py,ey,rfl⟩
    exact h x y px py (ex.trans ey.symm)

/-- 所有行读同一属性，原有的选方、药条、条件和时间仍须满足。 -/
def Readable (active : Entry K V A → Prop) (db : K → V → Prop) (m : I → A → Prop) :=
  ∀ e, active e → ∀ i, contains (m i) e.requires →
    db e.key e.value ∧ m i e.result

theorem guarded_iff (active : Entry K V A → Prop) (m : I → A → Prop) :
    Readable active (Records active) m ↔ ∀ e, active e → ∀ i, obey (m i) e.rule := by
  constructor
  · exact fun h e on i given => ⟨e.result,rfl,(h e on i given).2⟩
  · intro h e on i given
    obtain ⟨a,eq,seen⟩ := h e on i given
    exact ⟨⟨e,on,rfl,rfl⟩,(Option.some.inj eq).symm ▸ seen⟩

/-- 其他理论（含方后条件及旧有冲突）作为完整背景保留。
    若固定对象有两个互斥值，联合模型不可能存在。 -/
def Extended (base : Theory (I → A → Prop)) (active : Entry K V A → Prop)
    (z : (I → A → Prop) × (K → V → Prop)) :=
  base z.1 ∧ z.2 = Records active ∧ Single z.2 ∧ Readable active z.2 z.1

theorem object_projection (base : Theory (I → A → Prop)) (active : Entry K V A → Prop)
    (agree : Functional active)
    (included : ∀ m, base m → ∀ e, active e → ∀ i, obey (m i) e.rule) :
    ExactProjection base (Extended base active) Prod.fst := by
  intro m
  constructor
  · intro h
    exact ⟨(m,Records active),⟨h,rfl,(single_iff active).mpr agree,
      (guarded_iff active m).mpr (included m h)⟩,rfl⟩
  · rintro ⟨⟨m,db⟩,h,rfl⟩
    exact h.1

theorem common_iff (base : Theory (I → A → Prop)) (active : Entry K V A → Prop)
    (included : ∀ m, base m → ∀ e, active e → ∀ i, obey (m i) e.rule) :
    Possible (Extended base active) ↔ Possible base ∧ Functional active := by
  constructor
  · rintro ⟨⟨m,db⟩,p,q,s,_⟩
    exact ⟨⟨m,p⟩,(single_iff active).mp (q ▸ s)⟩
  · rintro ⟨⟨m,p⟩,h⟩
    obtain ⟨z,k,_⟩ := (object_projection base active h included m).mp p
    exact ⟨z,k⟩

theorem no_switch (db : K → V → Prop) (h : Single db) (key : K)
    (read : I → V) (evidence : ∀ i, db key (read i)) (i j : I) : read i = read j :=
  h _ _ _ (evidence i) (evidence j)

theorem keep_conflict (base : Theory (I → A → Prop)) (active : Entry K V A → Prop)
    {x y : Entry K V A} (hx : active x) (hy : active y)
    (eq : x.key = y.key) (diff : x.value ≠ y.value) :
    ¬Possible (Extended base active) := by
  rintro ⟨⟨m,db⟩,_,e,s,_⟩
  exact diff ((single_iff active).mp (e ▸ s) x y hx hy eq)

/-- 只固定药列不能倒推出这次选用。全无选用证据时，仍有满足原读表约束的解释。 -/
theorem no_prescription (active : Entry K V A → Prop)
    (guarded : ∀ e, active e → e.requires ≠ []) :
    Readable active (Records active) (fun (_ : I) (_ : A) => False) := by
  intro e h i given
  cases eq : e.requires with
  | nil => exact (guarded e h eq).elim
  | cons x _ => exact False.elim (given x (by simp [eq]))

end MedicalHarness.Global.Interpretation.Objects
