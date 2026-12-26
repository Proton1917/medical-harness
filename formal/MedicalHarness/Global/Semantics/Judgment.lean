import MedicalHarness.Global.Semantics.Legacy

namespace MedicalHarness.Global

/-- 对同一对象的实际发生、预见、宜、禁、可和预期结果分别解释。 -/
inductive Aspect where
  | actual | forecast | advised | forbidden | permitted | expected
  deriving DecidableEq, Repr

structure Modal (α : Type) where
  aspect : Aspect
  content : α
  deriving DecidableEq, Repr

variable {α : Type}

/-- 按原语气解释一条已确定所指的分项。否定的作用域在这里限于实际命题。
    若“陈述”包含预见等嵌套语义，须另作释读，不应用此直接映射。 -/
def direct (m : Semantics.Mode) (a : α) : Option (Formula (Modal α)) :=
  match m with
  | .stated => some (.atom ⟨.actual,a⟩)
  | .denied => some (.neg (.atom ⟨.actual,a⟩))
  | .permitted => some (.atom ⟨.permitted,a⟩)
  | .forbidden => some (.atom ⟨.forbidden,a⟩)
  | .advised => some (.atom ⟨.advised,a⟩)
  | _ => none

theorem direct_available (m : Semantics.Mode) (a : α) :
    (direct m a).isSome = m.assertive := by cases m <;> rfl

/-- 仅在已对齐同一行动、时点及适用范围，并要求规范相容时另加此项。 -/
def Norms (v : Modal α → Prop) :=
  ∀ a, v ⟨.forbidden,a⟩ → ¬v ⟨.advised,a⟩ ∧ ¬v ⟨.permitted,a⟩

theorem independent_aspects (a : α) (m : Aspect) (n : Aspect) (different : m ≠ n) :
    ∃ v : Modal α → Prop, Norms v ∧ v ⟨m,a⟩ ∧ ¬v ⟨n,a⟩ := by
  refine ⟨fun x => x.aspect = m,?_,rfl,Ne.symm different⟩
  intro b h
  change Aspect.forbidden = m at h
  subst m
  exact ⟨fun e => Aspect.noConfusion e,fun e => Aspect.noConfusion e⟩

/-- 在前件真值已经固定、仅余肯否要求和规范相容性时给出精确判据。
    其他约束（如析取、生成新前件的传递规则）须另行合并求解。 -/
def Respects (yes no : Modal α → Prop) (v : Modal α → Prop) :=
  Norms v ∧ (∀ a, yes a → v a) ∧ ∀ a, no a → ¬v a

theorem ground_iff (yes no : Modal α → Prop) :
    Possible (Respects yes no) ↔ Norms yes ∧ ∀ a, yes a → ¬no a := by
  constructor
  · rintro ⟨v,ok,p,n⟩
    refine ⟨?_,fun a h k => n a k (p a h)⟩
    intro a f
    have ban := ok a (p _ f)
    exact ⟨fun h => ban.1 (p _ h),fun h => ban.2 (p _ h)⟩
  · rintro ⟨ok,h⟩
    exact ⟨yes,ok,fun _ x => x,fun a k x => h a x k⟩

/-- 一个版本变量可在多条判断中复用。只有符合依赖约束的选择才可进入检验。 -/
structure Readings (Case : Type) (Variant : Case → Type) where
  allowed : (c : Case) → Variant c → Prop
  dependencies : ((c : Case) → Variant c) → Prop

def Readings.Valid {Case : Type} {Variant : Case → Type}
    (r : Readings Case Variant) (p : (c : Case) → Variant c) :=
  (∀ c, r.allowed c (p c)) ∧ r.dependencies p

theorem exclusive_choice {Case : Type} {Variant : Case → Type}
    (p : (c : Case) → Variant c) (c : Case) {a b : Variant c} (diff : a ≠ b) :
    ¬(p c = a ∧ p c = b) :=
  fun ⟨x,y⟩ => diff (x.symm.trans y)

/-- 出处回指已有底本位置、逐项切片与校读案。它不充当医学对象。 -/
structure Citation where
  location : Inventory.Location
  index : Nat
  entry : SemanticRecords.Entry
  readings : List String

def Citation.id (c : Citation) := s!"{c.location.key}@{c.index+1}"

def Citation.raw (c : Citation) :=
  String.ofList (c.location.text.toList.toArray.extract c.entry.start c.entry.stop).toList

def Citation.Valid (c : Citation) (idx : Inventory.Index) (t : SemanticRecords.Tables) :=
  idx.at? c.location.book c.location.line = some c.location ∧
  (t.entries.getD c.location.key #[])[c.index]? = some c.entry ∧
  c.entry.item.frame.location = c.location.key ∧
  c.entry.start < c.entry.stop ∧ c.entry.stop ≤ c.location.text.length ∧
  ∀ k ∈ c.readings, k ∈ t.links.getD c.location.key #[]

/-- 论证单位由外部已核的规则标识 ρ 给出。同一规则可有多处证据，研究假设
    另列。是否采用从固定配置读取，不能由模型自由选择。 -/
structure CorpusTheory (ρ P M : Type) where
  index : Inventory.Index
  entries : SemanticRecords.Tables
  cites : ρ → Citation → Prop
  verified : ∀ r c, cites r c → c.Valid index entries
  assumption : ρ → Prop
  accept : P → ρ → Prop
  justified : ∀ p r, accept p r → assumption r ∨ ∃ c, cites r c
  meaning : P → ρ → Theory M

def CorpusTheory.Models {ρ P M : Type} (t : CorpusTheory ρ P M) (p : P) (m : M) :=
  ∀ r, t.accept p r → t.meaning p r m

theorem evidence_independent {ρ P M : Type} (t u : CorpusTheory ρ P M) (p : P)
    (selected : ∀ r, t.accept p r ↔ u.accept p r)
    (interpret : ∀ r m, t.accept p r → (t.meaning p r m ↔ u.meaning p r m))
    (m : M) : t.Models p m ↔ u.Models p m := by
  constructor
  · intro h r k
    have a := (selected r).mpr k
    exact (interpret r m a).mp (h r a)
  · intro h r k
    exact (interpret r m k).mpr (h r ((selected r).mp k))


/-- 已审定适用、可直释且具有相同作用域的要求。无直释的语气若误启用，
    不能静默丢弃，也不能当作事实。 -/
def DirectModel (active : Semantics.Mode → α → Prop) (v : Modal α → Prop) :=
  Norms v ∧ ∀ m a, active m a → ∃ p, direct m a = some p ∧ p.Holds v

def DirectOK (active : Semantics.Mode → α → Prop) :=
  (∀ m a, active m a → m.assertive = true) ∧
  (∀ a, active .stated a → ¬active .denied a) ∧
  ∀ a, active .forbidden a → ¬active .advised a ∧ ¬active .permitted a

theorem direct_iff (active : Semantics.Mode → α → Prop) :
    Possible (DirectModel active) ↔ DirectOK active := by
  constructor
  · rintro ⟨v,norm,h⟩
    have byMode (m : Semantics.Mode) (a : α) := h m a
    refine ⟨?_,?_,?_⟩
    · intro m a k
      obtain ⟨p,e,_⟩ := h m a k
      rw [← direct_available m a,e]
      rfl
    · intro a p n
      have hp := byMode .stated a p
      have hn := byMode .denied a n
      simp [direct,Formula.Holds] at hp hn
      exact hn hp
    · intro a f
      have hf := byMode .forbidden a f
      have hp := byMode .permitted a
      have ha := byMode .advised a
      simp [direct,Formula.Holds] at hf hp ha
      exact ⟨fun x => (norm a hf).1 (ha x),fun x => (norm a hf).2 (hp x)⟩
  · rintro ⟨valid,sign,norm⟩
    let v : Modal α → Prop := fun j => match j.aspect with
      | .actual => active .stated j.content
      | .advised => active .advised j.content
      | .forbidden => active .forbidden j.content
      | .permitted => active .permitted j.content
      | _ => False
    refine ⟨v,norm,?_⟩
    intro m a h
    have hm := valid m a h
    cases m <;> simp [Semantics.Mode.assertive] at hm <;>
      simp [direct,Formula.Holds,v,h]
    exact fun yes => sign a yes h

theorem direct_uniform_iff {Θ S : Type} (domain : S → Prop)
    (active : Θ → S → Semantics.Mode → α → Prop) :
    Uniform domain (fun θ s => DirectModel (active θ s)) ↔
    ∃ θ, ∀ s, domain s → DirectOK (active θ s) := by
  simp only [Uniform,← direct_iff,Possible]

end MedicalHarness.Global
