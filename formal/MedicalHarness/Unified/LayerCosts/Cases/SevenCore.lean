import MedicalHarness.Unified.LayerCosts.Cases.SevenData
import MedicalHarness.Unified.LayerCosts.Shared

/-! 双列共用一次指定试验。只沿实际隐推导重放，原表反模型给不同分支分开计费。 -/
namespace MedicalHarness.Unified.LayerCosts.Seven
open Global Global.Joint Irredundance Irredundance.Factor Section Section.Outputs DualRoutes
open Scope Scope.Finite SupportPath
open scoped Classical

variable {A B : Type} {rs : List (Clause A B)} {old visible : Val A → Prop}
  {hidden : Val B → Prop} {p q : Pair A} {key : Clause A B}

structure Rigid (rs : List (Clause A B)) (p : Pair A) (key : Clause A B) : Prop where
  direct : ∀ r s, Exit rs p r → Exit rs p s → key.gives ≠ some (.inl p.goal) → r = s
  gate : ∀ t ∈ rs, On rs p.left t → Hidden t → ¬vis t p.bg → t = key

/-- 若共同位置没有给本列的显后件，唯一直接出口在两个试验上共用。
    重放迫使共同位置给一个反模型缺少的隐项，背景另得该隐项就足以推出目标。 -/
theorem force_hidden (e : Exact rs old visible hidden) (valid : Valid old visible p)
    (rigid : Rigid rs p key) (away : key.gives ≠ some (.inl p.goal)) :
    ∃ b, key.gives = some (.inr b) ∧ ¬H rs p.bg b ∧ StrongAt rs old hidden p b := by
  obtain ⟨bad,leg,ok,_⟩ := valid.left
  obtain ⟨bad',leg',ok',_⟩ := valid.right
  obtain ⟨out,m,g,l,r⟩ := e.fire bad leg ok
  obtain ⟨t,n,h,u,v⟩ := e.fire bad' leg' ok'
  have role : Exit rs p out := ⟨m,g,.inl ⟨l,r⟩⟩
  have eq := rigid.direct out t role ⟨n,h,.inr ⟨u,v⟩⟩ away
  subst t
  have share : vis out p.bg := fun i hi => valid.shared i ⟨l i hi,u i hi⟩
  obtain ⟨s,ms,a,c,no,w⟩ := first_read e bad leg ok valid.legal valid.omitGoal
  rcases w with yes|⟨b,gb,_,off⟩
  · exact (no (rigid.direct out s role ⟨ms,yes,.inl ⟨a,c⟩⟩ away ▸ share)).elim
  have same := rigid.gate s ms ⟨a,c⟩ ⟨b,gb⟩ no
  subst s
  exact ⟨b,gb,off,sufficient gb rigid.gate m g share r⟩

/-- 第三种费用的必要条件。所取隐步产生反模型没有的新项，并读到强制本列目标的隐项。 -/
def Next (rs : List (Clause A B)) (old : Val A → Prop) (hidden : Val B → Prop)
    (p : Pair A) (r : Clause A B) :=
  r ∈ rs ∧ On rs p.left r ∧ ∃ y, r.gives = some (.inr y) ∧ ¬H rs p.bg y ∧
    ∃ z, StrongAt rs old hidden p z ∧ Sum.inr z ∈ r.needs

theorem replay_left (e : Exact rs old visible hidden) (valid : Valid old visible p)
    (rigid : Rigid rs p key) (next : ∀ t, Next rs old hidden p t → t = key)
    {b : B} (g : key.gives = some (.inr b)) (strong : StrongAt rs old hidden p b) :
    H rs p.right b := by
  have small : sub (H rs p.left) (put (H rs p.bg) b) := by
    intro i hi
    induction hi with
    | step t y mem out seen inputs ih =>
      by_cases same : t = key
      · subst t
        exact .inr (Sum.inr.inj (Option.some.inj (out.symm.trans g)))
      have use : On rs p.left t := ⟨seen,inputs⟩
      have base : vis t p.bg := Classical.byContradiction fun no =>
        same (rigid.gate t mem use ⟨y,out⟩ no)
      left
      apply Classical.byContradiction
      intro off
      apply off
      apply h_closed t mem y out base
      intro z hz
      exact (ih z hz).resolve_right (by
        rintro rfl
        exact same (next t ⟨mem,use,y,out,off,_,strong,hz⟩))
  obtain ⟨bad,leg,ok,_⟩ := valid.left
  obtain ⟨bad',leg',ok',_⟩ := valid.right
  obtain ⟨out,m,h,l,r⟩ := e.fire bad leg ok
  obtain ⟨t,n,k,u,v⟩ := e.fire bad' leg' ok'
  have away : key.gives ≠ some (.inl p.goal) := by simp [g]
  have eq := rigid.direct out t ⟨m,h,.inl ⟨l,r⟩⟩ ⟨n,k,.inr ⟨u,v⟩⟩ away
  subst t
  apply Classical.byContradiction
  intro no
  have share : vis out p.bg := fun i hi => valid.shared i ⟨l i hi,u i hi⟩
  have inside : hid out (H rs p.bg) := fun z hz =>
    (small z (r z hz)).resolve_right fun a => no (a ▸ v z hz)
  obtain ⟨x,a,on⟩ := e.model valid.legal out m (body.mpr ⟨share,inside⟩)
  rw [Option.some.inj (a.symm.trans h)] at on
  exact valid.omitGoal on

theorem incompatible (e : Exact rs old visible hidden)
    (left : Valid old visible p) (right : Valid old visible q)
    (ne : p.goal ≠ q.goal) (incl : sub p.right q.bg)
    (l : Rigid rs p key) (r : Rigid rs q key)
    (next : ∀ t, Next rs old hidden p t → t = key) : False := by
  have a : key.gives ≠ some (.inl p.goal) := by
    intro yes
    obtain ⟨b,g,_⟩ := force_hidden e right r (by simp [yes,ne])
    simp [yes] at g
  obtain ⟨b,g,_,strong⟩ := force_hidden e left l a
  obtain ⟨z,h,no,_⟩ := force_hidden e right r (by simp [g])
  have eq := Sum.inr.inj (Option.some.inj (g.symm.trans h))
  subst z
  exact no (h_mono rs incl _ (replay_left e left l next g strong))

end MedicalHarness.Unified.LayerCosts.Seven
