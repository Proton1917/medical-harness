import MedicalHarness.Unified.LayerCosts.ScopeCases
import MedicalHarness.Unified.LayerCosts.Cases.RowFacts

/-! 双结论的三类选取。第一对行要同时挑两条，不能预定每行自身各有一条未占。 -/
namespace MedicalHarness.Unified.LayerCosts.Eleven
open Global Global.Joint Irredundance Irredundance.Factor SupportPath Scope Scope.Finite

def Data.arm (v : Data) : Arm :=
  ⟨v.m,v.m,[none,some v.h,some v.k],[],[],[(v.d,[v.h,v.k])]⟩

def Data.ok (v : Data) := Strong.Row source v.d v.a v.h v.k (val v.m)

variable {B : Type} {rs : List (Clause Int B)} {hidden : Val B → Prop}
    {u v : Data} {t : Clause Int B} {kept : List (Clause Int B)}

def Fits (rs : List (Clause Int B)) (v : Data) (t : Clause Int B) :=
  Pays source rs v.arm.range t ∧
  ∃ z ∈ t.needs, ∀ u, source u → contains u v.d → ext rs u z → u v.h ∧ u v.k

def PairFits (rs : List (Clause Int B)) (u v : Data) (t : Clause Int B) :=
  Fits rs u t ∨ Fits rs v t

private theorem downward (s t : Val Int) (ht : Replay.consistent t) (le : sub s t) :
    Replay.consistent s := fun a h n => ht a (le a h) (le _ n)

/-- 在同一份完整原模型上记录所用实际律、可见输入、显后件和强项条件。 -/
theorem fits (e : Exact rs source Replay.consistent hidden) (row : v.ok)
    (paid : Strong.paid rs source hidden v.d v.a v.h v.k t) (goal : Strong.goal v.h v.k t) :
    Fits rs v t := by
  obtain ⟨mem,ready,z,read,strong⟩ := paid
  have on : contains (ext rs (val v.m)) t.needs :=
    fun x hx => (Strong.closed e row downward).2.2 x (ready x hx)
  refine ⟨?_,z,read,?_⟩
  case refine_2 =>
    intro u ok base present
    obtain ⟨_,w,leg,m⟩ := (e.iff u).mp ok
    exact strong u (H rs u) ok base (e.down _ _ leg (h_sound m)) (e.model ok) present
  refine ⟨mem,row.model,on,(body.mp on).1,?_,by simp [Data.arm,Arm.range],?_⟩
  · rcases goal with h|h|⟨q,h⟩
    · exact ⟨_,h,by simp [Data.arm,Arm.range,kind],by simp [Data.arm,Arm.range]⟩
    · exact ⟨_,h,by simp [Data.arm,Arm.range,kind],by simp [Data.arm,Arm.range]⟩
    exact ⟨_,h,by simp [Data.arm,Arm.range,kind],by simp [Data.arm,Arm.range]⟩
  intro p hp w ok le fire x hx
  simp only [Data.arm,Arm.range,List.map_cons,List.map_nil,List.mem_singleton] at hp
  subst p
  have both := Scope.force_step e mem strong (.inl read) ok le fire
  change x ∈ [v.h,v.k] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  exact hx.elim (fun h => h.symm ▸ both.1) (fun h => h.symm ▸ both.2)

/-- 两个可用位置用尽时，两个位置都必须直接读本行输入。 -/
theorem both_read (e : Exact rs source Replay.consistent hidden) (row : v.ok)
    (x y : Clause Int B) (cover : ∀ t, Fits rs v t → t=x ∨ t=y) :
    x ≠ y ∧ Sum.inl v.a ∈ x.needs ∧ Sum.inl v.a ∈ y.needs := by
  apply Strong.two_goals downward e row _ x y
  · exact fun t a g => cover t (fits e row a g)
  intro w hw
  simp only [val,Data.m,List.mem_cons] at hw
  simp only [List.mem_cons]
  grind

/-- 一行至多借两个位置，其中一个不能直接读输入。 -/
theorem single (e : Exact rs source Replay.consistent hidden) (row : v.ok)
    (x y : Clause Int B) (cover : ∀ t ∈ kept, Fits rs v t → t=x ∨ t=y)
    (limited : x=y ∨ Sum.inl v.a ∉ y.needs) :
    ∃ t ∉ kept, Fits rs v t := by
  apply Classical.byContradiction
  intro no
  have all (t) (h : Fits rs v t) : t=x ∨ t=y :=
    cover t (Classical.byContradiction fun n => no ⟨t,n,h⟩) h
  obtain ⟨ne,_,read⟩ := both_read e row x y all
  exact limited.elim ne (· read)

/-- 两行各至多有一个原位置和同一共享位置。若共享位置直接读第一行的输入，
    它不能在缺该项的第二行使用。 -/
theorem shared (e : Exact rs source Replay.consistent hidden) (a : u.ok) (b : v.ok)
    (miss : u.a ∉ v.m) (x y z : Clause Int B)
    (left : ∀ t ∈ kept, Fits rs u t → t=x ∨ t=z)
    (right : ∀ t ∈ kept, Fits rs v t → t=y ∨ t=z) :
    ∃ t ∉ kept, PairFits rs u v t := by
  apply Classical.byContradiction
  intro no
  have inside (t) (use : PairFits rs u v t) : t ∈ kept :=
    Classical.byContradiction fun n => no ⟨t,n,use⟩
  have use := (both_read e a x z (fun t h => left t (inside t (.inl h)) h)).2.2
  have solo (t) (h : Fits rs v t) : t=y := by
    rcases right t (inside t (.inr h)) h with eq|rfl
    · exact eq
    exact (miss (h.1.inputs _ use)).elim
  exact (both_read e b y y (fun t h => .inl (solo t h))).1 rfl

/-- 两行各至多一个原位置时，它们合计至少还占两条不同的律。
    两个新增位置都保留两行能用的可能性。 -/
theorem double (e : Exact rs source Replay.consistent hidden) (a : u.ok) (b : v.ok)
    (miss : u.a ∉ v.m) (x y : Clause Int B)
    (left : ∀ t ∈ kept, Fits rs u t → t=x)
    (right : ∀ t ∈ kept, Fits rs v t → t=y) :
    ∃ r ∉ kept, ∃ s ∉ kept, r ≠ s ∧ PairFits rs u v r ∧ PairFits rs u v s := by
  obtain ⟨r,m,q⟩ := shared e a b miss x y x
    (fun t h p => .inl (left t h p)) (fun t h p => .inl (right t h p))
  obtain ⟨s,n,w⟩ := shared (kept:=r::kept) e a b miss x y r
    (fun t h p => (List.mem_cons.mp h).elim Or.inr (fun j => .inl (left t j p)))
    (fun t h p => (List.mem_cons.mp h).elim Or.inr (fun j => .inl (right t j p)))
  exact ⟨r,m,s,fun h => n (.tail _ h), fun eq => n (List.mem_cons.mpr (.inl eq.symm)),q,w⟩

end MedicalHarness.Unified.LayerCosts.Eleven
