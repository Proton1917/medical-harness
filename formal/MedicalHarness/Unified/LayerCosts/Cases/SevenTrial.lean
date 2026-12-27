import MedicalHarness.Unified.LayerCosts.Cases.SevenCore

namespace MedicalHarness.Unified.LayerCosts.Seven
open Global Global.Joint Irredundance Irredundance.Factor Section Section.Outputs DualRoutes
open Scope Scope.Finite SupportPath
open scoped Classical

structure Lane where
  x : Terms
  y : Terms
  bg : Terms
  goal : Int

def Lane.pair (d : Lane) : Pair Int := ⟨val d.x,val d.y,d.bg,d.goal⟩

def withGoal (w : Terms) (h : Int) : Terms :=
  match w with
  | [] => [h]
  | i::s => if h ≤ i then h::i::s else i::withGoal s h

theorem goal_eq (w : Terms) (h : Int) : val (withGoal w h) = put (val w) h := by
  funext i
  induction w with
  | nil => simp [withGoal,val,put]
  | cons a w ih =>
    simp only [withGoal]
    split
    · simp [val,put,or_comm]
    · simp [val,put] at ih ⊢
      rw [ih,or_assoc]

def direct (w : Terms) (h : Int) : Arm := ⟨withGoal w h,w,[some h],[],[],[]⟩
def Lane.gate (d : Lane) : Arm :=
  ⟨withGoal d.x d.goal,d.x,[none],[d.x.filter fun i => !d.bg.contains i],[],[]⟩
def Lane.step (d : Lane) : Arm :=
  ⟨withGoal d.x d.goal,d.x,[none],[],[d.bg],[(d.bg,[d.goal])]⟩

def Lane.Inside (d : Lane) (c : Record) :=
  direct d.x d.goal ∈ c.arms ∧ direct d.y d.goal ∈ c.arms ∧ d.gate ∈ c.arms

def Fits (c : Record) (p q : Lane) :=
  p.goal ≠ q.goal ∧ p.goal = c.h ∧ q.goal = c.k ∧
  Valid source Replay.consistent q.pair ∧ q.Inside c ∧
  ((Valid source Replay.consistent p.pair ∧ p.Inside c ∧ p.step ∈ c.arms ∧ sub p.pair.right q.pair.bg) ∨
    (Hole source Replay.consistent (val p.x) p.goal ∧ direct p.x p.goal ∈ c.arms ∧ c.left = none))

private theorem model_true {w : Terms} (h : source (val w)) : model laws w = true := by
  refine Bool.and_eq_true_iff.mpr ⟨?_,?_⟩
  · exact List.all_eq_true.mpr fun i hi => by simpa using h.1 i hi
  · apply List.all_eq_true.mpr
    intro r hr
    by_cases a : subset r.needs w = true
    · have ready : contains (val w) r.needs := by simpa [subset,contains,val] using a
      obtain ⟨i,eq,yes⟩ := h.2 r hr ready
      simp [checkLaw,eq,val] at yes ⊢
      exact .inr yes
    · simp [checkLaw,a]

private def holeTest (w : Terms) (h : Int) :=
  !w.contains h && !model laws w && model laws (h::w)

private theorem hole_sound {w : Terms} {h : Int} (ok : holeTest w h) :
    Hole source Replay.consistent (val w) h := by
  simp [holeTest] at ok
  have eq : val (h::w) = put (val w) h := by
    funext i
    simp [val,put,or_comm]
  have yes : source (val (h::w)) := model_ok ok.2
  rw [eq] at yes
  exact ⟨fun bad => by have a := model_true bad; simp [a] at ok,
    fun i a b => yes.1 i (.inl a) (.inl b),yes,ok.1.1⟩

private def good (d : Lane) :=
  holeTest d.x d.goal && holeTest d.y d.goal &&
    (d.x.all fun i => !(d.y.contains i) || d.bg.contains i) &&
    model laws d.bg && !d.bg.contains d.goal

private theorem good_sound {d : Lane} (h : good d) : Valid source Replay.consistent d.pair := by
  simp only [good,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,m⟩,n⟩ := h
  refine ⟨hole_sound a,hole_sound b,?_,model_ok m,by simpa [Lane.pair,Pair.bg] using n⟩
  rintro i ⟨l,r⟩
  have h := List.all_eq_true.mp c i l
  simp [show i ∈ d.y from r] at h
  exact h

private def has (c : Record) (a : Arm) :=
  c.arms.any (fun q => q.model == a.model && q.allowed == a.allowed && q.gives == a.gives &&
    q.reads == a.reads && q.absent == a.absent && q.forces == a.forces)

private theorem contains_arm {c : Record} {a : Arm} (h : has c a) : a ∈ c.arms := by
  obtain ⟨q,m,u⟩ := List.any_eq_true.mp h
  cases q
  cases a
  simp at u
  obtain ⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := u
  exact m

private def inside (c : Record) (d : Lane) :=
  has c (direct d.x d.goal) && has c (direct d.y d.goal) && has c d.gate

private theorem inside_sound {c : Record} {d : Lane} (h : inside c d) : d.Inside c := by
  simp only [inside,Bool.and_eq_true] at h
  exact ⟨contains_arm h.1.1,contains_arm h.1.2,contains_arm h.2⟩

def test (c : Record) (p q : Lane) :=
  p.goal != q.goal && p.goal == c.h && q.goal == c.k && good q && inside c q &&
    ((good p && inside c p && has c p.step && subset p.y q.bg) ||
     (holeTest p.x p.goal && has c (direct p.x p.goal) && c.left == none))

theorem fits {c : Record} {p q : Lane} (ok : test c p q) : Fits c p q := by
  simp only [test,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨ne,h⟩,k⟩,a⟩,b⟩,more⟩ := ok
  refine ⟨ne,h,k,good_sound a,inside_sound b,?_⟩
  rcases more with ⟨⟨⟨x,y⟩,z⟩,s⟩|⟨⟨x,y⟩,z⟩
  · refine .inl ⟨good_sound x,inside_sound y,contains_arm z,?_⟩
    simpa [subset,sub,Lane.pair,Pair.bg,val] using s
  · exact .inr ⟨hole_sound x,contains_arm y,z⟩

end MedicalHarness.Unified.LayerCosts.Seven
