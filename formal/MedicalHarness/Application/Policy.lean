import MedicalHarness.Unified.Trajectories
import MedicalHarness.Unified.Medication
import MedicalHarness.Studies.SH06C

/-! 可见病史上的处置策略。状态可以含有未见的病史、读法和反应。
    对同一段可见史，策略只给一个决定。终点须另有依据。 -/
namespace MedicalHarness.Application.Policy

open MedicalHarness.Unified MedicalHarness.Unified.Trajectories

variable {X A O : Type} (M : System X A O)
variable (finish : X → Prop) (need : X → A → O → Prop)

/-- 一个实际可达的后继就足以见证可能。若另有指定分支，则在此状态分别核实。 -/
def enabled (x : X) (a : A) :=
  ¬finish x ∧ (∃ y, M.step x a y) ∧
    ∀ o, need x a o → ∃ y, M.step x a y ∧ M.read y = o

def edge (x : X) (u : A × O) (y : X) := M.step x u.1 y ∧ M.read y = u.2

def post (S : X → Prop) (u : A × O) (y : X) := ∃ x, S x ∧ edge M x u y

def follow (S : X → Prop) : List (A × O) → X → Prop
  | [] => S
  | u :: us => follow (post M S u) us

theorem path_iff (S : X → Prop) (us : List (A × O)) (y : X) :
    follow M S us y ↔ ∃ x, S x ∧ walk (edge M) x us y := by
  induction us generalizing S with
  | nil => simp [follow, walk]
  | cons u us ih =>
    rw [follow, ih]
    constructor
    · rintro ⟨z,⟨x,h,e⟩,p⟩
      exact ⟨x,h,z,e,p⟩
    · rintro ⟨x,h,z,e,p⟩
      exact ⟨z,⟨x,h,e⟩,p⟩

abbrev Plan (A O : Type) := List (A × O) → Option A

/-- 从给定的可见前缀开始，在所有实际后继上按同一策略继续，至多 n 步结束。
    none 只接受已有依据的终点。 -/
def obey : Nat → Plan A O → X → Prop
  | 0, π, x => π [] = none ∧ finish x
  | n+1, π, x => (π [] = none ∧ finish x) ∨
      ∃ a, π [] = some a ∧ enabled M finish need x a ∧
        ∀ y, M.step x a y → obey n (fun us => π ((a,M.read y)::us)) y

def viable : Nat → (X → Prop) → Prop
  | 0, S => ∀ x, S x → finish x
  | n+1, S => (∀ x, S x → finish x) ∨
      ∃ a, (∀ x, S x → enabled M finish need x a) ∧
        ∀ o, viable n (post M S (a,o))

/-- 同一可见前缀的全部隐状态先共选一步，只能在看到下一报告后分选。
    空后继组没有义务，非空组不能靠把不可见的状态分开而通过。 -/
theorem policy_iff (n : Nat) (S : X → Prop) :
    (∃ π, ∀ x, S x → obey M finish need n π x) ↔ viable M finish need n S := by
  induction n generalizing S with
  | zero =>
    exact ⟨fun ⟨_,h⟩ x hx => (h x hx).2,
      fun h => ⟨fun _ => none,fun x hx => ⟨rfl,h x hx⟩⟩⟩
  | succ n ih =>
    rw [viable]
    constructor
    · rintro ⟨π,h⟩
      cases p : π [] with
      | none =>
        left
        exact fun x hx => by simpa [obey,p] using h x hx
      | some a =>
        have step (x) (hx : S x) : enabled M finish need x a ∧
            ∀ y, M.step x a y →
              obey M finish need n (fun us => π ((a,M.read y)::us)) y := by
          simpa [obey,p] using h x hx
        refine .inr ⟨a,fun x hx => (step x hx).1,fun o => (ih _).mp ?_⟩
        refine ⟨fun us => π ((a,o)::us),?_⟩
        rintro y ⟨x,hx,e,rfl⟩
        exact (step x hx).2 y e
    · rintro (h|⟨a,g,h⟩)
      · exact ⟨fun _ => none,fun x hx => .inl ⟨rfl,h x hx⟩⟩
      · obtain ⟨κ,k⟩ := (Core.fixed (fun o (π : Plan A O) =>
          ∀ y, post M S (a,o) y → obey M finish need n π y)).mpr
          (fun o => (ih _).mpr (h o))
        let π : Plan A O := fun
          | [] => some a
          | (_,o)::us => κ o us
        exact ⟨π,fun x hx => .inr ⟨a,rfl,g x hx,
          fun y e => k (M.read y) y ⟨x,hx,e,rfl⟩⟩⟩

theorem dead_end {S : X → Prop} {x : X} (hx : S x) (pending : ¬ finish x)
    (blocked : ∀ a y, ¬M.step x a y) (n : Nat) : ¬viable M finish need n S := by
  cases n with
  | zero => exact fun h => pending (h x hx)
  | succ n =>
    rintro (h|⟨a,h,_⟩)
    · exact pending (h x hx)
    · obtain ⟨y,e⟩ := (h x hx).2.1
      exact blocked a y e

/-! 《伤寒论》〔152〕与《金匮要略》〔12.22〕的同次复察。
    已给病仍在，两个原条件恰好分割下否。 -/
theorem triggers (s j : Prop) :
    Medication.Triggers none (some true) s j ↔ (s ∧ ¬j) ∨ (¬s ∧ j) := by
  simp [Medication.triggers_iff, MedicalHarness.Global.completes_iff]

/-- true 指已下支，false 指未下支。tag 指所问的要求，允许只读共同的次日要求。
    终点仅表示所问的文献判断已登记。 -/
def review (tag : Bool → A) (seen : Bool → O) : System (Option Bool) A O where
  read x := seen (x.getD false)
  menu x a := ∃ b, x = some b ∧ a = tag b
  step x a y := (∃ b, x = some b ∧ a = tag b) ∧ y = none
  legal _ _ _ h := h.1

def group (seen : Bool → O) (o : O) (x : Option Bool) := ∃ b, x = some b ∧ seen b = o

theorem single_report (tag : Bool → A) (seen : Bool → O) (o : O) :
    (∃ π, ∀ x, group seen o x →
      obey (review tag seen) (· = none) (fun _ _ _ => False) 1 π x) ↔
      ∃ a, ∀ b, seen b = o → a = tag b := by
  rw [policy_iff,viable]
  constructor
  · rintro (h|⟨a,h,_⟩)
    · exact ⟨tag true,fun b hb => by have e := h _ ⟨b,rfl,hb⟩; contradiction⟩
    · refine ⟨a,fun b hb => ?_⟩
      obtain ⟨_,⟨c,e,k⟩,_⟩ := (h _ ⟨b,rfl,hb⟩).2.1
      exact (Option.some.inj e) ▸ k
  · rintro ⟨a,h⟩
    refine .inr ⟨a,?_,?_⟩
    · rintro _ ⟨b,rfl,hb⟩
      exact ⟨by simp,⟨none,⟨b,rfl,h b hb⟩,rfl⟩,fun _ f => f.elim⟩
    · rintro _ _ ⟨_,_,⟨_,e⟩,_⟩
      exact e

theorem dates_iff (tag : Bool → A) (seen : Bool → O) :
    (∀ o, ∃ π, ∀ x, group seen o x →
      obey (review tag seen) (· = none) (fun _ _ _ => False) 1 π x) ↔
      (seen true = seen false → tag true = tag false) := by
  simp only [single_report]
  constructor
  · intro h e
    obtain ⟨a,p⟩ := h (seen false)
    exact (p true e).symm.trans (p false rfl)
  · intro h o
    by_cases e : seen true = o
    · refine ⟨tag true,?_⟩
      rintro (_|_) k
      · exact h (e.trans k.symm)
      · rfl
    · exact ⟨tag false,fun b k => by cases b; exact rfl; exact (e k).elim⟩

theorem branch_gap :
    let M := review id (fun _ => ())
    let works := obey M (· = none) (fun _ _ _ => False) 1
    (∀ b, ∃ π, works π (some b)) ∧ ¬(∃ π, ∀ b, works π (some b)) := by
  intro L works
  constructor
  · intro b
    exact ⟨fun l => if l = [] then some b else none,
      .inr ⟨b,rfl,⟨by simp,⟨none,⟨b,rfl,rfl⟩,rfl⟩,fun _ f => f.elim⟩,
        fun _ e => ⟨by simp,e.2⟩⟩⟩
  · rintro ⟨π,h⟩
    have e := (dates_iff id (fun _ => ())).mp (by
      intro o
      refine ⟨π,?_⟩
      rintro _ ⟨b,rfl,_⟩
      exact h b) rfl
    contradiction

open MedicalHarness.Studies

/-- 〔100〕的两条旧分支分别核对，第三条禁例独立。前支已服是本次可核的
    实施史，不能由前支的建议自动取得。 -/
theorem course100 (cold rough stringy taken persists vomiter : Bool) :
    let fires := fun (r : SHCore.Branch) (e : List Bool) =>
      SHCore.fires r fun i j => e[i]?.getD false && j == 0
    SH06C.readings[44].claim = "先小建中" ∧
    SH06C.readings[45].claim = "小柴胡汤" ∧
    SH06C.readings[46].claim = "不可用建中汤" ∧
    (fires SH06C.readings[44] [cold,rough,stringy] ↔ cold ∧ rough ∧ stringy) ∧
    (fires SH06C.readings[45] [taken,persists] ↔ taken ∧ persists) ∧
    (fires SH06C.readings[46] [vomiter] ↔ vomiter) := by
  cases cold <;> cases rough <;> cases stringy <;> cases taken <;> cases persists <;>
    cases vomiter <;> decide

end MedicalHarness.Application.Policy
