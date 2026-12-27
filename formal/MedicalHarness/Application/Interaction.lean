import MedicalHarness.Application.Composition
import MedicalHarness.Unified.Core

/-! 在固定病机、制法与时相下，药位有取和不取两值。逐目标及整方条件均可使用
    同一差分。系数只重建所给关系，不能从交互阶数读出实际药效强度。 -/
namespace MedicalHarness.Application.Interaction
open MedicalHarness.Unified

def Cube : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Cube n

/-- 以子集为下标。低支系数不含首位，高支系数须乘首位。 -/
def applyTerms : (n : Nat) → (Cube n → Int) → Cube n → Int
  | 0,c,_ => c ()
  | n+1,c,(k,x) =>
      let a := applyTerms n (fun s => c (false,s)) x
      let b := applyTerms n (fun s => c (true,s)) x
      if k then a + b else a

def differences : (n : Nat) → (Cube n → Int) → Cube n → Int
  | 0,f,_ => f ()
  | n+1,f,(k,x) =>
      if k then differences n (fun s => f (true,s) - f (false,s)) x
      else differences n (fun s => f (false,s)) x

theorem reconstruction (n : Nat) (f : Cube n → Int) : applyTerms n (differences n f) = f := by
  induction n with
  | zero => funext x; change Unit at x; cases x; rfl
  | succ n ih =>
    funext v
    change Bool × Cube n at v
    obtain ⟨k,x⟩ := v
    cases k
    · exact congrFun (ih (fun s => f (false,s))) x
    · change applyTerms n (differences n (fun s => f (false,s))) x +
        applyTerms n (differences n (fun s => f (true,s) - f (false,s))) x = _
      rw [ih,ih]
      omega

theorem coefficients (n : Nat) (c : Cube n → Int) : differences n (applyTerms n c) = c := by
  induction n with
  | zero => funext x; change Unit at x; cases x; rfl
  | succ n ih =>
    funext v
    change Bool × Cube n at v
    obtain ⟨k,x⟩ := v
    cases k
    · exact congrFun (ih (fun s => c (false,s))) x
    · have e : (fun s => applyTerms (n+1) c (true,s) - applyTerms (n+1) c (false,s)) =
          applyTerms n (fun t => c (true,t)) := by
        funext s
        simp [applyTerms]
        omega
      change differences n (fun s => applyTerms (n+1) c (true,s) -
        applyTerms (n+1) c (false,s)) x = _
      rw [e,ih]

/-- 不限交互阶数时，缺少任一角点就不能唯一恢复系数。 -/
theorem identifiable (n : Nat) (domain : Cube n → Prop) :
    Core.Determines (fun _ : Cube n → Int => True)
      (fun f (s : {s // domain s}) => f s.val) (differences n) ↔
    ∀ s, domain s := by
  classical
  constructor
  · intro h i
    apply Classical.byContradiction
    intro missing
    let a := fun _ : Cube n => (0:Int)
    let b := fun j : Cube n => if j = i then (1:Int) else 0
    have same := h a b trivial trivial (by
      funext s
      have ne : s.val ≠ i := fun e => missing (e ▸ s.property)
      simp [a,b,ne])
    have e := congrArg (applyTerms n) same
    rw [reconstruction,reconstruction] at e
    have bad := congrFun e i
    simp [a,b] at bad
  · intro all a b _ _ e
    have eq : a = b := funext fun x => congrFun e ⟨x,all x⟩
    rw [eq]

end MedicalHarness.Application.Interaction
