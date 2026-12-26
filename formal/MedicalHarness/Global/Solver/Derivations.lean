import MedicalHarness.Global.Solver.Provenance
import MedicalHarness.Global.Solver.Options

/-! 给定全表和固定解释，求同一输入能同时推出一组目标的所有极小依据。
    上界包含的只是候选。另查原输入相容、推导正确和撤一项后不再强制。 -/
namespace MedicalHarness.Global.Solver.Derivations
open MedicalHarness.Global.Joint
open MedicalHarness.Global.Solver.Provenance

def trace (rules : Array (Law Int)) (known goals : Bag) : List Nat → Bool
  | [] => goals.all known.contains
  | j::rest => match rules[j]? with
    | some ⟨need,some x⟩ => need.all known.contains && trace rules (x::known) goals rest
    | _ => false

/-- 每一步都由具备前件的实在规则推出，空后件不能作肯定证据。 -/
theorem trace_sound (rules : Array (Law Int)) (known goals : Bag) (path : List Nat)
    (m : Int → Prop) (all : ∀ r ∈ rules, obey m r) (initial : contains m known)
    (proof : trace rules known goals path) : contains m goals := by
  induction path generalizing known with
  | nil => exact fun x hx => initial x (List.contains_iff_mem.mp (List.all_eq_true.mp proof x hx))
  | cons j js ih =>
    rw [trace] at proof
    split at proof
    · rename_i need x h
      rw [Bool.and_eq_true] at proof
      obtain ⟨y,e,hy⟩ := all _ (Array.mem_of_getElem? h)
        (fun v hv => initial v (List.contains_iff_mem.mp (List.all_eq_true.mp proof.1 v hv)))
      have got : m x := Option.some.inj e.symm ▸ hy
      exact ih (x::known) (by simpa [contains] using And.intro got initial) proof.2
    · contradiction

/-- 只回溯与目标相连的前驱。其余规则仍然用于全表相容性检查。 -/
def closed (d : Menu) (e : Evidence) (rules : List (Law Int)) (fixed goals : Bag) :=
  (goals.all e.upper.contains) &&
  (e.upper.keys.all fun x => !d.rows.contains x || sweep d e (some x) [x] []) &&
  (fixed.all fun x => !e.upper.contains x || sweep d e (some x) [] []) &&
  (rules.all fun r => r.gives.all fun x => !e.upper.contains x ||
    (r.needs.all e.upper.contains && sweep d e (some x) [] r.needs)) &&
  sweep d e none [] goals

theorem derived_bound (d : Menu) (e : Evidence) (rules : List (Law Int)) (fixed goals : Bag)
    (ok : closed d e rules fixed goals) (on : Int → Prop) (allowed : Allowed d on)
    (absent : ¬Covered (listed e) on) (x : Int)
    (proof : Derived (· ∈ rules) (fun a => a ∈ fixed ∨ on a) x)
    (inside : x ∈ e.upper) : bounded e on x := by
  simp only [closed,Bool.and_eq_true] at ok
  have applySweep (a : Int) (p b : Bag) (sub : contains on p) (ready : contains (bounded e on) b)
      (pass : sweep d e (some a) p b) : bounded e on a := by
    obtain ⟨v,h,hv⟩ := sweep_sound d e on allowed absent (some a) p b sub ready pass
    exact Option.some.inj h.symm ▸ hv
  induction proof with
  | input a h =>
    rcases h with ha | ha
    · have hit := List.all_eq_true.mp ok.1.1.2 a ha
      apply applySweep a [] [] (by simp [contains]) (by simp [contains])
      simpa [inside] using hit
    · have hit := List.all_eq_true.mp ok.1.1.1.2 a (Std.HashMap.mem_keys.mpr inside)
      apply applySweep a [a] [] (by simpa [contains] using ha) (by simp [contains])
      simpa [allowed.1 a ha] using hit
  | step r a hr head _ ih =>
    have hit := List.all_eq_true.mp ok.1.2 r hr
    have pair : r.needs.all e.upper.contains ∧ sweep d e (some a) [] r.needs := by
      simpa [head,Option.all,inside] using hit
    exact applySweep a [] r.needs (by simp [contains]) (fun y hy =>
      ih y hy (List.all_eq_true.mp pair.1 y hy)) pair.2

theorem upper_complete (d : Menu) (e : Evidence) (rules : List (Law Int)) (fixed goals : Bag)
    (ok : closed d e rules fixed goals) (on : Int → Prop) (allowed : Allowed d on)
    (proof : contains (Derived (· ∈ rules) (fun a => a ∈ fixed ∨ on a)) goals) :
    Covered (listed e) on := by
  apply Classical.byContradiction
  intro absent
  have test := ok
  simp only [closed,Bool.and_eq_true] at test
  obtain ⟨_,bad,_⟩ := sweep_sound d e on allowed absent none [] goals (by simp [contains])
    (fun x hx => derived_bound d e rules fixed goals ok on allowed absent x (proof x hx)
      (List.all_eq_true.mp test.1.1.1.1 x hx)) test.2
  contradiction

def Model (rules : List (Law Int)) (ops : List Options.Choice)
    (given m : Int → Prop) :=
  fits (· ∈ rules) given m ∧ Replay.consistent m ∧ ∀ o ∈ ops, Options.realizes m o

/-- 对非析取候选的目标，无起点的环不能提供依据。由旧闭包扩张出合格模型时，
    新加入的候选不能替代这些目标。前提相容由存在性证明独立保证。 -/
theorem forced_iff (t : Options.Blocks) (rules : List (Law Int)) (ops : List Options.Choice)
    (compatible : Options.compatible t rules ops)
    (attached : ∀ o ∈ ops, o.denial ∈ rules) (given : Int → Prop)
    (clean : ∀ x, given x → -x ∉ t) (goals : Bag) (outside : ∀ a ∈ goals, a ∉ t)
    (live : Possible (Model rules ops given)) :
    Forced (Model rules ops given) (fun m => contains m goals) ↔
      contains (Derived (· ∈ rules) given) goals := by
  constructor
  · intro required
    obtain ⟨v,h,valid,_⟩ := live
    rw [Options.compatible,Bool.and_eq_true] at compatible
    have base := canonical ((Joint.joint_iff _ _).mp ⟨v,h⟩)
    have guard := List.all_eq_true.mp compatible.1
    have typed := List.all_eq_true.mp compatible.2
    have safe : Replay.consistent (Derived (· ∈ rules) given) :=
      fun a ha hn => valid a (least h ha) (least h hn)
    have actual : Model rules ops given
        (Options.extend (· ∈ ops) (Derived (· ∈ rules) given)) :=
      ⟨⟨fun x hx => Or.inl (base.1 x hx),fun r hr => Options.still_obeys typed r
         (guard r hr) (base.2 r hr)⟩,
       Options.still_consistent typed (Options.clean_closure clean guard) safe,
       fun o ho => Options.meets_choice typed o ho (base.2 _ (attached o ho))⟩
    exact fun x hx => Options.unchanged typed (outside x hx) (required.2 _ actual x hx)
  · exact fun proof => ⟨live,fun _ h x hx => least h.1 (proof x hx)⟩

/-- 每次撤去一个条件都给出真正的反模型，不把少给一项直接解释为明示反面。 -/
theorem minimal_inputs (t : Theory (Int → Prop)) (inputs goals : Bag)
    (counter : ∀ a ∈ inputs, ∃ m, t m ∧ contains m (inputs.filter (· != a)) ∧ ¬contains m goals)
    (part : Bag) (sub : part ⊆ inputs)
    (forces : ∀ m, t m → contains m part → contains m goals) :
    inputs ⊆ part := by
  intro a ha
  apply Classical.byContradiction
  intro miss
  obtain ⟨m,h,init,fails⟩ := counter a ha
  apply fails (forces m h ?_)
  intro x hx
  exact init x (List.mem_filter.mpr ⟨sub hx, by
    have ne : x ≠ a := by intro e; exact miss (e ▸ hx)
    simpa using ne⟩)

end MedicalHarness.Global.Solver.Derivations
