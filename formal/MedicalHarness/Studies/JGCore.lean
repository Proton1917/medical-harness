import MedicalHarness.Research

namespace MedicalHarness.Studies.JGCore
open MedicalHarness.Research MedicalHarness.Export

/-- 条文局部的证据集合。原词见引文，键是该语境下的简体短语。
未列入集合只表示没有这项证据。明示的否定有自己的键。
同一判断里的角色、前后次序和部位保留在相应条件中，不在分支之间作同义替换。 -/
abbrev Context := List String

structure Branch where
  source : Quote
  needs : Context
  conclusion : String
  layer : String
  deriving DecidableEq

def Applies (b : Branch) (facts : Context) : Prop := ∀ k ∈ b.needs, k ∈ facts
def check (b : Branch) (facts : Context) := b.needs.all (facts.contains ·)
def select (rules : List Branch) (facts : Context) := rules.filter (check · facts)

theorem exact_check (b : Branch) (x : Context) : check b x = true ↔ Applies b x := by
  simp [check, Applies]

theorem exact_select (rules : List Branch) (facts : Context) (b : Branch) :
    b ∈ select rules facts ↔ b ∈ rules ∧ Applies b facts := by
  simp [select, exact_check]

theorem witness (b : Branch) : Applies b b.needs := fun _ => id

theorem missing {b : Branch} {x : Context} {k : String}
    (need : k ∈ b.needs) (absent : k ∉ x) : ¬Applies b x := fun h => absent (h k need)

/-- 逐项撤去明文条件。只检验这条分支的适用性，不在缺项时推出相反事实。 -/
def without (x : Context) (k : String) := x.filter (· != k)
theorem withdraw (b : Branch) (k : String) (need : k ∈ b.needs) :
    check b (without b.needs k) = false := by
  have no := missing (x := without b.needs k) need (by simp [without])
  exact Bool.eq_false_iff.mpr (fun h => no ((exact_check b _).mp h))

def test (b : Branch) := check b b.needs && b.needs.all (fun k => !check b (without b.needs k))
theorem each_test (b : Branch) : test b = true := by
  simp only [test, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
  exact ⟨(exact_check b _).mpr (witness b), withdraw b⟩

theorem all_tests (rules : List Branch) : rules.all test = true :=
  List.all_eq_true.mpr fun b _ => each_test b

def rowJson (b : Branch) : Json := .obj [
  ("line",.num b.source.line),("layer",.str b.layer),("required",.strings b.needs),
  ("conclusion",.str b.conclusion),("self",.flag (check b b.needs)),
  ("withdraw",.array (b.needs.map fun k => .obj [("omitted",.str k),
    ("triggered",.flag (check b (without b.needs k)))]))]

def traceJson (rules : List Branch) (facts : Context) : Json := .obj [
  ("facts", .strings facts), ("matches",.strings ((select rules facts).map (·.conclusion)))]

def report (rules : List Branch) (cases : List Context) := Json.obj [
  ("branches",.array (rules.map rowJson)), ("comparisons",.array (cases.map (traceJson rules)))]

/-- 仅表示有某条证据支持相应结论，不假设结论为医学事实。 -/
def Supports (rules : List Branch) (x : Context) (y : String) :=
  ∃ b ∈ rules, Applies b x ∧ b.conclusion = y

theorem exact_support (rs : List Branch) (x : Context) (y : String) :
    y ∈ (select rs x).map (·.conclusion) ↔ Supports rs x y := by
  simp only [List.mem_map, exact_select, Supports, and_assoc]

/-- 禁令、实际实施、条件后果。前件成立不保证后件的逆命题。 -/
structure Ban (eligible forbidden done consequence : Prop) : Prop where
  restraint : eligible → forbidden
  effect : eligible → done → consequence

theorem both_histories : Ban True True True True ∧ Ban True True False False :=
  ⟨⟨id,fun _ => id⟩,⟨id,fun _ => id⟩⟩

theorem breach {e f d c : Prop} (r : Ban e f d c) (he : e) (hd : d) : f ∧ c :=
  ⟨r.restraint he,r.effect he hd⟩

end MedicalHarness.Studies.JGCore
