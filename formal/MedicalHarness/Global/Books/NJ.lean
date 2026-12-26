import MedicalHarness.Global.Books.NJ.Original
import MedicalHarness.Global.Books.NJ.Routes
import MedicalHarness.Studies.NJReading
import MedicalHarness.Studies.NJ16
import MedicalHarness.Studies.NJ30
import MedicalHarness.Studies.NJ77
import MedicalHarness.Studies.X15

/-! 《难经》五十八难的并列、脉候解释和七十七难的预期。
读法对所有病例固定。引入脉候证据后，分类的可行范围须能双向投影。 -/
namespace MedicalHarness.Global.Books.NJ
open MedicalHarness.Studies MedicalHarness.Studies.NJCore

/-- 句读与湿温脉的异文是两个选择。伤寒分称才可进入该脉候表。 -/
def pulseTable (adopt : Bool) := if adopt then NJReading.adoptedPulses else NJ57.pulses

def inputs (adopt alt : Bool) (k : String) : Terms :=
  if k = "湿温" then [k, if alt then "异读" else "正文"]
  else if k = "温病" ∧ !adopt then [k,"据底本断句"]
  else if k = "伤寒" then ["伤寒分称"] else [k]

def outputs (adopt alt : Bool) (k : String) :=
  applyTable (pulseTable adopt) (inputs adopt alt k)

theorem selected (adopt alt : Bool) :
    outputs adopt alt "湿温" = ["阳弱","阴小急",if alt then "阳浮" else "阳濡"] ∧
    outputs adopt alt "热病" =
      (if adopt then ["阴阳俱浮","浮之滑","沉之散涩"] else ["阴阳俱浮"]) ∧
    outputs adopt alt "温病" = (if adopt then [] else ["浮之滑","沉之散涩"]) ∧
    outputs adopt alt "伤寒" = ["阴阳俱盛紧涩"] ∧
    outputs adopt alt "伤寒总称" = [] := by
  cases adopt <;> cases alt <;> decide

/-- 一名患者可以有多个类别给出的证据。这里只界定表内依据，不把表外脉候判作不存在。 -/
def reports (adopt alt : Bool) (t : Conflict.Taxonomy) (i : Nat) (y : String) :=
  ∃ k ∈ NJ57.kinds, t.1 k i ∧ y ∈ outputs adopt alt k

def satisfies (adopt alt : Bool) (t : Conflict.Taxonomy) (p : Nat → String → Prop) :=
  ∀ i y, p i y ↔ ∃ k ∈ NJ57.kinds, t.1 k i ∧
    Supported (pulseTable adopt) (inputs adopt alt k) y

theorem extension (adopt alt : Bool) (t : Conflict.Taxonomy) :
    satisfies adopt alt t (reports adopt alt t) := by
  intro i y
  simp only [reports,outputs,exact_inputs]

theorem reachable (adopt alt : Bool) (t : Conflict.Taxonomy) (h : Conflict.inhabitedTables t)
    (p : Nat → String → Prop) (hp : satisfies adopt alt t p) (k : String) (hk : k ∈ NJ57.kinds) :
    ∃ i, t.1 k i ∧ ∀ y ∈ outputs adopt alt k, p i y := by
  obtain ⟨i,hi⟩ := h.1 k hk
  exact ⟨i,hi,fun y hy => (hp i y).mpr ⟨k,hk,hi,(exact_inputs _ _ _).mp hy⟩⟩

/-- 允许五类交叠。加入整张脉候表后，三项假设仍同时启用才冲突。 -/
theorem joint_iff (adopt alt : Bool) (keep : Conflict.Membership → Prop) :
    (∃ t p, Conflict.inhabitedTables t ∧ satisfies adopt alt t p ∧
        ∀ k, keep k → Conflict.correspondence t k) ↔ ∃ k, ¬keep k := by
  rw [← Conflict.proper_iff Conflict.taxonomy_core]
  constructor
  · rintro ⟨t,_,h,_,links⟩
    exact ⟨t,h,links⟩
  · rintro ⟨t,h,links⟩
    exact ⟨t,_,h,extension _ _ t,links⟩

/-- 脉候的共同依据不会迫使同一病例把「濡」和「浮」两个备选同时纳入。 -/
theorem alternatives (adopt alt : Bool) :
    let t : Conflict.Taxonomy := (X04.split, X04.allAt 1)
    Conflict.inhabitedTables t ∧
    reports adopt alt t 1 (if alt then "阳浮" else "阳濡") ∧
    ¬reports adopt alt t 1 (if alt then "阳濡" else "阳浮") := by
  refine ⟨⟨X04.members.1,X04.members.2.2 1⟩,⟨"湿温",by decide,rfl,?_⟩,?_⟩
  · rw [(selected adopt alt).1]
    simp
  · rintro ⟨k,_,hi,bad⟩
    have eq : k = "湿温" := by
      change X04.split k 1 at hi
      by_cases h : k = "湿温"
      · exact h
      · simp [X04.split,h] at hi
    subst k
    rw [(selected adopt alt).1] at bad
    cases alt <;> simp at bad

/-- 固定全书同一次肝重选择，肝及五脏和数同向变化；同一预期能容纳不同未来。
不能从预见传脾反推肝重，或用重量选择消去七十七难的任一未来。 -/
def weights (four : Bool) := NJ42.weights (if four then 4 else 2)

theorem liver_models (four later : Bool) :
    (weights four).sum = (if four then 183 else 151) ∧
    MedicalHarness.Prevention.Nanjing (NJ77.course later) true 1 MedicalHarness.Prevention.nan ∧
    ((NJ77.course later).ill true .spleen 2 ↔ later = true) := by
  obtain ⟨n,_,_,eq⟩ := NJ77.encoded later
  exact ⟨by cases four <;> decide,n,eq⟩

/-- 两书量纲相同且按器官归并时，分项相等迫使《难经》小肠余分读十六格。
这一读法与给定两种正文总量均不能精确相加。 -/
theorem shared_amount (k : Nat) :
    X15.regroup = NJ42.capacities k ↔ k = 16 := by
  rw [X15.same_parts.1]
  simp [NJ42.capacities]
  omega

theorem joint_gap {a b : Nat} (h : X15.regroup = NJ42.capacities a) (hb : X15.allowed b) :
    (NJ42.capacities a).sum ≠ NJ42.stated b := by
  rw [(shared_amount _).mp h]
  exact X15.no_pair (.inr rfl) hb

/-- 十六难的五例在同一次诊察中比较有是与无是。缺证和反证有不同作用。 -/
def coherent (seen denied : Terms) := ∀ x ∈ seen, x ∉ denied

theorem pulse_yes (pulse : String) (signs seen denied : Terms) :
    NJ16.verdict (pulse :: signs) seen denied = some true ↔
      pulse ∈ seen ∧ signs ⊆ seen := by
  unfold NJ16.verdict
  simp [List.cons_subset]

theorem pulse_no {pulse symptom : String} {signs seen denied : Terms}
    (ok : coherent seen denied) (required : symptom ∈ signs) :
    NJ16.verdict (pulse :: signs) seen denied = some false ↔
      pulse ∈ seen ∧ signs ⊆ denied := by
  have disjoint : signs ⊆ seen → ¬signs ⊆ denied :=
    fun pos neg => ok _ (pos required) (neg required)
  simp [NJ16.verdict,List.cons_subset]
  split <;> simp_all

theorem pulse_pending {pulse symptom : String} {signs seen denied : Terms}
    (required : symptom ∈ signs) (a : symptom ∉ seen) (b : symptom ∉ denied) :
    NJ16.verdict (pulse :: signs) seen denied = none := by
  have missing : ¬signs ⊆ seen := fun h => a (h required)
  have unknown : ¬signs ⊆ denied := fun h => b (h required)
  simp [NJ16.verdict,List.cons_subset,missing,unknown]

/-- 计量按每合二十四格，三合另加三合之大半与三合另加一合之大半分列。
只比较后段小肠水量一项；前段和后段的合计要求是额外检验。 -/
def water (original : Bool) (fraction : Nat) :=
  if original then NJMore.sample fraction else NJMore.single fraction

theorem water_matches (original : Bool) {fraction : Nat} (ok : X15.allowed fraction) :
    (NJ42.capacities fraction)[1]? = some (NJMore.grain + water original fraction) ↔
      original = false := by
  rcases ok with rfl | rfl <;> cases original <;> decide

theorem selected_water : water true 16 = 65*24 ∧ water false 16 = 63*24+16 ∧
    water true 16 = water false 16 + 32 := by decide

/-- 三十五难「非也」作用于五腑皆清净的全称句。它只要求一个反例，
不能推出各腑都不清净。这里的职名不代替该腑的其他属性。 -/
theorem not_all_iff {α : Type} (xs : List α) (p : α → Prop) :
    (¬∀ x ∈ xs, p x) ↔ ∃ x ∈ xs, ¬p x := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro none
    exact h (fun x hx => Classical.byContradiction fun bad => none ⟨x,hx,bad⟩)
  · rintro ⟨x,hx,bad⟩ all
    exact bad (all x hx)

def offices := NJ30.offices.take 5
def clearOffice (name : String) := "清净" ∈ applyTable offices [name]

theorem both_roles :
    "胆" ∈ offices.flatMap Prod.fst ∧ clearOffice "胆" ∧
    "胃" ∈ offices.flatMap Prod.fst ∧ ¬clearOffice "胃" ∧
    ¬(∀ x ∈ offices.flatMap Prod.fst, clearOffice x) := by
  have stomach : ¬clearOffice "胃" := by unfold clearOffice; decide
  exact ⟨by decide,by unfold clearOffice; decide,by decide,stomach,
    (not_all_iff _ _).mpr ⟨"胃",by decide,stomach⟩⟩

end MedicalHarness.Global.Books.NJ
