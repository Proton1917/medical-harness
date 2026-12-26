import MedicalHarness.Studies.X15
import MedicalHarness.Studies.NJMore

/-! 四十二难与平人绝谷的共同数值模型。以二十四分之一合为一格，
质量另以两、铢计。计算的总量和原文所载的总量始终同时保留。 -/
namespace MedicalHarness.Global.Books.NJ.Volumes
open MedicalHarness.Studies

def parts (small : Nat) := [350*24,240*24,63*24+small,100*24,75*24,93*24+3]

def grouped (small : Nat) :=
  [350*24,240*24+(63*24+small),100*24+75*24,93*24+3]

theorem grouping (a : Nat) :
    grouped a = NJ42.capacities a ∧ (parts a).sum = (grouped a).sum := by
  constructor
  · simp [grouped,NJ42.capacities]; omega
  · simp [parts,grouped]; omega

theorem from_both :
    parts 16 = LS30.capacity ∧ grouped 16 = X15.regroup ∧
    (parts 16).sum = 22123 ∧ NJ42.stated 16 = 22120 ∧ NJ42.stated 19 = 22123 := by decide

/-- 分项和总量两处分数分别取值，差距保留方向，避免自然数减法抹掉负差。 -/
theorem residue (a b : Nat) :
    (parts a).sum + b = NJ42.stated b + a + 3 := by
  rw [(grouping a).2,(grouping a).1,NJ42.capacity_gap]
  unfold NJ42.stated
  omega

theorem threshold (a b r : Nat) :
    X15.within (parts a).sum (NJ42.stated b) r ↔
      a+3 ≤ b+r ∧ b ≤ a+3+r := by
  have h := residue a b
  unfold X15.within
  omega

theorem no_fraction_pair {a b : Nat} (small : X15.allowed a) (total : X15.allowed b) :
    (parts a).sum ≠ NJ42.stated b := by
  rw [(grouping a).2,(grouping a).1]
  exact X15.no_pair small total

theorem radius_boundary (a r : Nat) :
    X15.within (parts a).sum (NJ42.stated a) r ↔ 3 ≤ r := by
  rw [threshold]
  omega

/-- 底本重出「三合」的读法与前段不等。只计后段水量，不另加到前段。 -/
theorem water_scope (k : Nat) :
    NJMore.sample k = NJMore.single k + 2*k ∧
    NJMore.single k + 240*24 = 303*24+k := by
  simp [NJMore.sample,NJMore.single,NJMore.rearWater]
  omega

/-- 选择变量不是重量。每种选择把同一个数同时交给肝这一项及五脏合计。 -/
def liver (four : Bool) := if four then 68 else 36
def throat (alternative : Bool) := if alternative then 12 else 10

theorem mass_ledger (four alternative : Bool) :
    NJ42.weights (if four then 4 else 2) = [liver four,12,35,51,17] ∧
    (NJ42.weights (if four then 4 else 2)).sum = liver four + 115 ∧
    (NJ42.organs (throat alternative))[8]?.bind NJ42.Quantity.weightInZhu =
      some (24*throat alternative) ∧
    (NJ42.organs (throat alternative))[7]?.bind NJ42.Quantity.weightInZhu = some (24*10) := by
  cases four <;> cases alternative <;> decide

theorem throat_equal (alternative : Bool) :
    throat alternative = 10 ↔ alternative = false := by cases alternative <;> decide

/-- 共同赋值的结构与正文原数、精确求和两个独立开关。
所选肝重、后段水量、舌和咽门重均固定在同一份赋值里。 -/
structure Assignment where
  components : List Nat
  joined : List Nat
  written : Nat
  calculated : Nat
  rearWater : Nat
  tongueZhu : Nat
  throatZhu : Nat
  liverLiang : Nat
  totalLiang : Nat
  selected : Nat

def fits (original four : Bool) (literal exact : Prop) (m : Assignment) :=
  m.components = LS30.capacity ∧ m.joined = NJ42.capacities 16 ∧
  m.joined = X15.regroup ∧ m.written = NJ42.stated 16 ∧
  m.calculated = m.components.sum ∧ m.calculated = m.joined.sum ∧
  m.calculated = NJ42.stated 19 ∧
  m.rearWater = (if original then NJMore.sample 16 else NJMore.single 16) ∧
  m.tongueZhu = 240 ∧ m.throatZhu = 240 ∧ m.liverLiang = liver four ∧
  m.totalLiang = m.liverLiang + 115 ∧
  (literal → m.selected = m.written) ∧ (exact → m.selected = m.calculated)

def model (original four : Bool) (n : Nat) : Assignment :=
  ⟨parts 16,grouped 16,22120,22123,if original then 1560 else 1528,
    240,240,liver four,liver four+115,n⟩

theorem model_iff (original four : Bool) (literal exact : Prop) (n : Nat) :
    fits original four literal exact (model original four n) ↔
      (literal → n = 22120) ∧ (exact → n = 22123) := by
  cases original <;> simp [fits,model,parts,grouped,LS30.capacity,NJ42.capacities,
    NJ42.stated,NJMore.sample,NJMore.single,NJMore.rearWater,X15.regroup]

theorem common_iff (original four : Bool) (literal exact : Prop) :
    (∃ m, fits original four literal exact m) ↔ ¬(literal ∧ exact) := by
  constructor
  · rintro ⟨m,_,_,_,raw,_,_,computed,_,_,_,_,_,l,e⟩ ⟨hl,he⟩
    have bad : NJ42.stated 16 = NJ42.stated 19 :=
      raw.symm.trans ((l hl).symm.trans ((e he).trans computed))
    exact (by decide : NJ42.stated 16 ≠ NJ42.stated 19) bad
  · intro ok
    by_cases h : literal
    · exact ⟨_,(model_iff original four literal exact 22120).mpr
        ⟨fun _ => rfl,fun e => (ok ⟨h,e⟩).elim⟩⟩
    · exact ⟨_,(model_iff original four literal exact 22123).mpr
        ⟨fun l => (h l).elim,fun _ => rfl⟩⟩

theorem releases (original four : Bool) :
    fits original four False True (model original four 22123) ∧
    fits original four True False (model original four 22120) ∧
    ¬∃ m, fits original four True True m := by
  rw [model_iff, model_iff, common_iff]
  simp

end MedicalHarness.Global.Books.NJ.Volumes
