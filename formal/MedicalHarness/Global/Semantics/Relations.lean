import MedicalHarness.Global.Semantics.Scope
import MedicalHarness.Global.Semantics.Judgment
import MedicalHarness.Studies.BCCore
import MedicalHarness.Studies.X15

namespace MedicalHarness.Global
open MedicalHarness.Studies

inductive Domain where
  | kind | organ | site | sign | cause | intervention | prescription | material | preparation
  deriving DecidableEq, Repr

/-- 标识只在已核读的义项及论域中使用。原词、显示名及引文均属外层记录。 -/
structure Concept (d : Domain) where
  key : String
  deriving DecidableEq, Repr

inductive Dimension where
  | count | length | capacity | mass | duration
  deriving DecidableEq, Repr

/-- 单位与量纲都是类型参数。跨单位运算须另给换算。 -/
structure Measure (d : Dimension) (unit : String) where
  amount : Rat
  deriving DecidableEq, Repr

def Measure.plus {d : Dimension} {u : String} (x y : Measure d u) : Measure d u :=
  ⟨x.amount + y.amount⟩

/-- 实例、类别、病程与方药关系。药条复用旧表的主附、部位、制法、角色和条件。 -/
inductive Relation where
  | member (e : Event) (kind : Concept .kind)
  | observed (e : Event) (sign : Concept .sign)
  | located (e : Event) (organ : Concept .organ) (site : Concept .site)
  | caused (e : Event) (cause : Concept .cause)
  | transmitted (fromEvent toEvent : Event) (origin target : Concept .organ)
  | treatment (e : Event) (act : Concept .intervention) (target : Concept .organ)
  | prescribed (e : Event) (rx : Concept .prescription)
  | ingredient (rx : Concept .prescription) (drug : Concept .material) (prep : Concept .preparation)
  | materia (claim : BCCore.Claim)
  | dose {d : Dimension} {u : String} (rx : Concept .prescription)
      (drug : Concept .material) (q : Measure d u)
  deriving DecidableEq

abbrev Judgment := Modal Relation

/-- 在所选范围内单向传递。是否包含实例另由存在量词检查。 -/
def inclusion (events : List Event) (a b : Concept .kind) : Formula Judgment :=
  .all events fun e =>
    .implies (.atom ⟨.actual,.member e a⟩) (.atom ⟨.actual,.member e b⟩)

def inhabitedClass (events : List Event) (k : Concept .kind) : Formula Judgment :=
  .someOf events fun e => .atom ⟨.actual,.member e k⟩

theorem inclusion_reachable (v : Judgment → Bool) (events : List Event) (a b : Concept .kind)
    (rule : (inclusion events a b).compile.eval v = true)
    (instanceA : (inhabitedClass events a).compile.eval v = true) :
    ∃ e ∈ events, v ⟨.actual,.member e a⟩ = true ∧ v ⟨.actual,.member e b⟩ = true := by
  rw [Formula.compile_iff] at rule instanceA
  obtain ⟨e,h,hit⟩ := instanceA
  exact ⟨e,h,hit,rule e h hit⟩

theorem inclusion_one_way (x y : Event) (different : x ≠ y) (a b : Concept .kind)
    (distinct : a ≠ b) :
    ∃ v : Judgment → Bool,
      (inclusion [x,y] a b).compile.eval v = true ∧
      (inhabitedClass [x,y] a).compile.eval v = true ∧
      (inclusion [x,y] b a).compile.eval v = false := by
  let v : Judgment → Bool := fun j =>
    decide (j = ⟨.actual,.member x a⟩ ∨ j = ⟨.actual,.member x b⟩ ∨ j = ⟨.actual,.member y b⟩)
  refine ⟨v,?_,?_,?_⟩ <;>
    simp [← Bool.not_eq_true,Formula.compile_iff,inclusion,inhabitedClass,
      Formula.Holds,reflectVal,v,different,Ne.symm different,distinct,Ne.symm distinct]

/-- 沿用 X15 的容量假设，每合二十四格，仅在此题作此换算。 -/
def capacity (ticks : Nat) : Measure .capacity "合" := ⟨(ticks : Rat) / 24⟩

theorem capacity_example :
    capacity (NJ42.capacities 16).sum = capacity LS30.capacity.sum ∧
    capacity LS30.capacity.sum = (capacity (NJ42.stated 16)).plus ⟨1/8⟩ := by
  rw [X15.common_gap.1]
  decide +kernel

end MedicalHarness.Global
