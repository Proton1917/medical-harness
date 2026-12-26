import MedicalHarness.Yangming
import MedicalHarness.Export.Json

/-! 对已经用作证明见证的模型直接求值，同时枚举一点上的八种赋值。 -/
namespace MedicalHarness.Export.Yangming
open MedicalHarness.Yangming Json

private def point (y z g : Bool) : Terms Bool :=
  ⟨fun _ => y = true, fun _ => z = true, fun _ => g = true⟩

private def result (p : Prop) (inst : Decidable p := by
    dsimp only [GroupA, GroupB, GroupC, GroupD, Classified, Necessary179,
      Necessary180, Sufficient179, Sufficient180, Q, D]
    infer_instance) : Json := flag (@decide p inst)

private def evaluate (id : String) (m : Terms Bool) (single : Bool)
    (dy : DecidablePred m.Y := by intro x; dsimp only [point, modelB, modelD, coincident]; infer_instance)
    (dz : DecidablePred m.Z := by intro x; dsimp only [point, modelB, modelD, coincident]; infer_instance)
    (dg : DecidablePred m.G := by intro x; dsimp only [point, modelB, modelD, coincident]; infer_instance) :
    Json :=
  let state := fun x => obj [("Y", flag (decide (m.Y x))), ("Z", flag (decide (m.Z x))),
    ("G", flag (decide (m.G x)))]
  let input := if single then [("values", state true)] else
    [("id", str id), ("a", state true), ("b", state false)]
  obj (input ++ [
    ("satisfies", obj [("A", result (GroupA m)), ("B", result (GroupB m)),
      ("C", result (GroupC m)), ("D", result (GroupD m))]),
    ("scope_equal", result (Q m)), ("has_difference", result (D m))])

private def group (id : String) (arrows : List String) (evidence : List Lean.Name) : Json :=
  obj [("id", str id), ("requires", strings ("shared_g" :: "ZY" :: arrows)), ("proofs", proofs evidence)]

/-- 分类的量词也对同一组有限模型直接判定。 -/
private def classification {α : Type} (id : String) (m : Terms α) (n : Names α)
    (witness : Lean.Name)
    (inc : Decidable (Included m n) := by
      simp only [Included, Classified, coincident, overlapping, emptyNames, narrow, others,
        partitioned, fourStates, partialNames, Option.forall, Prod.forall]; infer_instance)
    (has : Decidable (InhabitedKinds m n) := by
      simp only [InhabitedKinds, coincident, overlapping, emptyNames, narrow, others,
        partitioned, fourStates, partialNames, Option.exists, Prod.exists]; infer_instance)
    (apart : Decidable (Exclusive m n) := by
      simp only [Exclusive, coincident, overlapping, emptyNames, narrow, others,
        partitioned, fourStates, partialNames, Option.forall, Prod.forall]; infer_instance)
    (cover : Decidable (Exhaustive m n) := by
      simp only [Exhaustive, coincident, overlapping, emptyNames, narrow, others,
        partitioned, fourStates, partialNames, Option.forall, Prod.forall]; infer_instance)
    (diff : Decidable (D m) := by
      simp only [D, coincident, narrow, partitioned, fourStates, Option.exists, Prod.exists]
      infer_instance) : Json :=
  obj [("id", str id), ("included", flag (decide (Included m n))),
    ("all_inhabited", flag (decide (InhabitedKinds m n))),
    ("exclusive", flag (decide (Exclusive m n))), ("exhaustive", flag (decide (Exhaustive m n))),
    ("has_difference", flag (decide (D m))), ("proofs", proofs [witness])]

def data : Json :=
  let bits := [false, true]
  let table := bits.flatMap fun y => bits.flatMap fun z => bits.map fun g =>
    evaluate "" (point y z g) true
  obj [
    ("sources", strings ["sh179", "sh180", "sh181", "sh182", "sh183", "sh184", "sh185"]),
    ("predicates", obj [("Y", str "阳明病"), ("Z", str "正阳阳明"), ("G", str "胃家实")]),
    ("original_predicates", obj [("Y", str "陽明病"), ("Z", str "正陽陽明"), ("G", str "胃家實")]),
    ("assumptions", array [
      assumption "shared_g" ["sh179", "sh180"] "两处胃家实指同一谓词",
      assumption "ZY" ["sh179"] "正阳阳明归入阳明病",
      assumption "ZG" ["sh179"] "正阳阳明蕴含胃家实",
      assumption "GZ" ["sh179"] "胃家实蕴含正阳阳明",
      assumption "YG" ["sh180"] "阳明病蕴含胃家实",
      assumption "GY" ["sh180"] "胃家实蕴含阳明病"]),
    ("groups", rows [
      group "A" ["ZG", "GZ", "YG", "GY"] [``groupA_scope, ``groupA_model, ``groupA_conflict],
      group "B" ["ZG", "YG", "GY"] [``groupB_model, ``other_groups_coincident, ``groupB_witness_g],
      group "C" ["ZG", "GZ", "YG"] [``groupC_scope, ``other_groups_coincident],
      group "D" ["ZG", "GZ", "GY"] [``groupD_model, ``other_groups_coincident, ``groupD_witness_not_g]]),
    ("one_state_table", rows table),
    ("models", rows [evaluate "coincident" coincident false,
      evaluate "modelB" modelB false, evaluate "modelD" modelD false]),
    ("classification_models", rows [
      classification "overlap" coincident overlapping ``overlap_model,
      classification "empty_others" coincident emptyNames ``empty_others_model,
      classification "partition" partitioned others ``partition_model,
      classification "outside" narrow others ``outside_model,
      classification "nonexhaustive" fourStates partialNames ``nonexhaustive_model]),
    ("proofs", proofs [``scope_of_directions, ``no_difference, ``groupC_without_classification,
      ``separate_senses, ``one_distinct_kind, ``distinct_kinds, ``groupA_distinct_conflict])]

end MedicalHarness.Export.Yangming
