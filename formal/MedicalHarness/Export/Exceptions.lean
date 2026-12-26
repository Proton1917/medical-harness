import MedicalHarness.Exceptions
import MedicalHarness.Export.Json
import MedicalHarness.Display

namespace MedicalHarness.Export.Exceptions
open MedicalHarness.Exceptions Json

def title : Kind → String
  | .windWarmth => "風溫"
  | .warmHeat => "溫熱"
  | .epidemic => "溫疫"
  | .toxicWarmth => "溫毒"
  | .summerHeat => "暑溫"
  | .dampWarmth => "濕溫"
  | .autumnDryness => "秋燥"
  | .winterWarmth => "冬溫"
  | .warmMalaria => "溫瘧"

private def mentionName : Mention → String
  | .included => "included"
  | .excluded => "excluded"
  | .silent => "unmentioned"

private def kindRow (k : Kind) : Json :=
  obj [("name", str (Display.simplified (title k))), ("original_name",str (title k)),
    ("mention", str (mentionName (text k))),
    ("in_scope", optional flag (statedScope k))]

private def formulaName : Formula → String
  | .guizhi => "桂枝湯"
  | .yinqiao => "銀翹散"

/-- 只记原句的条件、方名、修饰语。初起是否兼及两支另在 trials 比较。 -/
private def branch (f : Formula) (condition : String) (qualifier : Option String) : Json :=
  obj [("source", str "wb4"), ("condition", str condition),
    ("qualifier", optional str qualifier), ("formula", str (Display.simplified (formulaName f))),
    ("original_formula",str (formulaName f)), ("action", str "主之")]

private def test (p : Prop) (inst : Decidable p := by
    dsimp only [ByFourth, Indication, extend, earlyCold, earlyHeat, lateHeat,
      allowAll, barExcluded, abstain]
    infer_instance) : Json := flag (@decide p inst)

/-- 仅当第四条沉默时才试三种补法。其他类不受补值影响。 -/
private def trials (k : Kind) : List Json :=
  let choices := if text k == .silent then
    [Mention.included, .excluded, .silent] else [.silent]
  choices.flatMap fun c => [Timing.firstOnly, .both].map fun mode =>
    obj [("name", str (Display.simplified (title k))),
      ("completion", if text k != .silent then null else
        str (if c == .silent then "neither" else mentionName c)),
      ("initial_for_both", flag (decide (mode = .both))),
      ("applies", test ((extend c).applies k)), ("excludes", test ((extend c).excludes k)),
      ("early_cold_guizhi", test (ByFourth (extend c) mode k earlyCold .guizhi)),
      ("early_heat_yinqiao", test (ByFourth (extend c) mode k earlyHeat .yinqiao)),
      ("late_heat_yinqiao", test (ByFourth (extend c) mode k lateHeat .yinqiao)),
      ("no_thirst_yinqiao", test (ByFourth (extend c) mode k
        { earlyHeat with thirst := False } .yinqiao))]

private def signs (id : String) (x : Signs)
    (dt : Decidable x.taiyin := by dsimp only [earlyCold,earlyHeat,lateHeat]; infer_instance)
    (di : Decidable x.initial := by dsimp only [earlyCold,earlyHeat,lateHeat]; infer_instance)
    (dw : Decidable x.windCold := by dsimp only [earlyCold,earlyHeat,lateHeat]; infer_instance)
    (dh : Decidable x.heatOnly := by dsimp only [earlyCold,earlyHeat,lateHeat]; infer_instance)
    (dc : Decidable x.chills := by dsimp only [earlyCold,earlyHeat,lateHeat]; infer_instance)
    (dr : Decidable x.thirst := by dsimp only [earlyCold,earlyHeat,lateHeat]; infer_instance) : Json :=
  obj [("id", str id), ("taiyin", flag (decide x.taiyin)), ("initial", flag (decide x.initial)),
    ("wind_cold", flag (decide x.windCold)), ("heat_only", flag (decide x.heatOnly)),
    ("chills", flag (decide x.chills)), ("thirst", flag (decide x.thirst))]

/-- 同一病类、同一症候、同一动作，变动的只有许可与禁止所用的模型。 -/
private def policies (k : Kind) : Json :=
  obj [("name", str (Display.simplified (title k))), ("signs", str "early_cold"), ("formula", str "桂枝汤"),
    ("allowAll", obj [("permits", test (allowAll.permits k earlyCold .guizhi)),
      ("forbids", test (allowAll.forbids k earlyCold .guizhi))]),
    ("barExcluded", obj [
      ("permits", test ((barExcluded (extend .silent) .both).permits k earlyCold .guizhi)),
      ("forbids", test ((barExcluded (extend .silent) .both).forbids k earlyCold .guizhi))]),
    ("abstain", obj [
      ("permits", test ((abstain (extend .silent) .both).permits k earlyCold .guizhi)),
      ("forbids", test ((abstain (extend .silent) .both).forbids k earlyCold .guizhi))])]

def data : Json := obj [
  ("sources", strings ["wb1", "wb2", "wb3", "wb4"]),
  ("kinds", rows (roster.map kindRow)),
  ("branches", obj [("guizhi", branch .guizhi "初起惡風寒者" none),
    ("yinqiao", branch .yinqiao "但熱不惡寒而渴者" (some "辛涼平劑"))]),
  ("assumptions", array [
    assumption "initial_for_both" ["wb4"] "初起也修饰第二支",
    assumption "wind_implies_chills" ["wb3","wb4"] "恶风寒蕴含恶寒",
    assumption "license" ["wb4"] "主之提供许可的依据",
    assumption "only_basis" ["wb4"] "补入许可只能来自本条的限制",
    assumption "complete" ["wb4"] "补入许可与禁止至少有一项成立的限制"]),
  ("sign_models", rows [signs "early_cold" earlyCold, signs "early_heat" earlyHeat,
    signs "late_heat" lateHeat, signs "no_thirst" { earlyHeat with thirst := False }]),
  ("trials", rows (roster.flatMap trials)),
  ("policy_models", rows ((roster.filter (fun k => decide (text k = .excluded))).map policies)),
  ("proofs", proofs [``all_nine, ``fourth_lists, ``stated_scope_iff, ``autumn_models, ``excluded_cannot_trigger,
    ``thirst_changes_result, ``timing_changes_result, ``incompatible_branches,
    ``without_symptom_link, ``excluded_policy_models, ``excluded_ban_with_extra_rules, ``closed_model])]

end MedicalHarness.Export.Exceptions
