import MedicalHarness.Prevention
import MedicalHarness.Export.Json
import MedicalHarness.Display

namespace MedicalHarness.Export.Prevention
open MedicalHarness.Prevention Json

/-- 具体模型只含这三个脏腑取值。“其他”容纳肝脾外的部位。 -/
local instance (p : Organ → Prop) [DecidablePred p] : Decidable (∀ o, p o) :=
  decidable_of_iff (p .liver ∧ p .spleen ∧ p .other) <| by
    constructor
    · rintro ⟨l, s, a⟩ o
      cases o
      · exact l
      · exact s
      · exact a
    · exact fun all => ⟨all .liver, all .spleen, all .other⟩

private def target (p : Prop) (inst : Decidable p := by
    dsimp only [Pending]; infer_instance) : Json := flag (@decide p inst)

/-- 与证明共用 Pending 的量词，病种 true 是所防之病，false 表示另一病种。 -/
private def sample (id : String) (h : History Bool) (t : Nat)
    (di : ∀ a o i, Decidable (h.ill a o i) := by
      intros; dsimp only [well,liverOnly,otherIllness,laterEntry]; infer_instance)
    (ds : ∀ a o s i, Decidable (h.enters a o s i) := by
      intros; dsimp only [well,liverOnly,otherIllness,laterEntry]; infer_instance)
    (de : ∀ a src dst i j, Decidable (h.expects a src dst i j) := by
      intros; dsimp only [well,liverOnly,otherIllness,laterEntry]; infer_instance) : Json :=
  obj [("id", str id), ("time", num t),
    ("liver_ill", flag (decide (h.ill true .liver t))),
    ("spleen_ill", flag (decide (h.ill true .spleen t))),
    ("other_disease_in_spleen", flag (decide (h.ill false .spleen t))),
    ("forecast_at_1_for_2", flag (decide (h.expects true .liver .spleen 1 2))),
    ("pending", obj [("whole", target (Pending h t .whole)),
      ("spleen", target (Pending h t (.organ .spleen))),
      ("incoming", target (Pending h t (.incoming true .spleen))),
      ("spleen_onset", target (Pending h t (.phase true .spleen .onset))),
      ("liver_onset", target (Pending h t (.phase true .liver .onset))),
      ("liver_peak", target (Pending h t (.phase true .liver .peak)))])]

private def test (p : Prop) (inst : Decidable p := by
    dsimp only [ScopedLink, Exception, NanAdvice.fortifyQi, nan]; infer_instance) : Json :=
  flag (@decide p inst)

private def advice (id : String) (j : JinAdvice)
    (dt : Decidable j.seasonApplies := by
      dsimp only [ordinary,withhold,distinguish,outsideSeason]; infer_instance)
    (ds : Decidable j.spleenStrong := by
      dsimp only [ordinary,withhold,distinguish,outsideSeason]; infer_instance)
    (dr : Decidable j.resistant := by
      dsimp only [ordinary,withhold,distinguish,outsideSeason]; infer_instance)
    (df : Decidable j.fortify := by
      dsimp only [JinAdvice.fortify,ordinary,withhold,distinguish,outsideSeason]; infer_instance)
    (db : Decidable j.supplement := by
      dsimp only [JinAdvice.supplement,ordinary,withhold,distinguish,outsideSeason]; infer_instance) : Json :=
  obj [("id", str id), ("season_applies", flag (decide j.seasonApplies)),
    ("strong", flag (decide j.spleenStrong)),
    ("resistant", flag (decide j.resistant)), ("exception", test (Exception j)),
    ("nan_fortify_qi", test nan.fortifyQi), ("jin_fortify", flag (decide j.fortify)),
    ("supplement", flag (decide j.supplement)),
    ("link_at_case", test (nan.fortifyQi ↔ j.fortify)),
    ("scoped_link_at_case", test (ScopedLink nan j)),
    ("same_action_at_case", flag (decide (j.fortify ↔ j.supplement)))]

private def step (id source phrase : String) (a : Instruction) (positive : Bool)
    (condition : String) : Json :=
  obj [("id", str id), ("source", str source), ("phrase", str phrase),
    ("action", str (Display.simplified a.verb)), ("original_action",str a.verb), ("site", str (match a.site with
      | .liver => "肝" | .spleen => "脾" | .other => "其他")),
    ("qualifier", optional (fun q => str (Display.simplified q)) a.qualifier), ("positive", flag positive),
    ("condition", str condition)]

private def rankName : Rank → String
  | .upper => "upper"
  | .next => "next"
  | .lower => "lower"

def data : Json := obj [
  ("sources", strings ["sw2", "ls55", "nj77", "jg1.1"]),
  ("book_cases", rows [
    obj [("source", str "sw2"), ("phrase", str "聖人不治已病，治未病"),
      ("proofs", proofs [``suwen_model])],
    obj [("source", str "ls55"), ("phrase", str "上工，刺其未病者也"),
      ("order", strings ["未病", "未盛", "已衰", "方襲", "形之盛", "病之與脈相逆"]),
      ("ranks", obj [("未病", str (rankName (ranks .beforeIllness))),
        ("未盛", str (rankName (ranks .notYetStrong))), ("已衰", str (rankName (ranks .declining))),
        ("方襲", str (rankName (ranks .attacking))), ("形之盛", str (rankName (ranks .full))),
        ("病之與脈相逆", str (rankName (ranks .contrary)))]),
      ("proofs", proofs [``lingshu_model, ``not_yet_strong_is_not_upper])],
    obj [("source", str "nj77"), ("phrase", str "先實其脾氣，無令得受肝之邪"),
      ("proofs", proofs [``nanjing_model])],
    obj [("source", str "jg1.1"), ("phrase", str "當先實脾，四季脾旺不受邪，即勿補之"),
      ("proofs", proofs [``jingui_model])]]),
  ("instructions", rows [
    step "nan_fortify_qi" "nj77" "先實其脾氣" fortifySpleenQi true "見肝之病，則知肝當傳之與脾",
    step "jin_fortify" "jg1.1" "當先實脾" fortifySpleen true "見肝之病，知肝傳脾",
    step "supplement" "jg1.1" "即勿補之" supplementSpleen false "四季脾旺不受邪"]),
  ("assumptions", array [
    assumption "same_case" ["sw2","ls55","nj77","jg1.1"] "同一人、同一时刻、对应的防治目标",
    assumption "forecast" ["nj77","jg1.1"] "预见传脾，实际传变另记",
    assumption "pronoun" ["jg1.1"] "勿补之的之回指脾",
    assumption "season" ["jg1.1"] "四季的适用范围、脾旺和不受邪共同限定例外",
    assumption "link" ["nj77","jg1.1"] "实其脾气对应实脾",
    assumption "scoped_link" ["nj77","jg1.1"] "只在例外之外对应两书建议",
    assumption "same_action" ["jg1.1"] "实脾与补脾为同一操作"]),
  ("models", rows [sample "well" well 1, sample "liverOnly" liverOnly 1,
    sample "liverOnly" liverOnly 2, sample "otherIllness" otherIllness 1,
    sample "laterEntry" laterEntry 1, sample "laterEntry" laterEntry 2]),
  ("advice_models", rows [advice "ordinary" ordinary, advice "withhold" withhold,
    advice "distinguish" distinguish, advice "outsideSeason" outsideSeason]),
  ("proofs", proofs [``liver_and_spared_spleen, ``incoming_not_organ, ``phase_model,
    ``suwen_nanjing_conflict, ``lingshu_jingui_conflict, ``joint_organ_model, ``joint_phase_model,
    ``linked_conflict, ``unrestricted_conflict, ``different_actions_model, ``scoped_same_action_model,
    ``forecast_open, ``instruction_fields, ``season_matters])]

end MedicalHarness.Export.Prevention
