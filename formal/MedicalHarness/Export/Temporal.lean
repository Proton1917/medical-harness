import MedicalHarness.Temporal
import MedicalHarness.Export.Json

namespace MedicalHarness.Export.Temporal
open MedicalHarness.Temporal Json

/-- 仅标注该短句的明文。空值保留未提到的症状。 -/
private def observation (source phase basis phrase : String)
    (chills fever bodyHeat sweat heatAversion : Option Bool) : Json :=
  obj [("source", str source), ("phase", str phase), ("basis", str basis), ("phrase", str phrase),
    ("chills", optional flag chills), ("fever", optional flag fever),
    ("body_heat", optional flag bodyHeat), ("sweat", optional flag sweat),
    ("averse_heat", optional flag heatAversion)]

private def bit (p : Prop) (inst : Decidable p := by
    dsimp only [StaticAt, ExteriorAt, Change, course, lateOnly, parallelCourses]
    infer_instance) : Bool := @decide p inst

/-- lateOnly 只更新阳明归属，两个例子的症状取自同一条病程。 -/
private def day (late : Bool) (t : Nat) : Json :=
  let y := if late then bit ((lateOnly 1 2).yangming () t) else bit ((course 1 2).yangming () t)
  let staticOK := if late then bit (StaticAt (lateOnly 1 2) () t) else bit (StaticAt (course 1 2) () t)
  let stageOK := if late then bit (ExteriorAt (lateOnly 1 2) () t) else bit (ExteriorAt (course 1 2) () t)
  obj [("day", num t), ("yangming", flag y), ("exterior", flag (bit ((course 1 2).exterior () t))),
    ("chills", flag (bit ((course 1 2).chills () t))), ("fever", flag (bit ((course 1 2).fever () t))),
    ("body_heat", flag (bit ((course 1 2).bodyHeat () t))), ("sweat", flag (bit ((course 1 2).sweat () t))),
    ("averse_heat", flag (bit ((course 1 2).averseHeat () t))),
    ("static_conflict", flag (!staticOK)), ("exterior_rule_holds", flag stageOK)]

def data : Json := obj [
  ("sources", strings ["sh182", "sh183", "sh184"]),
  ("observations", rows [
    observation "sh182" "exterior" "stated" "身熱，汗自出，不惡寒，反惡熱也" false none true true true,
    observation "sh183" "day_1" "stated" "不發熱而惡寒" true false none none none,
    observation "sh183" "after_cessation" "forecast" "惡寒將自罷，即自汗出而惡熱也" false none none true true,
    observation "sh184" "onset" "stated" "始雖惡寒" true none none none none,
    observation "sh184" "day_2" "cessation" "二日自止" false none none none none]),
  ("assumptions", array [
    assumption "static" ["sh182"] "把不恶寒扩到所有阳明时点",
    assumption "exterior" ["sh182"] "只在阳明外证阶段要求四项并见",
    assumption "course" ["sh183", "sh184"] "第一日也归入阳明，第二日进入外证阶段",
    assumption "lateOnly" ["sh184"] "只把第二日归入阳明"]),
  ("models", rows [
    obj [("id", str "course"), ("days", array ([1, 2].map (day false))),
      ("proofs", proofs [``two_day_model, ``two_day_static_conflict])],
    obj [("id", str "lateOnly"), ("days", array ([1, 2].map (day true))),
      ("proofs", proofs [``late_only_model])]]),
  ("same_day_comparison", obj [("day", num 1),
    ("first_course_chills", flag (bit (parallelCourses.chills true 1))),
    ("second_course_chills", flag (bit (parallelCourses.chills false 1))),
    ("same_course_change", flag (bit (Change (course 1 2) () 1 1)))]),
  ("proofs", proofs [``static_conflict, ``exterior_excludes_onset, ``same_time_impossible,
    ``ordered_model, ``change_possible_iff, ``different_courses])]

end MedicalHarness.Export.Temporal
