import MedicalHarness.Research
import MedicalHarness.Studies.WBCore

namespace MedicalHarness.Studies.WB02L
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.WBCore

def paths : List Path := [
  ⟨956, ["燥伤胃阴"], ["五汁饮","玉竹麦门冬汤"]⟩,
  ⟨960, ["玉竹麦门冬汤","土虚"], ["加生扁豆"]⟩,
  ⟨960, ["玉竹麦门冬汤","气虚"], ["加人参"]⟩,
  ⟨961, ["胃液干燥","外感已净"], ["牛乳饮"]⟩,
  ⟨965, ["牛乳饮","甚"], ["日再服"]⟩,
  ⟨966, ["燥证","气血两燔"], ["玉女煎"]⟩]

theorem checked : valid paths = true := by decide

theorem trials (r : Path) (h : r ∈ paths) :
    answers r r.needs ≠ [] ∧ ∀ x ∈ r.needs, answers r (r.needs.filter (· != x)) = [] :=
  trial checked r h

theorem single_options :
    (Realizes paths[0] ["燥伤胃阴"] ["五汁饮"] ∧ "玉竹麦门冬汤" ∉ ["五汁饮"]) ∧
    (Realizes paths[0] ["燥伤胃阴"] ["玉竹麦门冬汤"] ∧ "五汁饮" ∉ ["玉竹麦门冬汤"]) :=
  alternatives (by decide) (by decide) (by decide)

theorem different_basis :
    answers paths[3] ["胃液干燥"] = [] ∧ answers paths[5] ["气血两燔"] = [] ∧
    answers paths[1] ["五汁饮","土虚"] = [] := by decide


def findings : List Finding := [
  { id := "WB02L.branches"
    question := "中焦篇第一百条的两方必须合用吗？"
    evidence := [
      ⟨"WB02L", 956, "一〇〇、燥傷胃陰，五汁飲主之，玉竹麥門冬湯亦主之。"⟩,
      ⟨"WB02L", 957, "五汁飲（方法並見前）"⟩,
      ⟨"WB02L", 958, "玉竹麥門冬湯（甘寒法）"⟩,
      ⟨"WB02L", 960, "水五杯，煮取二杯，分二次服。土虛者，加生扁豆。氣虛者，加人參。"⟩,
      ⟨"WB02L", 961, "一〇一、胃液乾燥，外感已淨者，牛乳飲之。"⟩,
      ⟨"WB02L", 964, "牛乳（杯）"⟩,
      ⟨"WB02L", 965, "重湯燉熟，頓服之，甚者日再服。"⟩,
      ⟨"WB02L", 966, "一〇二、燥證氣血兩燔者，玉女煎主之。"⟩,
      ⟨"WB02L", 967, "玉女煎（方見上焦篇）"⟩]
    premises := [
      "依整理记录保留一〇〇、一〇一、一〇二。亦主之作可择另一方，未规定禁合用。",
      "五汁饮方见前，玉女煎回引上焦，回指不移植原证。牛乳原量仅记杯，不补数字。"]
    result := "两方各单取一方均满足第一百条，故合用并非必要。土虚加味只列在玉竹麦门冬汤下。后两条分别需要外感已净、燥证等条件。"
    status := .refuted
    proofs := [``checked, ``trials, ``answers_iff, ``single_options, ``different_basis]
    data := describeAll paths }]

end MedicalHarness.Studies.WB02L
