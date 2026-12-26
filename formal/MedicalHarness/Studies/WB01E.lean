import MedicalHarness.Research
import MedicalHarness.Studies.WBCore

namespace MedicalHarness.Studies.WB01E
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.WBCore

def paths : List Path := [
  ⟨268, ["暑兼湿热","偏热"], ["暑温、多手太阴证而宜清"]⟩,
  ⟨268, ["暑兼湿热","偏湿"], ["湿温、多足太阴证而宜温"]⟩,
  ⟨268, ["原称温热平等"], ["两解"]⟩,
  ⟨270, ["长夏受暑","过夏而发"], ["伏暑"]⟩,
  ⟨270, ["伏暑","霜未降发"], ["少轻"]⟩,
  ⟨270, ["伏暑","霜既降发"], ["重"]⟩,
  ⟨270, ["伏暑","冬日发"], ["尤重"]⟩,
  ⟨272, ["头痛","微恶寒","面赤","烦渴","舌白","脉濡而数"], ["太阴伏暑"]⟩,
  ⟨274, ["太阴伏暑","舌白","口渴","无汗"], ["银翘散去牛蒡元参加杏仁滑石"]⟩,
  ⟨276, ["太阴伏暑","舌赤","口渴","无汗"], ["银翘散加生地丹皮赤芍麦冬"]⟩,
  ⟨278, ["太阴伏暑","舌白","口渴","有汗"], ["银翘散去牛蒡子元参芥穗加杏仁石膏黄芩"]⟩,
  ⟨278, ["太阴伏暑","脉洪大","渴甚","汗多"], ["白虎法"]⟩,
  ⟨278, ["太阴伏暑","脉虚大而芤"], ["人参白虎法"]⟩,
  ⟨280, ["太阴伏暑","舌赤","口渴","汗多"], ["加减生脉散"]⟩,
  ⟨283, ["第三十八条方","胸闷"], ["加郁金香豉"]⟩]

theorem checked : valid paths = true := by decide

theorem trials (r : Path) (h : r ∈ paths) :
    answers r r.needs ≠ [] ∧ ∀ x ∈ r.needs, answers r (r.needs.filter (· != x)) = [] :=
  trial checked r h

/-- 季序仅表示先后，一季延迟并非必要。 -/
def delayed (summer onset : Nat) := summer < onset

theorem winter : delayed 1 3 ∧
    answers paths[7] (paths[7].needs ++ ["冬月"]) = ["太阴伏暑"] ∧
    answers paths[7] ["冬月"] = [] := by
  exact ⟨show 1 < 3 by decide, by decide, by decide⟩

theorem after_summer {a b c : Nat} (frost : delayed a b) (later : b ≤ c) :
    delayed a c := Nat.lt_of_lt_of_le frost later

theorem color_change :
    answers paths[8] paths[9].needs = [] ∧ answers paths[9] paths[8].needs = [] ∧
    answers paths[8] paths[8].needs ≠ answers paths[9] paths[9].needs := by decide


def findings : List Finding := [
  { id := "WB01E.branches"
    question := "过夏才发与冬月仍可辨太阴伏暑是否相容？"
    evidence := [
      ⟨"WB01E", 267, "（按暑溫伏暑，名雖異而病實同，治法須前後互參，故中下焦篇不另一門。）"⟩,
      ⟨"WB01E", 268, "三五、暑兼濕熱，偏於暑之熱者為暑溫，多手太陰證而宜清；偏於暑之濕者為濕溫，多足太陰證而宜溫；溫熱平等者兩解之。各宜分曉，不可混也。"⟩,
      ⟨"WB01E", 270, "三六、長夏受暑，過夏而發者，名曰伏暑。霜未降而發者少輕，霜既降而發者則重，冬日發者尤重，子、午、醜、未之年為多也。"⟩,
      ⟨"WB01E", 272, "三七、頭痛微惡寒，面赤煩渴，舌白，脈濡而數者，雖在冬月，猶為太陰伏暑也。"⟩,
      ⟨"WB01E", 274, "三八、太陰伏暑，舌白口渴，無汗者，銀翹散去牛蒡、元參加杏仁、滑石主之。"⟩,
      ⟨"WB01E", 275, "此邪在氣分而表實之證也。"⟩,
      ⟨"WB01E", 276, "三九、太陰伏暑，舌赤口渴，無汗者，銀翹散加生地、丹皮、赤芍、麥冬主之。"⟩,
      ⟨"WB01E", 277, "此邪在血分而表實之證也。"⟩,
      ⟨"WB01E", 278, "四十、太陰伏暑、舌白口渴，有汗，或大汗不止者，銀翹散去牛蒡子、元參、芥穗，加杏仁、石膏、黃芩主之；脈洪大，渴甚汗多者，仍用白虎法；脈虛大而芤者，仍用人參白虎法。"⟩,
      ⟨"WB01E", 279, "此邪在氣分而表虛之證也。"⟩,
      ⟨"WB01E", 280, "四一、太陰伏暑，舌赤口渴汗多，加減生脈散主之。"⟩,
      ⟨"WB01E", 281, "此邪在血分而表虛之證也。"⟩,
      ⟨"WB01E", 283, "即於銀翹散內，去牛蒡子、元參，加杏仁六錢，飛滑石一兩。服如銀翹散法。胸悶加鬱金四錢，香豉四錢；嘔而痰多，加半夏六錢，茯苓六錢：小便短，加薏仁八錢，白通草四錢。"⟩,
      ⟨"WB01E", 292, "四二、伏暑、暑溫、濕溫，證本一源，前後互參，不可偏執。"⟩]
    premises := [
      "长夏受暑与其后发病分时。冬月视为过夏，霜降前后轻重与诊断条件分列。",
      "第三十五条本表保留原称“溫熱平等”。校读采用另一传本“濕熱平等”，指前列暑之湿与热。多见不取全称。汗多、有汗和无汗分开。"]
    result := "长夏后发病的时间条件可延续到冬月。第三十七条给齐症候时冬月仍可成立，冬月本身不足。无汗两支仅换舌色即改变加减。未据同源说作无条件替换。"
    status := .proved
    proofs := [``checked, ``trials, ``answers_iff, ``winter, ``after_summer, ``color_change]
    data := describeAll paths }]

end MedicalHarness.Studies.WB01E
