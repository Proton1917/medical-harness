import MedicalHarness.Research
import MedicalHarness.Studies.WBCore
import MedicalHarness.Exceptions

namespace MedicalHarness.Studies.WB01G
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.WBCore
open MedicalHarness.Exceptions

def paths : List Path := [
  ⟨334, ["骨节疼烦","时呕","脉如平","但热不寒"], ["温疟、白虎加桂枝汤"]⟩,
  ⟨338, ["白虎加桂枝汤","不知"], ["再服"]⟩,
  ⟨338, ["白虎加桂枝汤","知后"], ["仍服一剂、中病即已"]⟩,
  ⟨339, ["但热不寒","舌干","口渴"], ["瘅疟、五汁饮"]⟩,
  ⟨339, ["微寒多热","舌干","口渴"], ["瘅疟、五汁饮"]⟩,
  ⟨342, ["五汁饮","欲清表热"], ["加竹叶连翘"]⟩,
  ⟨342, ["五汁饮","欲泻阳明独胜之热保肺化源"], ["加知母"]⟩,
  ⟨343, ["舌白渴饮","咳嗽频仍","寒从背起","伏暑所致"], ["肺疟、杏仁汤"]⟩,
  ⟨344, ["肺疟"], ["忌俗例小柴胡汤"]⟩,
  ⟨348, ["热多昏狂","谵语烦渴","舌赤中黄","脉弱而数"], ["心疟、加减银翘散"]⟩,
  ⟨348, ["心疟","兼秽","舌浊","口气重"], ["安宫牛黄丸"]⟩]

theorem checked : valid paths = true := by decide

theorem trials (r : Path) (h : r ∈ paths) :
    answers r r.needs ≠ [] ∧ ∀ x ∈ r.needs, answers r (r.needs.filter (· != x)) = [] :=
  trial checked r h

theorem dedicated : answers paths[0] paths[0].needs = ["温疟、白虎加桂枝汤"] ∧
    answers paths[3] paths[0].needs = [] ∧
    answers paths[0] paths[4].needs = [] := by decide

theorem separate {s : Scope} (ok : Faithful s) (mode : Timing) (x : Signs) (f : Formula) :
    ¬ ByFourth s mode .warmMalaria x f ∧ answers paths[0] paths[0].needs ≠ [] :=
  ⟨excluded_cannot_trigger ok rfl, (trials _ (show paths[0] ∈ paths by decide)).1⟩


def findings : List Finding := [
  { id := "WB01G.branches"
    question := "第四条排除温疟，是否与第五十条另有专方相冲突？"
    evidence := [
      ⟨"WB01G", 334, "五十、骨節疼煩，時嘔，其脈如平，但熱不寒，名曰溫瘧，白虎加桂枝湯主之。"⟩,
      ⟨"WB01G", 335, "陰氣先傷，陽氣獨發，故但熱不寒，令人消爍肌肉，與伏暑相似，亦溫病之類也。彼此實足以相混，故附於此，可以參觀而並見。治以白虎加桂枝湯者，以白虎保肺清金，峻瀉陽明獨勝之熱，使不消爍肌肉"⟩,
      ⟨"WB01G", 338, "水八碗，煮取三碗。先服一碗，得汗為知，不知再服，知後仍服一劑，中病即已。"⟩,
      ⟨"WB01G", 339, "五一、但熱不寒，或微寒多熱，舌乾口渴，此乃陰氣先傷，陽氣獨發，名曰癉瘧，五汁飲主之。"⟩,
      ⟨"WB01G", 342, "〔加減法〕此甘寒救胃陰之方也。欲清表熱。則加竹葉、連翹；欲瀉陽明獨勝之熱，而保肺之化源，則加知母；欲救陰血，則加生地、元參；欲宣肺氣，則加杏仁；欲行三焦開邪出路，則加滑石。"⟩,
      ⟨"WB01G", 343, "五二、舌白渴飲，咳嗽頻仍，寒從背起，伏暑所致，名曰肺瘧，杏仁湯主之。"⟩,
      ⟨"WB01G", 344, "肺瘧，瘧之至淺者。肺瘧雖云易解，稍緩則深，最忌用治瘧印板俗例之小柴胡湯，蓋肺去少陽半表半裡之界尚遠，不得引邪深入也，故以杏仁湯輕宣肺氣，無使邪聚則愈。"⟩,
      ⟨"WB01G", 348, "五三、熱多昏狂，譫語煩渴，舌赤中黃，脈弱而數，名曰心瘧，加減銀翹散主之；兼穢，舌濁口氣重者，安宮牛黃丸主之。"⟩,
      ⟨"WB01G", 349, "心瘧者，心不受邪，受邪則死，瘧邪始受在肺，逆傳心包絡。其受之淺者，以加減銀翹散清肺與膈中之熱，領邪出衛；其受之重其，邪閉心包之竅，則有閉脫之危，故以牛黃丸，清宮城而安君主也。"⟩]
    premises := [
      "沿用第四条的适用范围。白虎加桂枝汤作为第五十条专方，不按同含桂枝并入桂枝汤。",
      "瘅疟两支把舌干口渴读为共有，肺疟保留伏暑所致，心疟兼秽单列。"]
    result := "任取遵守第四条明文的模型，温疟都不能据第四条触发两方，仍有第五十条专方实例。但热不寒不足以合并温疟与瘅疟。"
    status := .proved
    proofs := [``checked, ``trials, ``answers_iff, ``dedicated, ``extension_faithful, ``separate]
    data := describeAll paths }]

end MedicalHarness.Studies.WB01G
