import MedicalHarness.Research
import MedicalHarness.Studies.WBCore

namespace MedicalHarness.Studies.WB02E
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.WBCore

def paths : List Path := [
  ⟨599, ["脉洪滑","面赤身热头晕","不恶寒但恶热","舌黄滑苔","渴欲凉饮","饮不解渴","得水则呕","按之胸下痛","小便短","大便闭"], ["阳明暑温水结在胸、小陷胸汤加枳实"]⟩,
  ⟨604, ["阳明暑温","脉滑数","不食不饥不便","浊痰凝聚","心下痞"], ["半夏泻心汤去人参干姜大枣甘草加枳实杏仁"]⟩,
  ⟨608, ["第三十九条方","虚"], ["复纳人参大枣"]⟩,
  ⟨609, ["阳明暑温","湿气已化","热结独存","口燥咽干","渴欲饮水","面目俱赤","舌燥黄","脉沉实"], ["小承气汤各等分"]⟩,
  ⟨612, ["暑温蔓延三焦","舌滑微黄","邪在气分"], ["三石汤"]⟩,
  ⟨612, ["暑温蔓延三焦","邪气久留","舌绛苔少","热搏血分"], ["加味清宫汤"]⟩,
  ⟨612, ["暑温蔓延三焦","神识不清","热闭内窍"], ["先紫雪丹再清宫汤"]⟩,
  ⟨619, ["加味清宫汤"], ["清宫汤加知母银花竹沥"]⟩,
  ⟨621, ["暑温或伏暑","三焦均受","舌灰白","胸痞闷","潮热呕恶","烦渴自利","汗出溺短"], ["杏仁滑石汤"]⟩]

theorem checked : valid paths = true := by decide

theorem trials (r : Path) (h : r ∈ paths) :
    answers r r.needs ≠ [] ∧ ∀ x ∈ r.needs, answers r (r.needs.filter (· != x)) = [] :=
  trial checked r h

theorem water_test {g : List String} (hit : answers paths[0] g ≠ []) :
    "饮不解渴" ∈ g ∧ "得水则呕" ∈ g ∧ "按之胸下痛" ∈ g := by
  have key : ∀ x ∈ paths[0].needs, x ∈ g := by
    intro x h
    exact Classical.byContradiction fun h' => hit (missing _ _ _ h h')
  exact ⟨key _ (by decide),key _ (by decide),key _ (by decide)⟩

theorem no_pool :
    "心下痞" ∉ paths[0].needs ∧ answers paths[0] paths[0].needs ≠ [] ∧
    "得水则呕" ∉ paths[1].needs ∧ answers paths[1] paths[1].needs ≠ [] ∧
    answers paths[6] paths[5].needs = [] := by decide


def findings : List Finding := [
  { id := "WB02E.branches"
    question := "水结在胸一支须核哪些饮水反应？心下痞是否也必需？"
    evidence := [
      ⟨"WB02E", 599, "三八、脈洪滑，面赤身熱頭暈，不惡寒，但惡熱，舌上黃滑苔，渴欲涼飲，飲不解渴，得水則嘔，按之胸下痛，小便短，大便閉者，陽明暑溫，水結在胸也，小陷胸湯加枳實主之。"⟩,
      ⟨"WB02E", 604, "三九、陽明暑溫，脈滑數，不食不飢不便，濁痰凝聚，心下痞者，半夏瀉心湯去人參、乾薑、大棗、甘草加枳實、杏仁主之。"⟩,
      ⟨"WB02E", 606, "半夏瀉心湯去乾薑甘草加枳實杏仁方（苦辛寒法）"⟩,
      ⟨"WB02E", 607, "半夏（一兩）　黃連（二錢）　黃芩（三錢）　枳實（二錢）　杏仁（三錢）"⟩,
      ⟨"WB02E", 608, "水八杯，煮取三杯，分三次服。虛者復納人參二錢，大棗三枚。"⟩,
      ⟨"WB02E", 609, "四十、陽明暑溫，濕氣已化，熱結獨存，口燥咽乾，渴欲飲水，面目俱赤，舌燥黃，脈沉實者，小承氣湯各等分下之。"⟩,
      ⟨"WB02E", 611, "小承氣湯（方義並見前。此處不必以大黃為君，三物各等分可也）"⟩,
      ⟨"WB02E", 612, "四一、暑溫蔓延三焦，舌滑微黃，邪在氣分者，三石湯主之；邪氣久留，舌絳苔少，熱搏血分者，加味清宮湯主之；神識不清，熱閉內竅者，先與紫雪丹，再與清宮湯。"⟩,
      ⟨"WB02E", 619, "即於前清宮湯內加知母三錢、銀花二錢、竹瀝五茶匙衝入。"⟩,
      ⟨"WB02E", 621, "四二、暑溫伏暑，三焦均受，舌灰白，胸痞悶，潮熱嘔惡，煩渴自利，汗出溺短者，杏仁滑石湯主之。"⟩]
    premises := [
      "第三十八条按本条合取读，第三十九条不继承前条的饮水反应。第四十一条分气、血与闭窍。",
      "第三十九条条文明去四味，方题只写去二味，虚者复纳人参大枣另列。"]
    result := "水结在胸一支需要饮不解渴、得水则呕和按之胸下痛，未列心下痞也能满足。邻条反之。热搏血分不自动推出热闭内窍的给药顺序。"
    status := .proved
    proofs := [``checked, ``trials, ``answers_iff, ``water_test, ``no_pool]
    data := describeAll paths }]

end MedicalHarness.Studies.WB02E
