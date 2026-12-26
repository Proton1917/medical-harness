import MedicalHarness.Research
import MedicalHarness.Studies.WBCore

namespace MedicalHarness.Studies.WB04B
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.WBCore

def paths : List Path := [
  ⟨1368, ["篇中第一方"], ["桂枝汤"]⟩,
  ⟨1368, ["本论方法之始"], ["银翘散"]⟩,
  ⟨1369, ["确见伤寒"], ["无论何时仍宗仲景"]⟩,
  ⟨1369, ["明辨六气","非伤寒"], ["于本论求之"]⟩,
  ⟨1373, ["作者自述"], ["未收大顺散冷香饮子浆水散"]⟩,
  ⟨1377, ["寒疫","未化热","恶寒"], ["辛温解肌"]⟩,
  ⟨1377, ["寒疫","已化热","如风温证"], ["辛凉清热"]⟩,
  ⟨1381, ["古称自利"], ["泄泻通利太过"]⟩,
  ⟨1381, ["滞"], ["淤涩不通"]⟩,
  ⟨1385, ["伤寒"], ["起足太阳"]⟩,
  ⟨1385, ["温病"], ["起手太阴"]⟩,
  ⟨1385, ["足太阳"], ["亦主营卫阴阳、窍开于下"]⟩,
  ⟨1385, ["手太阴"], ["亦主营卫阴阳、窍开于上"]⟩,
  ⟨1389, ["燥气化热伤津"], ["辛甘微凉"]⟩,
  ⟨1389, ["燥气寒化"], ["苦温"]⟩]

theorem checked : valid paths = true := by decide

theorem trials (r : Path) (h : r ∈ paths) :
    answers r r.needs ≠ [] ∧ ∀ x ∈ r.needs, answers r (r.needs.filter (· != x)) = [] :=
  trial checked r h

structure Account where
  controls : String → Prop
  opensAbove : String → Prop
  starts : String → String

def Fits (a : Account) :=
  a.controls "手太阴" ∧ a.controls "足太阳" ∧ a.opensAbove "手太阴" ∧
  ¬a.opensAbove "足太阳" ∧ a.starts "温病" = "手太阴" ∧ a.starts "伤寒" = "足太阳"

theorem compatible : ∃ a, Fits a :=
  ⟨⟨fun _ => True,(· = "手太阴"),fun x => if x == "温病" then "手太阴" else "足太阳"⟩,
    trivial,trivial,rfl,by decide,rfl,rfl⟩

theorem different {a} (h : Fits a) :
    a.controls (a.starts "温病") ∧ a.controls (a.starts "伤寒") ∧ a.starts "温病" ≠ a.starts "伤寒" := by
  obtain ⟨p,q,x,y,e,f⟩ := h
  rw [e,f]
  exact ⟨p,q,fun bad => y (bad ▸ x)⟩


def findings : List Finding := [
  { id := "WB04B.branches"
    question := "同主营卫阴阳能把温病与伤寒的起病部位合并吗？"
    evidence := [
      ⟨"WB04B", 1366, "本論起銀翹散論"⟩,
      ⟨"WB04B", 1368, "本論第一方用桂枝湯者，以初春余寒之氣未消，雖曰風溫（系少陽之氣），少陽緊承厥陰，厥陰根乎寒水，初起惡寒之證尚多，故仍以桂枝為首，猶時文之領上文來脈也。本論方法之始，實始於銀翹散。"⟩,
      ⟨"WB04B", 1369, "吳按：六氣播於四時，常理也。診病者，要知夏日亦有寒病，冬日亦為溫病，次年春夏尚有上年伏暑，錯綜變化，不可枚舉，全在測證的確。本論凡例內云：除傷寒宗仲景法外，俾四時雜感，朗若列眉，後"⟩,
      ⟨"WB04B", 1371, "本論粗具規模論"⟩,
      ⟨"WB04B", 1373, "如暑證中之大順散、冷香飲子、漿水散之類，俱未收錄。"⟩,
      ⟨"WB04B", 1375, "寒疫論"⟩,
      ⟨"WB04B", 1377, "世多言寒疫者，究其病狀，則憎寒壯熱，頭痛骨節煩疼，雖發熱而不甚渴，時行則里巷之中，病俱相類，若役使者然；非若溫病之不甚頭痛骨痛而渴甚，故名曰寒疫耳。蓋六氣寒水司天在泉，或五運寒水太"⟩,
      ⟨"WB04B", 1379, "偽病名論"⟩,
      ⟨"WB04B", 1381, "病有一定之名，近有古無今有之偽名，蓋因俗人不識本病之名而偽造者，因而亂治，以致誤人性命。如滯下、腸澼，便下膿血，古有之矣，今則反名曰痢疾。蓋利者，滑利之義，古稱自利者，皆泄瀉通利太"⟩,
      ⟨"WB04B", 1383, "溫病起手太陰論"⟩,
      ⟨"WB04B", 1385, "四時溫病，多似傷寒；傷寒起足太陽，今謂溫病起手太陰，何以手太陰亦主外感乎？手太陰之見證，何以大略似足太陽乎？手足有上下之分，陰陽有反正之義，庸可混乎！《素問·平人氣象論》曰：臟真高於肺，以行營衛陰陽也。《傷寒論》中，分營分衛，言陰言陽，以外感初起，必由衛而營，由陽而陰。足太陽如人家大門，由外以統內，主營衛陰陽；手太陰為華蓋，三才之天，由上以統下，亦由外以包內，亦主營衛陰陽，故大略相同也。大雖同而細終異，異者何？如太陽之竅主出，太陰之竅兼主出入；太陽之竅開於下，太陰之竅開於上之類，學者須於同中求異，異中驗同，同異互參，真詮自見。"⟩,
      ⟨"WB04B", 1387, "燥氣論"⟩,
      ⟨"WB04B", 1389, "前三焦篇所序之燥氣，皆言化熱傷津之證，治以辛甘微涼（金必剋木，木受克，則子為母復仇，火來勝復矣）未及寒化。蓋燥氣寒化，乃燥氣之正，《素問》謂「陽明所至為清勁」是也。《素問》又謂「燥急而澤」（土為金母，水為金子也）本論多類及於寒濕伏暑門中，如腹痛嘔吐之類，經謂「燥淫所勝，民病善嘔，心脅痛不能轉側」者是也。治以苦溫，《內經》治燥之正法也。前人有六氣之中，惟燥不為病之說。蓋以燥統於寒（吳氏《素問》注云：寒統燥濕，暑統風火，故云寒暑六入也），而近於寒，凡"⟩]
    premises := [
      "卷一第二条（wb2）与本论温病起手太阴相对读。问题句只引出讨论，起点与窍位采用正文陈述。",
      "按同一次定位，窍开于下不同时作开于上。篇中首方与方法起点分别定义。"]
    result := "两者同主营卫阴阳，与两病起点有别相容。按窍位区别，任一合乎前提的模型起点都不同。病名批评不建立跨书别名，燥之寒化与热化分别列出。"
    status := .proved
    proofs := [``checked, ``trials, ``answers_iff, ``compatible, ``different]
    data := describeAll paths }]

end MedicalHarness.Studies.WB04B
