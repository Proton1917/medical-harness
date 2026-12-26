import MedicalHarness.Research
import MedicalHarness.Studies.NJCore

namespace MedicalHarness.Studies.NJ04
open MedicalHarness.Research MedicalHarness.Export
open MedicalHarness.Studies.NJCore

def qualities : Table := [
  (["呼出"], ["心","肺"]),
  (["吸入"], ["肾","肝"]),
  (["呼吸之间"], ["脾","在中"]),
  (["浮","大散"], ["心"]),
  (["浮","短涩"], ["肺"]),
  (["沉","牢长"], ["肝"]),
  (["沉","按濡","举实"], ["肾"]),
  (["沉","滑","两项"], ["一阴一阳"]),
  (["沉","滑","长","三项"], ["一阴二阳"]),
  (["浮","滑","长","时一沉","四项"], ["一阴三阳"]),
  (["浮","涩","两项"], ["一阳一阴"]),
  (["长","沉","涩","三项"], ["一阳二阴"]),
  (["沉","涩","短","时一浮","四项"], ["一阳三阴"])]

/-- 六组按完整的征象组合命名，不能因多项含有两项就同时判两名。 -/
def mixture (xs : Terms) : Terms :=
  let n := match xs.length with
    | 2 => "两项"
    | 3 => "三项"
    | 4 => "四项"
    | _ => "项数未列"
  applyTable (qualities.drop 7) (xs ++ [n])

theorem mixtures :
    mixture ["沉","滑"] = ["一阴一阳"] ∧
    mixture ["沉","滑","长"] = ["一阴二阳"] ∧
    mixture ["浮","滑","长","时一沉"] = ["一阴三阳"] ∧
    mixture ["浮","涩"] = ["一阳一阴"] ∧
    mixture ["长","沉","涩"] = ["一阳二阴"] ∧
    mixture ["沉","涩","短","时一浮"] = ["一阳三阴"] ∧
    mixture ["沉","滑","时一浮"] = [] := by decide

theorem qualities_cases :
    applyTable qualities ["浮"] = [] ∧
    applyTable qualities ["沉"] = [] ∧
    applyTable qualities ["浮","短涩"] = ["肺"] ∧
    applyTable qualities ["浮","滑","长"] = [] ∧
    mixture ["浮","滑","长","时一沉"] = ["一阴三阳"] := by decide

def weight : Table := [
  (["三菽","皮毛"], ["肺部"]),
  (["六菽","血脉"], ["心部"]),
  (["九菽","肌肉"], ["脾部"]),
  (["十二菽","筋"], ["肝部"]),
  (["至骨","举指来实","正文"], ["肾部"]),
  (["至骨","举指来疾","异读"], ["肾部"])]

theorem weight_cases :
    applyTable weight ["十五菽"] = [] ∧
    applyTable weight ["至骨","举指来实","正文"] = ["肾部"] ∧
    applyTable weight ["至骨","举指来疾","异读"] = ["肾部"] ∧
    applyTable weight ["至骨","举指来疾","正文"] = [] := by decide

def depth : Table := [
  (["浮损小","沉实大"], ["阴盛阳虚"]),
  (["沉损小","浮实大"], ["阳盛阴虚"])]

theorem depth_cases :
    applyTable depth ["浮损小","沉实大"] = ["阴盛阳虚"] ∧
    applyTable depth ["沉损小","浮实大"] = ["阳盛阴虚"] ∧
    applyTable depth ["浮损小"] = [] := by decide

def periods : Table := [
  (["少阳"], ["乍大乍小乍短乍长","王脉"]),
  (["阳明"], ["浮大而短","王脉"]),
  (["太阳"], ["洪大而长","王脉"]),
  (["太阴"], ["紧大而长","王脉"]),
  (["少阴"], ["紧细而微","王脉"]),
  (["厥阴"], ["沉短而敦","王脉"])]

theorem periods_cases :
    applyTable periods ["少阳"] = ["乍大乍小乍短乍长","王脉"] ∧
    applyTable periods ["厥阴"] = ["沉短而敦","王脉"] := by decide


def polar : List (Nat × Nat) := (qualities.drop 7).map fun r =>
  ((r.1.filter (["沉","短","涩","时一沉"].contains ·)).length,
   (r.1.filter (["浮","长","滑","时一浮"].contains ·)).length)

theorem counts : polar = [(1,1),(1,2),(1,3),(1,1),(2,1),(3,1)] := by decide

def weights (xs : List Nat) := xs.take 4 = [3,6,9,12] ∧ xs.length = 5
instance (xs : List Nat) : Decidable (weights xs) := by unfold weights; infer_instance

theorem bone_open :
    weights [3,6,9,12,15] ∧ weights [3,6,9,12,16] ∧
    [3,6,9,12,15].getLast? ≠ [3,6,9,12,16].getLast? := by decide

def days := (periods.map fun _ => 60).sum
theorem year : days = 360 ∧ periods.length = 6 := by decide
theorem other_year {n : Nat} (same : n = days) (added : n = 365) : False := by
  rw [same, year.1] at added
  contradiction

def findings : List Finding := [
  { id := "NJ04.qualities"
    question := "四难怎样分开呼吸、浮沉与阴阳兼见？"
    evidence := [⟨"NJ04", 16, "四難曰：脈有陰陽之法，何謂也？"⟩,
      ⟨"NJ04", 17, "然，呼出心與肺，吸入腎與肝，呼吸之間，脾受穀氣（或作「味」。）也，其脈在中。浮者陽也，沉者陰也，故曰陰陽也。"⟩,
      ⟨"NJ04", 18, "心肺俱浮，何以別之？"⟩,
      ⟨"NJ04", 19, "然，浮而大散者，心也；浮而短濇者，肺也。"⟩,
      ⟨"NJ04", 20, "腎肝俱沉，何以別之？"⟩,
      ⟨"NJ04", 21, "然，牢而長者，肝也；按之濡，舉指來實者，腎也。脾者中州，故其脈在中，是陰陽之法也。"⟩,
      ⟨"NJ04", 22, "脈有一陰一陽，一陰二陽，一陰三陽；有一陽一陰，一陽二陰，一陽三陰。如此之言，寸口有六脈俱動耶？"⟩,
      ⟨"NJ04", 23, "然，此言者，非有六脈俱動也，謂浮、沉、長、短、滑、濇也。浮者陽也，滑者陽也，長者陽也；沉者陰也，短者陰也，濇者陰也。所謂一陰一陽者，謂脈來沉而滑也；一陰二陽者，謂脈來沉滑而長也；一陰三陽者，謂脈來浮滑而長，時一沉也。所言一陽一陰者，謂脈來浮而濇也；一陽二陰者，謂脈來長而沉濇也；一陽三陰者，謂脈來沉濇而短，時一浮也。各以其經所在，名病逆順也。"⟩]
    premises := ["呼出、吸入和呼吸之间分记。脾受谷气异作味，不参与浮沉比较。","心肺取浮，肾肝取沉为追问背景。时一沉、时一浮各只算一个带时相的征象。","六个兼见名称按全组所含项数核对。项数由所列征象逐项计，不把部分符合当全组符合。"]
    result := "浮沉各不足以独定一脏。六组中两组阴阳计数同为一比一，脉象不同。六组兼见不表示六脉俱动。逆顺仍需经所在。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``qualities_cases, ``counts, ``mixtures]
    data := Json.obj [("判断",tableData qualities [["浮"],["沉"],["浮","短涩"],["沉","滑","两项"],["沉","滑","长","三项"],["浮","涩","两项"],["浮","滑","长","三项"],["浮","滑","长","时一沉","四项"]]),("六组阴阳项数",.array (polar.map fun x => .array [.num x.1,.num x.2]))] },
  { id := "NJ04.weight"
    question := "五难能否从前四档等差推出肾部十五菽？"
    evidence := [⟨"NJ04", 26, "五難曰：脈有輕重，何謂也？"⟩,
      ⟨"NJ04", 27, "然，初持脈如三菽之重，與皮毛相得者，肺部也。如六菽之重，與血脈相得者，心部也。如九菽之重，與肌肉相得者，脾部也。如十二菽之重，與筋平者，肝部也。按之至骨，舉指來實（或作「疾」。）者，腎部也。故曰輕重也。"⟩]
    premises := ["菽重和相应部位合用。至骨另记，举指来实与来疾分读。"]
    result := "前三次递增均为三菽。至骨一档两读均未给定菽数，十五、十六两种补值都符合前四档，均非原文数值。"
    status := .insufficient
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``weight_cases, ``bone_open]
    data := tableData weight [["十五菽"],["至骨","举指来实","正文"],["至骨","举指来疾","异读"],["至骨","举指来疾","正文"]] },
  { id := "NJ04.depth"
    question := "六难互换浮沉两处的损小与实大，判断怎样变？"
    evidence := [⟨"NJ04", 30, "六難曰：脈有陰盛陽虛，陽盛陰虛，何謂也？"⟩,
      ⟨"NJ04", 31, "然，浮之損小，沉之實大，故曰陰盛陽虛。沉之損小，浮之實大，故曰陽盛陰虛。是陰陽虛實之意也。"⟩]
    premises := ["每支都要求浮沉两项同见，损小、实大按原组合保留。"]
    result := "交换后阴盛阳虚变为阳盛阴虚。仅浮之损小尚缺沉项。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``depth_cases]
    data := tableData depth [["浮损小","沉实大"],["沉损小","浮实大"],["浮损小"]] },
  { id := "NJ04.periods"
    question := "七难所引六脉怎样和六段王时相配？"
    evidence := [⟨"NJ04", 34, "七難曰：經言少陽之至，乍大乍小，乍短乍長；陽明之至，浮大而短；太陽之至，洪大而長；太陰之至，緊大而長；少陰之至，緊細而微；厥陰之至，沉短而敦。此六者，是平脈邪？將病脈耶？"⟩,
      ⟨"NJ04", 35, "然，皆王脈也。"⟩,
      ⟨"NJ04", 36, "其氣以何月各王幾日？"⟩,
      ⟨"NJ04", 37, "然，冬至之後，得甲子少陽王，復得甲子陽明王，復得甲子太陽王，復得甲子太陰王，復得甲子少陰王，復得甲子厥陰王。王各六十日，六六三百六十日，以成一歲。此三陽三陰之王時日大要也。"⟩]
    premises := ["以冬至后得甲子为起点，按再次得甲子的次序分段。每段六十日。","引经给脉象，答者判为王脉。"]
    result := "六段合三百六十日。若另加一岁三百六十五日且同一岁长的前提则矛盾。原文未给具体公历起点。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``periods_cases, ``year, ``other_year]
    data := Json.obj [("判断",tableData periods [["少阳"],["厥阴"]]),("王时日数",.num days)] }]

end MedicalHarness.Studies.NJ04
