import MedicalHarness.Studies.SHCore
import MedicalHarness.Studies.SHFormulaCore

namespace MedicalHarness.Studies.SH10
open MedicalHarness.Research MedicalHarness.Export Json
open MedicalHarness.Studies.SHCore

open MedicalHarness.Studies.SHFormula

def formulas : List Formula := [
  ⟨1003, "桂枝加芍藥湯方", "桂枝加芍药汤方", 5,
   [⟨"桂枝", "桂枝", "桂枝（三兩，去皮）"⟩,
    ⟨"芍藥", "芍药", "芍藥（六兩）"⟩,
    ⟨"甘草", "甘草", "甘草（二兩，炙）"⟩,
    ⟨"大棗", "大枣", "大棗（十二枚，擘）"⟩,
    ⟨"生薑", "生姜", "生薑（三兩，切）"⟩],
   "右五味，以水七升，煮取三升，去滓，溫分三服。本云：桂枝湯，今加芍藥。"⟩,
  ⟨1006, "桂枝加大黃湯方", "桂枝加大黄汤方", 6,
   [⟨"桂枝", "桂枝", "桂枝（三兩，去皮）"⟩,
    ⟨"大黃", "大黄", "大黃（二兩）"⟩,
    ⟨"芍藥", "芍药", "芍藥（六兩）"⟩,
    ⟨"生薑", "生姜", "生薑（三兩，切）"⟩,
    ⟨"甘草", "甘草", "甘草（二兩，炙）"⟩,
    ⟨"大棗", "大枣", "大棗（十二枚，擘）"⟩],
   "右六味，以水七升，煮取三升，去滓，溫服一升，日三服。"⟩]

theorem formulaModels : ∀ f ∈ formulas, counts f ∧ ¬counts {f with drugs := f.drugs.tail} := by
  have ok : formulas.all (fun f => counts f && decide (0 < f.count)) := by decide
  intro f hf
  obtain ⟨h,p⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok f hf)
  exact ⟨h, shortList f h (of_decide_eq_true p)⟩

def reduceDose (taiyin weak continued planned : Bool) :=
  taiyin && weak && continued && planned

theorem fullCase : reduceDose true true true true := by decide

theorem exactConditions (taiyin weak continued planned : Bool) :
    reduceDose taiyin weak continued planned ↔
    taiyin = true ∧ weak = true ∧ continued = true ∧ planned = true := by
  simp [reduceDose, and_assoc]

def omissions := [
  reduceDose false true true true,
  reduceDose true false true true,
  reduceDose true true false true,
  reduceDose true true true false]

theorem everyOmission : ¬omissions.any id := by decide

theorem bothDrugs (t w c r p : Bool) :
    reduceDose t w c (r || p) ↔ reduceDose t w c r ∨ reduceDose t w c p := by
  simp [reduceDose,and_or_left]

def readings : List Branch := [
  ⟨990, [["太阴病"]], "腹满吐、食不下、自利益甚、时腹自痛"⟩,
  ⟨990, [["太阴病"],["下之"]], "胸下结硬"⟩,
  ⟨992, [["太阴中风"],["四肢烦疼"],["阳微"],["阴涩而长"]], "欲愈"⟩,
  ⟨994, [["太阴病"]], "欲解从亥至丑上"⟩,
  ⟨996, [["太阴病"],["脉浮"]], "可发汗，宜桂枝汤"⟩,
  ⟨998, [["自利"],["不渴"]], "属太阴，当温，宜四逆辈"⟩,
  ⟨1000, [["伤寒"],["浮缓"],["手足自温"]], "系太阴"⟩,
  ⟨1000, [["太阴"],["小便自利"]], "不能发黄"⟩,
  ⟨1000, [["伤寒"],["浮缓"],["手足自温"],["系太阴"],["七八日"],["暴烦下利"],["日十余行"]], "必自止"⟩,
  ⟨1002, [["本太阳"],["反下"],["腹满时痛"]], "属太阴，桂枝加芍药汤"⟩,
  ⟨1002, [["本太阳"],["反下"],["大实痛"]], "桂枝加大黄汤"⟩,
  ⟨1010, [["太阴"],["脉弱"],["续自便利"],["设当行大黄","设当行芍药"]], "宜减之"⟩]

theorem branchModels : ∀ r ∈ readings, fires r firstOnly ∧
    ∀ i, i < r.groups.length → ¬fires r (withoutGroup i) := table (by decide)

def findings : List Finding := [
  ⟨"SH10.limits", "第280条“宜减之”能否脱离脉弱与续自便利？",
   [⟨"SH10", 986, "卷第六"⟩,
    ⟨"SH10", 988, "辨太陰病脈證並治第十"⟩,
    ⟨"SH10", 1002, "〔279〕本太陽病，醫反下之，因爾腹滿時痛者，屬太陰也，桂枝加芍藥湯主之；大實痛者，桂枝加大黃湯主之。"⟩,
    ⟨"SH10", 1010, "〔280〕太陰為病，脈弱，其人續自便利，設當行大黃、芍藥者，宜減之，以其人胃氣弱，易動故也。"⟩],
   ["依次取太阴病、脉弱、续自便利和设当行所列药。大黄、芍药先作任选，另验按具体药分读。",
    "第279条腹满时痛与大实痛各有方名，不从其中列药自动补足第280条脉和便。"],
   "每项撤去都会失去本条依据。按任选读法，两药的分支并集与总判定一致。原句未定具体减量。",
   .refuted, [``fullCase, ``exactConditions, ``everyOmission, ``bothDrugs],
   obj [("display",str "宜减之"),("omissions",array (omissions.map flag))]⟩,
  ⟨"SH10.conditions", "按本批逐项列出的读法，每支选足条件与逐组删去有何差别？",
   [⟨"SH10", 990, "〔273〕太陰之為病，腹滿而吐，食不下，自利益甚，時腹自痛。若下之，必胸下結鞕。"⟩,
    ⟨"SH10", 992, "〔274〕太陰中風，四肢煩疼，脈陽微陰濇而長者，為欲愈。"⟩,
    ⟨"SH10", 994, "〔275〕太陰病，欲解時，從亥至丑上。"⟩,
    ⟨"SH10", 996, "〔276〕太陰病，脈浮者，可發汗，宜桂枝湯。"⟩,
    ⟨"SH10", 998, "〔277〕自利不渴者，屬太陰，以其臟有寒故也，當溫之，宜服四逆輩。"⟩,
    ⟨"SH10", 1000, "〔278〕傷寒脈浮而緩，手足自溫者，繫在太陰。太陰當發身黃，若小便自利者，不能發黃；至七八日，雖暴煩下利，日十餘行，必自止，以脾家實，腐穢當去故也。"⟩,
    ⟨"SH10", 1002, "〔279〕本太陽病，醫反下之，因爾腹滿時痛者，屬太陰也，桂枝加芍藥湯主之；大實痛者，桂枝加大黃湯主之。"⟩,
    ⟨"SH10", 1010, "〔280〕太陰為病，脈弱，其人續自便利，設當行大黃、芍藥者，宜減之，以其人胃氣弱，易動故也。"⟩],
   ["同一支各组并取，组内任选一项。每项只表示提供该句所需的依据，未提供也不推为反面。",
    "每支先取各组首项作为见证，再逐次删去一组。只验此支能否触发，不将禁令、预期或建议当成已发生。",
    "第277条的四逆辈不收窄为单一方名。第278条与第187条分别保留来源。"],
   "各支均有满足条件的输入。逐组删去后该支均不触发。结论限于表列条件和各自原句，未证明所有可能读法。",
   .proved, [``branchModels, ``SHCore.exactTest, ``SHCore.witness, ``SHCore.missing, ``SHCore.table],
   branchData readings⟩,
  ⟨"SH10.formulas", "列有“右若干味”的方，逐方列味数与所报是否一致？",
   [⟨"SH10", 1003, "桂枝加芍藥湯方"⟩,
    ⟨"SH10", 1004, "桂枝（三兩，去皮）　芍藥（六兩）　甘草（二兩，炙）　大棗（十二枚，擘）　生薑（三兩，切）"⟩,
    ⟨"SH10", 1005, "右五味，以水七升，煮取三升，去滓，溫分三服。本云：桂枝湯，今加芍藥。"⟩,
    ⟨"SH10", 1006, "桂枝加大黃湯方"⟩,
    ⟨"SH10", 1007, "桂枝（三兩，去皮）　大黃（二兩）　芍藥（六兩）　生薑（三兩，切）　甘草（二兩，炙）　大棗（十二枚，擘）"⟩,
    ⟨"SH10", 1008, "右六味，以水七升，煮取三升，去滓，溫服一升，日三服。"⟩],
   ["只取方题、列药、方后自报味数连续的方段。以各段列药为准，加减、异说及方后另加物不混入。",
    "保留各味原量、原制法与方后全文。“各”字的管辖仍按原列回查，不换算剂量。"],
   "本批所列 2 段逐方一致，任删去首味均破坏计数。计数相合不能推出异本、剂量或方证相同。",
   .proved, [``formulaModels, ``SHFormula.countRule, ``SHFormula.shortList],
   formulaData formulas⟩]

end MedicalHarness.Studies.SH10
