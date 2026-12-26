import MedicalHarness.Studies.SHCore
import MedicalHarness.Studies.SHFormulaCore

namespace MedicalHarness.Studies.SH14
open MedicalHarness.Research MedicalHarness.Export Json
open MedicalHarness.Studies.SHCore

open MedicalHarness.Studies.SHFormula

def formulas : List Formula := [
  ⟨1317, "燒褌散方", "烧裈散方", 1,
   [⟨"婦人中褌", "妇人中裈", "婦人中褌，近隱處，取燒作灰。"⟩],
   "右一味，水服方寸匕。日三服。小便即利，陰頭微腫，此為愈矣。婦人病，取男子褌燒服。"⟩,
  ⟨1322, "枳實梔子豉湯方", "枳实栀子豉汤方", 3,
   [⟨"枳實", "枳实", "枳實（三枚，炙）"⟩,
    ⟨"梔子", "栀子", "梔子（十四個，擘）"⟩,
    ⟨"香豉", "香豉", "香豉（一升，綿裹）"⟩],
   "右三味，以清漿水七升，空煮取四升，內枳實、梔子，煮取二升，下豉，更煮五六沸，去滓，溫分再服。覆令微似汗。若有宿食者，內大黃如博棋子大五六枚，服之愈。"⟩,
  ⟨1329, "牡蠣澤瀉散方", "牡蛎泽泻散方", 7,
   [⟨"牡蠣", "牡蛎", "牡蠣（熬）"⟩,
    ⟨"澤瀉", "泽泻", "澤瀉"⟩,
    ⟨"蜀漆", "蜀漆", "蜀漆（暖水洗去腥）"⟩,
    ⟨"葶藶子", "葶苈子", "葶藶子（熬）"⟩,
    ⟨"商陸根", "商陆根", "商陸根（熬）"⟩,
    ⟨"海藻", "海藻", "海藻（洗去鹹）"⟩,
    ⟨"栝蔞根", "栝蒌根", "栝蔞根（各等分）"⟩],
   "右七味，異搗，下篩為散，更於臼中治之，白飲和，服方寸匕，日三服。小便利，止後服。"⟩,
  ⟨1336, "竹葉石膏湯方", "竹叶石膏汤方", 7,
   [⟨"竹葉", "竹叶", "竹葉（二把）"⟩,
    ⟨"石膏", "石膏", "石膏（一斤）"⟩,
    ⟨"半夏", "半夏", "半夏（半斤，洗）"⟩,
    ⟨"麥門冬", "麦门冬", "麥門冬（一升，去心）"⟩,
    ⟨"人參", "人参", "人參（二兩）"⟩,
    ⟨"甘草", "甘草", "甘草（二兩，炙）"⟩,
    ⟨"粳米", "粳米", "粳米（半升）"⟩],
   "右七味，以水一斗，煮取六升，去滓，內粳米，煮米熟，湯成，去米，溫服一升，日三服。"⟩]

theorem formulaModels : ∀ f ∈ formulas, counts f ∧ ¬counts {f with drugs := f.drugs.tail} := by
  have ok : formulas.all (fun f => counts f && decide (0 < f.count)) := by decide
  intro f hf
  obtain ⟨h,p⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok f hf)
  exact ⟨h, shortList f h (of_decide_eq_true p)⟩

def explanation (settled dusk mild newRecovery forced weak unable : Bool) :=
  settled && dusk && mild && newRecovery && forced && weak && unable

theorem fullCase : explanation true true true true true true true := by decide

theorem exactConditions (settled dusk mild newRecovery forced weak unable : Bool) :
    explanation settled dusk mild newRecovery forced weak unable ↔
    settled = true ∧ dusk = true ∧ mild = true ∧ newRecovery = true ∧ forced = true ∧ weak = true ∧ unable = true := by
  simp [explanation, and_assoc]

def omissions := [
  explanation false true true true true true true,
  explanation true false true true true true true,
  explanation true true false true true true true,
  explanation true true true false true true true,
  explanation true true true true false true true,
  explanation true true true true true false true,
  explanation true true true true true true false]

theorem everyOmission : ¬omissions.any id := by decide

def recovered (dusk : Bool) (restored fed reduced : Nat) :=
  decide (restored < fed ∧ fed < reduced) && dusk

theorem order : recovered true 1 2 3 ∧ ¬recovered true 2 1 3 := by decide

def readings : List Branch := [
  ⟨1316, [["伤寒阴阳易"],["身重"],["少气"],["少腹里急"],["热上冲胸"],["头重不欲举"],["眼花"],["膝胫拘急"]], "烧裈散，或引阴中拘挛"⟩,
  ⟨1321, [["大病差后"],["劳复"]], "枳实栀子豉汤"⟩,
  ⟨1324, [["同方"],["有宿食"]], "另入大黄"⟩,
  ⟨1326, [["伤寒差后"],["更发热"]], "小柴胡汤"⟩,
  ⟨1326, [["伤寒差后"],["更发热"],["脉浮"]], "汗解"⟩,
  ⟨1326, [["伤寒差后"],["更发热"],["沉实"]], "下解"⟩,
  ⟨1328, [["大病差后"],["腰以下水气"]], "牡蛎泽泻散"⟩,
  ⟨1331, [["小便利"]], "止后服"⟩,
  ⟨1333, [["大病差后"],["喜唾"],["久不了了"],["胸上寒"]], "宜理中丸"⟩,
  ⟨1335, [["伤寒解后"],["虚羸"],["少气"],["气逆"],["欲吐"]], "竹叶石膏汤"⟩,
  ⟨1340, [["脉已解"],["日暮微烦"],["病新差"],["强与谷"],["脾胃气弱"],["不消谷"],["损谷"]], "文中记愈"⟩]

theorem branchModels : ∀ r ∈ readings, fires r firstOnly ∧
    ∀ i, i < r.groups.length → ¬fires r (withoutGroup i) := table (by decide)

def findings : List Finding := [
  ⟨"SH14.food", "第398条能否由日暮微烦单独推出原文对饮食的解释？",
   [⟨"SH14", 1314, "辨陰陽易差後勞復病脈證並治第十四"⟩,
    ⟨"SH14", 1321, "〔393〕大病差後，勞復者，枳實梔子豉湯主之。"⟩,
    ⟨"SH14", 1326, "〔394〕傷寒差以後，更發熱，小柴胡湯主之。脈浮者，以汗解之；脈沈實者，以下解之。"⟩,
    ⟨"SH14", 1340, "〔398〕病人脈已解，而日暮微煩，以病新差，人強與穀，脾胃氣尚弱，不能消穀，故令微煩，損穀則愈。"⟩],
   ["按脉已解、日暮、微烦、新愈、强与谷、脾胃尚弱、不能消谷逐项保留。另取新愈、强与谷、损谷依次发生作模型。",
    "第393条劳复与第394条更发热另列，不因同为病后而互换。"],
   "删去新愈或强与谷也会失去本段完整解释。将强与谷提前到新愈之前，不满足这一次序读法。未将“损谷则愈”推广到所有微烦者。",
   .refuted, [``fullCase, ``exactConditions, ``everyOmission, ``order],
   obj [("display",str "新愈后日暮微烦"),("omissions",array (omissions.map flag))]⟩,
  ⟨"SH14.conditions", "按本批逐项列出的读法，每支选足条件与逐组删去有何差别？",
   [⟨"SH14", 1316, "〔392〕傷寒陰陽易之為病，其人身體重，少氣，少腹裏急，或引陰中拘攣，熱上衝胸，頭重不欲舉，眼中生花，膝脛拘急者，燒褌散主之。"⟩,
    ⟨"SH14", 1321, "〔393〕大病差後，勞復者，枳實梔子豉湯主之。"⟩,
    ⟨"SH14", 1324, "右三味，以清漿水七升，空煮取四升，內枳實、梔子，煮取二升，下豉，更煮五六沸，去滓，溫分再服。覆令微似汗。若有宿食者，內大黃如博棋子大五六枚，服之愈。"⟩,
    ⟨"SH14", 1326, "〔394〕傷寒差以後，更發熱，小柴胡湯主之。脈浮者，以汗解之；脈沈實者，以下解之。"⟩,
    ⟨"SH14", 1328, "〔395〕大病差後，從腰以下有水氣者，牡蠣澤瀉散主之。"⟩,
    ⟨"SH14", 1331, "右七味，異搗，下篩為散，更於臼中治之，白飲和，服方寸匕，日三服。小便利，止後服。"⟩,
    ⟨"SH14", 1333, "〔396〕大病差後，喜唾，久不了了，胸上有寒，當以丸藥溫之，宜理中丸。"⟩,
    ⟨"SH14", 1335, "〔397〕傷寒解後，虛羸少氣，氣逆欲吐，竹葉石膏湯主之。"⟩,
    ⟨"SH14", 1340, "〔398〕病人脈已解，而日暮微煩，以病新差，人強與穀，脾胃氣尚弱，不能消穀，故令微煩，損穀則愈。"⟩],
   ["同一支各组并取，组内任选一项。每项只表示提供该句所需的依据，未提供也不推为反面。",
    "每支先取各组首项作为见证，再逐次删去一组。只验此支能否触发，不将禁令、预期或建议当成已发生。",
    "第392条方后异性用物原文单存。第398条为末条，卷后无条号诸篇仍独立定位。"],
   "各支均有满足条件的输入。逐组删去后该支均不触发。结论限于表列条件和各自原句，未证明所有可能读法。",
   .proved, [``branchModels, ``SHCore.exactTest, ``SHCore.witness, ``SHCore.missing, ``SHCore.table],
   branchData readings⟩,
  ⟨"SH14.formulas", "列有“右若干味”的方，逐方列味数与所报是否一致？",
   [⟨"SH14", 1317, "燒褌散方"⟩,
    ⟨"SH14", 1318, "婦人中褌，近隱處，取燒作灰。"⟩,
    ⟨"SH14", 1319, "右一味，水服方寸匕。日三服。小便即利，陰頭微腫，此為愈矣。婦人病，取男子褌燒服。"⟩,
    ⟨"SH14", 1322, "枳實梔子豉湯方"⟩,
    ⟨"SH14", 1323, "枳實（三枚，炙）　梔子（十四個，擘）　香豉（一升，綿裹）"⟩,
    ⟨"SH14", 1324, "右三味，以清漿水七升，空煮取四升，內枳實、梔子，煮取二升，下豉，更煮五六沸，去滓，溫分再服。覆令微似汗。若有宿食者，內大黃如博棋子大五六枚，服之愈。"⟩,
    ⟨"SH14", 1329, "牡蠣澤瀉散方"⟩,
    ⟨"SH14", 1330, "牡蠣（熬）　澤瀉　蜀漆（暖水洗去腥）　葶藶子（熬）　商陸根（熬）　海藻（洗去鹹）　栝蔞根（各等分）"⟩,
    ⟨"SH14", 1331, "右七味，異搗，下篩為散，更於臼中治之，白飲和，服方寸匕，日三服。小便利，止後服。"⟩,
    ⟨"SH14", 1336, "竹葉石膏湯方"⟩,
    ⟨"SH14", 1337, "竹葉（二把）　石膏（一斤）　半夏（半斤，洗）　麥門冬（一升，去心）　人參（二兩）　甘草（二兩，炙）　粳米（半升）"⟩,
    ⟨"SH14", 1338, "右七味，以水一斗，煮取六升，去滓，內粳米，煮米熟，湯成，去米，溫服一升，日三服。"⟩],
   ["只取方题、列药、方后自报味数连续的方段。以各段列药为准，加减、异说及方后另加物不混入。",
    "保留各味原量、原制法与方后全文。“各”字的管辖仍按原列回查，不换算剂量。"],
   "本批所列 4 段逐方一致，任删去首味均破坏计数。计数相合不能推出异本、剂量或方证相同。",
   .proved, [``formulaModels, ``SHFormula.countRule, ``SHFormula.shortList],
   formulaData formulas⟩]

end MedicalHarness.Studies.SH14
