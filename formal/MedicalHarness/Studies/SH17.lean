import MedicalHarness.Studies.SHCore

namespace MedicalHarness.Studies.SH17
open MedicalHarness.Research MedicalHarness.Export Json
open MedicalHarness.Studies.SHCore

/-- 只比较抽象四元组的可识别性。序号是五个匿名位置，未分配给原文。 -/
def choices (n : Nat) := (List.range 5).filter (· != n)

theorem sameCount :
    (choices 0).length = 4 ∧ (choices 1).length = 4 ∧
    0 ∉ choices 0 ∧ 0 ∈ choices 1 := by decide

theorem notIdentified : ¬∀ x y : List Nat, x.Nodup → y.Nodup →
    x.length = 4 → y.length = 4 → (0 ∈ x ↔ 0 ∈ y) := by
  intro h
  exact sameCount.2.2.1 ((h _ _ (by decide : (choices 0).Nodup)
    (by decide : (choices 1).Nodup) sameCount.1 sameCount.2.1).mpr sameCount.2.2.2)

def stop (spring hit : Bool) := (spring,hit)

theorem independent : stop true true = (true,true) ∧ stop true false = (true,false) := by decide

def readings : List Branch := [
  ⟨1369, [["发汗多"],["亡阳"],["谵语"]], "不可下，与柴胡桂枝汤"⟩,
  ⟨1376, [["春"]], "宜吐"⟩,
  ⟨1377, [["用吐汤"],["中病"]], "即止"⟩,
  ⟨1378, [["胸上诸实"],["胸郁痛"],["不能食"],["欲按"],["反有涎唾"],["下利日十余行"],["脉反迟"],["寸微滑"]], "可吐，吐之利止"⟩,
  ⟨1379, [["宿食"],["上脘"]], "当吐"⟩,
  ⟨1380, [["手足厥冷"],["脉乍结"],["心下满"],["烦"],["欲食不能食"]], "病在胸中，当吐"⟩]

theorem branchModels : ∀ r ∈ readings, fires r firstOnly ∧
    ∀ i, i < r.groups.length → ¬fires r (withoutGroup i) := table (by decide)

def findings : List Finding := [
  ⟨"SH17.reference", "第十八篇“合四证”是否能单凭数目确定所指？",
   [⟨"SH17", 1366, "卷第八"⟩,
    ⟨"SH17", 1368, "辨發汗後病脈證並治第十七"⟩,
    ⟨"SH17", 1369, "發汗多亡陽，譫語者，不可下，與柴胡桂枝湯。和其榮衛，以通津液，後自愈。"⟩,
    ⟨"SH17", 1370, "此一卷，第十七篇，凡三十一證，前有詳說。"⟩,
    ⟨"SH17", 1372, "辨不可吐第十八"⟩,
    ⟨"SH17", 1373, "合四證，已具太陽篇中。"⟩,
    ⟨"SH17", 1375, "辨可吐第十九"⟩,
    ⟨"SH17", 1376, "大法，春宜吐。"⟩,
    ⟨"SH17", 1377, "凡用吐湯，中病即止，不必盡劑也。"⟩],
   ["篇题和合计仅作回指。假定有五个匿名候选位置，比较两个无重复的四元集合，不把匿名位置分配到条号。",
    "太阳篇第23条可见不可更吐，第166条方后另有限定瓜蒂散的禁令。药物禁令不自动上升为一切不可吐。"],
   "仅知四证和回指太阳篇，不能确定任一候选是否在内。第十七篇三十一证也只按声明登记，未补造条次。第十九篇春宜吐和中病止各有条件。",
   .insufficient, [``sameCount, ``notIdentified, ``independent],
   obj [("display",str "太阳篇回指"),("reported",array [num 31,num 4]),("anonymous_sizes",array ([0,1].map fun n => num (choices n).length)),("resolved",Json.null)]⟩,
  ⟨"SH17.conditions", "按本批逐项列出的读法，每支选足条件与逐组删去有何差别？",
   [⟨"SH17", 1369, "發汗多亡陽，譫語者，不可下，與柴胡桂枝湯。和其榮衛，以通津液，後自愈。"⟩,
    ⟨"SH17", 1376, "大法，春宜吐。"⟩,
    ⟨"SH17", 1377, "凡用吐湯，中病即止，不必盡劑也。"⟩,
    ⟨"SH17", 1378, "病胸上諸實，胸中鬱鬱而痛，不能食，欲使人按之，而反有涎唾，下利日十餘行，其脈反遲，寸口脈微滑，此可吐之，吐之利則止。"⟩,
    ⟨"SH17", 1379, "宿食在上脘者，當吐之。"⟩,
    ⟨"SH17", 1380, "病人手足厥冷，脈乍結，以客氣在胸中。心下滿而煩，欲食不能食者，病在胸中，當吐之。"⟩],
   ["同一支各组并取，组内任选一项。每项只表示提供该句所需的依据，未提供也不推为反面。",
    "每支先取各组首项作为见证，再逐次删去一组。只验此支能否触发，不将禁令、预期或建议当成已发生。",
    "末段“乍结”不改作第355条“乍紧”。回指的准确范围待考。"],
   "各支均有满足条件的输入。逐组删去后该支均不触发。结论限于表列条件和各自原句，未证明所有可能读法。",
   .proved, [``branchModels, ``SHCore.exactTest, ``SHCore.witness, ``SHCore.missing, ``SHCore.table],
   branchData readings⟩]

end MedicalHarness.Studies.SH17
