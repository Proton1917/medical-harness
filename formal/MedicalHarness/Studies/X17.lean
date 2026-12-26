import MedicalHarness.Studies.YearReading
import MedicalHarness.Studies.WB00B

/-! 《原病篇》节引《六元正纪大论》。以整轮干支验证纪名，只改处在岁支位置的字。 -/
namespace MedicalHarness.Studies.X17
open MedicalHarness.Research MedicalHarness.Export SW71A YearReading

def calendar := governments.flatMap Government.years
def paired (y : String) := y.toList.getLast? == some '巳' || y.toList.getLast? == some '亥' 
def literal (y : String) := y == "己亥"
def entries := calendar.filter paired
def government := (governments.filter (fun g => g.sky == "厥阴")).flatMap Government.years
def six := ["辰戌","卯酉","寅申","丑未","子午","巳亥"]

theorem branch_pairs :
    (six.flatMap String.toList).Nodup ∧
    (six.flatMap String.toList).length = 12 ∧
    branch.all (fun s => six.any fun pair => pair.toList.any (fun c => [c] == s.toList)) = true ∧
    ("己" ∉ branch ∧ "己" ∈ stem) := by decide

set_option maxHeartbeats 2000000 in
theorem alignment :
    entries = government ∧ entries.length = 10 ∧ entries.Nodup ∧
    calendar.filter literal = ["己亥"] ∧ "己亥" ∈ entries ∧
    "丁巳" ∈ entries ∧ literal "丁巳" = false ∧
    (governments.filter (fun g => g.sky == "厥阴")).map Government.sourceLine = [1680] := by decide

theorem exact {y : String} :
    y ∈ government ↔ y ∈ labels full ∧ (y.toList.getLast? == some '巳' || y.toList.getLast? == some '亥' ) = true := by
  rw [← alignment.1,corresponds]
  exact List.mem_filter

theorem location :
    schedule "丁巳" 5 = ["畏火司令"] ∧ schedule "己亥" 5 = ["畏火司令"] ∧
    schedule "丁巳" 4 ≠ ["畏火司令"] ∧ schedule "甲辰" 5 ≠ ["畏火司令"] := by decide

def findings : List Finding := [
  ⟨"X17.branches","两处纪名的己亥若按单一干支年读，能覆盖厥阴所列岁名吗？",
   [⟨"WB00B",26,"己亥之歲，終之氣，其病溫厲"⟩,
    ⟨"SW71A",1675,"己亥之紀也"⟩,⟨"SW71A",1675,"丁巳天符，丁亥天符"⟩,
    ⟨"SW71A",1677,"己巳、己亥"⟩,⟨"SW71A",1680,"終之氣，畏火司令"⟩,
    ⟨"SW71A",1680,"其病溫厲"⟩],
   ["以六政所列六十岁为比较范围。厥阴纪名按岁支配对读，保留六元段具体年份中的天干己。",
    "《温病条辨》原病篇第一条的终之气对应每政第六气。两书的岁名与气次分别核对。"],
   "单年读只能选出己亥，丁巳就是反例。采用巳亥两支恰好选出厥阴十岁。其中仍有真正的己亥年，不能在全书把己替换为巳。",
   .refuted,[``SW71A.coverage,``YearReading.complete,``branch_pairs,``alignment,``exact,``location],
   .obj [("岁支配对",.strings six),("单年读",.strings (calendar.filter literal)),
         ("岁支读",.strings entries),("厥阴原表",.strings government),
         ("丁巳终气",.strings (schedule "丁巳" 5)),("己亥终气",.strings (schedule "己亥" 5))]⟩]

end MedicalHarness.Studies.X17
