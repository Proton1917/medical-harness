import MedicalHarness.Research
import MedicalHarness.Evidence
import MedicalHarness.Studies.WB05A
import MedicalHarness.Studies.JG21

namespace MedicalHarness.Studies.X14
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Export.Json
open WBCore

/-- 分别取原回答、后书转引、作者另说和所引《心典》的条件，不跨层补字。 -/
def asPath (b : JGCore.Branch) : Path := ⟨b.source.line,b.needs,[b.conclusion]⟩

theorem preserve (b : JGCore.Branch) (facts : List String) :
    b.conclusion ∈ answers (asPath b) facts ↔ JGCore.Applies b facts := by
  rw [answers_iff]
  simp [asPath,JGCore.Applies]

def source : List Path := JG21.first.map asPath
def cited : List Path := (WB05A.paths.drop 2).take 3
def author : List Path := (WB05A.paths.drop 7).take 3
def commentary : List Path := (WB05A.paths.drop 10).take 3

theorem levels :
    cited.map Path.line = [1432,1432,1432] ∧ author.map Path.line = [1436,1436,1436] ∧
    commentary.map Path.line = [1440,1440,1440] ∧
    answers author[2] ["液短"] = [] ∧ answers author[2] ["产后本脏自病","液短"] = ["大便难"] ∧
    answers commentary[2] ["心典","亡津液胃燥","大肠失润"] = ["液病、大便难"] := by decide

theorem records : valid (source ++ cited ++ author ++ commentary) = true ∧
    source.map Path.options = cited.map Path.options ∧
    source.map Path.needs ≠ cited.map Path.needs := by decide

theorem every_path (r : Path) (h : r ∈ source ++ cited ++ author ++ commentary) :
    answers r r.needs ≠ [] ∧ ∀ x ∈ r.needs, answers r (r.needs.filter (· != x)) = [] :=
  trial records.1 r h

/-- 一条路径在联合题内逐项映射为条件和结论。 -/
def localRules (ps : List Path) : List (MedicalHarness.Evidence.Rule String String) :=
  ps.flatMap (fun p => p.options.map fun o => ⟨p.needs,o⟩)

open MedicalHarness.Evidence in
theorem cold_missing :
    (∃ m n, Valid (localRules source) ["亡血复汗"] m ∧ Valid (localRules source) ["亡血复汗"] n ∧
      m "郁冒" ∧ ¬n "郁冒" ∧ ∀ x, x ≠ "郁冒" → (m x ↔ n x)) ∧
    (∀ m, Valid (localRules cited) ["亡血复汗"] m → m "郁冒") :=
  ⟨JG21.coldOpen, (derives_iff _ _ _).mp (by decide)⟩

def full := source[1]'(by decide)
def shorter := cited[1]'(by decide)

theorem forward {x : List String} (h : "郁冒" ∈ answers full x) :
    "郁冒" ∈ answers shorter x :=
  (answers_iff _ _ _).mpr ⟨fun k p => ((answers_iff _ _ _).mp h).1 k
    (by change k ∈ ["亡血复汗"] at p; simp at p; subst k; decide),by decide⟩

theorem strict :
    "郁冒" ∈ answers full ["亡血复汗","寒多"] ∧
    "郁冒" ∈ answers shorter ["亡血复汗"] ∧
    "郁冒" ∉ answers full ["亡血复汗"] := by decide

/-- 只对同一结果“大便难”比较两个前件。额外判定病因唯一会排斥并存。 -/
def Causes (loss dry short hard : Prop) :=
  (loss → dry → hard) ∧ (short → hard)

theorem alternative :
    Causes True True False True ∧ Causes False False True True ∧
    Causes True True True True ∧ Causes False False False True :=
  ⟨⟨fun _ => id,fun _ => trivial⟩,⟨fun _ _ => trivial,id⟩,
   ⟨fun _ => id,id⟩,⟨fun _ _ => trivial,fun _ => trivial⟩⟩

theorem exclusivity {a b c d : Prop} (r : Causes a b c d) (ha : a) (hb : b)
    (hc : c) (unique : d → a ∧ b → ¬c) : False :=
  unique (r.1 ha hb) ⟨ha,hb⟩ hc

def findings : List Finding := [
  ⟨"X14.quotation","产后三病之名相同，转引的条件是否相同？",
    [⟨"JG21",2863,"一者病痙，二者病鬱冒，三者大便難"⟩,
      ⟨"JG21",2863,"新產血虛，多汗出，喜中風，故令病痙"⟩,
      ⟨"WB05A",1432,"新產血虛，多汗出，喜中風，故令人病痙"⟩,
      ⟨"JG21",2863,"亡血復汗，寒多，故令鬱冒"⟩,
      ⟨"WB05A",1432,"一者病痙，二者病鬱冒，三者大便難"⟩,⟨"WB05A",1432,"亡血復汗，故令鬱冒"⟩],
    ["限新产语境。第四层心典独立列出。比较郁冒时暂将寒多读作前件之一，转引按本句明文。"],
    "三病名称依次对应。满足原回答郁冒条件的证据可触发转引路径，反向不成立。仅知亡血复汗，原回答容许发生和未发生郁冒两种解释。转引未写寒多，不算作明说无寒。",
    .refuted,[``JG21.three,``JG21.coldEntails,``records,``preserve,``every_path,``cold_missing,``forward,``strict],obj [("answer",rows (source.map describe)),("quotation",rows (cited.map describe))]⟩,
  ⟨"X14.cause","同为大便难，能否反推唯一成因？",
    [⟨"JG21",2863,"亡津液，胃燥，故大便難"⟩,
      ⟨"WB05A",1436,"按產後亦有不因中風，而本臟自病鬱冒、痙厥、大便難三大證者"⟩,⟨"WB05A",1436,"液短則大便難"⟩,
      ⟨"WB05A",1440,"血虛汗出，筋脈失養，風入而益其勁，此筋病也"⟩,
      ⟨"WB05A",1440,"亡陰血虛，陽氣遂厥，而寒復郁之，則頭眩而目瞀，此神病也"⟩,
      ⟨"WB05A",1440,"亡津液胃燥，則大腸失其潤而大便難，此液病也"⟩],
    ["限新产且本脏自病的对照，亡津液并胃燥、液短分别作充分条件，不预设两词等价。","心典所述中间过程和筋病、神病、液病分类另记。"],
    "相同结果可由不同前件支持，两个前件也可并存。额外规定两项互斥才与共现例冲突。不能反推实际病因。",
    .refuted,[``levels,``alternative,``exclusivity],obj [("author",rows (author.map describe)),
      ("quoted_commentary",rows (commentary.map describe))]⟩]

end MedicalHarness.Studies.X14
