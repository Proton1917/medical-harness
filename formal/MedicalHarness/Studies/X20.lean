import MedicalHarness.Studies.SH07B
import MedicalHarness.Studies.JGMoreRows
import MedicalHarness.Studies.SHMoreSteps

/-! 十枣汤。同一药目、计量文字和方后触发条件须分别比较。 -/
namespace MedicalHarness.Studies.X20
open MedicalHarness.Research MedicalHarness.Export

def song := SH07B.formulas[0]
def jin := JGMore.formsJG12B[0]
def names (ds : List SHFormula.Drug) := ds.map (·.raw)

theorem columns :
    song.headingLine = 656 ∧ jin.heading.line = 2218 ∧
    names song.drugs = names jin.drugs ∧ names jin.drugs = ["芫花","甘遂","大戟"] ∧
    song.count = 3 ∧ jin.stated = some 3 ∧ jin.shared = [(1,3)] ∧
    "大棗" ∉ names song.drugs ∧ "大棗" ∉ names jin.drugs := by decide

def transmitted := ("八合","一錢匕")
def collation (liquid measure : Bool) :=
  (if liquid then "八合" else "六合",if measure then "一錢匕" else "一錢七分")

theorem compare_iff (l m : Bool) :
    collation l m = transmitted ↔ l = true ∧ m = true := by
  cases l <;> cases m <;> decide

/-- 所比较的是“下”是否发生和其后病是否仍在。未知的后果只在已下分支有意义。 -/
def nextSong (evacuated persists : Prop) := evacuated ∧ persists
def nextJin (evacuated : Prop) := ¬evacuated

def repeatNote := SHMoreSteps.notes07B[2]

theorem anchored : repeatNote.line = 658 ∧ repeatNote.requires = ["下后","病不除"] ∧
    repeatNote.thenText = "明日更服加半钱" ∧
    SHMoreSteps.triggered repeatNote [0] = [] ∧
    SHMoreSteps.triggered repeatNote [1] = [] := by decide

theorem disjoint {e p : Prop} (a : nextSong e p) (b : nextJin e) : False := b a.1

theorem witnesses :
    (nextSong True True ∧ ¬nextJin True) ∧
    (nextJin False ∧ ¬nextSong False True) ∧
    (¬nextSong True False ∧ ¬nextJin True) := by
  simp [nextSong,nextJin]

def casesData := Json.array ([false,true].flatMap fun l => [false,true].map fun m =>
  let pair := collation l m
  Json.obj [("校初取量",.flag l),("校强人量",.flag m),("取量原词",.str pair.1),
    ("强人量原词",.str pair.2),("同伤寒两项",.flag (pair == transmitted))])

def quotes : List Quote := [
  ⟨"SH07B",656,"十棗湯方"⟩,⟨"SH07B",657,"芫花（熬）　甘遂　大戟"⟩,
  ⟨"SH07B",658,song.directions⟩,jin.heading,jin.listSource,
  ⟨"JG12B",2220,"右三味，搗篩，以水一升五合，先煮肥大棗十枚。取六合，去滓，內藥末，強人服一錢七分，羸人服半錢，平旦溫服之；不下者，明日更加半錢。得快下後，糜粥自養。"⟩]

def findings : List Finding := [
  ⟨"X20.measures","两书十枣汤主列相同，枣汤取量和强人量的文字也相同吗？",quotes,
   ["沿用两书的原方表，只计主列。大枣在先煮语中出现，未并入三味。按原词比较两处量，不换算钱匕。",
    "《金匮》两处各自比较底本和另本。取量与强人量的校读依据分见本篇两案。"],
   "主列三项同序。底本两处量词不同，只有同时采用八合和一钱匕时，这两项才同《伤寒论》。其他步骤与适用条件仍须另核。",
   .proved,[``columns,``compare_iff,``JGMore.compareJG12B],
   .obj [("主列原词",.strings (names jin.drugs)),("对照",casesData)]⟩,
  ⟨"X20.repeat","两处量校读相同，能否共用次日再服的触发条件？",quotes,
   ["同一次观察中，按《伤寒论》下后且病不除、《金匮》未下两句的字面分支比较。",
    "已下、未下均要有证据。只判原有条件，不以沉默作未下，不推断实际疗效。"],
   "已下而病未除只符合前者，未下只符合后者，已下而病已除两者都不符合。两种条件不能在同一次观察中同时成立。",
   .refuted,[``anchored,``SHMoreSteps.exact,``witnesses,``disjoint],
   .obj [("伤寒条件",.strings repeatNote.requires),("金匮条件",.strings ["不下"])]⟩]

end MedicalHarness.Studies.X20
