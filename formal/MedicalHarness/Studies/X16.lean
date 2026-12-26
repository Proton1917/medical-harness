import MedicalHarness.Studies.LS19
import MedicalHarness.Studies.WB00B
import MedicalHarness.Studies.Conflict

/-! 两书第五禁刺的同一性只比较条件。保留原引及后文注文各自的文字。 -/
namespace MedicalHarness.Studies.X16
open MedicalHarness.Research MedicalHarness.Export WBCore

def original : Path := ⟨45,["热病","汗大出","呕","下血"],["不可刺"]⟩
def corrected : Path := ⟨45,["热病","汗不出","呕","下血"],["不可刺"]⟩
def earlier : Path := ⟨2416,["热病","汗不出","呕","下血"],["不可刺"]⟩

theorem in_context :
    original ∈ WB00B.paths ∧ corrected ∉ WB00B.paths ∧
    valid [original,corrected,earlier] = true ∧
    answers original corrected.needs = [] ∧ answers corrected original.needs = [] := by decide

theorem same_inputs (given : List String) : answers corrected given = answers earlier given := rfl

theorem exact_condition (g : List String) :
    "不可刺" ∈ answers corrected g ↔
    "热病" ∈ g ∧ "汗不出" ∈ g ∧ "呕" ∈ g ∧ "下血" ∈ g := by
  simp [answers_iff,corrected]

/-- 两处俱提禁刺并不说明两套条件能同时满足。先固定呕与下血，允许时点分开。 -/
structure Observation where
  sweat : Nat → Prop
  heavy : Nat → Prop
  cited : Nat

def base (x : Observation) := ∀ t, x.heavy t → x.sweat t

inductive Premise | first | second | same deriving DecidableEq

def applies (x : Observation) : Premise → Prop
  | .first => (LS19.fifth (x.sweat 0) (x.heavy 0) True True).1
  | .second => (LS19.fifth (x.sweat x.cited) (x.heavy x.cited) True True).2
  | .same => x.cited = 0

def witness (drop : Premise) : Observation :=
  match drop with
  | .first => ⟨fun _ => True,fun _ => True,0⟩
  | .second => ⟨fun _ => False,fun _ => False,0⟩
  | .same => ⟨(· = 1),(· = 1),1⟩

theorem released (i : Premise) :
    base (witness i) ∧ ∀ j, j ≠ i → applies (witness i) j := by
  cases i <;> constructor
  all_goals first | exact fun _ h => h | intro j diff; cases j <;> simp_all [applies,witness,LS19.fifth]

theorem minimal : Conflict.Minimal base applies := by
  refine ⟨?_,fun i => ⟨_,released i⟩⟩
  intro x h p
  have a := p .second
  have eq : x.cited = 0 := p .same
  simp only [applies,eq] at a
  exact LS19.incompatible (h 0) (p .first) a

def premises : List Premise := [.first,.second,.same]

theorem verdict (keep : Premise → Bool) :
    Conflict.conflict premises keep = true ↔ ¬Conflict.feasible base applies (fun i => keep i = true) :=
  Conflict.check_iff minimal premises (by intro i; cases i <;> decide) keep

def quotes : List Quote := [
  ⟨"LS19",2416,"五曰，汗不出，嘔下血者，死。"⟩,
  ⟨"WB00B",45,"五曰汗大出，嘔。下血者死。"⟩,
  ⟨"WB00B",57,"汗不出為邪陽盛，嘔為正陽衰；下血者，熱邪深入不得外出"⟩,
  ⟨"WB00B",57,"以上九條，雖皆不可刺，後文亦間立治法，亦有可生者。"⟩]

def findings : List Finding := [
  ⟨"X16.minimum","第五禁刺按《温病条辨》原引读，两书的条件何时无法并存？",quotes,
   ["固定热病、呕、下血，汗大出蕴含出汗。一个观察对象容许不同时点。",
    "另要求灵枢条件成立、温病原引条件成立、两处对应同一时点。"],
   "三项同时成立会要求同一时点既出汗又不出汗。错开时点有相容模型，撤去任一书的条件也有。条件相冲不等于两条禁令相反。",
   .proved,[``LS19.comparison,``LS19.incompatible,``released,``minimal,``verdict,
     ``Conflict.proper_iff,``Conflict.subsets_cover],
   Conflict.encode premises (fun
     | .first => "灵枢分支成立"
     | .second => "温病原引分支成立"
     | .same => "时点相同")⟩,
  ⟨"X16.adopted","按《灵枢》和吴氏后文读作汗不出，两个分支还会分离吗？",quotes,
   ["呕和下血按并见读。只比较热病篇第五项所列条件和禁刺结论。",
    "保留电子底本原引的汗大出。未列出汗证据不代替汗不出。"],
   "采用读法下，两处在任一相同输入上的结果一致。热病、汗不出、呕、下血缺一项即不能据此项推出禁刺。九项以外的处置及生死不在这个等价关系内。",
   .proved,[``in_context,``same_inputs,``exact_condition,``answers_iff,``trial],
   .obj [("原引",describe original),("校读",describe corrected),("灵枢",describe earlier)]⟩]

end MedicalHarness.Studies.X16
