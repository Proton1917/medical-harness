import MedicalHarness.Studies.JGReason

namespace MedicalHarness.Studies.JG08
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.JGCore MedicalHarness.Studies.JGReason

def q1945 : Quote := ⟨"JG08", 1945, "〔8.1〕師曰：病有奔豚，有吐膿，有驚怖，有火邪，此四部病，皆從驚發得之。師曰：奔豚病，從少腹起，上衝咽喉，發作欲死，復還止，皆從驚恐得之。"⟩
def q1947 : Quote := ⟨"JG08", 1947, "〔8.2〕奔豚氣上衝胸，腹痛，往來寒熱，奔豚湯主之。"⟩
def q1952 : Quote := ⟨"JG08", 1952, "〔8.3〕發汗後，燒鍼令其汗，鍼處被寒，核起而赤者，必發奔豚，氣從少腹上至心，灸其核上各一壯，與桂枝加桂湯主之。"⟩
def q1957 : Quote := ⟨"JG08", 1957, "〔8.4〕發汗後，臍下悸者，欲作奔豚，茯苓桂枝甘草大棗湯主之。"⟩

def branches : List Branch := [
  ⟨q1945, ["奔豚"], "惊恐为所从", "正文"⟩,
  ⟨q1945, ["吐脓"], "惊发为所从", "正文"⟩,
  ⟨q1945, ["惊怖"], "惊发为所从", "正文"⟩,
  ⟨q1945, ["火邪"], "惊发为所从", "正文"⟩,
  ⟨q1945, ["奔豚"], "少腹起，上冲咽喉，复还止", "正文"⟩,
  ⟨q1947, ["奔豚气上冲胸","腹痛","往来寒热"], "奔豚汤", "正文"⟩,
  ⟨q1952, ["发汗后","烧针令汗","针处被寒","核起而赤"], "必发奔豚", "正文"⟩,
  ⟨q1952, ["发汗后","烧针令汗","针处被寒","核起而赤","气从少腹上至心"], "桂枝加桂汤", "正文"⟩,
  ⟨q1957, ["发汗后","脐下悸"], "欲作奔豚", "正文"⟩,
  ⟨q1957, ["发汗后","脐下悸"], "茯苓桂枝甘草大枣汤", "正文"⟩]

def trials : List Context := [
  ["奔豚"],
  ["发汗后"],
  ["发汗后","脐下悸"],
  ["发汗后","烧针令汗","针处被寒","核起而赤"]]

theorem compatible (x : Context) : MedicalHarness.Evidence.Valid (rules branches) x (· ∈ outcomes branches x) := by
  unfold outcomes
  rw [← bridge]
  exact MedicalHarness.Evidence.witness _ _

theorem verified : branches.all test = true := all_tests branches

theorem comparisons : trials.map (outcomes branches) =
    [["惊恐为所从","少腹起，上冲咽喉，复还止"],[],["欲作奔豚","茯苓桂枝甘草大枣汤"],["必发奔豚"]] := by decide

structure Course where
  sweated : Prop
  palpitation : Prop
  impending : Prop
  occurredLater : Prop

def Reading (c : Course) := c.sweated → c.palpitation → c.impending
def episode (future : Prop) : Course := ⟨True, True, True, future⟩

theorem early {c : Course} (h : Reading c) (a : c.sweated) (p : c.palpitation) :
    c.impending := h a p

theorem both (future : Prop) :
    Reading (episode future) ∧ (episode future).sweated ∧ (episode future).palpitation ∧
    ((episode future).occurredLater ↔ future) := ⟨fun _ _ => trivial,trivial,trivial,Iff.rfl⟩

theorem not_guaranteed : ¬ ∀ c : Course, Reading c → c.sweated → c.palpitation → c.occurredLater :=
  fun h => h (episode False) (both False).1 trivial trivial

def findings : List Finding := [
  { id := "JG08.branches"
    question := "如何区分第八篇的已发、必发与欲作？"
    evidence := [q1945, q1947, q1952, q1957]
    premises := ["逐条核对摘录中的条件，缺项表示没有该项依据。下列结论仅在本表给定读法中解释。","欲作读为对后时可能发作的判断。第一条描述已发情形，第三条的必发另取其全部前提。没有把后时已经发作列为第四条结论。"]
    result := "第三条的明示组合和第四条的发汗后脐下悸分别支持必发和欲作。第四条没有提供发作完成的观察。"
    status := .proved
    proofs := [``verified, ``compatible, ``comparisons, ``exact_select, ``exact_support, ``withdraw, ``JGReason.exact, ``early, ``both, ``not_guaranteed]
    data := report branches trials }
  , { id := "JG08.future"
      question := "欲作能推出下一时刻必定发作吗？"
      evidence := [q1945, q1952, q1957]
      premises := ["欲作读为对后时可能发作的判断。第一条描述已发情形，第三条的必发另取其全部前提。没有把后时已经发作列为第四条结论。","两个时点分别记录，第四条只约束早一时点。"]
      result := "同一早期条件下，后一时点发作或没有发作各有满足模型。"
      status := .insufficient
      proofs := [``compatible, ``both, ``early, ``not_guaranteed]
      data := Json.array (trials.map (traceJson branches)) }]

end MedicalHarness.Studies.JG08
