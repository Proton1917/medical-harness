import MedicalHarness.Studies.JGReason

namespace MedicalHarness.Studies.JG09
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.JGCore MedicalHarness.Studies.JGReason

def q1964 : Quote := ⟨"JG09", 1964, "〔9.1〕師曰：夫脈當取太過不及，陽微陰弦，即胸痹而痛，所以然者，責其極虛也。今陽虛知在上焦，所以胸痹、心痛者，以其陰弦故也。"⟩
def q1966 : Quote := ⟨"JG09", 1966, "〔9.2〕平人無寒熱，短氣不足以息者，實也。"⟩
def q1968 : Quote := ⟨"JG09", 1968, "〔9.3〕胸痹之病，喘息咳唾，胸背痛，短氣，寸口脈沉而遲，關上小緊數，栝蔞薤白白酒湯主之。"⟩
def q1973 : Quote := ⟨"JG09", 1973, "〔9.4〕胸痹不得臥，心痛徹背者，栝蔞薤白半夏湯主之。"⟩
def q1978 : Quote := ⟨"JG09", 1978, "〔9.5〕胸痹心中痞，留氣結在胸，胸滿，脅下逆搶心，枳實薤白桂枝湯主之；人參湯亦主之。"⟩
def q1986 : Quote := ⟨"JG09", 1986, "〔9.6〕胸痹，胸中氣塞，短氣，茯苓杏仁甘草湯主之；橘枳薑湯亦主之。"⟩
def q1992 : Quote := ⟨"JG09", 1992, "右三味，以水五升，煮取二升，分溫再服。（《肘後》《千金》云：治胸痹，胸中愊愊如滿，噎塞習習如癢，喉中澀燥，唾沫。）"⟩
def q1994 : Quote := ⟨"JG09", 1994, "〔9.7〕胸痹緩急者，薏苡附子散主之。"⟩
def q1999 : Quote := ⟨"JG09", 1999, "〔9.8〕心中痞，諸逆，心懸痛，桂枝生薑枳實湯主之。"⟩
def q2004 : Quote := ⟨"JG09", 2004, "〔9.9〕心痛徹背，背痛徹心，烏頭赤石脂丸主之。"⟩
def q2010 : Quote := ⟨"JG09", 2010, "九痛丸：治九種心痛。"⟩

def branches : List Branch := [
  ⟨q1964, ["阳微","阴弦"], "胸痹而痛", "正文"⟩,
  ⟨q1966, ["平人","无寒热","短气不足以息"], "实", "正文"⟩,
  ⟨q1968, ["胸痹","喘息咳唾","胸背痛","短气","寸口沉迟","关上小紧数"], "栝蒌薤白白酒汤", "正文"⟩,
  ⟨q1973, ["胸痹","不得卧","心痛彻背"], "栝蒌薤白半夏汤", "正文"⟩,
  ⟨q1978, ["胸痹","心中痞","留气结胸","胸满","胁下逆抢心"], "枳实薤白桂枝汤", "正文"⟩,
  ⟨q1978, ["胸痹","心中痞","留气结胸","胸满","胁下逆抢心"], "人参汤", "正文"⟩,
  ⟨q1986, ["胸痹","胸中气塞","短气"], "茯苓杏仁甘草汤", "正文"⟩,
  ⟨q1986, ["胸痹","胸中气塞","短气"], "橘枳姜汤", "正文"⟩,
  ⟨q1992, ["胸痹","胸中愊愊如满","噎塞习习如痒","喉中涩燥","唾沫"], "橘枳姜汤", "肘后与千金"⟩,
  ⟨q1994, ["胸痹","缓急"], "薏苡附子散", "正文"⟩,
  ⟨q1999, ["心中痞","诸逆","心悬痛"], "桂枝生姜枳实汤", "正文"⟩,
  ⟨q2004, ["心痛彻背","背痛彻心"], "乌头赤石脂丸", "正文"⟩,
  ⟨q2010, ["九种心痛"], "九痛丸", "附方"⟩]

def trials : List Context := [
  ["心痛彻背"],
  ["胸痹","不得卧","心痛彻背"],
  ["背痛彻心","心痛彻背"],
  ["胸痹","不得卧","心痛彻背","背痛彻心"],
  ["胸痹","胸中气塞","短气"]]

theorem compatible (x : Context) : MedicalHarness.Evidence.Valid (rules branches) x (· ∈ outcomes branches x) := by
  unfold outcomes
  rw [← bridge]
  exact MedicalHarness.Evidence.witness _ _

theorem verified : branches.all test = true := all_tests branches

theorem comparisons : trials.map (outcomes branches) =
    [[],["栝蒌薤白半夏汤"],["乌头赤石脂丸"],["栝蒌薤白半夏汤","乌头赤石脂丸"],["茯苓杏仁甘草汤","橘枳姜汤"]] := by decide

inductive Site | heart | back deriving DecidableEq
def oneWay (a b : Site) : Prop := a = .heart ∧ b = .back
theorem directions : oneWay .heart .back ∧ ¬oneWay .back .heart :=
  ⟨⟨rfl,rfl⟩,fun h => by cases h.1⟩
theorem bothDirections {r : Site → Site → Prop} (symm : ∀ a b, r a b → r b a)
    (forward : r .heart .back) : r .heart .back ∧ r .back .heart :=
  ⟨forward,symm _ _ forward⟩

def findings : List Finding := [
  { id := "JG09.branches"
    question := "胸背痛的牵引方向如何影响原文分支？"
    evidence := [q1964, q1966, q1968, q1973, q1978, q1986, q1992, q1994, q1999, q2004, q2010]
    premises := ["逐条核对摘录中的条件，缺项表示没有该项依据。下列结论仅在本表给定读法中解释。","第四条要求不得卧和心痛彻背，第九条列明两方向。第五、六条的亦主之表示原文另列一方。"]
    result := "单有心痛彻背不能触发第九条。第四条与第九条可只满足其一，也可同时满足。第六条两方同列不推出必须合用。"
    status := .proved
    proofs := [``verified, ``compatible, ``comparisons, ``exact_select, ``exact_support, ``withdraw, ``JGReason.exact, ``directions, ``bothDirections]
    data := report branches trials }
  , { id := "JG09.direction"
      question := "心痛彻背就一定有背痛彻心吗？"
      evidence := [q1973, q2004]
      premises := ["第四条要求不得卧和心痛彻背，第九条列明两方向。第五、六条的亦主之表示原文另列一方。","以起处和所至组成有方向的关系。没有增设关系对称性。"]
      result := "只含从心到背的一条关系能满足第四条的方向前提，不能满足第九条的双向要求。"
      status := .refuted
      proofs := [``compatible, ``directions, ``bothDirections]
      data := Json.array (trials.map (traceJson branches)) }]

end MedicalHarness.Studies.JG09
