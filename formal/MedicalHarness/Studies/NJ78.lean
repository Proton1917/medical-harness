import MedicalHarness.Research
import MedicalHarness.Studies.NJCore

namespace MedicalHarness.Studies.NJ78
open MedicalHarness.Research MedicalHarness.Export
open MedicalHarness.Studies.NJCore

def action : Table := [
  (["知为针"], ["信左"]),
  (["不知为针"], ["信右"]),
  (["当刺"], ["左手厌按营俞","弹而努","爪而下","候气如动脉","顺针"]),
  (["得气","推而内"], ["补"]),
  (["得气","动而伸"], ["泻"]),
  (["初不得气"], ["男外女内"]),
  (["复不得气"], ["十死不治"])]

theorem action_cases :
    applyTable action ["推而内"] = [] ∧
    applyTable action ["得气","推而内"] = ["补"] ∧
    applyTable action ["得气","动而伸"] = ["泻"] ∧
    applyTable action ["初不得气"] = ["男外女内"] := by decide

def meet : Table := [
  (["迎而夺"], ["泻子"]),
  (["随而济"], ["补母"]),
  (["心病","泻手心主俞"], ["迎而夺"]),
  (["心病","补手心主井"], ["随而济"]),
  (["气来实牢"], ["得"]),
  (["气来濡虚"], ["失"])]

theorem meet_cases :
    applyTable meet ["心病","泻手心主俞"] = ["迎而夺"] ∧
    applyTable meet ["心病","泻手心主井"] = [] ∧
    applyTable meet ["心病","补手心主井"] = ["随而济"] ∧
    applyTable meet ["气来实牢"] = ["得"] ∧
    applyTable meet ["气来濡虚"] = ["失"] := by decide

def entry : Table := [
  (["左手见气来"], ["乃内针"]),
  (["针入","见气尽"], ["乃出针"])]

theorem entry_cases :
    applyTable entry ["左手见气来"] = ["乃内针"] ∧
    applyTable entry ["针入","见气尽"] = ["乃出针"] ∧
    applyTable entry ["见气尽"] = [] := by decide

def disease : Table := [
  (["肝实","肺虚"], ["肝木肺金","当知金平木"]),
  (["肺实","肝虚","微少气","不补肝","反重实肺"], ["实实虚虚","损不足益有余","中工所害"])]

theorem disease_cases :
    applyTable disease ["肝实","肺虚"] = ["肝木肺金","当知金平木"] ∧
    applyTable disease ["肺实","肝虚","微少气"] = [] ∧
    applyTable disease ["肺实","肝虚","微少气","不补肝","反重实肺"] = ["实实虚虚","损不足益有余","中工所害"] ∧
    applyTable disease ["肝实","肺虚","微少气","不补肝","反重实肺"] = ["肝木肺金","当知金平木"] := by decide


def Timed (arrive enter spent leave : Nat) :=
  arrive < enter ∧ enter < spent ∧ spent < leave

theorem timeline : Timed 1 2 3 4 := ⟨by decide, by decide, by decide⟩
theorem order {a i s o : Nat} (h : Timed a i s o) : a < o ∧ ¬ o ≤ i := by
  unfold Timed at h
  omega

structure Record where
  illness : Terms
  pulseFull : Bool

def clinicalFacts (first : Bool) : Terms :=
  if first then ["肝实","肺虚"] else ["肺实","肝虚","微少气","不补肝","反重实肺"]
def Meaning (first : Bool) (r : Record) :=
  r.illness = clinicalFacts first ∧
  (if first then "当知金平木" else "损不足益有余") ∈ applyTable disease r.illness

theorem both_examples (first : Bool) :
    ∃ a b, Meaning first a ∧ Meaning first b ∧ a.pulseFull = true ∧ b.pulseFull = false := by
  refine ⟨⟨clinicalFacts first,true⟩,⟨clinicalFacts first,false⟩,
    ⟨rfl,?_⟩,⟨rfl,?_⟩,rfl,rfl⟩ <;> cases first <;> decide

def findings : List Finding := [
  { id := "NJ78.action"
    question := "七十八难以什么条件分补泻与不得气诸支？"
    evidence := [⟨"NJ78", 425, "七十八難曰：針有補瀉，何謂也？"⟩,
      ⟨"NJ78", 426, "然，補瀉之法，非必呼吸出內針也。知為針者，信其左；不知為針者，信其右。當刺之時，先以左手厭（音義通「壓」。）按所針榮俞之處，彈而努之，爪而下之，其氣之來，如動脈之狀，順針而刺之，得氣，因推而內之，是謂補；動而伸之，是謂瀉。不得氣，乃與男外女內。不得氣，是為十死不治也。"⟩]
    premises := ["非必读作不要求呼吸出内同步。厌据音义按压。先按、弹、爪、候气、顺针为两支背景。","两处不得气暂按初次、复次读，男外女内保留原词，不补具体方法。"]
    result := "同在得气后，推而内与动而伸分别得补、泻。若只记动作而未记得气，不触发。末句十死不治仅记录原判断。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``action_cases]
    data := tableData action [["推而内"],["得气","推而内"],["得气","动而伸"],["初不得气"]] },
  { id := "NJ78.meet"
    question := "七十九难迎随、母子及得失怎样分别承接？"
    evidence := [⟨"NJ78", 429, "七十九難曰：經言迎而奪之，安得無虛？隨而濟之，安得無實？虛之與實，若得若失，實之與虛，若有若無，何謂也？"⟩,
      ⟨"NJ78", 430, "然，迎而奪之者，瀉其子也；隨而濟之者，補其母也。假令心病，瀉手心主俞，是謂迎而奪之者也；補手心主井，是謂隨而濟之者也。所謂實之與虛者，牢濡之意也。氣來實牢者為得，濡虛者為失，故曰若得若失也。"⟩]
    premises := ["心病取假令。母子按答辞，手心主俞与井不外推到其他病。气来实牢、濡虚另作得失条件。"]
    result := "迎夺配泻子，随济配补母。心病例换俞井后不满足原组合。得失另需牢濡，不从手法名推出。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``meet_cases]
    data := tableData meet [["心病","泻手心主俞"],["心病","泻手心主井"],["心病","补手心主井"],["气来实牢"],["气来濡虚"]] },
  { id := "NJ78.entry"
    question := "八十难见气来与见气尽能否互换？"
    evidence := [⟨"NJ78", 433, "八十難曰：經言有見如入，有見如出者，何謂也？"⟩,
      ⟨"NJ78", 434, "然，所謂有見如入者，謂左手見氣來至乃內針，針入，見氣盡乃出針，是謂有見如入，有見如出也。"⟩]
    premises := ["按乃字次序把来、入、尽、出分别记时，试取严格早于。"]
    result := "四步严格有序时来在出前，出先于入与这组约束矛盾。只见气来不能满足出针支。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``entry_cases, ``timeline, ``order]
    data := tableData entry [["左手见气来"],["针入","见气尽"],["见气尽"]] },
  { id := "NJ78.disease"
    question := "八十一难两个假令能否当作寸口脉实虚读数？"
    evidence := [⟨"NJ78", 437, "八十一難曰：經言無實實虛虛，損不足而益有餘，是寸口脈耶？將病自有虛實耶？其損益奈何？"⟩,
      ⟨"NJ78", 438, "然，是病，非謂寸口脈也，謂病自有虛實也。假令肝實而肺虛，肝者木也，肺者金也，金木當更相平，當知金平木。假令肺實而肝虛微少氣，用針不補其肝，而反重實其肺，故曰實實虛虛，損不足而益有餘。此者，中工之所害也。"⟩]
    premises := ["虚实以本病为对象。第一例肝实肺虚说明金平木。第二例肺实肝虚微少气，不补肝反重实肺另作错误行为前提。","无实实虚虚为戒，不从病证推出违规已发生。"]
    result := "第一例只给当平关系。第二例须合并错误行为才得损不足益有余。两例各可配不同寸口记录，病证不能确定该记录。"
    status := .insufficient
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``disease_cases, ``both_examples]
    data := tableData disease [["肝实","肺虚"],["肺实","肝虚","微少气"],["肺实","肝虚","微少气","不补肝","反重实肺"],["肝实","肺虚","微少气","不补肝","反重实肺"]] }]

end MedicalHarness.Studies.NJ78
