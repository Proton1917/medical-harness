import MedicalHarness.Research
import MedicalHarness.Studies.NJCore

namespace MedicalHarness.Studies.NJ19
open MedicalHarness.Research MedicalHarness.Export
open MedicalHarness.Studies.NJCore

def groups : Table := [
  (["男"], ["寅木阳","常在关上","尺恒弱"]),
  (["女"], ["申金阴","常在关下","尺恒盛"]),
  (["男","女脉"], ["反","不足","病在内"]),
  (["女","男脉"], ["反","太过","病在四肢"]),
  (["男","女脉","左得"], ["在左"]),
  (["男","女脉","右得"], ["在右"]),
  (["女","男脉","左得"], ["在左"]),
  (["女","男脉","右得"], ["在右"])]

theorem groups_cases :
    applyTable groups ["男","男脉"] = ["寅木阳","常在关上","尺恒弱"] ∧
    applyTable groups ["男","女脉","左得"] = ["寅木阳","常在关上","尺恒弱","反","不足","病在内","在左"] ∧
    applyTable groups ["男","女脉","右得"] = ["寅木阳","常在关上","尺恒弱","反","不足","病在内","在右"] ∧
    applyTable groups ["女","男脉","左得"] = ["申金阴","常在关下","尺恒盛","反","太过","病在四肢","在左"] ∧
    applyTable groups ["女","男脉","右得"] = ["申金阴","常在关下","尺恒盛","反","太过","病在四肢","在右"] := by decide

def hidden : Table := [
  (["阴部","阳脉"], ["阳乘阴"]),
  (["阴部","阳脉","时沉涩短"], ["阳中伏阴"]),
  (["阳部","阴脉"], ["阴乘阳"]),
  (["阳部","阴脉","时浮滑长"], ["阴中伏阳"]),
  (["重阳"], ["狂"]),
  (["重阴"], ["癫"]),
  (["脱阳"], ["见鬼"]),
  (["脱阴"], ["目盲"])]

theorem hidden_cases :
    applyTable hidden ["阴部","阳脉"] = ["阳乘阴"] ∧
    applyTable hidden ["阴部","阳脉","时沉涩短"] = ["阳乘阴","阳中伏阴"] ∧
    applyTable hidden ["阳部","阴脉","时浮滑长"] = ["阴乘阳","阴中伏阳"] ∧
    applyTable hidden ["阳部","阴脉","时沉涩短"] = ["阴乘阳"] := by decide

def shape : Table := [
  (["形病","脉表面不病"], ["经言曰生","答辞息数不应脉数"]),
  (["形不病","脉病"], ["经言曰死"])]

theorem shape_cases :
    applyTable shape ["形病","脉表面不病"] = ["经言曰生","答辞息数不应脉数"] ∧
    applyTable shape ["形不病","脉病"] = ["经言曰死"] ∧
    applyTable shape ["形病"] = [] := by decide


/-- true 表示形病而脉表面不病，false 表示反向。 -/
def TwoReadings (life mismatch : Bool → Prop) :=
  life true ∧ ¬life false ∧ mismatch true

theorem asymmetry :
    ∃ life m n, TwoReadings life m ∧ TwoReadings life n ∧ m false ∧ ¬n false :=
  ⟨(· = true), fun _ => True, (· = true), ⟨rfl,by decide,trivial⟩,
    ⟨rfl,by decide,rfl⟩, trivial, by decide⟩

def findings : List Finding := [
  { id := "NJ19.groups"
    question := "十九难男女之反及病位能否互换？"
    evidence := [⟨"NJ19", 129, "十九難曰：經言脈有逆順，男女有常（或作「恆」。）。而反者，何謂也？"⟩,
      ⟨"NJ19", 130, "然，男子生於寅，寅為木，陽也；女子生於申，申為金，陰也。故男脈在關上，女脈在關下。是以男子尺脈恆弱；女子尺脈恆盛，是其常也。反者，男得女脈，女得男脈也。"⟩,
      ⟨"NJ19", 131, "其為病何如？"⟩,
      ⟨"NJ19", 132, "然，男得女脈為不足，病在內，左得之，病則在左，右得之，病則在右，隨脈言之也。女得男脈為太過，病在四肢。左得之，病則在左；右得之，病則在右，隨脈言之，此之謂也。"⟩]
    premises := ["常与恒从本句同读，经言问题与答者所举寅申背景分开。以答辞男得女脉、女得男脉为反。"]
    result := "男得女脉指不足、病在内，女得男脉指太过、病在四肢。两支均随所见左右，常脉不触发反支。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``groups_cases]
    data := tableData groups [["男","男脉"],["男","女脉","左得"],["男","女脉","右得"],["女","男脉","左得"],["女","男脉","右得"]] },
  { id := "NJ19.hidden"
    question := "二十难乘与伏对脉位、间见脉形的要求有何不同？"
    evidence := [⟨"NJ19", 135, "二十難曰：經言脈有伏匿，伏匿於何藏而言伏匿耶？"⟩,
      ⟨"NJ19", 136, "然，謂陰陽更相乘，更相伏也。脈居陰部，而反陽脈見者，為陽乘陰也。脈雖時沉濇而短，此謂陽中伏陰也。脈居陽部，而反陰脈見者，為陰乘陽也。雖陰脈（或作「脈雖」。），時浮滑而長，此謂陰中伏陽也。"⟩,
      ⟨"NJ19", 137, "重陽者狂，重陰者癲，脫陽者見鬼，脫陰者目盲。"⟩]
    premises := ["伏在各自相乘背景下加时见脉形。虽阴脉、脉虽两读均承前阴脉。"]
    result := "错位可得相乘，加间见脉形才判伏。重阴阳和脱阴阳各另有判断，未与相乘等同。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``hidden_cases]
    data := tableData hidden [["阴部","阳脉"],["阴部","阳脉","时沉涩短"],["阳部","阴脉","时浮滑长"],["阳部","阴脉","时沉涩短"]] },
  { id := "NJ19.shape"
    question := "二十一难互换形病和脉病，答辞是否也对称？"
    evidence := [⟨"NJ19", 140, "二十一難曰：經言人形病，脈不病，曰生；脈病，形不病，曰死。何謂也？"⟩,
      ⟨"NJ19", 141, "然，人形病，脈不病，非有不病者也，謂息數不應脈數也。此大法。"⟩]
    premises := ["将经言的脉不病记作表面所见。答辞非有不病及息数不应脉数只承形病一支。"]
    result := "两向在经言中分别曰生、曰死。将同一数目不应的解释扩大到另一支，原有三项条件并不能决定。"
    status := .insufficient
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``shape_cases, ``asymmetry]
    data := tableData shape [["形病","脉表面不病"],["形不病","脉病"],["形病"]] }]

end MedicalHarness.Studies.NJ19
