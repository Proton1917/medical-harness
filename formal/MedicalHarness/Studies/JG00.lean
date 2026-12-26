import MedicalHarness.Research

namespace MedicalHarness.Studies.JG00
open MedicalHarness.Research MedicalHarness.Export

/-- 序文记录的编纂步骤。三卷分工与重编后的三卷不能只按卷数等同。 -/
structure Edition where
  volumes : Nat
  contents : List String
  appendices : Bool
  reordered : Bool
  deriving DecidableEq

def recovered : Edition := ⟨3, ["辨伤寒","论杂病","载方并疗妇人"],false,false⟩
def compiled : Edition := ⟨3, ["自杂病至饮食禁忌"],true,true⟩

/-- 布尔量限于孙奇等这次所作的编辑动作。 -/
def Reform (before after : Edition) :=
  before.volumes = after.volumes ∧ ¬before.appendices = true ∧ after.appendices = true ∧
  ¬before.reordered = true ∧ after.reordered = true

theorem witness : Reform recovered compiled := by unfold Reform; decide

theorem different {a b : Edition} (h : Reform a b) : a ≠ b := by
  rintro rfl
  exact h.2.1 h.2.2.1

theorem volume_count_insufficient :
    ∃ a b, Reform a b ∧ a.volumes = b.volumes ∧ a ≠ b :=
  ⟨_,_,witness,witness.1,different witness⟩

/-- 序称除重复后共二百六十二方，重复次数未知。 -/
def AfterDedup (entries repeats : Nat) := entries = 262 + repeats
theorem raw_count_open :
    (∃ r, AfterDedup 263 r) ∧ (∃ r, AfterDedup 264 r) :=
  ⟨⟨1,rfl⟩,⟨2,rfl⟩⟩

def describe (a : Edition) := Json.obj [("volumes",.num a.volumes),
  ("range",.strings a.contents),("appendedHere",.flag a.appendices),("reorderedHere",.flag a.reordered)]

def findings : List Finding := [
  { id := "JG00.edition", question := "王洙所得与本次编定同为三卷，能按卷数等同吗？"
    evidence := [⟨"JG00",1497,"於蠹簡中得仲景《金匱玉函要略方》三卷：上則辨傷寒，中則論雜病，下則載其方，並療婦人"⟩,
      ⟨"JG00",1497,"仍以逐方次於證候之下"⟩,⟨"JG00",1497,"又採散在諸家之方，附於逐篇之末"⟩,
      ⟨"JG00",1497,"故斷自雜病以下，終於飲食禁忌，凡二十五篇，除重複合二百六十二方，勒成上、中、下三卷"⟩,
      ⟨"JG00",1498,"太子右贊善大夫臣高保衡，尚書都官員外郎臣孫奇，尚書司封郎中充秘閣校理臣林億等傳上。"⟩]
    premises := ["只按高保衡、孙奇、林亿等传上序文的自述。重排与附方仅标本次编辑行为。"]
    result := "同为三卷的两份记录可因重排与附方而不同。序中疗效评语不归入正文规则。"
    proofs := [``witness,``different,``volume_count_insufficient], status := .refuted
    data := .array [describe recovered,describe compiled] }
  , { id := "JG00.dedup", question := "除重复后的总数能确定除重前恰有二百六十三方次吗？"
      evidence := [⟨"JG00",1497,"除重複合二百六十二方"⟩]
      premises := ["把原方次分解为去重方数和重复方次，未指定重复次数。"]
      result := "重复一次和两次都符合序称总数，未用序中数字代替今本实测。"
      proofs := [``raw_count_open], status := .insufficient, data := .num 262 }
]

end MedicalHarness.Studies.JG00
