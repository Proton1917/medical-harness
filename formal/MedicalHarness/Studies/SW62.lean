import MedicalHarness.Research
import MedicalHarness.Studies.SWCore

namespace MedicalHarness.Studies.SW62
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.SWCore

def rules : List Rule := [
  ⟨1210, [⟨.subject, "神"⟩, ⟨.degree, "有余"⟩], ⟨.sign, "笑不休"⟩⟩,
  ⟨1210, [⟨.subject, "神"⟩, ⟨.degree, "不足"⟩], ⟨.sign, "悲"⟩⟩,
  ⟨1216, [⟨.subject, "气"⟩, ⟨.degree, "有余"⟩], ⟨.sign, "喘咳上气"⟩⟩,
  ⟨1216, [⟨.subject, "气"⟩, ⟨.degree, "不足"⟩], ⟨.sign, "息利少气"⟩⟩,
  ⟨1222, [⟨.subject, "血"⟩, ⟨.degree, "有余"⟩], ⟨.sign, "怒"⟩⟩,
  ⟨1222, [⟨.subject, "血"⟩, ⟨.degree, "不足"⟩], ⟨.sign, "恐"⟩⟩,
  ⟨1228, [⟨.subject, "形"⟩, ⟨.degree, "有余"⟩], ⟨.sign, "腹胀"⟩⟩,
  ⟨1228, [⟨.subject, "形"⟩, ⟨.degree, "有余"⟩], ⟨.sign, "泾溲不利"⟩⟩,
  ⟨1228, [⟨.subject, "形"⟩, ⟨.degree, "不足"⟩], ⟨.sign, "四肢不用"⟩⟩,
  ⟨1234, [⟨.subject, "志"⟩, ⟨.degree, "有余"⟩], ⟨.sign, "腹胀"⟩⟩,
  ⟨1234, [⟨.subject, "志"⟩, ⟨.degree, "有余"⟩], ⟨.sign, "飧泄"⟩⟩,
  ⟨1234, [⟨.subject, "志"⟩, ⟨.degree, "不足"⟩], ⟨.sign, "厥"⟩⟩,
  ⟨1248, [⟨.site, "孙脉"⟩, ⟨.degree, "满"⟩], ⟨.event, "传入络脉"⟩⟩,
  ⟨1248, [⟨.site, "络脉"⟩, ⟨.degree, "满"⟩], ⟨.event, "输于大经脉"⟩⟩,
  ⟨1250, [⟨.context, "寒湿中人"⟩, ⟨.sign, "皮肤不收"⟩, ⟨.sign, "肌肉坚紧"⟩, ⟨.sign, "荣血泣"⟩, ⟨.sign, "卫气去"⟩], ⟨.kind, "虚"⟩⟩]

theorem mind :
    (∀ m, Valid rules [⟨.subject, "神"⟩, ⟨.degree, "有余"⟩] m → m ⟨.sign, "笑不休"⟩) ∧
    OpenAt rules [⟨.subject, "神"⟩] ⟨.sign, "笑不休"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem breath :
    (∀ m, Valid rules [⟨.subject, "气"⟩, ⟨.degree, "不足"⟩] m → m ⟨.sign, "息利少气"⟩) ∧
    OpenAt rules [⟨.subject, "气"⟩, ⟨.degree, "有余"⟩] ⟨.sign, "息利少气"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem blood :
    (∀ m, Valid rules [⟨.subject, "血"⟩, ⟨.degree, "有余"⟩] m → m ⟨.sign, "怒"⟩) ∧
    OpenAt rules [⟨.subject, "血"⟩, ⟨.degree, "不足"⟩] ⟨.sign, "怒"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem body :
    (∀ m, Valid rules [⟨.subject, "形"⟩, ⟨.degree, "有余"⟩] m → m ⟨.sign, "泾溲不利"⟩) ∧
    OpenAt rules [⟨.subject, "志"⟩, ⟨.degree, "有余"⟩] ⟨.sign, "泾溲不利"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem will :
    (∀ m, Valid rules [⟨.subject, "志"⟩, ⟨.degree, "有余"⟩] m → m ⟨.sign, "飧泄"⟩) ∧
    OpenAt rules [⟨.subject, "形"⟩, ⟨.degree, "有余"⟩] ⟨.sign, "飧泄"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem vein :
    (∀ m, Valid rules [⟨.site, "孙脉"⟩, ⟨.degree, "满"⟩] m → m ⟨.event, "传入络脉"⟩) ∧
    OpenAt rules [⟨.site, "络脉"⟩, ⟨.degree, "满"⟩] ⟨.event, "传入络脉"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

def examples := records rules [
  [⟨.subject, "神"⟩, ⟨.degree, "有余"⟩],
  [⟨.subject, "神"⟩],
  [⟨.subject, "气"⟩, ⟨.degree, "不足"⟩],
  [⟨.subject, "气"⟩, ⟨.degree, "有余"⟩],
  [⟨.subject, "血"⟩, ⟨.degree, "有余"⟩],
  [⟨.subject, "血"⟩, ⟨.degree, "不足"⟩],
  [⟨.subject, "形"⟩, ⟨.degree, "有余"⟩],
  [⟨.subject, "志"⟩, ⟨.degree, "有余"⟩],
  [⟨.site, "孙脉"⟩, ⟨.degree, "满"⟩],
  [⟨.site, "络脉"⟩, ⟨.degree, "满"⟩]]


structure History where
  excess : Nat → Prop
  deficient : Nat → Prop
def Exclusive (h : History) := ∀ t, h.excess t → ¬h.deficient t
def change : History := ⟨(· = 0), (· = 1)⟩
theorem different : Exclusive change ∧ change.excess 0 ∧ change.deficient 1 := by
  refine ⟨?_,rfl,rfl⟩
  rintro _ rfl
  exact Nat.zero_ne_one
theorem same {h t} (e : Exclusive h) (x : h.excess t) (y : h.deficient t) :
    False := e t x y
theorem unrestricted :
    ∃ h : History, h.excess 0 ∧ h.deficient 0 :=
  ⟨⟨(· = 0),(· = 0)⟩,rfl,rfl⟩

def findings : List Finding := [
  { id := "SW62.subjects"
    question := "五项有余不足与经传部位能否混用？"
    evidence := [⟨"SW62", 1204, "歧伯對曰：「有餘有五，不足亦有五。帝欲何問？」"⟩,
      ⟨"SW62", 1206, "歧伯曰：「神有餘有不足，氣有餘有不足，血有餘有不足，形有餘有不足，志有餘有不足，凡此十者，其氣不等也。」"⟩,
      ⟨"SW62", 1210, "歧伯曰：「神有餘則笑不休，神不足則悲。血氣未并，五藏安定，邪客於形，洒淅起於毫毛，未入於經絡也。故命曰：『神之微。』」"⟩,
      ⟨"SW62", 1216, "歧伯曰：「氣有餘則喘、欬、上氣，不足則息利、少氣。血氣未并，五藏安定，皮膚微病，命曰：『白氣微泄』。」"⟩,
      ⟨"SW62", 1222, "歧伯曰：「血有餘則怒，不足則恐。血氣未并，五藏安定，孫絡水溢，則經有留血。」"⟩,
      ⟨"SW62", 1228, "歧伯曰：「形有餘則腹脹，涇溲不利。不足則四支不用。血氣未并，五藏安定，肌肉蠕動，命曰微風。」"⟩,
      ⟨"SW62", 1234, "歧伯曰：「志有餘則腹脹、飧泄，不足則厥。血氣未并，五藏安定，骨節有動。」"⟩,
      ⟨"SW62", 1248, "歧伯曰：「風雨之傷人也，先客於皮膚，傳入於孫脈，孫脈滿則傳入於絡脈，絡脈滿則輸於大經脈，血氣與邪并客於分腠之閒，其脈堅大，故曰實。實者，外堅充滿不可按之，按之則痛。」"⟩,
      ⟨"SW62", 1250, "歧伯曰：「寒濕之中人也，皮膚不收。肌肉堅緊，榮血泣，衛氣去，故曰虛。虛者，聶辟，氣不足，按之則氣足以溫之，故快然而不痛。」"⟩]
    premises := ["每次输入限定一个观察对象和时点。满不自动等于有余。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "形、志有余同见腹胀，各自另见泾溲不利或飧泄。神未载程度时不能断定笑不休，孙脉满与络脉满各有传入对象。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``mind, ``breath, ``blood, ``body, ``will, ``vein]
    data := examples },
  { id := "SW62.time"
    question := "同一对象有余与不足并见必须矛盾吗？"
    evidence := [⟨"SW62", 1206, "歧伯曰：「神有餘有不足，氣有餘有不足，血有餘有不足，形有餘有不足，志有餘有不足，凡此十者，其氣不等也。」"⟩]
    premises := ["额外加入同一对象同一时点有余、不足互斥。未记不另造平态。"]
    result := "互斥下同刻并见才矛盾，先有余后不足仍相容。去掉互斥，同刻两项也可在逻辑模型中成立。"
    status := .conflict
    proofs := [``different, ``same, ``unrestricted]
    data := Json.obj [("有余时",Json.num 0),("不足时",Json.num 1)] }]

end MedicalHarness.Studies.SW62

