import MedicalHarness.Research
import MedicalHarness.Studies.SWCore

namespace MedicalHarness.Studies.SW65
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.SWCore

def rules : List Rule := [
  ⟨1319, [⟨.before, "病"⟩, ⟨.after, "逆"⟩], ⟨.advice, "治本"⟩⟩,
  ⟨1319, [⟨.before, "逆"⟩, ⟨.after, "病"⟩], ⟨.advice, "治本"⟩⟩,
  ⟨1319, [⟨.before, "寒"⟩, ⟨.after, "病"⟩], ⟨.advice, "治本"⟩⟩,
  ⟨1319, [⟨.before, "病"⟩, ⟨.after, "寒"⟩], ⟨.advice, "治本"⟩⟩,
  ⟨1319, [⟨.before, "热"⟩, ⟨.after, "病"⟩], ⟨.advice, "治本"⟩⟩,
  ⟨1319, [⟨.before, "热"⟩, ⟨.after, "中满"⟩], ⟨.advice, "治标"⟩⟩,
  ⟨1319, [⟨.before, "病"⟩, ⟨.after, "泄"⟩], ⟨.advice, "治本"⟩⟩,
  ⟨1319, [⟨.before, "泄"⟩, ⟨.after, "他病"⟩], ⟨.advice, "治本"⟩⟩,
  ⟨1319, [⟨.before, "泄"⟩, ⟨.after, "他病"⟩], ⟨.advice, "先调后治他病"⟩⟩,
  ⟨1319, [⟨.before, "病"⟩, ⟨.after, "中满"⟩], ⟨.advice, "治标"⟩⟩,
  ⟨1319, [⟨.before, "中满"⟩, ⟨.after, "烦心"⟩], ⟨.advice, "治本"⟩⟩,
  ⟨1319, [⟨.sign, "小大不利"⟩], ⟨.advice, "治标"⟩⟩,
  ⟨1319, [⟨.sign, "小大利"⟩], ⟨.advice, "治本"⟩⟩,
  ⟨1319, [⟨.context, "病发"⟩, ⟨.degree, "有余"⟩], ⟨.advice, "先本后标"⟩⟩,
  ⟨1319, [⟨.context, "病发"⟩, ⟨.degree, "不足"⟩], ⟨.advice, "先标后本"⟩⟩,
  ⟨1319, [⟨.degree, "闲"⟩], ⟨.advice, "并行"⟩⟩,
  ⟨1319, [⟨.degree, "甚"⟩], ⟨.advice, "独行"⟩⟩,
  ⟨1319, [⟨.before, "小大不利"⟩, ⟨.after, "病"⟩], ⟨.advice, "治本"⟩⟩]

theorem illFull :
    (∀ m, Valid rules [⟨.before, "病"⟩, ⟨.after, "中满"⟩] m → m ⟨.advice, "治标"⟩) ∧
    OpenAt rules [⟨.before, "病"⟩, ⟨.after, "泄"⟩] ⟨.advice, "治标"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem heatFull :
    (∀ m, Valid rules [⟨.before, "热"⟩, ⟨.after, "中满"⟩] m → m ⟨.advice, "治标"⟩) ∧
    OpenAt rules [⟨.before, "热"⟩, ⟨.after, "病"⟩] ⟨.advice, "治标"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem fullVexed :
    (∀ m, Valid rules [⟨.before, "中满"⟩, ⟨.after, "烦心"⟩] m → m ⟨.advice, "治本"⟩) ∧
    OpenAt rules [⟨.before, "烦心"⟩, ⟨.after, "中满"⟩] ⟨.advice, "治本"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem drain :
    (∀ m, Valid rules [⟨.before, "泄"⟩, ⟨.after, "他病"⟩] m → m ⟨.advice, "先调后治他病"⟩) ∧
    OpenAt rules [⟨.before, "病"⟩, ⟨.after, "泄"⟩] ⟨.advice, "先调后治他病"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem former :
    (∀ m, Valid rules [⟨.before, "小大不利"⟩, ⟨.after, "病"⟩] m → m ⟨.advice, "治本"⟩) ∧
    OpenAt rules [⟨.sign, "小大不利"⟩] ⟨.advice, "治本"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem priority :
    (∀ m, Valid rules [⟨.context, "病发"⟩, ⟨.degree, "有余"⟩] m → m ⟨.advice, "先本后标"⟩) ∧
    OpenAt rules [⟨.context, "病发"⟩, ⟨.degree, "不足"⟩] ⟨.advice, "先本后标"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem parallelCare :
    (∀ m, Valid rules [⟨.degree, "闲"⟩] m → m ⟨.advice, "并行"⟩) ∧
    OpenAt rules [⟨.degree, "甚"⟩] ⟨.advice, "并行"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

def examples := records rules [
  [⟨.before, "病"⟩, ⟨.after, "中满"⟩],
  [⟨.before, "病"⟩, ⟨.after, "泄"⟩],
  [⟨.before, "热"⟩, ⟨.after, "中满"⟩],
  [⟨.before, "热"⟩, ⟨.after, "病"⟩],
  [⟨.before, "中满"⟩, ⟨.after, "烦心"⟩],
  [⟨.before, "烦心"⟩, ⟨.after, "中满"⟩],
  [⟨.before, "泄"⟩, ⟨.after, "他病"⟩],
  [⟨.before, "小大不利"⟩, ⟨.after, "病"⟩],
  [⟨.sign, "小大不利"⟩],
  [⟨.context, "病发"⟩, ⟨.degree, "有余"⟩],
  [⟨.context, "病发"⟩, ⟨.degree, "不足"⟩],
  [⟨.degree, "闲"⟩],
  [⟨.degree, "甚"⟩]]


structure Transfer where
  origin : String
  intervals : List Nat
  winter : String
  summer : String
  deriving DecidableEq

def transfers : List Transfer := [
  ⟨"心",[1,3,5,3],"夜半","日中"⟩, ⟨"肺",[3,1,5,10],"日入","日出"⟩,
  ⟨"肝",[3,5,3,3],"日入","早食"⟩, ⟨"脾",[1,2,3,10],"人定","晏食"⟩,
  ⟨"肾",[3,3,3,3],"大晨","晏晡"⟩, ⟨"胃",[5,3,5,6],"夜半后","日昳"⟩,
  ⟨"膀胱",[5,1,1,2],"鸡鸣","下晡"⟩]
theorem durations :
    transfers.map (·.intervals.sum) = [12,19,14,16,12,19,9] ∧
    transfers.all (fun t => t.intervals.length == 4 && t.winter != t.summer) = true := by decide
theorem notIdentified : ∃ a ∈ transfers, ∃ b ∈ transfers,
    a.origin ≠ b.origin ∧ a.intervals.sum = b.intervals.sum ∧ a.winter ≠ b.winter := by
  exact ⟨⟨"心",[1,3,5,3],"夜半","日中"⟩, by decide,
    ⟨"肾",[3,3,3,3],"大晨","晏晡"⟩, by decide, by decide⟩
def paths := Json.array (transfers.map fun t => Json.obj [
  ("起病",Json.str t.origin),("日间隔",Json.array (t.intervals.map Json.num)),
  ("合计",Json.num t.intervals.sum),("冬",Json.str t.winter),("夏",Json.str t.summer)])

def findings : List Finding := [
  { id := "SW65.branch"
    question := "先热后中满与先病后中满是否都有治标明文？"
    evidence := [⟨"SW65", 1316, "黃帝問曰：「病有標本，刺有逆從，奈何？」"⟩,
      ⟨"SW65", 1317, "歧伯對曰：「凡刺之方，必別陰陽，前後相應，逆從得施，標本相移，故曰：『有其在標而求之於標，有其在本而求之於本，有其在本而求之於標，有其在標而求之於本。』」故治有取標而得者，有取本而得者，有逆取而得者，有從取而得者。故知逆與從，正行無問，知標本者，萬舉萬當。不知標本，是謂妄行。"⟩,
      ⟨"SW65", 1319, "治反為逆，治得為從。先病而後逆者，治其本。先逆而後病者，治其本：先寒而後生病者，治其本。先病而後生寒者，治其本。先熱而後生病者，治其本。先熱而後生中滿者，治其標。先病而後泄者，治其本。先泄而後生他病者，治其本，必且調之，乃治其他病。先病而後中滿者，治其標。先中滿而後煩心者，治其本。人有客氣有同氣，小大不利，治其標。小大利，治其本。病發而有餘，本而標之，先治其本，後治其標。病發而不足，標而本之，先治其標，後治其本。謹察間甚，以意調之。閒者并行，甚者獨行，先小大不利而後生病者，治其本。"⟩]
    premises := ["先后是有序位置。生中满和中满在本段同取中满，热与病仍分开。",
      "小大不利现候与病前发生分记，闲甚与有余不足各自取值。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "两条分别可推治标。先热后病、先病后泄、先中满后烦心则列治本。先泄后他病另有先调，闲甚分并行独行。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``illFull, ``heatFull, ``fullVexed, ``drain, ``former, ``priority, ``parallelCare]
    data := examples },
  { id := "SW65.transfer"
    question := "病传段若按间隔累加，合计日数能否唯一确定起病处及冬夏时点？"
    evidence := [⟨"SW65", 1320, "夫病傳者，心病先心痛。一日而欬。三日脇支痛。五日閉塞不通，身痛體重。三日不已，死。冬夜半，夏日中。"⟩,
      ⟨"SW65", 1321, "肺病喘欬。三日而脇支滿痛。一日身重體痛。五日而脹。十日不已，死。冬日入，夏日出。"⟩,
      ⟨"SW65", 1322, "肝病，頭目眩，脇支滿。三日體重身痛。五日而脹，三日腰脊少腹痛脛痠。三日不已，死。冬日入，夏早食。"⟩,
      ⟨"SW65", 1323, "脾病，身痛體重。一日而脹。二日少腹腰脊痛脛痠。三日背𦛗筋痛小便閉。十日不已，死。冬人定，夏晏食。"⟩,
      ⟨"SW65", 1324, "腎病少腹腰脊痛、䯒痠。三日背𦛗筋痛小便閉。三日腹脹。三日兩脇支痛。三日不已，死。冬大晨，夏晏晡。"⟩,
      ⟨"SW65", 1325, "胃病脹滿。五日少腹腰脊痛䯒痠。三日背𦛗筋痛小便閉。五日身體重。六日不已，死。冬夜半後，夏日昳。"⟩,
      ⟨"SW65", 1326, "膀胱病，小便閉。五日少腹脹腰脊痛䯒痠。一日腹脹。一日身體痛。二日不已，死。冬雞鳴，夏下晡。"⟩,
      ⟨"SW65", 1327, "諸病以次是相傳，如是者皆有死期，不可刺。間一藏止。及至三四藏者，乃可刺也。"⟩]
    premises := ["仅考察以次相传且末段不已的条件。各日数当作相邻间隔相加，不另算首日，不据此判定实际发生。"]
    result := "心、肾同为十二日，冬时分别夜半与大晨。肺、胃也同为十九日。末句按间传另列，不并入本表的依次相传。"
    status := .refuted
    proofs := [``durations, ``notIdentified]
    data := paths }]

end MedicalHarness.Studies.SW65

