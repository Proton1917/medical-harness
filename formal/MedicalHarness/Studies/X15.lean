import MedicalHarness.Studies.NJ42
import MedicalHarness.Studies.LS30

/-! 同为合的二十四分之一。复用两书各自的算式，不由数值相合推定版本传承。 -/
namespace MedicalHarness.Studies.X15
open MedicalHarness.Research MedicalHarness.Export

def allowed (x : Nat) : Prop := x = 12 ∨ x = 16

/-- 固定原文其他分项。把两处分数分别当作未知数，给出恰好相等的条件。 -/
theorem fits_iff (a b : Nat) :
    (NJ42.capacities a).sum = NJ42.stated b ↔ b = a + 3 := by
  rw [NJ42.capacity_gap]
  unfold NJ42.stated
  omega

theorem no_pair {a b : Nat} (ha : allowed a) (hb : allowed b) :
    (NJ42.capacities a).sum ≠ NJ42.stated b := by
  rw [Ne, fits_iff]
  unfold allowed at *
  omega

theorem mixed_examples :
    NJ42.stated 16 = (NJ42.capacities 12).sum + 1 ∧
    (NJ42.capacities 16).sum = NJ42.stated 12 + 7 ∧
    (NJ42.capacities 12).sum = NJ42.stated 15 := by decide

/-- 《灵枢》分开的谷和水，按器官同组相加后对照四项。 -/
def regroup : List Nat :=
  [LS30.capacity[0], LS30.capacity[1] + LS30.capacity[2],
   LS30.capacity[3] + LS30.capacity[4], LS30.capacity[5]]

theorem same_parts : regroup = NJ42.capacities 16 ∧
    regroup.sum = LS30.capacity.sum := by decide

theorem common_gap :
    (NJ42.capacities 16).sum = LS30.capacity.sum ∧
    LS30.capacity.sum = NJ42.stated 16 + 3 ∧
    (∀ k, (NJ42.capacities k).sum = NJ42.stated k + 3) := by
  refine ⟨?_,LS30.capacity_gap.1,NJ42.capacity_gap⟩
  rw [← same_parts.1, same_parts.2]

/-- 若仅给总量留绝对误差，能纳入两份合计的最小宽限是多少？ -/
def within (sum total radius : Nat) := sum ≤ total + radius ∧ total ≤ sum + radius

theorem tolerance (fraction radius : Nat) :
    within (NJ42.capacities fraction).sum (NJ42.stated fraction) radius ↔ 3 ≤ radius := by
  rw [NJ42.capacity_gap]
  unfold within; omega

/-- 版本异文另列。等长比较必须先剔除唇齿至胃的距离。 -/
theorem same_segment (small : Nat) :
    LS30.gut small = NJ42.lengths.sum * 10 ↔ small = 3200 := by
  rw [NJ42.length_ok]
  unfold LS30.gut
  omega

theorem two_bases :
    LS30.gut 3200 = NJ42.lengths.sum * 10 ∧
    LS30.gut 3300 = NJ42.lengths.sum * 10 + 100 ∧
    LS30.total 3200 = NJ42.lengths.sum * 10 + 204 := by decide

/-- 括注的乘式与括注末的分数解释应分别核验。以二十四份为一合，
少半取三分之一，大半取 k 份。交叉相乘后是九乘 k 等于二乘三乘二十四。 -/
def annotation (k : Nat) := 9*k = 2*3*24

theorem annotation_iff (k : Nat) : annotation k ↔ k = 16 := by
  unfold annotation; omega

theorem annotation_models :
    annotation 16 ∧ ¬ annotation 12 ∧ (NJ42.capacities 16).sum ≠ NJ42.stated 16 :=
  ⟨(annotation_iff 16).mpr rfl, fun h => absurd ((annotation_iff 12).mp h) (by decide),
    no_pair (.inr rfl) (.inr rfl)⟩

theorem annotation_conflict (k : Nat) (product : annotation k) (half : k = 12) : False := by
  have forced := (annotation_iff _).mp product
  omega

def markers : List Quote := [
  ⟨"NJ42",248,"水六升三合合之太（或作「大」。）半"⟩,
  ⟨"NJ42",248,"受穀九升三合八分合之一"⟩,
  ⟨"NJ42",248,"合受水穀九斗二升一合合之大半"⟩,
  ⟨"LS30",2484,"橫屈受水穀三斗五升"⟩,
  ⟨"LS30",2485,"受穀二斗四升，水六升三合合之大半"⟩,
  ⟨"LS30",2485,"受穀九升三合八分合之一"⟩,
  ⟨"LS30",2486,"受水穀九斗二升一合合之大半"⟩]

def trials := [(12,12),(16,16),(12,16),(16,12),(12,15)]
def totals : Json := .array (trials.map fun (a,b) =>
  let s := (NJ42.capacities a).sum
  let t := NJ42.stated b
  .obj [("小肠余分",.num a),("总量余分",.num b),("分项合计",.num s),("原总量读值",.num t),
    ("差的绝对值",.num ((s-t)+(t-s))),("相等",.flag (s == t)),
    ("两种候选读值内",.flag ([12,16].contains a && [12,16].contains b))])

def findings : List Finding := [
  { id := "X15.annotation"
    question := "四十二难所附今人括注的乘式，与同一括注末的分数解释能否同时成立？"
    evidence := [⟨"NJ42",248,"少半乘大半，九分之二也"⟩,
      ⟨"NJ42",248,"知「少半」為1/3，「大（太）半」為1/2"⟩]
    premises := ["仅检验本地电子底本的括注，不能把这条说明当成《难经》原作者所说。",
      "按普通分数乘法理解乘式，少半取三分之一，大半在乘式和解释中指同一数。"]
    result := "乘式要求大半等于三分之二，括注末写的是二分之一。这组前提相冲突。即便按乘式取值，两书分项与正文总量的八分之一合差额仍在。"
    status := .conflict
    proofs := [``annotation_iff, ``annotation_models, ``annotation_conflict, ``common_gap]
    data := .array ([12,16].map fun x => .obj [("大半折格",.num x),("每合格数",.num 24),
      ("乘式成立",.flag (9*x == 2*3*24)),("等于一半",.flag (x == 12))]) },
  { id := "X15.capacity"
    question := "《难经》四十二难和《灵枢·平人绝谷》的分项是否各自恰好加成所载总量？"
    evidence := markers
    premises := ["一斗十升，一升十合，一合取二十四份。把分项视为同一口径下可加的精确数，按正文总量计算。","《灵枢》大半取十六份。《难经》两处各试十二份或十六份，不把底本括注混入正文。"]
    result := "同读十六份时，两书按器官归并后四项完全相同，都多三份，即八分之一合。《难经》即使把两处分数分别从十二和十六份中取值，四种组合都不相等。"
    status := .refuted
    proofs := [``same_parts, ``common_gap, ``NJ42.capacity_gap, ``LS30.capacity_gap, ``fits_iff, ``no_pair, ``mixed_examples]
    data := .obj [("每合份数",.num 24),("灵枢归并",.array (regroup.map Json.num)),("组合与反例",totals)] },
  { id := "X15.precision"
    question := "差额在什么条件下可以消失？"
    evidence := markers
    premises := ["两处余分先取为同一数，再单独放宽总数的绝对误差。另试解除分数读值限制。","这两个对照只检验数值条件，原文未指定这种误差或改读。"]
    result := "只放宽总量时，容差至少八分之一合才容得下分项合计。精确相等要求总量余分比小肠余分多三份。十二与十五份仅为数学见证，不能据此改字。"
    status := .proved
    proofs := [``tolerance, ``fits_iff, ``mixed_examples]
    data := totals },
  { id := "X15.length"
    question := "两书肠胃长度应从哪一段开始比较？"
    evidence := [⟨"NJ42",248,"長三丈二尺"⟩,⟨"NJ42",248,"故腸胃凡長五丈八尺四寸"⟩,
      ⟨"LS30",2477,"唇至齒，長九分"⟩,⟨"LS30",2479,"長三丈三尺"⟩,⟨"LS30",2480,"長六丈四寸四分"⟩,
      ⟨"LS30",2485,"長三丈二尺"⟩,⟨"LS30",2486,"腸胃之長，凡五丈八尺四寸"⟩]
    premises := ["以分计，一寸十分。从胃到广肠与从唇齿到全程分别计算。只改变小肠长度。"]
    result := "同段相等当且仅当小肠取三丈二尺。三丈三尺一读多一尺，另将唇齿至胃计入则增加二百零四分。篇别和起点均保留。"
    status := .proved
    proofs := [``same_segment, ``two_bases, ``NJ42.length_ok, ``LS30.required_length]
    data := .array ([3200,3300].map fun n => .obj [("小肠",.num n),("肠胃段",.num (LS30.gut n)),("全程",.num (LS30.total n))]) }]

end MedicalHarness.Studies.X15
