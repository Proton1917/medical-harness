import MedicalHarness.Research
import MedicalHarness.Studies.NJCore

namespace MedicalHarness.Studies.NJ01
open MedicalHarness.Research MedicalHarness.Export
open MedicalHarness.Studies.NJCore

def site : Table := [
  (["脉之大要会","五脏六腑之所终始"],["法取寸口"]),
  (["关至尺"],["尺内","阴","一寸","沉"]),
  (["关至鱼际"],["寸内","阳","九分","浮"]),
  (["关前","遂上鱼"],["溢","外关内格","阴乘","真脏之脉"]),
  (["关后","遂入尺"],["覆","内关外格","阳乘","真脏之脉"])]

theorem sites :
    applyTable site ["十二经皆有动脉"] = [] ∧
    applyTable site ["脉之大要会","五脏六腑之所终始"] = ["法取寸口"] ∧
    applyTable site ["关前","遂入尺"] = [] ∧
    "溢" ∈ applyTable site ["关前","遂上鱼"] ∧
    "覆" ∈ applyTable site ["关后","遂入尺"] := by decide

def travel (cycles : Nat) := cycles * (3 + 3)
def separate (halves : Nat) := halves * 3

theorem converted (n : Nat) : travel n = separate (n * 2) := by
  unfold travel separate
  omega

theorem day :
    travel 1 = 6 ∧ travel 13500 = 81000 ∧ 50 * 1620 = travel 13500 ∧
    25 + 25 = 50 ∧ travel 270 = 1620 := by decide

theorem mistaken {n : Nat} (pos : n > 0) : separate n ≠ travel n := by
  unfold travel separate
  omega

def expected (front : Bool) := if front then 9 else 10

def classify (front : Bool) (n : Nat) :=
  if n < expected front then "不及" else if n > expected front then "太过" else "合度"

theorem boundary (front : Bool) (n : Nat) :
    (classify front n = "太过" ↔ expected front < n) ∧
    (classify front n = "不及" ↔ n < expected front) ∧
    (classify front n = "合度" ↔ n = expected front) := by
  unfold classify
  split <;> try split
  all_goals simp <;> omega

theorem sides :
    expected false + expected true = 19 ∧ classify false 9 = "不及" ∧
    classify true 9 = "合度" ∧ classify true 10 = "太过" ∧
    classify false 10 = "合度" ∧ applyTable site ["关前","太过"] = [] := by decide

def sideData := Json.array ([true,false].map fun f =>
  .obj [("位置", .str (if f then "关前" else "关后")), ("分", .num (expected f)),
    ("九分", .str (classify f 9)), ("十分", .str (classify f 10))])

def findings : List Finding := [
  { id := "NJ01.site"
    question := "一难为何独取寸口？"
    evidence := [⟨"NJ01", 4, "一難曰：十二經皆有動脈，獨取寸口，以決五藏六府死生吉凶之法，何謂也？"⟩,
      ⟨"NJ01", 5, "寸口者，脈之大要會，手太陰之動脈（或作「脈動」。）也。"⟩,
      ⟨"NJ01", 5, "寸口者，五藏六府之所終始，故法取於寸口也。"⟩]
    premises := ["以答辞所举大会、终始合取为充分理由。动脉与脉动保留异文，均不解释成现代解剖术语。"]
    result := "两项理由合用可得取寸口。仅知十二经皆有动脉不足以触发这项解释。未检验死生预测效力。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``sites]
    data := tableData site [["十二经皆有动脉"],["脉之大要会","五脏六腑之所终始"]] },
  { id := "NJ01.cycle"
    question := "一难按息数怎样复算脉行？"
    evidence := [⟨"NJ01", 5, "然，寸口者，脈之大要會，手太陰之動脈（或作「脈動」。）也。人一呼脈行三寸，一吸脈行三寸，呼吸定息，脈行六寸。人一日一夜凡一萬三千五百息，脈行五十度周於身。漏水下百刻，榮衛行陽二十五度，行陰亦二十五度，為一周也，故五十度復會於手太陰。寸口者，五藏六府之所終始，故法取於寸口也。"⟩]
    premises := ["一呼、一吸各三寸，合为一息。五十度按等长周身分摊。","漏水百刻为同日尺度。营卫行阴阳合一周与脉行周身分开记数。"]
    result := "一息六寸，二百七十息行一千六百二十寸，一昼夜八万一千寸。阳阴各二十五度合五十度，数值相等不推出所指相同。"
    status := .proved
    proofs := [``day, ``converted]
    data := Json.obj [("一息寸",.num (travel 1)), ("一昼夜息",.num 13500), ("日行寸",.num (travel 13500)), ("每度寸",.num (travel 13500 / 50)), ("漏水刻",.num 100)] },
  { id := "NJ01.unit"
    question := "一难把每一次呼或吸分别当作一息，行度仍相等吗？"
    evidence := [⟨"NJ01", 5, "人一呼脈行三寸，一吸脈行三寸，呼吸定息，脈行六寸。"⟩]
    premises := ["同一正数分别作单次呼或吸的总数和完整息数。"]
    result := "前者为后者的一半。同一行度下单次呼吸的合计次数须为息数的两倍。"
    status := .refuted
    proofs := [``day, ``converted, ``mistaken]
    data := Json.obj [("单次合计一万三千五百次的寸数",.num (separate 13500)), ("同数完整息的寸数",.num (travel 13500))] },
  { id := "NJ01.measure"
    question := "二难关前关后的分界与总长如何核对？"
    evidence := [⟨"NJ01", 8, "二難曰：脈有尺寸，何謂也？"⟩,
      ⟨"NJ01", 9, "然，尺寸者，脈之大要會也。從關至尺是尺內，陰之所治也。從關至魚際是寸（或作「寸口」。）內，陽之所治也。故分寸為尺，分尺為寸。故陰得尺內一寸，陽得寸內九分，尺寸終始，一寸九分，故曰尺寸也。"⟩]
    premises := ["一寸合十分。寸与寸口两读只沿本句所指关至鱼际取值。"]
    result := "关至尺属阴十分，关至鱼际属阳九分，相加十九分。"
    status := .proved
    proofs := [``sides]
    data := sideData },
  { id := "NJ01.limits"
    question := "三难相同长度换到关另一侧是否仍合度？"
    evidence := [⟨"NJ01", 12, "三難曰：脈有太過，有不及，有陰陽相乘，有覆有溢，有關有格，何謂也？"⟩,
      ⟨"NJ01", 13, "然，關之前者，陽之動，脈當見九分而浮。過者，法曰太過；減者，法曰不及。遂上魚為溢，為外關內格，此陰乘之脈也。關以後者，陰之動也，脈當見一寸而沉。過者，法曰太過；減者，法曰不及。遂入尺為覆，為內關外格，此陽乘之脈也。故曰覆溢，是其真藏之脈，人不病而死也。"⟩]
    premises := ["读关前为寸内，关后为尺内。只验长度，浮沉另记。","遂上鱼、遂入尺分别作为溢、覆的附加条件。"]
    result := "九分在关前合度，在关后不及。十分在关后合度，在关前太过。仅太过不能触发溢。真脏之脉后的死生断语仅作引文保留。"
    status := .proved
    proofs := [``sites, ``boundary, ``sides]
    data := Json.obj [("基准",sideData),("条件",tableData site [["关前","太过"],["关前","遂上鱼"],["关后","遂入尺"]])] }]

end MedicalHarness.Studies.NJ01
