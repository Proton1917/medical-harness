import MedicalHarness.Studies.SW71B
import MedicalHarness.Studies.NumericReadings

/-! 六元正纪大论所列先后次序、三位和补行，分开核对。 -/
namespace MedicalHarness.Studies.YearReading
open MedicalHarness.Research MedicalHarness.Export SW71B NumericReadings

def restored : List Row := [
  ⟨["丙戌","丙辰"],"太阳水","太羽水","太阴土"⟩,
  ⟨["丁亥","丁巳"],"厥阴木","少角木","少阳相火"⟩]

def insertRows (xs : List Row) := rows.take 22 ++ xs ++ rows.drop 22
def full := insertRows restored
def labels (table : List Row) := table.flatMap Row.pair
def earlier := SW71A.governments.flatMap SW71A.Government.years

def stem := ["甲","乙","丙","丁","戊","己","庚","辛","壬","癸"]
def branch := ["子","丑","寅","卯","辰","巳","午","未","申","酉","戌","亥"]
def middles := ["太宫土","少商金","太羽水","少角木","太徵火",
                "少宫土","太商金","少羽水","太角木","少徵火"]
def upper := ["少阴火","太阴土","少阳相火","阳明金","太阳水","厥阴木"]
def lower := ["阳明金","太阳水","厥阴木","少阴火","太阴土","少阳相火"]

def year (k : Nat) := stem[k%10]?.getD "" ++ branch[k%12]?.getD ""
def aligned (r : Row) (k : Nat) : Bool :=
  r.pair == [year k,year (k+30)] && upper[k%6]? == some r.sky &&
  middles[k%10]? == some r.middle && lower[k%6]? == some r.earth

def ordered (table : List Row) := table.length == 30 &&
  table.zipIdx.all fun (r,i) => aligned r i

theorem cycle (n : Nat) : year (n+60) = year n := by
  unfold year
  rw [show (n+60)%10 = n%10 by omega,show (n+60)%12 = n%12 by omega]

theorem unique_slots {a b : Row} {i : Nat} (left : aligned a i = true)
    (right : aligned b i = true) : a = b := by
  cases a; cases b
  simp only [aligned,Bool.and_eq_true,beq_iff_eq] at left right
  simp_all

set_option maxHeartbeats 4000000 in
theorem complete :
    ordered full = true ∧ (labels full).length = 60 ∧ (labels full).Nodup ∧
    (labels full).all (fun y => earlier.contains y) = true ∧
    earlier.all (fun y => (labels full).contains y) = true := by decide

theorem corresponds {y : String} : y ∈ labels full ↔ y ∈ earlier := by
  constructor
  · intro h
    exact List.contains_iff_mem.mp (List.all_eq_true.mp complete.2.2.2.1 y h)
  · intro h
    exact List.contains_iff_mem.mp (List.all_eq_true.mp complete.2.2.2.2 y h)

theorem line_unchanged :
    (full.take 22 ++ full.drop 24).map (fun r => (r.pair,r.sky,r.middle,r.earth)) =
     rows.map (fun r => (r.pair,r.sky,r.middle,r.earth)) ∧
    (labels restored).all (fun y => missing.contains y && (named "天符").contains y) = true := by
  decide

def switchedSky (r : Row) : Row := { r with sky := r.earth, earth := r.sky }

set_option maxHeartbeats 1500000 in
theorem countertests :
    ordered rows = false ∧ ordered (insertRows restored.reverse) = false ∧
    ordered (insertRows (restored.map switchedSky)) = false ∧
    ordered (insertRows (restored.map fun r => { r with middle := "太宫土" })) = false ∧
    (labels (insertRows restored.reverse)).length = 60 := by decide

def encodedRow (r : Row) (k : Nat) : Json := .obj [
  ("years",.strings r.pair),("sky",.str r.sky),("middle",.str r.middle),("earth",.str r.earth),
  ("local_line",if k == 22 || k == 23 then .null else .num (1706+k-(if k ≥ 24 then 2 else 0))),
  ("reading",if k == 22 || k == 23 then .str "SWB.1727.a" else .null)]

def findings : List Finding := [
  ⟨"SW71B.restored","六元正纪的后表按他本补入两组，能否逐位对上六十岁？",
   [⟨"SW71B",1694,"丙辰、丙戌，太羽上臨太陽。如是者三。丁巳、丁亥，少角上臨厥陰"⟩,
    ⟨"SW71B",1706,"甲子、甲午歲，上少陰火，中太宮土運，下陽明金"⟩,
    ⟨"SW71B",1727,"乙酉、乙卯歲。上陽明金，中少商金運，下少陰火"⟩,
    ⟨"SW71B",1728,"戊子、戊午歲。上少陰火，中太徵火運，下陽明金"⟩,
    ⟨"SW71B",1733,"癸巳、癸亥。上厥陰木，中少徵火運，下少陽相火"⟩],
   ["只补读《黄帝素问直解》和《素问吴注》在乙酉乙卯后同列的两组。每组第二岁后移三十位。",
    "取甲子为起点，干十支十二循环。上、下按六组循环，中按十干对运。前段六政表另作岁名对照。"],
   "补入丙戌丙辰、丁亥丁巳后，三十组共六十岁，无重漏，各组的岁对及上中下三位均吻合。交换两组仍有六十岁，却不再符合次序。原底本二十八组保留。",
   .proved,[``SW71A.coverage,``SW71B.gaps,``cycle,``unique_slots,``complete,``corresponds,``line_unchanged,``countertests],
   choice "上临段和两个注本共同支持补读两组，校读位置单列"
    [note "黄帝素问直解" "六元正纪" "丙戌丙辰歲。上太陽水，中太羽水運，下太陰土。" "黃帝素問直解",
     note "黄帝素问直解" "六元正纪" "丁亥丁巳歲。上厥陰木，中少角木運，下少陽相火。" "黃帝素問直解",
     note "素问吴注" "六元正纪" "丙戌丙辰歲" "素問吳註",
     note "素问吴注" "六元正纪" "丁亥丁巳歲" "素問吳註"]
    yearData (.array (full.zipIdx.map fun (r,i) => encodedRow r i))⟩]

end MedicalHarness.Studies.YearReading
