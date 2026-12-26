import MedicalHarness.Research
import MedicalHarness.Studies.SH22

namespace MedicalHarness.Studies.SHMoreDoses
open MedicalHarness.Research MedicalHarness.Export Json
open MedicalHarness.Studies

open SHFormula

/-- 逐段登记重列，或把卷尾加减作用在该条明确所指的底方。
凡增量而药名已在方中的，不重列药名。 -/
structure Edit where
  line : Nat
  full : Option Nat
  remove : List String
  add : List String

def edits : List Edit := [
  ⟨1427,some 0,[],[]⟩, ⟨1430,none,[],["厚朴","杏仁"]⟩,
  ⟨1432,none,[],["附子"]⟩, ⟨1434,none,["芍藥"],[]⟩,
  ⟨1436,none,["芍藥"],["附子"]⟩, ⟨1438,some 1,[],[]⟩,
  ⟨1441,some 2,[],[]⟩, ⟨1444,none,[],["人參"]⟩,
  ⟨1446,none,["桂枝"],["茯苓","白朮"]⟩, ⟨1449,none,[],["半夏"]⟩,
  ⟨1451,none,[],["人參"]⟩, ⟨1453,none,[],["甘草"]⟩,
  ⟨1455,none,[],["生薑"]⟩, ⟨1457,none,[],["芒硝"]⟩,
  ⟨1459,none,[],[]⟩, ⟨1462,some 3,[],[]⟩, ⟨1465,some 4,[],[]⟩,
  ⟨1468,some 5,[],[]⟩, ⟨1471,some 6,[],[]⟩,
  ⟨1474,none,[],["半夏","生薑"]⟩, ⟨1477,some 7,[],[]⟩,
  ⟨1480,none,[],[]⟩, ⟨1482,some 8,[],[]⟩,
  ⟨1486,none,[],["人參"]⟩, ⟨1488,none,[],["豬膽汁"]⟩]

def names (f : Formula) := f.drugs.map (·.raw)
def restore (e : Edit) (l : SH22.Link) : Option (List String) := do
  guard (e.line == l.line)
  if let some i := e.full then
    let f ← SH22.formulas[i]?
    guard (f.headingLine == e.line)
    return names f
  else
    let f ← l.base
    guard (e.remove.all (names f |>.contains ·))
    return ((names f).filter fun x => !(e.remove.contains x)) ++ e.add

def agrees (e : Edit) (l : SH22.Link) : Bool := Id.run do
  let some after := restore e l | return false
  let some before := l.sourceFormula | return false
  return after.length == before.drugs.length &&
    after.all (fun x => after.count x == 1 && (names before).contains x) &&
    (names before).all (after.contains ·)

def pairs := edits.zip SH22.links

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem restored :
    (edits.map (·.line)) = (SH22.links.map (·.line)) ∧
    edits.countP (·.full.isSome) = 9 ∧
    pairs.length = 25 ∧ pairs.all (fun x => agrees x.1 x.2) := by decide

theorem checked (e : Edit) (l : SH22.Link) (h : (e,l) ∈ pairs) :
    agrees e l := List.all_eq_true.mp restored.2.2.2 _ h

theorem changed : ¬agrees ⟨1432,none,[],[]⟩ SH22.links[2] ∧
    ¬agrees ⟨1434,none,["附子"],[]⟩ SH22.links[3] := by decide

def traceData := rows <| pairs.map fun (e,l) =>
  obj [("line",num e.line),("heading",str l.heading),("display",str l.display),
       ("base",num l.baseLine),("compared_with",num l.sourceLine),
       ("full",flag e.full.isSome),("removed",strings e.remove),("added",strings e.add),
       ("reconstructed",optional strings (restore e l)),
       ("counterpart",optional (fun f => strings (names f)) l.sourceFormula),
       ("candidate",flag l.tentative),("match",flag (agrees e l))]

/-- 同一味、同一计量单位下的两次记载。数值是各自单位的分子，分母另记。
“继承”只约束另给足量沿用的读法。候选方名是否相应是另一开关。 -/
structure Amount where
  source : Nat
  other : Nat
  raw : String
  display : String
  unit : String
  divisor : Nat
  first : Nat
  second : Nat
  inherited : Bool
  tentative : Bool
  deriving DecidableEq

def differences : List Amount := [
  ⟨217,1433,"甘草","甘草","两",1,3,2,true,false⟩,
  ⟨286,1450,"生薑","生姜","两",1,2,3,true,false⟩,
  ⟨508,1458,"芒硝","芒硝","两",1,2,6,false,false⟩,
  ⟨1007,1478,"大黃","大黄","两",1,2,1,false,false⟩,
  ⟨1211,1483,"當歸","当归","两",1,3,2,false,true⟩,
  ⟨1309,1489,"乾薑","干姜","两",2,6,3,true,true⟩]

def activated (inheritAmounts acceptCandidates : Bool) (a : Amount) :=
  (!a.inherited || inheritAmounts) && (!a.tentative || acceptCandidates)

def conflicts (i c : Bool) :=
  differences.filter fun a => activated i c a && a.first != a.second

theorem varyingAssumptions :
    (conflicts false false).map (·.source) = [508,1007] ∧
    (conflicts true false).map (·.source) = [217,286,508,1007] ∧
    (conflicts false true).map (·.source) = [508,1007,1211] ∧
    (conflicts true true) = differences := by decide

def Entries (a : Amount) (x y : Nat) := x = a.first ∧ y = a.second

theorem separate (a : Amount) : ∃ x y, Entries a x y := ⟨_,_,rfl,rfl⟩

theorem collision (a : Amount) (i c : Bool) (inList : a ∈ conflicts i c)
    (x y : Nat) (texts : Entries a x y)
    (same : activated i c a → x = y) : False := by
  have h := (List.mem_filter.mp inList).2
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  exact h.2 (texts.1.symm.trans ((same h.1).trans texts.2))

def comparisons := rows <| differences.map fun a =>
  obj [("line",num a.source),("appendix",num a.other),("raw",str a.raw),
    ("display",str a.display),("unit",str a.unit),("divisor",num a.divisor),
    ("source_numerator",num a.first),("appendix_numerator",num a.second),
    ("inferred_from_base",flag a.inherited),("tentative",flag a.tentative)]

/-- 第104条与卷末加法的六项比较，不跨项换算两和枚。 -/
def six : List (String × Nat × Nat) :=
  [("黄芩",1,3),("人参",1,3),("甘草",1,3),("生姜",1,3),("大枣",4,12),("芒硝",2,6)]

def proportional (k : Nat) := six.all fun (_,small,big) => k*small == big

theorem scale : proportional 3 ∧ ¬proportional 1 := by decide

theorem uniqueScale (k : Nat) : proportional k ↔ k = 3 := by
  constructor
  · intro h
    have first := List.all_eq_true.mp h ("黄芩",1,3) (by decide)
    simpa using first
  · rintro rfl
    exact scale.1

def acceptedGinger (allowOther : Bool) (halfLiang : Nat) :=
  decide (halfLiang = 3) || (allowOther && decide (halfLiang = 6))

theorem otherGinger :
    acceptedGinger false 3 ∧ ¬acceptedGinger false 6 ∧ acceptedGinger true 6 ∧
    ¬acceptedGinger true 4 := by decide

def findings : List Finding := [
  ⟨"SH22.rebuild", "按卷尾明列的加减复原药名，各段能与前卷所列药名一一对应吗？",
   [⟨"SH05B", 195, "桂枝（三兩，去皮）　芍藥（三兩）　甘草（二兩，炙）　生薑（三兩，切）　大棗（十二枚，擘）"⟩,
    ⟨"SH05B", 202, "葛根（四兩）　桂枝（二兩，去皮）　芍藥（二兩）　生薑（三兩，切）　甘草（二兩，炙）　大棗（十二枚，擘）　麻黃（三兩，去節）"⟩,
    ⟨"SH05B", 217, "桂枝（三兩，去皮）　芍藥（三兩）　甘草（三兩，炙）　生薑（三兩，切）　大棗（十二枚，擘）　附子（一枚，炮，去皮，破八片）"⟩,
    ⟨"SH05B", 222, "桂枝（三兩，去皮）　甘草（二兩，炙）　生薑（三兩，切）　大棗（十二枚，擘）"⟩,
    ⟨"SH05B", 227, "桂枝（三兩，去皮）　甘草（二兩，炙）　生薑（三兩，切）　大棗（十二枚，擘）　附子（一枚，炮，去皮，破八片）"⟩,
    ⟨"SH05B", 232, "桂枝（一兩十六銖，去皮）　芍藥　生薑（切）　甘草（炙）　麻黃（去節，各一兩）　大棗（四枚，擘）　杏仁（二十四枚，湯浸，去皮尖及兩仁者）"⟩,
    ⟨"SH05B", 239, "桂枝（一兩十七銖，去皮）　芍藥（一兩六銖）　麻黃（十六銖，去節）　生薑（一兩六銖，切）　杏仁（十六個，去皮尖）　甘草（一兩二銖，炙）　大棗（五枚，擘）"⟩,
    ⟨"SH05B", 244, "知母（六兩）　石膏（一斤，碎，綿裹）　甘草（二兩，炙）　粳米（六合）　人參（三兩）"⟩,
    ⟨"SH05B", 254, "芍藥（三兩）　甘草（二兩，炙）　生薑（三兩，切）　白朮　茯苓（各三兩）　大棗（十二枚，擘）"⟩,
    ⟨"SH05B", 268, "甘草（二兩，炙）　乾薑（一兩半）　附子（一枚，生用，去皮，破八片）"⟩,
    ⟨"SH06A", 279, "葛根（四兩）　麻黃（三兩，去節）　桂枝（二兩，去皮）　生薑（三兩，切）　甘草（二兩，炙）　芍藥（二兩）　大棗（十二枚，擘）"⟩,
    ⟨"SH06A", 286, "葛根（四兩）　麻黃（三兩，去節）　甘草（二兩，炙）　芍藥（二兩）　桂枝（二兩，去皮）　生薑（二兩，切）　半夏（半升，洗）　大棗（十二枚，擘）"⟩,
    ⟨"SH06A", 322, "桂枝（三兩，去皮）　甘草（二兩，炙）　生薑（三兩，切）　芍藥（三兩）　大棗（十二枚，擘）　厚朴（二兩，炙，去皮）　杏仁（五十枚，去皮尖）"⟩,
    ⟨"SH06B", 366, "桂枝（三兩，去皮）　芍藥（四兩）　甘草（二兩，炙）　人參（三兩）　大棗（十二枚，擘）　生薑（四兩）"⟩,
    ⟨"SH06B", 424, "梔子（十四個，擘）　香豉（四合，綿裹）"⟩,
    ⟨"SH06B", 427, "梔子（十四個，擘）　甘草（二兩，炙）　香豉（四合，綿裹）"⟩,
    ⟨"SH06B", 430, "梔子（十四個，擘）　生薑（五兩，切）　香豉（四合，綿裹）"⟩,
    ⟨"SH06C", 483, "柴胡（半斤）　黃芩（三兩）　人參（三兩）　半夏（半升，洗）　甘草（炙）　生薑（切，各三兩）　大棗（十二枚，擘）"⟩,
    ⟨"SH06D", 508, "柴胡（二兩十六銖）　黃芩（一兩）　人參（一兩）　甘草（一兩，炙）　生薑（一兩，切）　半夏（二十銖，本云五枚，洗）　大棗（四枚，擘）　芒硝（二兩）"⟩,
    ⟨"SH06D", 546, "桂枝（五兩，去皮）　芍藥（三兩）　生薑（三兩，切）　甘草（二兩，炙）　大棗（十二枚，擘）"⟩,
    ⟨"SH07A", 636, "桂枝（一兩半，去皮）　黃芩（一兩半）　人參（一兩半）　甘草（一兩，炙）　半夏（二合半，洗）　芍藥（一兩半）　大棗（六枚，擘）　生薑（一兩半，切）　柴胡（四兩）"⟩,
    ⟨"SH07B", 669, "大黃（二兩）　黃連（一兩）　黃芩（一兩）　附子（一枚，炮，去皮，破，別煮取汁）"⟩,
    ⟨"SH07B", 676, "生薑（四兩，切）　甘草（三兩，炙）　人參（三兩）　乾薑（一兩）　黃芩（三兩）　半夏（半升，洗）　黃連（一兩）　大棗（十二枚，擘）"⟩,
    ⟨"SH07B", 682, "甘草（四兩，炙）　黃芩（三兩）　半夏（半升，洗）　大棗（十二枚，擘）　黃連（一兩）　乾薑（三兩）"⟩,
    ⟨"SH07C", 725, "黃芩（三兩）　芍藥（二兩）　甘草（二兩，炙）　大棗（十二枚，擘）"⟩,
    ⟨"SH07C", 728, "黃芩（三兩）　芍藥（二兩）　甘草（二兩，炙）　大棗（十二枚，擘）　半夏（半升，洗）　生薑（一兩半，一方三兩，切）"⟩,
    ⟨"SH07C", 751, "知母（六兩）　石膏（一斤，碎）　甘草（二兩，炙）　粳米（六合）"⟩,
    ⟨"SH10", 1004, "桂枝（三兩，去皮）　芍藥（六兩）　甘草（二兩，炙）　大棗（十二枚，擘）　生薑（三兩，切）"⟩,
    ⟨"SH10", 1007, "桂枝（三兩，去皮）　大黃（二兩）　芍藥（六兩）　生薑（三兩，切）　甘草（二兩，炙）　大棗（十二枚，擘）"⟩,
    ⟨"SH12B", 1206, "當歸（三兩）　桂枝（三兩，去皮）　芍藥（三兩）　細辛（三兩）　甘草（二兩，炙）　通草（二兩）　大棗（二十五枚，擘，一法十二枚）"⟩,
    ⟨"SH12B", 1211, "當歸（三兩）　芍藥（三兩）　甘草（二兩，炙）　通草（二兩）　大棗（二十五枚，擘）　桂枝（三兩，去皮）　細辛（三兩）　生薑（半斤，切）　吳茱萸（二升）"⟩,
    ⟨"SH13", 1293, "甘草（二兩，炙）　附子（一枚，生，去皮，破八片）　乾薑（一兩半）　人參（一兩）"⟩,
    ⟨"SH13", 1309, "甘草（二兩，炙）　乾薑（三兩，強人可四兩）　附子（大者一枚，生，去皮，破八片）　豬膽汁（半合）"⟩,
    ⟨"SH22", 1427, "桂枝加葛根湯主之方"⟩,
    ⟨"SH22", 1428, "葛根（四兩）　芍藥（二兩）　甘草（二兩）　生薑（三兩，切）　大棗（十二枚，擘）　桂枝（二兩，去皮）　麻黃（三兩，去節）"⟩,
    ⟨"SH22", 1430, "桂枝加厚朴杏子湯方"⟩,
    ⟨"SH22", 1431, "於桂枝湯方內，加厚朴二兩，杏仁五十個，去皮尖，餘依前法。"⟩,
    ⟨"SH22", 1432, "桂枝加附子湯方"⟩,
    ⟨"SH22", 1433, "於桂枝湯方內，加附子一枚，炮，去皮，破八片，餘依前法。朮附湯方，附於此方內，去桂枝，加白朮四兩，依前法。"⟩,
    ⟨"SH22", 1434, "桂枝去芍藥湯方"⟩,
    ⟨"SH22", 1435, "於桂枝湯方內，去芍藥，餘依前法。"⟩,
    ⟨"SH22", 1436, "桂枝去芍藥加附子湯方"⟩,
    ⟨"SH22", 1437, "於桂枝湯方內，去芍藥，加附子一枚，炮，去皮，破八片，餘依前法。"⟩,
    ⟨"SH22", 1438, "桂枝麻黃各半湯方"⟩,
    ⟨"SH22", 1439, "桂枝（一兩十六銖，去皮）　芍藥　生薑（切）　甘草（炙）　麻黃（各一兩，去節）　大棗（四枚，擘）　杏仁（二十四個，湯浸，去皮尖及兩仁者）"⟩,
    ⟨"SH22", 1441, "桂枝二麻黃一湯方"⟩,
    ⟨"SH22", 1442, "桂枝（一兩十七銖，去皮）　芍藥（一兩六銖）　麻黃（十六銖，去節）　生薑（一兩六銖，切）　杏仁（十六個，去皮尖）　甘草（一兩二銖，炙）　大棗（五枚，擘）"⟩,
    ⟨"SH22", 1444, "白虎加人參湯方"⟩,
    ⟨"SH22", 1445, "於白虎湯方內，加人參三兩，餘依白虎湯法。"⟩,
    ⟨"SH22", 1446, "桂枝去桂加茯苓白朮湯方"⟩,
    ⟨"SH22", 1447, "於桂枝湯方內，去桂枝，加茯苓、白朮各三兩，餘依前法煎服。小便利則愈。"⟩,
    ⟨"SH22", 1449, "葛根加半夏湯方"⟩,
    ⟨"SH22", 1450, "於葛根湯方內，加入半夏半升，餘依葛根湯法。"⟩,
    ⟨"SH22", 1451, "桂枝加芍藥生薑人參新加湯方"⟩,
    ⟨"SH22", 1452, "於第二卷桂枝湯方內，更加芍藥、生薑各一兩，人參三兩，餘依桂枝湯法服。"⟩,
    ⟨"SH22", 1453, "梔子甘草豉湯方"⟩,
    ⟨"SH22", 1454, "於梔子豉湯方內，加入甘草二兩，餘依前法。得吐，止後服。"⟩,
    ⟨"SH22", 1455, "梔子生薑豉湯方"⟩,
    ⟨"SH22", 1456, "於梔子豉湯方內，加生薑五兩，餘依前法。得吐，止後服。"⟩,
    ⟨"SH22", 1457, "柴胡加芒硝湯方"⟩,
    ⟨"SH22", 1458, "於小柴胡湯方內，加芒硝六兩，餘依前法。服不解，更服。"⟩,
    ⟨"SH22", 1459, "桂枝加桂湯方"⟩,
    ⟨"SH22", 1460, "於第二卷桂枝湯方內，更加桂二兩，共五兩，餘依前法。"⟩,
    ⟨"SH22", 1462, "柴胡桂枝湯方"⟩,
    ⟨"SH22", 1463, "桂枝（去皮）　黃芩　人參（各一兩半）　甘草（一兩，炙）　半夏（二合半）　芍藥（一兩半）　大棗（六枚，擘）　生薑（一兩半，切）　柴胡（四兩）"⟩,
    ⟨"SH22", 1465, "附子瀉心湯方"⟩,
    ⟨"SH22", 1466, "大黃（二兩）　黃連　黃芩（各一兩）　附子（一枚，炮，去皮，破，別煮取汁）"⟩,
    ⟨"SH22", 1468, "生薑瀉心湯方"⟩,
    ⟨"SH22", 1469, "生薑（四兩，切）　甘草（三兩，炙）　人參（三兩）　乾薑（一兩）　黃芩（三兩）　半夏（半升，洗）　黃連（一兩）　大棗（十二枚）"⟩,
    ⟨"SH22", 1471, "甘草瀉心湯方"⟩,
    ⟨"SH22", 1472, "甘草（四兩）　黃芩（三兩）　乾薑（三兩）　半夏（半升，洗）　黃連（一兩）　大棗（十二枚，擘）"⟩,
    ⟨"SH22", 1474, "黃芩加半夏生薑湯方"⟩,
    ⟨"SH22", 1475, "於黃芩湯方內，加半夏半升，生薑一兩半，餘依黃芩湯法服。"⟩,
    ⟨"SH22", 1477, "桂枝加大黃湯方"⟩,
    ⟨"SH22", 1478, "桂枝（三兩，去皮）　大黃（一兩）　芍藥（六兩）　生薑（三兩，切）　甘草（二兩，炙）　大棗（十二枚，擘）"⟩,
    ⟨"SH22", 1480, "桂枝加芍藥湯方"⟩,
    ⟨"SH22", 1481, "於第二卷桂枝湯方內，更加芍藥三兩，隨前共六兩，餘依桂枝湯法。"⟩,
    ⟨"SH22", 1482, "四逆加吳茱萸生薑湯方"⟩,
    ⟨"SH22", 1483, "當歸（二兩）　芍藥（三兩）　甘草（二兩，炙）　通草（二兩）　桂枝（三兩，去皮）　細辛（三兩）　生薑（半斤，切）　大棗（二十五枚，擘）　吳茱萸（二升）"⟩,
    ⟨"SH22", 1486, "四逆加人參湯方"⟩,
    ⟨"SH22", 1487, "於四逆湯方內，加人參一兩，餘依四逆湯法服。"⟩,
    ⟨"SH22", 1488, "四逆加豬膽汁湯方"⟩,
    ⟨"SH22", 1489, "於四逆湯方內，加入豬膽汁半合，餘依前法服；如無豬膽，以羊膽代之。"⟩],
   ["沿用卷尾二十五个独立方题及前卷候选。九题直接取重列，十六题依明指底方增删。只增分量时不另列同名药。",
    "逐段检查回指、被删项是否在原方、药名不重复、味数及双向包含。暂不比较顺序、单位、炮制、用量和方证。",
    "第352、390条仍是候选。术附汤在附述中，不计独立方题。"],
   "这二十五组在上述读法下药名均能对应。省掉桂枝加附子汤的新增药，或在桂枝去芍药汤中误删附子，检查均失败。药名相合没有解决题名、分量异同。",
   .proved, [``restored, ``checked, ``changed],
   traceData⟩,
  ⟨"SH22.quantities", "卷尾异量何时变成逻辑冲突？",
   [⟨"SH05B", 195, "桂枝（三兩，去皮）　芍藥（三兩）　甘草（二兩，炙）　生薑（三兩，切）　大棗（十二枚，擘）"⟩,
    ⟨"SH05B", 217, "桂枝（三兩，去皮）　芍藥（三兩）　甘草（三兩，炙）　生薑（三兩，切）　大棗（十二枚，擘）　附子（一枚，炮，去皮，破八片）"⟩,
    ⟨"SH05B", 268, "甘草（二兩，炙）　乾薑（一兩半）　附子（一枚，生用，去皮，破八片）"⟩,
    ⟨"SH06A", 279, "葛根（四兩）　麻黃（三兩，去節）　桂枝（二兩，去皮）　生薑（三兩，切）　甘草（二兩，炙）　芍藥（二兩）　大棗（十二枚，擘）"⟩,
    ⟨"SH06A", 286, "葛根（四兩）　麻黃（三兩，去節）　甘草（二兩，炙）　芍藥（二兩）　桂枝（二兩，去皮）　生薑（二兩，切）　半夏（半升，洗）　大棗（十二枚，擘）"⟩,
    ⟨"SH06D", 508, "柴胡（二兩十六銖）　黃芩（一兩）　人參（一兩）　甘草（一兩，炙）　生薑（一兩，切）　半夏（二十銖，本云五枚，洗）　大棗（四枚，擘）　芒硝（二兩）"⟩,
    ⟨"SH10", 1007, "桂枝（三兩，去皮）　大黃（二兩）　芍藥（六兩）　生薑（三兩，切）　甘草（二兩，炙）　大棗（十二枚，擘）"⟩,
    ⟨"SH12B", 1211, "當歸（三兩）　芍藥（三兩）　甘草（二兩，炙）　通草（二兩）　大棗（二十五枚，擘）　桂枝（三兩，去皮）　細辛（三兩）　生薑（半斤，切）　吳茱萸（二升）"⟩,
    ⟨"SH13", 1309, "甘草（二兩，炙）　乾薑（三兩，強人可四兩）　附子（大者一枚，生，去皮，破八片）　豬膽汁（半合）"⟩,
    ⟨"SH22", 1433, "於桂枝湯方內，加附子一枚，炮，去皮，破八片，餘依前法。朮附湯方，附於此方內，去桂枝，加白朮四兩，依前法。"⟩,
    ⟨"SH22", 1450, "於葛根湯方內，加入半夏半升，餘依葛根湯法。"⟩,
    ⟨"SH22", 1458, "於小柴胡湯方內，加芒硝六兩，餘依前法。服不解，更服。"⟩,
    ⟨"SH22", 1478, "桂枝（三兩，去皮）　大黃（一兩）　芍藥（六兩）　生薑（三兩，切）　甘草（二兩，炙）　大棗（十二枚，擘）"⟩,
    ⟨"SH22", 1482, "四逆加吳茱萸生薑湯方"⟩,
    ⟨"SH22", 1483, "當歸（二兩）　芍藥（三兩）　甘草（二兩，炙）　通草（二兩）　桂枝（三兩，去皮）　細辛（三兩）　生薑（半斤，切）　大棗（二十五枚，擘）　吳茱萸（二升）"⟩,
    ⟨"SH22", 1488, "四逆加豬膽汁湯方"⟩,
    ⟨"SH22", 1489, "於四逆湯方內，加入豬膽汁半合，餘依前法服；如無豬膽，以羊膽代之。"⟩],
   ["只核六处预选差异。各自记录数量时可相容。再加同一味必须同量这一约束，逐行验算。",
    "余依前法是否承袭未说的全部用量，并不等于方题有别的两组候选是否同方。两项开关独立。",
    "第390条干姜取三两主读，卷末若按四逆汤原量取一两半，两个数均以半两计。未把强人四两并入主读。"],
   "两项假设均关时已有芒硝、大黄两处明列异量。同量约束下，只开继承检出四处，只开候选检出三处，两项均开检出六处。无同量约束时，各自存录无矛盾。",
   .conflict, [``varyingAssumptions, ``separate, ``collision],
   comparisons⟩,
  ⟨"SH22.scale", "柴胡加芒硝汤卷末六两与第104条二两是否孤立的倍数差？",
   [⟨"SH06C", 483, "柴胡（半斤）　黃芩（三兩）　人參（三兩）　半夏（半升，洗）　甘草（炙）　生薑（切，各三兩）　大棗（十二枚，擘）"⟩,
    ⟨"SH06D", 508, "柴胡（二兩十六銖）　黃芩（一兩）　人參（一兩）　甘草（一兩，炙）　生薑（一兩，切）　半夏（二十銖，本云五枚，洗）　大棗（四枚，擘）　芒硝（二兩）"⟩,
    ⟨"SH22", 1458, "於小柴胡湯方內，加芒硝六兩，餘依前法。服不解，更服。"⟩],
   ["假设“于小柴胡汤方内”沿用未明改的药量。甘草与生姜的各三两按原列并及二味。黄芩、人参、甘草、生姜、芒硝按两，大枣按枚，各项只比同单位。",
    "柴胡斤与两铢、半夏升与铢及本云五枚不换算。不据六项比例判整方按比例缩放。"],
   "六项都满足卷末读数是第104条的三倍，三是唯一同时合格的自然数倍数。撤去沿用量的假设后，仅芒硝的二两与六两是两处直载。",
   .proved, [``scale, ``uniqueScale],
   rows (six.map fun (s,x,y) => obj [("display",str s),("source",num x),("appendix",num y)])⟩,
  ⟨"SH22.ginger", "卷末黄芩加半夏生姜汤的生姜量与哪种记法相应？",
   [⟨"SH07C", 728, "黃芩（三兩）　芍藥（二兩）　甘草（二兩，炙）　大棗（十二枚，擘）　半夏（半升，洗）　生薑（一兩半，一方三兩，切）"⟩,
    ⟨"SH22", 1475, "於黃芩湯方內，加半夏半升，生薑一兩半，餘依黃芩湯法服。"⟩],
   ["以半两为内部单位，主读一两半取三，异方三两取六。只比生姜一项。"],
   "卷末只对应主读。一并收录异方才容许六个半两，仍不容许四个半两。",
   .proved, [``otherGinger],
   obj [("display",str "生姜"),("primary",array ([3,4,6].map fun n => flag (acceptedGinger false n))),("including_variant",array ([3,4,6].map fun n => flag (acceptedGinger true n)))]⟩]

end MedicalHarness.Studies.SHMoreDoses
