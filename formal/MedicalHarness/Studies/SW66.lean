import MedicalHarness.Research
import MedicalHarness.Studies.SWCore

namespace MedicalHarness.Studies.SW66
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.SWCore

def rules : List Rule := [
  ⟨1349, [⟨.subject, "甲"⟩], ⟨.relation, "土运"⟩⟩,
  ⟨1349, [⟨.subject, "乙"⟩], ⟨.relation, "金运"⟩⟩,
  ⟨1349, [⟨.subject, "丙"⟩], ⟨.relation, "水运"⟩⟩,
  ⟨1349, [⟨.subject, "丁"⟩], ⟨.relation, "木运"⟩⟩,
  ⟨1349, [⟨.subject, "戊"⟩], ⟨.relation, "火运"⟩⟩,
  ⟨1349, [⟨.subject, "己"⟩], ⟨.relation, "土运"⟩⟩,
  ⟨1349, [⟨.subject, "庚"⟩], ⟨.relation, "金运"⟩⟩,
  ⟨1349, [⟨.subject, "辛"⟩], ⟨.relation, "水运"⟩⟩,
  ⟨1349, [⟨.subject, "壬"⟩], ⟨.relation, "木运"⟩⟩,
  ⟨1349, [⟨.subject, "癸"⟩], ⟨.relation, "火运"⟩⟩,
  ⟨1351, [⟨.context, "第六十六篇上见"⟩, ⟨.subject, "子"⟩], ⟨.relation, "少阴"⟩⟩,
  ⟨1351, [⟨.context, "第六十六篇上见"⟩, ⟨.subject, "丑"⟩], ⟨.relation, "太阴"⟩⟩,
  ⟨1351, [⟨.context, "第六十六篇上见"⟩, ⟨.subject, "寅"⟩], ⟨.relation, "少阳"⟩⟩,
  ⟨1351, [⟨.context, "第六十六篇上见"⟩, ⟨.subject, "卯"⟩], ⟨.relation, "阳明"⟩⟩,
  ⟨1351, [⟨.context, "第六十六篇上见"⟩, ⟨.subject, "辰"⟩], ⟨.relation, "太阳"⟩⟩,
  ⟨1351, [⟨.context, "第六十六篇上见"⟩, ⟨.subject, "已"⟩], ⟨.relation, "厥阴"⟩⟩,
  ⟨1351, [⟨.context, "第六十六篇上见"⟩, ⟨.subject, "午"⟩], ⟨.relation, "少阴"⟩⟩,
  ⟨1351, [⟨.context, "第六十六篇上见"⟩, ⟨.subject, "未"⟩], ⟨.relation, "太阴"⟩⟩,
  ⟨1351, [⟨.context, "第六十六篇上见"⟩, ⟨.subject, "申"⟩], ⟨.relation, "少阳"⟩⟩,
  ⟨1351, [⟨.context, "第六十六篇上见"⟩, ⟨.subject, "酉"⟩], ⟨.relation, "阳明"⟩⟩,
  ⟨1351, [⟨.context, "第六十六篇上见"⟩, ⟨.subject, "戌"⟩], ⟨.relation, "太阳"⟩⟩,
  ⟨1351, [⟨.context, "第六十六篇上见"⟩, ⟨.subject, "亥"⟩], ⟨.relation, "厥阴"⟩⟩]

theorem pair :
    (∀ m, Valid rules [⟨.subject, "甲"⟩] m → m ⟨.relation, "土运"⟩) ∧
    OpenAt rules [⟨.relation, "土运"⟩] ⟨.subject, "甲"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem variant :
    (∀ m, Valid rules [⟨.context, "第六十六篇上见"⟩, ⟨.subject, "已"⟩] m → m ⟨.relation, "厥阴"⟩) ∧
    OpenAt rules [⟨.context, "第六十六篇上见"⟩, ⟨.subject, "巳"⟩] ⟨.relation, "厥阴"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

def examples := records rules [
  [⟨.subject, "甲"⟩],
  [⟨.relation, "土运"⟩],
  [⟨.context, "第六十六篇上见"⟩, ⟨.subject, "已"⟩],
  [⟨.context, "第六十六篇上见"⟩, ⟨.subject, "巳"⟩]]


inductive Qi where
  | jueyin | shaoyin | taiyin | shaoyang | yangming | taiyang
  deriving DecidableEq, Repr

open Qi
def cycle := [jueyin,shaoyin,taiyin,shaoyang,yangming,taiyang]
def Qi.label : Qi → String
  | jueyin => "厥阴" | shaoyin => "少阴" | taiyin => "太阴"
  | shaoyang => "少阳" | yangming => "阳明" | taiyang => "太阳"

def left : Qi → Qi
  | jueyin => shaoyin | shaoyin => taiyin | taiyin => shaoyang
  | shaoyang => yangming | yangming => taiyang | taiyang => jueyin
def right : Qi → Qi
  | jueyin => taiyang | shaoyin => jueyin | taiyin => shaoyin
  | shaoyang => taiyin | yangming => shaoyang | taiyang => yangming
def below : Qi → Qi
  | jueyin => shaoyang | shaoyin => yangming | taiyin => taiyang
  | shaoyang => jueyin | yangming => shaoyin | taiyang => taiyin

theorem faces (q : Qi) : right (left q) = q ∧ below (below q) = q ∧
    left (left (left q)) = below q ∧ below q ≠ q ∧ left q ≠ right q := by
  cases q <;> decide

theorem least : 30 % 5 = 0 ∧ 30 % 6 = 0 ∧
    ∀ d : Nat, 0 < d → d % 5 = 0 → d % 6 = 0 → 30 ≤ d := by
  refine ⟨rfl,rfl,?_⟩
  intro d hp h5 h6
  omega
theorem quantities : 720 / 30 = 24 ∧ 1440 / 60 = 24 ∧ 30 % 12 ≠ 0 := by decide
def directions := Json.array (cycle.map fun q => Json.obj [
  ("上",Json.str q.label), ("面北左",Json.str (left q).label), ("面北右",Json.str (right q).label),
  ("下",Json.str (below q).label), ("面南左",Json.str (left (below q)).label),
  ("面南右",Json.str (right (below q)).label)])

def findings : List Finding := [
  { id := "SW66.stem"
    question := "按年干支分组，能否反向唯一推出年干并自行订正文中的已？"
    evidence := [⟨"SW66", 1349, "鬼臾區曰：「昭乎哉問！明乎哉道！如鼓之應桴，響之應聲也。臣聞之，甲己之歲，土運統之。乙庚之歲，金運統之。丙辛之歲，水運統之。丁壬之歲，木運統之。戊癸之歲，火運統之。」"⟩,
      ⟨"SW66", 1351, "鬼臾區曰：「子午之歲，上見少陰。丑未之歲，上見太陰。寅申之歲，上見少陽。卯酉之歲，上見陽明。辰戌之歲，上見太陽。已亥之歲，上見厥陰。少陰所謂標也，厥陰所謂終也。厥陰之上，風氣主之。少陰之上，熱氣主之。太陰之上，濕氣主之。少陽之上，相火主之。陽明之上，燥氣主之。太陽之上，寒氣主之，所謂本也，是謂六元。」"⟩,
      ⟨"SW66", 1357, "鬼臾區曰：「土主甲己，金主乙庚，水主丙辛，木主丁壬，火主戊癸。子午之上，少陰主之。丑未之上，太陰主之。寅申之上，少陽主之。卯酉之上，陽明主之。辰戌之上，太陽主之。己亥之上，厥陰主之，不合陰陽，其故何也？」"⟩]
    premises := ["每对分拆为两个输入。已亥与下一篇己亥逐字记录，不直接订为巳亥。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "甲己均属土运，土运不能唯一回推出甲。第六十六篇的已不能在无校勘依据时按巳输入。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``pair, ``variant]
    data := examples },
  { id := "SW66.faces"
    question := "六种上见的对位与左右满足什么规律？"
    evidence := [⟨"SW66", 1362, "歧伯曰：「所謂上下者，歲上下見陰陽之所在也。左右者，諸上見厥陰，左少陰右太陽。見少陰，左太陰，右厥陰。見太陰，左少陽，右少陰。見少陽，左陽明，右太陰。見陽明，左太陽，右少陽。見太陽，左厥陰，右陽明。所謂面北而命其位，言其見也。」"⟩,
      ⟨"SW66", 1364, "歧伯曰：「厥陰在上，則少陽在下，左陽明，右太陰。少陰在上，則陽明在下，左太陽，右少陽。太陰在上，則太陽在下，左厥陰，右陽明。少陽在上，則厥陰在下，左少陰，右太陽。陽明在上，則少陰在下，左太陰，右厥陰。太陽在上，則太陰在下，左少陽，右少陰，所謂面南而命其位，言其見也。上下相遘，寒暑相臨，氣相得則和，不相得則病。」"⟩]
    premises := ["面北定上，面南定下。下位左右取其中心气的同序邻位。"]
    result := "六项上、下互换两次复原，按表左行三位到下。任一中心的左右均有别。"
    status := .proved
    proofs := [``faces]
    data := directions },
  { id := "SW66.years"
    question := "五岁六期最早何时同归，各纪平均气数是否相符？"
    evidence := [⟨"SW66", 1345, "鬼臾區曰：「天以六為節，地以五為制，周天氣者，六朞為一備，終地紀者，五歲為一周。君火以明，相火以位。五六相合而七百二十氣為一紀，凡三十歲。千四百四十氣，凡六十歲而為一周，不及太過斯皆見矣。」"⟩]
    premises := ["两周同起，期按岁。十二支另计，不把五六同归当作干支复位。"]
    result := "最小同归为30岁，30岁720气与60岁1440气均每岁平均24气，30不能被12整除。"
    status := .proved
    proofs := [``least, ``quantities]
    data := Json.array ([720/30,1440/60].map Json.num) }]

end MedicalHarness.Studies.SW66

