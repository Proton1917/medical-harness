import MedicalHarness.Research
import MedicalHarness.Studies.SWCore
import MedicalHarness.Studies.SW66

namespace MedicalHarness.Studies.SW68
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.SWCore

def rules : List Rule := [
  ⟨1410, [⟨.context, "期至"⟩, ⟨.event, "气至"⟩], ⟨.kind, "和"⟩⟩,
  ⟨1410, [⟨.context, "期至"⟩, ⟨.absence, "气至"⟩], ⟨.kind, "来气不及"⟩⟩,
  ⟨1410, [⟨.context, "未至期"⟩, ⟨.event, "气至"⟩], ⟨.kind, "来气有余"⟩⟩]

theorem early :
    (∀ m, Valid rules [⟨.context, "未至期"⟩, ⟨.event, "气至"⟩] m → m ⟨.kind, "来气有余"⟩) ∧
    OpenAt rules [⟨.context, "期至"⟩, ⟨.event, "气至"⟩] ⟨.kind, "来气有余"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem missed :
    (∀ m, Valid rules [⟨.context, "期至"⟩, ⟨.absence, "气至"⟩] m → m ⟨.kind, "来气不及"⟩) ∧
    OpenAt rules [⟨.context, "期至"⟩] ⟨.kind, "来气不及"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

def examples := records rules [
  [⟨.context, "未至期"⟩, ⟨.event, "气至"⟩],
  [⟨.context, "期至"⟩, ⟨.event, "气至"⟩],
  [⟨.context, "期至"⟩, ⟨.absence, "气至"⟩],
  [⟨.context, "期至"⟩]]


open MedicalHarness.Studies.SW66 Qi

def southRight : Qi → Qi
  | shaoyang => yangming | yangming => taiyang | taiyang => jueyin
  | jueyin => shaoyin | shaoyin => taiyin | taiyin => shaoyang

theorem reorient (q : Qi) : southRight q = left q ∧ southRight q ≠ right q ∧
    right (southRight q) = q := by cases q <;> decide

/-- 天数终点以半刻为单位，百刻写成二百，不用零。 -/
def ends := [175,150,125,100,75,50,25,200,175,150,125,100,
  75,50,25,200,175,150,125,100,75,50,25,200]
def expectedEnd (index : Nat) := 200 - ((index+1)*25)%200
def start (year : Nat) := 1 + (year*25)%100
theorem steps :
    (List.range 24).map expectedEnd = ends ∧
    (List.range 5).map start = [1,26,51,76,1] := by decide
theorem recurrence (n : Nat) : start (n+4) = start n ∧ start (n+1) ≠ start n := by
  unfold start
  omega
def bearings := Json.array (cycle.map fun q => Json.obj [
  ("气",Json.str q.label),("面北右",Json.str (right q).label),
  ("面南右",Json.str (southRight q).label)])

def findings : List Finding := [
  { id := "SW68.arrival"
    question := "至与不至如何联系预定时点？"
    evidence := [⟨"SW68", 1409, "帝曰：「其有至而至，有至而不至，有至而太過，何也？」"⟩,
      ⟨"SW68", 1410, "歧伯曰：「至而至者，和。至而不至，來氣不及也。未至而至，來氣有餘也。」"⟩]
    premises := ["第一至作期至，后一至作气至，未记与未至区分。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "到期而至为和，提前至记有余。到期但无是否已至的资料，不能按明言不至处理。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``early, ``missed]
    data := examples },
  { id := "SW68.face"
    question := "按南面而待取右，与上篇面北的左右如何对应？"
    evidence := [⟨"SW66", 1362, "歧伯曰：「所謂上下者，歲上下見陰陽之所在也。左右者，諸上見厥陰，左少陰右太陽。見少陰，左太陰，右厥陰。見太陰，左少陽，右少陰。見少陽，左陽明，右太陰。見陽明，左太陽，右少陽。見太陽，左厥陰，右陽明。所謂面北而命其位，言其見也。」"⟩,
      ⟨"SW68", 1408, "歧伯曰：「上下有位，左右有紀。故少陽之右，陽明治之，陽明之右，太陽治之，太陽之右，厥陰治之，厥陰之右，少陰治之，少陰之右，太陰治之，太陰之右，少陽治之，此所謂氣之標，蓋南面而待也。故曰：『因天之序，盛衰之時，移光定位，正立而待之。』此之謂也。少陽之上，火氣治之，中見厥陰。陽明之上，燥氣治之，中見太陰。太陽之上，寒氣治之，中見少陰。厥陰之上，風氣治之，中見少陽。少陰之上，熱氣治之，中見太陽。太陰之上，濕氣治之，中見陽明。所謂本也，本之下，中之見也，見之下，氣之標也。本標不同，氣應異象。」"⟩]
    premises := ["固定同一中心对象，观察者转向后交换左右，不把第六十七篇下位改为上位。"]
    result := "六项面南右逐项等于面北左，均不等于面北右。"
    status := .proved
    proofs := [``reorient]
    data := bearings },
  { id := "SW68.clock"
    question := "四岁二十四步终刻和次岁起刻是否按固定余数循环？"
    evidence := [⟨"SW68", 1437, "歧伯曰：「所謂步者，六十度而有奇。故二十四步，積盈百刻而成日也。」"⟩,
      ⟨"SW68", 1441, "歧伯曰：「天氣始於甲，地氣始於子，子甲相合，命曰歲立，謹候其時，氣可與期。」"⟩,
      ⟨"SW68", 1443, "歧伯曰：「明乎哉問也！甲子之歲，初之氣，天數始於水下一刻，終於八十七刻半。二之氣，始於八十七刻六分，終於七十五刻。三之氣，始於七十六刻，終於六十二刻半。四之氣，始於六十二刻六分，終於五十刻。五之氣，始於五十一刻，終於三十七刻半。六之氣，始於三十七刻六分，終於二十五刻。所謂初六天之數也。"⟩,
      ⟨"SW68", 1444, "乙丑歲初之氣，天數始於二十六刻，終於一十二刻半。二之氣始於一十二刻六分，終於水下百刻。三之氣始於一刻，終於八十七刻半。四之氣始於八十七刻六分，終於七十五刻。五之氣始於七十六刻，終於六十二刻半。六之氣始於六十二刻六分，終於五十刻。所謂六二天之數也。"⟩,
      ⟨"SW68", 1445, "丙寅歲初之氣，天數始於五十一刻，終於三十七刻半。二之氣始於三十七刻六分，終於二十五刻。三之氣始於二十六刻，終於一十二刻半。四之氣始於一十二刻六分，終於水下百刻。五之氣始於一刻，終於八十七刻半。六之氣始於八十七刻六分，終於七十五刻。所謂六三天之數也。"⟩,
      ⟨"SW68", 1446, "丁卯歲初之氣，天數始於七十六刻，終於六十二刻半。二之氣始於六十二刻六分，終於五十刻。三之氣始於五十一刻，終於三十七刻半。四之氣始於三十七刻六分，終於二十五刻。五之氣始於二十六刻，終於一十二刻半。六之氣始於一十二刻六分，終於水下百刻。所謂六四天之數也，次戊辰歲初之氣，復始於一刻，常如是無已，周而復始。」"⟩,
      ⟨"SW68", 1448, "歧伯曰：「悉乎哉問也！日行一周，天氣始於一刻。日行再周，天氣始於二十六刻。日行三周天氣始於五十一刻。日行四周，天氣始於七十六刻，日行五周天氣復始於一刻，所謂一紀也。是故寅午戌歲氣會同，卯未亥歲氣會同，辰申子歲氣會同，巳酉丑歲氣會同，終而復始。」"⟩]
    premises := ["首岁甲子，步序从零。仅按百刻取余核对终点，每次减十二刻半，百刻不写作零。",
      "另以年序从零、起刻每岁加二十五取余。六分和半刻的衔接未另换算。"]
    result := "二十四个终点逐一相符。甲子至戊辰岁首为一、二十六、五十一、七十六、一刻，四年复位。"
    status := .proved
    proofs := [``steps, ``recurrence]
    data := Json.obj [("终点（半刻）",Json.array (ends.map Json.num)),("岁首（刻）",Json.array ((List.range 5).map fun n => Json.num (start n)))] }]

end MedicalHarness.Studies.SW68

