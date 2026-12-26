import MedicalHarness.Research
import MedicalHarness.Studies.SWCore

namespace MedicalHarness.Studies.SW01
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.SWCore

def rules : List Rule := [
  ⟨30, [⟨.group, "上古知道者"⟩, ⟨.context, "法阴阳和术数"⟩, ⟨.context, "饮食有节起居有常"⟩, ⟨.context, "不妄作劳"⟩], ⟨.expected, "度百岁"⟩⟩,
  ⟨31, [⟨.group, "今时之人"⟩, ⟨.context, "以酒为浆妄为常"⟩, ⟨.context, "醉以入房"⟩, ⟨.context, "起居无节"⟩, ⟨.context, "耗精散真不知持满不时御神务快其心"⟩], ⟨.expected, "半百而衰"⟩⟩,
  ⟨34, [⟨.group, "女子"⟩, ⟨.time, "十四岁"⟩], ⟨.event, "天癸至"⟩⟩,
  ⟨35, [⟨.group, "丈夫"⟩, ⟨.time, "十六岁"⟩], ⟨.event, "天癸至"⟩⟩,
  ⟨34, [⟨.group, "女子"⟩, ⟨.time, "四十九岁"⟩, ⟨.context, "任脉虚太冲脉衰少"⟩, ⟨.context, "天癸竭地道不通"⟩], ⟨.absence, "有子"⟩⟩,
  ⟨36, [⟨.context, "五脏皆衰"⟩, ⟨.context, "筋骨解堕"⟩, ⟨.context, "天癸尽"⟩], ⟨.absence, "有子"⟩⟩,
  ⟨38, [⟨.group, "老而有子者"⟩], ⟨.context, "天寿过度"⟩⟩,
  ⟨38, [⟨.group, "老而有子者"⟩], ⟨.context, "气脉常通"⟩⟩,
  ⟨38, [⟨.group, "老而有子者"⟩], ⟨.context, "肾气有余"⟩⟩,
  ⟨40, [⟨.group, "道者"⟩, ⟨.context, "身年虽寿"⟩], ⟨.expected, "能生子"⟩⟩]

theorem ageAlone :
    (∀ m, Valid rules [⟨.group, "女子"⟩, ⟨.time, "四十九岁"⟩, ⟨.context, "任脉虚太冲脉衰少"⟩, ⟨.context, "天癸竭地道不通"⟩] m → m ⟨.absence, "有子"⟩) ∧
    OpenAt rules [⟨.group, "女子"⟩, ⟨.time, "四十九岁"⟩] ⟨.absence, "有子"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem longLife :
    (∀ m, Valid rules [⟨.group, "上古知道者"⟩, ⟨.context, "法阴阳和术数"⟩, ⟨.context, "饮食有节起居有常"⟩, ⟨.context, "不妄作劳"⟩] m → m ⟨.expected, "度百岁"⟩) ∧
    OpenAt rules [⟨.group, "上古知道者"⟩] ⟨.expected, "度百岁"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem late :
    (∀ m, Valid rules [⟨.group, "道者"⟩, ⟨.context, "身年虽寿"⟩] m → m ⟨.expected, "能生子"⟩) ∧
    OpenAt rules [⟨.context, "身年虽寿"⟩] ⟨.expected, "能生子"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

def examples := records rules [
  [⟨.group, "女子"⟩, ⟨.time, "四十九岁"⟩, ⟨.context, "任脉虚太冲脉衰少"⟩, ⟨.context, "天癸竭地道不通"⟩],
  [⟨.group, "女子"⟩, ⟨.time, "四十九岁"⟩],
  [⟨.group, "上古知道者"⟩, ⟨.context, "法阴阳和术数"⟩, ⟨.context, "饮食有节起居有常"⟩, ⟨.context, "不妄作劳"⟩],
  [⟨.group, "上古知道者"⟩],
  [⟨.group, "道者"⟩, ⟨.context, "身年虽寿"⟩],
  [⟨.context, "身年虽寿"⟩]]


def ages (step n : Nat) := (List.range n).map (fun k => (k+1)*step)
theorem intervals (k step : Nat) : (k+2)*step = (k+1)*step + step := Nat.succ_mul _ _
theorem limits :
    ages 7 7 = [7,14,21,28,35,42,49] ∧
    ages 8 8 = [8,16,24,32,40,48,56,64] ∧
    7*8 = 56 ∧ 7*8 ≠ 8*8 := by decide
def sequence (step : Nat) (events : List String) :=
  Json.array (((ages step events.length).zip events).map fun p =>
    Json.obj [("岁",Json.num p.1), ("分期摘录",Json.str p.2)])
def stages := Json.obj [
  ("女子",sequence 7 ["肾气盛","天癸至","真牙生","筋骨坚","阳明脉衰","三阳脉衰","天癸竭"]),
  ("丈夫",sequence 8 ["肾气实","天癸至","真牙生","筋骨隆盛","肾气衰","阳气衰竭于上","天癸竭","齿发去"])]

def findings : List Finding := [
  { id := "SW01.person"
    question := "仅有年龄或人群信息能否推出个体寿夭、生育？"
    evidence := [⟨"SW01", 29, "昔在黃帝，生而神靈，弱而能言，幼而徇齊，長而敦敏，成而登天。迺問於天師曰：「余聞上古之人，春秋皆度百歲，而動作不衰，今時之人，年半百而動作皆衰者，時世異耶？人將失之耶？」"⟩,
      ⟨"SW01", 30, "歧伯對曰：「上古之人，其知道者，法於陰陽，和於術數。食飲有節，起居有常，不妄作勞，故能形與神俱，而盡終其天年，度百歲乃去。"⟩,
      ⟨"SW01", 31, "「今時之人不然也，以酒為漿，以妄為常，醉以入房，以欲竭其精，以耗散其真。不知持滿，不時御神。務快其心，逆於生樂。起居無節，故半百而衰也。"⟩,
      ⟨"SW01", 33, "帝曰：「人年老而無子者，材力盡邪？將天數然也？」"⟩,
      ⟨"SW01", 34, "歧伯曰：「女子七歲，腎氣盛，齒更髮長。二七而天癸至，任脈通，太衝脈盛，月事以時下，故有子。三七腎氣平均，故真牙生而長極。四七筋骨堅，髮長極，身體盛壯。五七陽明脈衰，面始焦，髮始墮。六七三陽脈衰於上，面皆焦，髮始白。七七任脈虛，太衝脈衰少，天癸竭，地道不通，故形壞而無子也。"⟩,
      ⟨"SW01", 35, "「丈夫八歲，腎氣實，髮長齒更。二八腎氣盛，天癸至，精氣溢寫，陰陽和，故能有子。三八腎氣平均，筋骨勁強，故真牙生而長極。四八筋骨隆盛，肌肉滿壯。五八腎氣衰，髮墮齒槁。六八陽氣衰竭於上，面焦，髮鬢頒白。七八肝氣衰，筋不能動，天癸竭，精少，腎藏衰，形體皆極。八八則齒髮去。"⟩,
      ⟨"SW01", 36, "「腎者主水，受五藏六府之精而藏之，故五藏盛乃能寫。今五藏皆衰，筋骨解墮，天癸盡矣。故髮鬢白，身體重，行步不正，而無子耳。」"⟩,
      ⟨"SW01", 37, "帝曰：「有其年已老而有子者，何也？」"⟩,
      ⟨"SW01", 38, "歧伯曰：「此其天壽過度，氣脈常通，而腎氣有餘也。此雖有子，男不過盡八八，女不過盡七七，而天地之精氣皆竭矣。」"⟩,
      ⟨"SW01", 39, "帝曰：「夫道者年皆百數，能有子乎！」"⟩,
      ⟨"SW01", 40, "歧伯曰：「夫道者，能卻老而全形，身年雖壽，能生子也。」"⟩]
    premises := ["采用条件读法。把七七段列明的变化合并作无子的前提，道者的能生与实际生子分开。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "各组条件全时可推出对应判断。仅知女子四十九岁、上古知道者或年寿时，分别存在满足同表而在无子、度百岁、能生子上取值不同的模型。"
    status := .insufficient
    proofs := [``SWCore.coherent, ``SWCore.entails, ``ageAlone, ``longLife, ``late]
    data := examples },
  { id := "SW01.intervals"
    question := "两列分期的步长和天癸竭位置如何核算？"
    evidence := [⟨"SW01", 34, "歧伯曰：「女子七歲，腎氣盛，齒更髮長。二七而天癸至，任脈通，太衝脈盛，月事以時下，故有子。三七腎氣平均，故真牙生而長極。四七筋骨堅，髮長極，身體盛壯。五七陽明脈衰，面始焦，髮始墮。六七三陽脈衰於上，面皆焦，髮始白。七七任脈虛，太衝脈衰少，天癸竭，地道不通，故形壞而無子也。"⟩,
      ⟨"SW01", 35, "「丈夫八歲，腎氣實，髮長齒更。二八腎氣盛，天癸至，精氣溢寫，陰陽和，故能有子。三八腎氣平均，筋骨勁強，故真牙生而長極。四八筋骨隆盛，肌肉滿壯。五八腎氣衰，髮墮齒槁。六八陽氣衰竭於上，面焦，髮鬢頒白。七八肝氣衰，筋不能動，天癸竭，精少，腎藏衰，形體皆極。八八則齒髮去。"⟩]
    premises := ["按岁数相乘，每一期摘取一项。"]
    result := "女子七期止四十九岁，丈夫八期止六十四岁。丈夫天癸竭列于五十六岁，不能移至末项。"
    status := .proved
    proofs := [``intervals, ``limits]
    data := stages }]

end MedicalHarness.Studies.SW01

