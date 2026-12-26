import MedicalHarness.Research
import MedicalHarness.Studies.SWCore
import MedicalHarness.Studies.SW02

namespace MedicalHarness.Studies.SW05
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.SWCore

def rules : List Rule := [
  ⟨104, [⟨.before, "痛"⟩, ⟨.after, "肿"⟩], ⟨.relation, "气伤形"⟩⟩,
  ⟨104, [⟨.before, "肿"⟩, ⟨.after, "痛"⟩], ⟨.relation, "形伤气"⟩⟩,
  ⟨108, [⟨.direction, "东方"⟩], ⟨.relation, "肝主目"⟩⟩,
  ⟨109, [⟨.direction, "南方"⟩], ⟨.relation, "心主舌"⟩⟩,
  ⟨110, [⟨.direction, "中央"⟩], ⟨.relation, "脾主口"⟩⟩,
  ⟨111, [⟨.direction, "西方"⟩], ⟨.relation, "肺主鼻"⟩⟩,
  ⟨112, [⟨.direction, "北方"⟩], ⟨.relation, "肾主耳"⟩⟩,
  ⟨141, [⟨.context, "三阳离合"⟩, ⟨.subject, "太阳"⟩], ⟨.role, "开"⟩⟩,
  ⟨141, [⟨.context, "三阳离合"⟩, ⟨.subject, "阳明"⟩], ⟨.role, "阖"⟩⟩,
  ⟨141, [⟨.context, "三阳离合"⟩, ⟨.subject, "少阳"⟩], ⟨.role, "枢"⟩⟩,
  ⟨145, [⟨.context, "三阴离合"⟩, ⟨.subject, "太阴"⟩], ⟨.role, "开"⟩⟩,
  ⟨145, [⟨.context, "三阴离合"⟩, ⟨.subject, "厥阴"⟩], ⟨.role, "阖"⟩⟩,
  ⟨145, [⟨.context, "三阴离合"⟩, ⟨.subject, "少阴"⟩], ⟨.role, "枢"⟩⟩,
  ⟨151, [⟨.context, "脉之阴阳"⟩, ⟨.subject, "阴"⟩], ⟨.relation, "真脏"⟩⟩,
  ⟨151, [⟨.context, "脉之阴阳"⟩, ⟨.subject, "阳"⟩], ⟨.relation, "胃脘之阳"⟩⟩,
  ⟨152, [⟨.context, "脉动"⟩, ⟨.sign, "静"⟩], ⟨.kind, "阴"⟩⟩,
  ⟨152, [⟨.context, "脉动"⟩, ⟨.sign, "动"⟩], ⟨.kind, "阳"⟩⟩,
  ⟨152, [⟨.context, "脉速"⟩, ⟨.sign, "迟"⟩], ⟨.kind, "阴"⟩⟩,
  ⟨152, [⟨.context, "脉速"⟩, ⟨.sign, "数"⟩], ⟨.kind, "阳"⟩⟩]

theorem order :
    (∀ m, Valid rules [⟨.before, "痛"⟩, ⟨.after, "肿"⟩] m → m ⟨.relation, "气伤形"⟩) ∧
    OpenAt rules [⟨.before, "肿"⟩, ⟨.after, "痛"⟩] ⟨.relation, "气伤形"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem hinge :
    (∀ m, Valid rules [⟨.context, "三阳离合"⟩, ⟨.subject, "少阳"⟩] m → m ⟨.role, "枢"⟩) ∧
    OpenAt rules [⟨.context, "三阳离合"⟩, ⟨.subject, "少阳"⟩] ⟨.relation, "胃脘之阳"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem ear :
    (∀ m, Valid rules [⟨.direction, "北方"⟩] m → m ⟨.relation, "肾主耳"⟩) ∧
    OpenAt rules [⟨.direction, "北方"⟩] ⟨.relation, "肾开窍于二阴"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

def examples := records rules [
  [⟨.before, "痛"⟩, ⟨.after, "肿"⟩],
  [⟨.before, "肿"⟩, ⟨.after, "痛"⟩],
  [⟨.context, "三阳离合"⟩, ⟨.subject, "少阳"⟩],
  [⟨.direction, "北方"⟩]]


open MedicalHarness.Studies.SW02
structure Pairing where
  season : Season
  harm : String
  nextSeason : Season
  sign : String
def course : Season → Pairing
  | .winter => ⟨.winter,"寒",.spring,"温病"⟩
  | .spring => ⟨.spring,"风",.summer,"飧泄"⟩
  | .summer => ⟨.summer,"暑",.autumn,"痎疟"⟩
  | .autumn => ⟨.autumn,"湿",.winter,"咳嗽"⟩

theorem follows (s : Season) :
    (course s).nextSeason = s.next ∧ (course s).nextSeason ≠ s := by
  cases s <;> decide
theorem winterSpring {c : Cycle} {t : Nat} (h : Reading c) (w : c.atTime t = .winter) :
    c.atTime (t+1) = (course .winter).nextSeason ∧ c.atTime (t+1) ≠ .winter := by
  rw [h.1, w]
  decide
def pairs := Json.array ([Season.winter,.spring,.summer,.autumn].map fun s =>
  let p := course s
  Json.str ((response s).name ++ "伤于" ++ p.harm ++ "，" ++
    (response p.nextSeason).name ++ "见" ++ p.sign))

def findings : List Finding := [
  { id := "SW05.axes"
    question := "应象、离合、别论能否凭阳字移用脉义？"
    evidence := [⟨"SW05", 104, "「氣味辛甘發散為陽，酸苦涌泄為陰。陰勝則陽病，陽勝則陰病。陽勝則熱，陰勝則寒。重寒則熱，重熱則寒。寒傷形，熱傷氣。氣傷痛，形傷腫。故先痛而後腫者，氣傷形也。先腫而後痛者，形傷氣也。"⟩,
      ⟨"SW05", 108, "歧伯對曰：「東方生風，風生木，木生酸，酸生肝，肝生筋，筋生心。肝主目，其在天為玄，在人為道，在地為化，化生五味。道生智，玄生神，神在天為風，在地為木，在體為筋，在藏為肝，在色為蒼，在音為角，在聲為呼，在變動為握，在竅為目，在味為酸，在志為怒。怒傷肝，悲勝怒，風傷筋，燥勝風，酸傷筋，辛勝酸。"⟩,
      ⟨"SW05", 109, "「南方生熱，熱生火，火生苦，苦生心，心生血，血生脾，心主舌，其在天為熱，在地為火，在體為脈，在藏為心，在色為赤，在音為徵，在聲為笑，在變動為憂，在竅為舌，在志為喜，在味為苦。喜傷心，恐勝喜，熱傷氣，寒勝熱，苦傷氣，鹹勝苦。"⟩,
      ⟨"SW05", 110, "「中央生濕，濕生土，土生甘，甘生脾，脾生肉，肉生肺。脾主口，其在天為濕，在地為土，在體為肉，在藏為脾，在色為黃，在音為宮，在聲為歌，在變動為噦，在竅為口，在味為甘，在志為思。思傷脾，怒勝思，濕傷肉，風勝濕，甘傷肉，酸勝甘。"⟩,
      ⟨"SW05", 111, "「西方生燥，燥生金，金生辛，辛生肺，肺生皮毛，皮毛生腎。肺主鼻，其在天為燥，在地為金，在體為皮毛，在藏為肺，在色為白，在音為商，在聲為哭，在變動為欬，在竅為鼻，在味為辛，在志為憂。憂傷肺，喜勝憂，熱傷皮毛，寒勝熱，辛傷皮毛，苦勝辛。"⟩,
      ⟨"SW05", 112, "「北方生寒，寒生水，水生鹹，鹹生腎，腎生骨髓，髓生肝。腎主耳，其在天為寒，在地為水，在體為骨，在藏為腎，在色為黑，在音為羽，在聲為呻，在變動為慄，在竅為耳，在味為鹹，在志為恐。恐傷腎，思勝恐，寒傷血，燥勝寒，鹹傷血，甘勝鹹。"⟩,
      ⟨"SW05", 141, "「厥陰之表，名曰少陽。少陽根起於竅陰，名曰陰中之少陽。是故三陽之離合也，太陽為開，陽明為闔，少陽為樞。三經者不得相失也，搏而勿浮，命曰一陽。"⟩,
      ⟨"SW05", 145, "「是故三陰之離合也，太陰為開，厥陰為闔，少陰為樞。三經者不得相失也。搏而勿沉，名曰一陰。陰陽𩅞𩅞，積傳為一周，氣裏形表而為相成也。」"⟩,
      ⟨"SW05", 151, "所謂陰者，真藏也。見則為敗，敗必死也。所謂陽者，胃脘之陽也。別於陽者，知病處也。別於陰者，知死生之期。"⟩,
      ⟨"SW05", 152, "三陽在頭，三陰在手，所謂一也。別於陽者，知病忌時。別於陰者，知死生之期。謹熟陰陽，無與眾謀。所謂陰陽者，去者為陰，至者為陽。靜者為陰，動者為陽。遲者為陰，數者為陽。凡持真脈之藏脈者，肝至懸絕急，十八日死。心至懸絕，九日死。肺至懸絕，十二日死。腎至懸絕，七日死。脾至懸絕，四日死。」"⟩]
    premises := ["先后作有序输入，三阴三阳开阖枢与脉之阴阳采用不同语境。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "少阳为枢不能转作胃脘之阳。先痛后肿与先肿后痛结论不同。第五篇肾主耳不自动承接第四篇开窍表。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``order, ``hinge, ``ear]
    data := examples },
  { id := "SW05.course"
    question := "冬伤于寒与春温是否和其余三项一样相隔一季？"
    evidence := [⟨"SW05", 106, "冬傷於寒，春必溫病。春傷於風，夏生飧泄。夏傷於暑，秋必痎瘧。秋傷於濕，冬生欬嗽。"⟩]
    premises := ["按第二篇模型逐季编号，次季的病候为本段所述，不外推临床必然性。"]
    result := "四组按春夏秋冬循环均在次季，冬与春跨年相接。"
    status := .proved
    proofs := [``SW02.coherent, ``follows, ``winterSpring]
    data := pairs }]

end MedicalHarness.Studies.SW05

