import MedicalHarness.Research

namespace MedicalHarness.Studies.LS42
open MedicalHarness.Research MedicalHarness.Export

structure Course where
  start : String
  visits : List (Nat × String)
  waits : Nat
  winter : String
  summer : String

def routes : List Course :=
  [⟨"心",[(1,"肺"),(3,"肝"),(5,"脾")],3,"夜半","日中"⟩,
   ⟨"肺",[(3,"肝"),(1,"脾"),(5,"胃")],10,"日入","日出"⟩,
   ⟨"肝",[(3,"脾"),(5,"胃"),(3,"腎")],3,"日入","蚤食"⟩,
   ⟨"脾",[(1,"胃"),(2,"腎"),(3,"膂膀胱")],10,"人定","晏食"⟩,
   ⟨"胃",[(5,"腎"),(3,"膂膀胱"),(5,"心")],2,"夜半","日昳"⟩,
   ⟨"腎",[(3,"膂膀胱"),(3,"心"),(3,"小腸")],3,"大晨","早晡"⟩,
   ⟨"膀胱",[(5,"腎"),(1,"小腸"),(1,"心")],2,"雞鳴","下晡"⟩]

def elapsed (r : Course) := (r.visits.map Prod.fst).sum + r.waits

theorem chronology : (routes.map Course.start).Nodup ∧
    routes.map elapsed = [12,19,14,16,15,12,9] ∧ ¬(routes.map elapsed).Nodup ∧
    routes.all (fun r => r.visits.length == 3 && r.visits.all fun v => v.1 > 0) := by decide

def phases := [("朝","春","慧"),("日中","夏","安"),("日入","秋","加"),("夜半","冬","甚")]

def Night (ordinary organDominates overcome severe : Prop) :=
  (ordinary → severe) ∧ (organDominates ∧ overcome → severe)

theorem exception : Night True False False True ∧ Night False True False False ∧
    Night False True True True := by simp [Night]

theorem winter_not_midnight : routes.any (fun r => r.winter != "夜半") ∧
    ("夜半","冬","甚") ∈ phases := by decide

def Dream (lungFull lodged flying : Prop) := (lungFull → flying) ∧ (lodged → flying)

theorem same_dream : Dream True False True ∧ Dream False True True := by simp [Dream]

def Tendency (loose coarse weak wind bi : Prop) :=
  (weak ∧ loose → wind) ∧ (coarse ∧ weak → bi)

theorem constitutions : Tendency True False True True False ∧
    Tendency False True True False True ∧ Tendency True True True True True := by
  simp [Tendency]

def findings : List Finding := [
  { id := "LS42.routes"
    question := "七条病传按段计日，日数可否唯一识别起病处？"
    evidence := [⟨"LS42", 2546, "黃帝曰：大氣入藏，奈何。歧伯曰：病先發於心，一日而之肺，三日而之肝，五日而之脾，三日不已，死，冬夜半，夏日中。病先發於肺，三日而之肝，一日而之脾，五日而之胃，十日不已，死，冬日入，夏日出。病先發於肝，三日而之脾，五日而之胃，三日而之腎，三日不已，死，冬日入，夏蚤食。病先發於脾，一日而之胃，二日而之腎，三日而之膂膀胱，十日不已，死，冬人定，夏晏食。病先發於胃，五日而之腎，三日而之膂膀胱，五日而上之心，二日不已，死，冬夜半，夏日昳。病先發於腎，三日而之膂膀胱，三日而上之心，三日而之小腸，三日不已，死，冬大晨，夏早晡。病先發於膀胱，五日而之腎，一日而之小腸，一日而之心，二日不已，死，冬雞鳴，夏下晡。諸病以次相傳，如是者，皆有死期，不可刺也，間一藏及二三四藏者，乃可刺也。"⟩]
    premises := ["每次而之读作自前一站起计，最后再加不已所列日数。膂膀胱保留原词。只算依次传且不已，间传不纳入。"]
    result := "七条各三次转移。心与肾起病两例均合十二日，路径与所记冬夏时点有别。不能从合计数唯一倒推。"
    status := .refuted
    proofs := [``chronology]
    data := Json.rows (routes.map fun r => .obj [("raw",.str r.start),
      ("visits",.rows (r.visits.map fun (d,o) => .obj [("after",.num d),("site",.str o)])),
      ("persistent",.num r.waits),("elapsed",.num (elapsed r)),("winter",.str r.winter),("summer",.str r.summer)]) },
  { id := "LS42.day"
    question := "夜半为冬可否把病传的冬季时点都改为夜半，并一概判甚？"
    evidence := [⟨"LS42", 2546, "黃帝曰：大氣入藏，奈何。歧伯曰：病先發於心，一日而之肺，三日而之肝，五日而之脾，三日不已，死，冬夜半，夏日中。病先發於肺，三日而之肝，一日而之脾，五日而之胃，十日不已，死，冬日入，夏日出。病先發於肝，三日而之脾，五日而之胃，三日而之腎，三日不已，死，冬日入，夏蚤食。病先發於脾，一日而之胃，二日而之腎，三日而之膂膀胱，十日不已，死，冬人定，夏晏食。病先發於胃，五日而之腎，三日而之膂膀胱，五日而上之心，二日不已，死，冬夜半，夏日昳。病先發於腎，三日而之膂膀胱，三日而上之心，三日而之小腸，三日不已，死，冬大晨，夏早晡。病先發於膀胱，五日而之腎，一日而之小腸，一日而之心，二日不已，死，冬雞鳴，夏下晡。諸病以次相傳，如是者，皆有死期，不可刺也，間一藏及二三四藏者，乃可刺也。"⟩,
      ⟨"LS42", 2556, "黃帝曰：夫百病之所始生者，必起於燥濕寒暑風雨陰陽喜怒飲食居然，氣合而有形，得藏而有名，余知其然也。夫百病者，多以旦慧，晝安，夕加，夜甚，何也。歧伯曰：四時之氣使然。黃帝曰：願聞四時之氣。歧伯曰：春生夏長，秋收冬藏，是氣之常也，人亦應之。以一日分為四時，朝則為春，日中為夏，日入為秋，夜半為冬，朝則人氣始生，病氣衰，故旦慧。日中人氣長，長則勝邪，故安。夕則人氣始衰，邪氣始生，故加。夜半人氣入藏，邪氣獨居於身，故甚也。黃帝曰：其時有反者何也。歧伯曰：是不應四時之氣，藏獨主其病者，是必以藏氣之所不勝時者甚，以其所勝時者起也。黃帝曰：治之奈何。歧伯曰：順天之時，而病可與期，順者為工，逆者為粗。"⟩]
    premises := ["朝、日中、日入、夜半为日内分段。旦慧昼安夕加夜甚只作常态。脏独主其病时另看其所不胜。"]
    result := "肺病传冬日入已有别于夜半。日内夜半也可在脏独主而不具所不胜条件时不取甚，不能把多见扩成必然。"
    status := .refuted
    proofs := [``winter_not_midnight, ``exception]
    data := Json.rows (phases.map fun (d,s,o) => .strings [d,s,o]) },
  { id := "LS42.clues"
    question := "同一梦象或同一肉不坚的外候能否决定单一归因？"
    evidence := [⟨"LS42", 2551, "肺氣盛，則夢恐懼，哭泣，飛揚。"⟩,
      ⟨"LS42", 2552, "客於肺，則夢飛揚。"⟩,
      ⟨"LS42", 2563, "遠者司外揣內，近者，司內揣外"⟩,
      ⟨"LS42", 2568, "黃帝曰：人之善病風厥漉汗者，何以候之，少俞答曰：肉不堅，腠理疏，則善病風。黃帝曰：何以候肉之不堅也。少俞答曰：膕肉不堅，而無分理，理者粗理，粗理而皮不緻者，腠理疏，此言其渾然者。"⟩,
      ⟨"LS42", 2571, "黃帝曰：何以候人之善病痹者，少俞答曰：粗理而肉不堅者，善病痹。黃帝曰：痹之高下有處乎。少俞答曰：欲知其高下者，各視其部。"⟩]
    premises := ["飞扬只取共同一项，外揣不预设双向等价。五变的善病按倾向记录，腠理疏和粗理各自保留。"]
    result := "肺气盛和厥气客肺两例均可梦飞扬。肉不坚伴疏或粗可分别给出善病风与痹的不同组合，兼具亦相容。"
    status := .refuted
    proofs := [``same_dream, ``constitutions]
    data := Json.strings ["肺气盛","厥气客肺","腠理疏","粗理"] }]

end MedicalHarness.Studies.LS42
