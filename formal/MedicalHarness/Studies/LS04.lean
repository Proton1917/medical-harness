import MedicalHarness.Research

namespace MedicalHarness.Studies.LS04
open MedicalHarness.Research MedicalHarness.Export

/-- 根结与开阖枢为两列，厥阴另络膻中不改结点。 -/
def links : List (String × String × String × String) :=
  [("太陽","至陰","命門","開"), ("陽明","厲兌","顙大","闔"), ("少陽","竅陰","窗籠","樞"),
   ("太陰","隱白","太倉","開"), ("少陰","湧泉","廉泉","樞"), ("厥陰","大敦","玉英","闔")]

theorem distinct_endpoint : (links.map (·.2.2.1)).Nodup ∧
    (links.map (·.2.1)).Nodup ∧ ¬(links.map (·.2.2.2)).Nodup := by decide

/-- 取十二经皆上面一段，用任意不同的两经为例。 -/
def Meet {α β : Type} (edge : α → β → Prop) (y : β) := ∀ x, edge x y

theorem witness : Meet (fun (_ : Fin 12) (y : Bool) => y = true) true :=
  fun _ => rfl

theorem many_origins {α β : Type} {e : α → β → Prop} {y : β} (all : Meet e y)
    {a b : α} (ab : a ≠ b) : ¬(∀ i j, e i y → e j y → i = j) :=
  fun unique => ab (unique a b (all a) (all b))

theorem face_counterexample :
    ¬(∀ i j : Fin 12, (true : Bool) = true → (true : Bool) = true → i = j) :=
  many_origins witness (a := 0) (b := 1) (by decide)

def implications (normal ill wasted outweigh longLife death : Prop) :=
  (normal ∧ outweigh → longLife) ∧ (ill ∧ wasted ∧ outweigh → death)

theorem scope :
    implications True False False True True False ∧
    implications False True True True False True ∧
    implications False True False True False False := by simp [implications]

/-- 同字“輸刺”分别按所属名录与序位定位。 -/
def techniques := [(9,1,"刺諸經滎俞藏俞"),(12,7,"稀發鍼而深之"),(5,5,"深內之至骨")]
theorem contexts : (techniques.map Prod.fst).Nodup ∧
    (techniques.map (·.2.2)).Nodup := by decide

def findings : List Finding := [
  { id := "LS04.endpoint"
    question := "诸经上面能由共同所至反推经别吗？"
    evidence := [⟨"LS04", 2174, "中於面，則下陽明。中於項，則下太陽。中於頰，則下少陽。"⟩,
      ⟨"LS04", 2175, "十二經脈，三百六十五絡，其血氣皆上於面而走空竅"⟩,
      ⟨"LS04", 2188, "太陽根於至陰，結於命門。命門者，目也。陽明根於厲兌，結於顙大。顙大者，鉗耳也。少陽根於竅陰，結於窗籠者。窗籠者，耳中也。太陽為開，陽明為闔，少陽為樞，故開折則肉節瀆而暴病起矣。故暴病者，取之太陽，視有餘不足，瀆者，皮肉宛膲而弱也。闔折則氣無所止息，而痿疾起矣，故痿疾者，取之陽明，視有餘不足，無所止息者，真氣稽留，邪氣居之也，樞折即骨繇而不安於地，故骨繇者，取之少陽，視有餘不足。骨繇者，節緩而不收也。所謂骨繇者，搖故也，當窮其本也。太陰根於隱白，結於太倉。少陰根於湧泉，結於廉泉。厥陰根於大敦，結於玉英，絡於膻中。太陰為開，厥陰為闔，少陰為樞。故開折則倉廩無所輸膈洞，膈洞者，取之太陰，視有餘不足，故開折者，氣不足而生病也，闔折即氣絕而喜悲。悲者，取之厥陰，視有餘不足。樞折則脈有所結而不通，不通者，取之少陰，視有餘不足，有結者，皆取之不足。"⟩]
    premises := ["上行于面与邪中于面下阳明方向不同。取十二个不同经号，面仅作上行所至。",
      "根结另列根、结及开阖枢，命门等按本篇所记，不跨篇自动对译。"]
    result := "任取两条不同经便能反驳以所至唯一倒推来路。根结六例的结名本身各异，重复的是开阖枢职分。"
    status := .refuted
    proofs := [``witness, ``many_origins, ``face_counterexample, ``distinct_endpoint]
    data := Json.rows (links.map fun (n,r,e,f) =>
      .obj [("name",.str n),("root",.str r),("end",.str e),("role",.str f)]) },
  { id := "LS04.population"
    question := "气胜形可以省略人群条件一概判寿吗？"
    evidence := [⟨"LS04", 2198, "平人而氣勝形者壽，病而形肉脫，氣勝形者死，形勝氣者危矣。"⟩]
    premises := ["按伯高末答分别取平人、病且形肉脱。两条均只取充分方向。"]
    result := "病而形肉脱者可满足气胜形而取死不取寿。另取病而未脱一例，两条都不触发。"
    status := .refuted
    proofs := [``scope]
    data := Json.strings ["平人","病而形肉脱","病而形肉未脱"] },
  { id := "LS04.technique"
    question := "官针三次输刺能用同一序号和释文定位吗？"
    evidence := [⟨"LS04", 2205, "一曰輸刺，輸刺者，刺諸經滎俞藏俞也"⟩,
      ⟨"LS04", 2206, "七曰輸刺，輸刺者，直入直出，稀發鍼而深之"⟩,
      ⟨"LS04", 2208, "五曰輸刺，輸刺者，直入直出，深內之至骨"⟩]
    premises := ["按九变、十二节、五脏三种列举范围登记，不假定同名字义相同或互斥。"]
    result := "三条的所属范围与所引限定各异，须保留名录上下文。"
    status := .proved
    proofs := [``contexts]
    data := Json.rows (techniques.map fun (n,i,s) =>
      .obj [("total",.num n),("index",.num i),("raw",.str s)]) }]

end MedicalHarness.Studies.LS04
