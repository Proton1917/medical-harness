import MedicalHarness.Research
import MedicalHarness.Studies.SWCore

namespace MedicalHarness.Studies.SW17
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.SWCore

def rules : List Rule := [
  ⟨318, [⟨.time, "平旦"⟩, ⟨.context, "阴气未动阳气未散"⟩, ⟨.absence, "进饮食"⟩, ⟨.context, "经脉未盛络脉调匀气血未乱"⟩], ⟨.advice, "可诊有过之脉"⟩⟩,
  ⟨338, [⟨.subject, "胃脉"⟩, ⟨.degree, "实"⟩], ⟨.sign, "胀"⟩⟩,
  ⟨338, [⟨.subject, "胃脉"⟩, ⟨.degree, "虚"⟩], ⟨.sign, "泄"⟩⟩,
  ⟨355, [⟨.number, "一呼一动"⟩, ⟨.number, "一吸一动"⟩], ⟨.kind, "少气"⟩⟩,
  ⟨355, [⟨.number, "一呼三动"⟩, ⟨.number, "一吸三动"⟩, ⟨.sign, "躁"⟩, ⟨.sign, "尺热"⟩], ⟨.kind, "病温"⟩⟩,
  ⟨355, [⟨.number, "一呼三动"⟩, ⟨.number, "一吸三动"⟩, ⟨.sign, "躁"⟩, ⟨.absence, "尺热"⟩, ⟨.sign, "脉滑"⟩], ⟨.kind, "病风"⟩⟩,
  ⟨356, [⟨.time, "春"⟩, ⟨.sign, "胃微弦"⟩], ⟨.kind, "平"⟩⟩,
  ⟨357, [⟨.time, "夏"⟩, ⟨.sign, "胃微钩"⟩], ⟨.kind, "平"⟩⟩,
  ⟨358, [⟨.time, "长夏"⟩, ⟨.sign, "胃微耎弱"⟩], ⟨.kind, "平"⟩⟩,
  ⟨359, [⟨.time, "秋"⟩, ⟨.sign, "胃微毛"⟩], ⟨.kind, "平"⟩⟩,
  ⟨360, [⟨.time, "冬"⟩, ⟨.sign, "胃微石"⟩], ⟨.kind, "平"⟩⟩]

theorem atDawn :
    (∀ m, Valid rules [⟨.time, "平旦"⟩, ⟨.context, "阴气未动阳气未散"⟩, ⟨.absence, "进饮食"⟩, ⟨.context, "经脉未盛络脉调匀气血未乱"⟩] m → m ⟨.advice, "可诊有过之脉"⟩) ∧
    OpenAt rules [⟨.context, "阴气未动阳气未散"⟩, ⟨.absence, "进饮食"⟩, ⟨.context, "经脉未盛络脉调匀气血未乱"⟩] ⟨.advice, "可诊有过之脉"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem wind :
    (∀ m, Valid rules [⟨.number, "一呼三动"⟩, ⟨.number, "一吸三动"⟩, ⟨.sign, "躁"⟩, ⟨.absence, "尺热"⟩, ⟨.sign, "脉滑"⟩] m → m ⟨.kind, "病风"⟩) ∧
    OpenAt rules [⟨.number, "一呼三动"⟩, ⟨.number, "一吸三动"⟩, ⟨.sign, "躁"⟩, ⟨.sign, "脉滑"⟩] ⟨.kind, "病风"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem season :
    (∀ m, Valid rules [⟨.time, "夏"⟩, ⟨.sign, "胃微钩"⟩] m → m ⟨.kind, "平"⟩) ∧
    OpenAt rules [⟨.time, "秋"⟩, ⟨.sign, "胃微钩"⟩] ⟨.kind, "平"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

def examples := records rules [
  [⟨.time, "平旦"⟩, ⟨.context, "阴气未动阳气未散"⟩, ⟨.absence, "进饮食"⟩, ⟨.context, "经脉未盛络脉调匀气血未乱"⟩],
  [⟨.context, "阴气未动阳气未散"⟩, ⟨.absence, "进饮食"⟩, ⟨.context, "经脉未盛络脉调匀气血未乱"⟩],
  [⟨.number, "一呼三动"⟩, ⟨.number, "一吸三动"⟩, ⟨.sign, "躁"⟩, ⟨.absence, "尺热"⟩, ⟨.sign, "脉滑"⟩],
  [⟨.number, "一呼三动"⟩, ⟨.number, "一吸三动"⟩, ⟨.sign, "躁"⟩, ⟨.sign, "脉滑"⟩],
  [⟨.time, "夏"⟩, ⟨.sign, "胃微钩"⟩],
  [⟨.time, "秋"⟩, ⟨.sign, "胃微钩"⟩]]


structure Breath where
  outBeats : Nat
  inBeats : Nat
  pauseBeats : Nat
def total (b : Breath) := b.outBeats + b.inBeats + b.pauseBeats
def Normal (b : Breath) := b.outBeats = 2 ∧ b.inBeats = 2 ∧ total b = 5
theorem witness : Normal ⟨2,2,1⟩ := by unfold Normal total; decide
theorem surplus {b} (h : Normal b) : b.pauseBeats = 1 ∧ b.outBeats + b.inBeats ≠ 5 := by
  unfold Normal total at h
  omega

def findings : List Finding := [
  { id := "SW17.time"
    question := "诊法未载时点能否算已具平旦条件？"
    evidence := [⟨"SW17", 318, "歧伯對曰：「診法常以平旦，陰氣未動，陽氣未散，飲食未進，經脈未盛，絡脈調勻，氣血未亂，故乃可診有過之脈。切脈動靜而視精明，察五色，觀五藏有餘不足，六府強弱，形之盛衰，以此參伍，決死生之分。"⟩,
      ⟨"SW17", 338, "歧伯曰：「胃脈實則脹，虛則泄。」"⟩,
      ⟨"SW17", 355, "歧伯對曰：「人一呼脈再動，一吸脈亦再動，呼吸定息脈五動，閏以太息，命曰平人，平人者不病也。常以不病調病人，醫不病，故為病人平息，以調之為法。人一呼脈一動，一吸脈一動，曰少氣。人一呼脈三動，一吸脈三動而躁，尺熱曰病溫，尺不熱，脈滑曰病風，脈濇曰痹。人一呼脈四動以上曰死，脈絕不至曰死，乍疏乍數曰死。"⟩,
      ⟨"SW17", 356, "「平人之常氣稟於胃。胃者，平人之常氣也。人無胃氣曰逆，逆者死。春胃微弦，曰平。弦多胃少，曰肝病，但弦無胃，曰死。胃而有毛，曰秋病，毛甚，曰今病。藏真散於肝，肝藏筋膜之氣也。"⟩,
      ⟨"SW17", 357, "「夏胃微鉤曰平，鉤多胃少曰心病，但鉤無胃曰死。胃而有石，曰冬病。石甚曰今病。藏真通於心，心藏血脈之氣也。"⟩,
      ⟨"SW17", 358, "「長夏胃微耎弱曰平，弱多胃少曰脾病，但代無胃曰死。耎弱有石曰冬病。弱甚曰今病。藏真濡於脾，脾藏肌肉之氣也。"⟩,
      ⟨"SW17", 359, "「秋胃微毛曰平，毛多胃少曰肺病，但毛無胃曰死。毛而有弦曰春病。弦甚曰今病。藏真高於肺，以行榮衛陰陽也。"⟩,
      ⟨"SW17", 360, "「冬胃微石曰平，石多胃少曰腎病，但石無胃曰死。石而有鉤曰夏病。鉤甚曰今病。藏真下於腎，腎藏骨髓之氣也。"⟩]
    premises := ["常以平旦作本句典型条件，不主张其余时点不能诊。",
      "尺不热须有明文，季脉各限相应季节。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "遗漏时点时本表不能确定是否适用。尺热未记不能替代尺不热，夏胃微钩的平脉条件也不能移至秋。"
    status := .insufficient
    proofs := [``SWCore.coherent, ``SWCore.entails, ``atDawn, ``wind, ``season]
    data := examples },
  { id := "SW17.breath"
    question := "按加法解释定息，呼吸两项合计还差几动？"
    evidence := [⟨"SW17", 355, "歧伯對曰：「人一呼脈再動，一吸脈亦再動，呼吸定息脈五動，閏以太息，命曰平人，平人者不病也。常以不病調病人，醫不病，故為病人平息，以調之為法。人一呼脈一動，一吸脈一動，曰少氣。人一呼脈三動，一吸脈三動而躁，尺熱曰病溫，尺不熱，脈滑曰病風，脈濇曰痹。人一呼脈四動以上曰死，脈絕不至曰死，乍疏乍數曰死。"⟩]
    premises := ["把闰以太息暂作另计的余项，仅对本段数字列式。"]
    result := "一呼二动，一吸二动，合四动。定息五动另需一动。是否每次呼吸均有这一余项须另辨。"
    status := .proved
    proofs := [``witness, ``surplus]
    data := Json.obj [("一呼",Json.num 2),("一吸",Json.num 2),("定息",Json.num (total ⟨2,2,1⟩))] }]

end MedicalHarness.Studies.SW17

