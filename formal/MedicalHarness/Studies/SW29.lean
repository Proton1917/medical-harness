import MedicalHarness.Research
import MedicalHarness.Studies.SWCore
import MedicalHarness.Yangming

namespace MedicalHarness.Studies.SW29
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.SWCore

def rules : List Rule := [
  ⟨631, [⟨.context, "犯贼风虚邪"⟩], ⟨.event, "阳受"⟩⟩,
  ⟨631, [⟨.context, "食饮不节"⟩, ⟨.context, "起居不时"⟩], ⟨.event, "阴受"⟩⟩,
  ⟨631, [⟨.event, "阳受"⟩], ⟨.site, "入六府"⟩⟩,
  ⟨631, [⟨.event, "阴受"⟩], ⟨.site, "入五脏"⟩⟩,
  ⟨633, [⟨.context, "脾病"⟩, ⟨.context, "不能为胃行津液"⟩], ⟨.sign, "四肢不用"⟩⟩,
  ⟨637, [⟨.subject, "足太阴"⟩], ⟨.relation, "属脾"⟩⟩,
  ⟨637, [⟨.subject, "足太阴"⟩], ⟨.relation, "贯胃"⟩⟩,
  ⟨637, [⟨.subject, "阳明"⟩], ⟨.relation, "表"⟩⟩,
  ⟨642, [⟨.subject, "阳明"⟩], ⟨.relation, "胃脉"⟩⟩,
  ⟨644, [⟨.context, "足阳明脉病"⟩, ⟨.degree, "热甚"⟩], ⟨.sign, "恶火"⟩⟩,
  ⟨646, [⟨.context, "阳明厥"⟩], ⟨.sign, "喘而惋"⟩⟩,
  ⟨646, [⟨.context, "阳明厥"⟩, ⟨.sign, "惋"⟩], ⟨.sign, "恶人"⟩⟩,
  ⟨648, [⟨.context, "厥逆"⟩, ⟨.site, "连脏"⟩], ⟨.expected, "死"⟩⟩,
  ⟨648, [⟨.context, "厥逆"⟩, ⟨.site, "连经"⟩], ⟨.expected, "生"⟩⟩]

theorem route :
    (∀ m, Valid rules [⟨.context, "食饮不节"⟩, ⟨.context, "起居不时"⟩] m → m ⟨.event, "阴受"⟩) ∧
    OpenAt rules [⟨.context, "食饮不节"⟩] ⟨.event, "阴受"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem heat :
    (∀ m, Valid rules [⟨.context, "足阳明脉病"⟩, ⟨.degree, "热甚"⟩] m → m ⟨.sign, "恶火"⟩) ∧
    OpenAt rules [⟨.context, "足阳明脉病"⟩] ⟨.sign, "恶火"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem link :
    (∀ m, Valid rules [⟨.context, "厥逆"⟩, ⟨.site, "连脏"⟩] m → m ⟨.expected, "死"⟩) ∧
    OpenAt rules [⟨.context, "厥逆"⟩, ⟨.site, "连经"⟩] ⟨.expected, "死"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

def examples := records rules [
  [⟨.context, "食饮不节"⟩, ⟨.context, "起居不时"⟩],
  [⟨.context, "食饮不节"⟩],
  [⟨.context, "足阳明脉病"⟩, ⟨.degree, "热甚"⟩],
  [⟨.context, "足阳明脉病"⟩],
  [⟨.context, "厥逆"⟩, ⟨.site, "连脏"⟩],
  [⟨.context, "厥逆"⟩, ⟨.site, "连经"⟩]]


open MedicalHarness.Yangming
def obs : List Fact := [⟨.context, "足阳明脉病"⟩, ⟨.degree, "热甚"⟩]

theorem independent :
    GroupA coincident ∧ Valid rules obs (· ∈ run rules obs) ∧
    (⟨.sign,"恶火"⟩ : Fact) ∈ run rules obs ∧
    coincident.Y true ∧ ¬coincident.Y false :=
  ⟨groupA_model.1, coherent rules obs, by decide, rfl, Bool.false_ne_true⟩

theorem withLink {α} {m : Terms α} (h : GroupA m) (channel : α → Prop)
    (link : ∀ a, channel a → m.G a) (a : α) (p : channel a) : m.Y a :=
  h.2.2.2.2 a (link a p)

def findings : List Finding := [
  { id := "SW29.pulse"
    question := "两个阳明段落中，受病、恶火和厥逆结论分别需何条件？"
    evidence := [⟨"SW29", 628, "黃帝問曰：「太陰陽明為表裏，脾胃脈也。生病而異者，何也？」"⟩,
      ⟨"SW29", 629, "歧伯對曰：「陰陽異位，更虛更實，更逆更從，或從內，或從外，所從不同，故病異名也。」"⟩,
      ⟨"SW29", 631, "歧伯曰：「陽者，天氣也，主外。陰者，地氣也，主內。故陽道實，陰道虛。故犯賊風虛邪者，陽受之。食飲不節，起居不時者，陰受之。陽受之則入六府，陰受之則入五藏。入六府則身熱，不時臥，上為喘呼。入五藏則䐜滿閉塞，下為飧泄，久為腸澼。故喉主天氣，咽主地氣，故陽受風氣，陰受濕氣。故陰氣從足上行至頭，而下行循臂至指端。陽氣從手上行至頭，而下行至足。故曰：『陽病者，上行極而下。陰病者，下行極而上。』故傷於風者，上先受之。傷於濕者，下先受之。」"⟩,
      ⟨"SW29", 632, "帝曰：「脾病而四支不用，何也？」"⟩,
      ⟨"SW29", 633, "歧伯曰：「四支皆稟氣於胃，而不得至經。必因於脾，乃得稟也。今脾病不能為胃行其津液，四支不得稟水穀氣，氣日以衰，脈道不利，筋骨肌肉皆無氣以生，故不用焉。」"⟩,
      ⟨"SW29", 637, "歧伯曰：「足太陰者，三陰也，其脈貫胃，屬脾，絡嗌，故太陰為之行氣於三陰。陽明者，表也，五藏六府之海也，亦為之行氣於三陽，藏府各因其經而受氣於陽明，故為胃行其津液，四支不得稟水穀氣，日以益衰，陰道不利，筋骨肌肉無氣以生，故不用焉。」"⟩,
      ⟨"SW29", 641, "黃帝問曰：「足陽明之脈病，惡人與火，聞木音則惕然而驚，鐘鼓不為動，聞木音而驚，何也？願聞其故。」"⟩,
      ⟨"SW29", 642, "歧伯對曰：「陽明者，胃脈也，胃者，土也，故聞木音而驚者，土惡木也。」"⟩,
      ⟨"SW29", 644, "歧伯曰：「陽明主肉，其脈血氣盛，邪客之則熱，熱甚則惡火。」"⟩,
      ⟨"SW29", 646, "歧伯曰：「陽明厥則喘而惋，惋則惡人。」"⟩,
      ⟨"SW29", 647, "帝曰：「或喘而死者，或喘而生者，何也？」"⟩,
      ⟨"SW29", 648, "歧伯曰：「厥逆連藏則死，連經則生。」"⟩]
    premises := ["表里按关系读，阳明脉解的恶火承接足阳明脉病问。",
      "食饮、起居暂取合读。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "只有食饮不节、只有足阳明脉病或把连脏换为连经，分别不能照搬原结论。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``route, ``heat, ``link]
    data := examples },
  { id := "SW29.name"
    question := "即使采纳首题甲组，足阳明脉病能自动判为《伤寒论》的阳明病吗？"
    evidence := [⟨"SW29", 641, "黃帝問曰：「足陽明之脈病，惡人與火，聞木音則惕然而驚，鐘鼓不為動，聞木音而驚，何也？願聞其故。」"⟩,
      ⟨"SW29", 642, "歧伯對曰：「陽明者，胃脈也，胃者，土也，故聞木音而驚者，土惡木也。」"⟩,
      ⟨"SW29", 644, "歧伯曰：「陽明主肉，其脈血氣盛，邪客之則熱，熱甚則惡火。」"⟩]
    premises := ["复用首题第179、180条甲组定义。两个状态取相同足阳明脉病、热甚观察，另设向胃家实的桥接作对照。"]
    result := "两状态均触发恶火，甲组的阳明病只在其中一点成立。若另能从脉病推出胃家实，才可沿甲组充分方向推得阳明病。"
    status := .refuted
    proofs := [``independent, ``withLink]
    data := records rules [obs] }]

end MedicalHarness.Studies.SW29

