import MedicalHarness.Research
import MedicalHarness.Studies.SWCore

namespace MedicalHarness.Studies.SW03
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.SWCore

def rules : List Rule := [
  ⟨68, [⟨.time, "平旦"⟩], ⟨.event, "人气生"⟩⟩,
  ⟨68, [⟨.time, "日中"⟩], ⟨.event, "阳气隆"⟩⟩,
  ⟨68, [⟨.time, "日西"⟩], ⟨.event, "阳气已虚"⟩⟩,
  ⟨68, [⟨.time, "日西"⟩], ⟨.event, "气门闭"⟩⟩,
  ⟨68, [⟨.time, "暮"⟩], ⟨.ban, "扰筋骨"⟩⟩,
  ⟨68, [⟨.time, "暮"⟩], ⟨.ban, "见雾露"⟩⟩,
  ⟨79, [⟨.direction, "东风"⟩], ⟨.time, "春"⟩⟩,
  ⟨79, [⟨.direction, "东风"⟩], ⟨.site, "肝"⟩⟩,
  ⟨79, [⟨.direction, "东风"⟩], ⟨.relation, "俞在颈项"⟩⟩,
  ⟨79, [⟨.direction, "南风"⟩], ⟨.time, "夏"⟩⟩,
  ⟨79, [⟨.direction, "南风"⟩], ⟨.site, "心"⟩⟩,
  ⟨79, [⟨.direction, "南风"⟩], ⟨.relation, "俞在胸胁"⟩⟩,
  ⟨79, [⟨.direction, "西风"⟩], ⟨.time, "秋"⟩⟩,
  ⟨79, [⟨.direction, "西风"⟩], ⟨.site, "肺"⟩⟩,
  ⟨79, [⟨.direction, "西风"⟩], ⟨.relation, "俞在肩背"⟩⟩,
  ⟨79, [⟨.direction, "北风"⟩], ⟨.time, "冬"⟩⟩,
  ⟨79, [⟨.direction, "北风"⟩], ⟨.site, "肾"⟩⟩,
  ⟨79, [⟨.direction, "北风"⟩], ⟨.relation, "俞在腰股"⟩⟩,
  ⟨79, [⟨.direction, "中央"⟩], ⟨.site, "脾"⟩⟩,
  ⟨79, [⟨.direction, "中央"⟩], ⟨.relation, "俞在脊"⟩⟩,
  ⟨82, [⟨.time, "夏暑"⟩, ⟨.absence, "汗出"⟩], ⟨.expected, "秋成风疟"⟩⟩,
  ⟨83, [⟨.time, "平旦至日中"⟩], ⟨.kind, "阳中之阳"⟩⟩,
  ⟨83, [⟨.time, "日中至黄昏"⟩], ⟨.kind, "阳中之阴"⟩⟩,
  ⟨83, [⟨.time, "合夜至鸡鸣"⟩], ⟨.kind, "阴中之阴"⟩⟩,
  ⟨83, [⟨.time, "鸡鸣至平旦"⟩], ⟨.kind, "阴中之阳"⟩⟩,
  ⟨88, [⟨.direction, "东方"⟩], ⟨.relation, "肝开窍于目"⟩⟩,
  ⟨89, [⟨.direction, "南方"⟩], ⟨.relation, "心开窍于耳"⟩⟩,
  ⟨90, [⟨.direction, "中央"⟩], ⟨.relation, "脾开窍于口"⟩⟩,
  ⟨91, [⟨.direction, "西方"⟩], ⟨.relation, "肺开窍于鼻"⟩⟩,
  ⟨92, [⟨.direction, "北方"⟩], ⟨.relation, "肾开窍于二阴"⟩⟩]

theorem dusk :
    (∀ m, Valid rules [⟨.time, "暮"⟩] m → m ⟨.ban, "扰筋骨"⟩) ∧
    OpenAt rules [⟨.time, "日中"⟩] ⟨.ban, "扰筋骨"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem north :
    (∀ m, Valid rules [⟨.direction, "北方"⟩] m → m ⟨.relation, "肾开窍于二阴"⟩) ∧
    OpenAt rules [⟨.direction, "北方"⟩] ⟨.relation, "肾开窍于耳"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem sweat :
    (∀ m, Valid rules [⟨.time, "夏暑"⟩, ⟨.absence, "汗出"⟩] m → m ⟨.expected, "秋成风疟"⟩) ∧
    OpenAt rules [⟨.time, "夏暑"⟩] ⟨.expected, "秋成风疟"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

def examples := records rules [
  [⟨.time, "暮"⟩],
  [⟨.time, "日中"⟩],
  [⟨.direction, "北方"⟩],
  [⟨.time, "夏暑"⟩, ⟨.absence, "汗出"⟩],
  [⟨.time, "夏暑"⟩]]


/-- 冬、春按相邻季编号。温病与病温暂分两个谓词，藏精对应哪一冬留作参数。 -/
structure Course where
  cold : Nat → Prop
  stored : Nat → Prop
  warm : Nat → Prop
  illWarm : Nat → Prop
def Seasons (c : Course) :=
  (∀ w, c.cold w → c.warm (w+1)) ∧ (∀ w, c.stored w → ¬c.illWarm (w+1))
def separate : Course := ⟨(· = 0), (· = 0), (· = 1), fun _ => False⟩
theorem witness : Seasons separate ∧ separate.cold 0 ∧ separate.stored 0 := by
  refine ⟨⟨?_, fun _ _ h => h⟩,rfl,rfl⟩
  rintro _ rfl
  rfl
theorem collision {c w} (h : Seasons c) (cold : c.cold w) (keep : c.stored w)
    (link : c.warm (w+1) → c.illWarm (w+1)) : False :=
  h.2 w keep (link (h.1 w cold))

def staggered : Course := ⟨(· = 0), (· = 4), (· = 1), (· = 1)⟩
theorem anotherYear : Seasons staggered ∧ staggered.cold 0 ∧ staggered.stored 4 ∧
    (∀ t, staggered.warm t → staggered.illWarm t) := by
  refine ⟨⟨?_,?_⟩,rfl,rfl,fun _ h => h⟩
  · rintro _ rfl
    rfl
  · rintro _ rfl
    exact (by decide : 4 + 1 ≠ 1)

def findings : List Finding := [
  { id := "SW03.positions"
    question := "日内分段、方位和季节并见时，第四篇能单独给出哪些限定？"
    evidence := [⟨"SW03", 68, "「故陽氣者，一日而主外。平旦人氣生，日中而陽氣隆，日西而陽氣已虛，氣門乃閉。是故暮而收拒，無擾筋骨，無見霧露，反此三時，形乃困薄。」"⟩,
      ⟨"SW03", 79, "「東風生於春，病在肝，俞在頸項。南風生於夏，病在心，俞在胸脇。西風生於秋，病在肺，俞在肩背。北風生於冬，病在腎，俞在腰股。中央為土，病在脾，俞在脊。"⟩,
      ⟨"SW03", 82, "「夫精者，身之本也。故藏於精者，春不病溫。夏暑，汗不出者，秋成風瘧。此平人脈法也。"⟩,
      ⟨"SW03", 83, "「故曰陰中有陰，陽中有陽。平旦至日中，天之陽，陽中之陽也。日中至黃昏，天之陽，陽中之陰也。合夜至雞鳴，天之陰，陰中之陰也。雞鳴至平旦，天之陰，陰中之陽也。故人亦應之。"⟩,
      ⟨"SW03", 88, "歧伯曰：「有。東方青色，入通於肝，開竅於目，藏精於肝。其病發驚駭。其味酸，其類草木。其畜雞。其穀麥。其應四時，上為歲星。是以春氣在頭也。其音角。其數八。是以知病之在筋也。其臭臊。"⟩,
      ⟨"SW03", 89, "「南方赤色，入通於心，開竅於耳，藏精於心。故病在五藏。其味苦，其類火。其畜羊。其穀黍。其應四時，上為熒惑星。是以知病之在脈也。其音徵。其數七。其臭焦。"⟩,
      ⟨"SW03", 90, "「中央黃色，入通於脾，開竅於口，藏精於脾。其味甘，其類土。故病在舌本。其畜牛。其穀稷。其應四時，上為鎮星。是以知病之在肉也。其音宮。其數五。其臭香。"⟩,
      ⟨"SW03", 91, "「西方白色，入通於肺，開竅於鼻，藏精於肺。故病在背。其味辛，其類金。其畜馬。其穀稻。其應四時，上為太白星。是以知病之在皮毛也。其音商。其數九。其臭腥。"⟩,
      ⟨"SW03", 92, "「北方黑色，入通於腎，開竅於二陰，藏精於腎。故病在谿。其味鹹，其類水。其畜彘。其穀豆。其應四時，上為辰星。是以知病之在骨也。其音羽。其數六。其臭腐。"⟩,
      ⟨"SW03", 93, "「故善為脈者，謹察五藏六府，一逆一從，陰陽表裏，雌雄之紀，藏之心意，合心於精。非其人勿教，非其真勿授，是謂得道。」"⟩]
    premises := ["日内分段不当作四季。风向与方位各按所问登记，开窍沿本篇五行原次。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "暮的限制不直接适用于日中。第四篇北方条指二阴，南方条指耳。夏暑少了汗不出条件不能仅凭此句推出秋成风疟。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``dusk, ``north, ``sweat]
    data := examples },
  { id := "SW03.winter"
    question := "冬伤寒与藏精何时推出冲突？"
    evidence := [⟨"SW03", 72, "「因於露風，乃生寒熱。是以春傷於風，邪氣留連，乃為洞泄。夏傷於暑，秋為痎瘧。秋傷於濕，上逆而欬，發為痿厥。冬傷於寒，春必溫病。四時之氣，更傷五藏。"⟩,
      ⟨"SW03", 82, "「夫精者，身之本也。故藏於精者，春不病溫。夏暑，汗不出者，秋成風瘧。此平人脈法也。"⟩]
    premises := ["同人同冬，藏于精者暂按该冬藏精读，两句都指紧随的同一春。",
      "额外加入温病足以算作病温。"]
    result := "两句独立可相容。两条件同冬且有上述词义桥接才在本读法下推出矛盾。藏精移至翌冬则有相容实例。"
    status := .conflict
    proofs := [``witness, ``collision, ``anotherYear]
    data := Json.obj [("冬",Json.num 0), ("春",Json.num 1), ("改置冬",Json.num 4)] }]

end MedicalHarness.Studies.SW03

