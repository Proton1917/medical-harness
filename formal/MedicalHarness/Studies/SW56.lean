import MedicalHarness.Research
import MedicalHarness.Studies.SWCore

namespace MedicalHarness.Studies.SW56
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.SWCore

def rules : List Rule := [
  ⟨1095, [⟨.context, "邪客络脉"⟩, ⟨.context, "留而不去"⟩], ⟨.event, "入经"⟩⟩,
  ⟨1095, [⟨.context, "邪客经脉"⟩, ⟨.context, "留而不去"⟩], ⟨.event, "入府"⟩⟩,
  ⟨1097, [⟨.context, "邪客皮"⟩], ⟨.event, "腠理开"⟩⟩,
  ⟨1097, [⟨.context, "络脉满"⟩], ⟨.event, "注于经脉"⟩⟩,
  ⟨1097, [⟨.context, "经脉满"⟩], ⟨.event, "入舍府脏"⟩⟩,
  ⟨1107, [⟨.subject, "阴络"⟩], ⟨.relation, "色应其经"⟩⟩,
  ⟨1107, [⟨.subject, "阳络"⟩], ⟨.relation, "色随四时"⟩⟩,
  ⟨1107, [⟨.subject, "阳络"⟩, ⟨.degree, "寒多"⟩], ⟨.sign, "青黑"⟩⟩,
  ⟨1107, [⟨.subject, "阳络"⟩, ⟨.degree, "热多"⟩], ⟨.sign, "黄赤"⟩⟩]

theorem stay :
    (∀ m, Valid rules [⟨.context, "邪客络脉"⟩, ⟨.context, "留而不去"⟩] m → m ⟨.event, "入经"⟩) ∧
    OpenAt rules [⟨.context, "邪客络脉"⟩] ⟨.event, "入经"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem path :
    (∀ m, Valid rules [⟨.context, "经脉满"⟩] m → m ⟨.event, "入舍府脏"⟩) ∧
    OpenAt rules [⟨.context, "络脉满"⟩] ⟨.event, "入舍府脏"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem colour :
    (∀ m, Valid rules [⟨.subject, "阳络"⟩, ⟨.degree, "寒多"⟩] m → m ⟨.sign, "青黑"⟩) ∧
    OpenAt rules [⟨.subject, "阴络"⟩, ⟨.degree, "寒多"⟩] ⟨.sign, "青黑"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

def examples := records rules [
  [⟨.context, "邪客络脉"⟩, ⟨.context, "留而不去"⟩],
  [⟨.context, "邪客络脉"⟩],
  [⟨.context, "经脉满"⟩],
  [⟨.context, "络脉满"⟩],
  [⟨.subject, "阳络"⟩, ⟨.degree, "寒多"⟩],
  [⟨.subject, "阴络"⟩, ⟨.degree, "寒多"⟩]]


/-- 按行取每个明列小计一次。目瞳子、浮白暂作共二。 -/
def groups : List (List Nat) := [
  [50],
  [72],
  [59,57,25,10,2,2,2],
  [2,2,2,2,1,2],
  [2,2,2,2,4],
  [2,1,2,2,2,2,2],
  [1,2,2,1,1,12],
  [2,12,2,2],
  [4,2]]
def vessels : List (String × Nat) := [
  ("足太阳",78),("足少阳",62),("足阳明",68),("手太阳",36),("手阳明",22),
  ("手少阳",32),("督脉",28),("任脉",28),("冲脉",22)]
def count (extra : Nat) := groups.flatten.sum + extra
theorem alternatives : count 0 = 358 ∧ count 25 = 383 ∧
    count 2 = 360 ∧ count 27 = 385 ∧ (vessels.map Prod.snd).sum = 376 := by decide
theorem implied (extra : Nat) (h : count extra = 365) : extra = 7 := by
  change 358 + extra = 365 at h
  omega
theorem sides : 5*5 + 2*5 + 2*1 = 37 ∧ 5*5 + 5 + 1 ≠ 37 := by decide
def report := Json.obj [
  ("按行", Json.array (groups.zipIdx.map fun p => Json.obj [
    ("行",Json.num (1118+p.2)),("列数",Json.array (p.1.map Json.num)),("小计",Json.num p.1.sum)])),
  ("并计差异",Json.array ([0,2,25,27].map fun x => Json.num (count x))),
  ("气府分经",Json.obj (vessels.map fun p => (p.1,Json.num p.2))),
  ("分经和",Json.num (vessels.map Prod.snd).sum)]

def findings : List Finding := [
  { id := "SW56.layers"
    question := "入络后是否必入经，阴络与阳络是否同用颜色判断？"
    evidence := [⟨"SW56", 1095, "凡十二經絡脈者，皮之部也。是故百病之始生也，必先於皮毛邪！中之則腠理開，開則入客於絡脈，留而不去，傳入於經，留而不去，傳入於府，廩於腸胃。邪之始入於皮也，泝然起毫毛，開腠理。其入於絡也，則絡脈盛，色變。其入客於經也，則感虛乃陷下。其留於筋骨之間，寒多則筋攣骨痛，熱多則筋弛骨消，肉爍䐃破，毛直而敗。」"⟩,
      ⟨"SW56", 1097, "歧伯曰：「皮者，脈之部也。邪客於皮則腠理開，開則邪入客於絡脈，絡脈滿則注於經脈，經脈滿則入舍於府藏也。故皮者有分部，不與而生大病也。」"⟩,
      ⟨"SW56", 1105, "歧伯曰：「心赤肺白肝青脾黃腎黑，皆亦應其經脈之色也。」"⟩,
      ⟨"SW56", 1107, "歧伯曰：「陰絡之色，應其經，陽絡之色變無常，隨四時而行也。寒多則凝泣，凝泣則青黑，熱多則淖澤，淖澤則黃赤，此皆常色，謂之無病。五色具見者，謂之寒熱。」"⟩]
    premises := ["留而不去与满作两段各自的条件，阳络变色承接随四时。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "仅客络尚无留的条件。络满与经满的所入不同，阴络应经与阳络寒多色青黑分开。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``stay, ``path, ``colour]
    data := examples },
  { id := "SW56.counts"
    question := "逐处小计与分经名数相加是否都得三百六十五？"
    evidence := [⟨"SW56", 1112, "黃帝問曰：「余聞氣穴三百六十五，以應一歲，未知其所，願卒聞之。」"⟩,
      ⟨"SW56", 1118, "藏俞五十穴。"⟩,
      ⟨"SW56", 1119, "府俞七十二穴。"⟩,
      ⟨"SW56", 1120, "熱俞五十九穴，水俞五十七穴。頭上五行，行五，五五二十五穴。中𦛗兩傍各五，凡十穴。大椎上兩傍各一凡二穴。目瞳子、浮白二穴。兩髀厭分中，二穴。"⟩,
      ⟨"SW56", 1121, "犢鼻二穴。耳中多所聞，二穴。眉本，二穴。完骨，二穴。頂中央，一穴。枕骨，二穴。"⟩,
      ⟨"SW56", 1122, "上關，二穴。大迎，二穴。下關，二穴。天柱，二穴。巨虛上下廉，四穴。"⟩,
      ⟨"SW56", 1123, "曲牙，二穴。天突，一穴。天府，二穴。天牖，二穴。扶突，二穴。天窗，二穴。肩解，二穴。"⟩,
      ⟨"SW56", 1124, "關元，一穴。委陽，二穴。肩貞，二穴。瘖門，一穴。齊，一穴。胸俞，十二穴。"⟩,
      ⟨"SW56", 1125, "背俞，二穴。膺俞，十二穴。分肉，二穴。踝上橫，二穴。"⟩,
      ⟨"SW56", 1126, "陰陽蹻，四穴。水俞在諸分。熱俞在氣穴。寒熱俞，在兩骸厭中，二穴。大禁二十五，在天府下五寸。凡三百六十五穴，鍼之所由行也。」"⟩,
      ⟨"SW56", 1135, "足太陽脈氣所發者，七十八穴。兩眉頭各一。入髮至項，三寸半傍五，相去三寸。其浮氣在皮中者，凡五行，行五，五五二十五。項中大筋兩傍各一。風府兩傍各一。"⟩,
      ⟨"SW56", 1138, "足少陽脈氣所發者，六十二穴，兩角上各二。直目上髮際內，各五。耳前角上各一。耳前角下各一。"⟩,
      ⟨"SW56", 1141, "足陽明脈氣所發者，六十八穴。額顱髮際傍各三。面鼽骨空各一。大迎之骨空各一。人迎各一。缺盆外骨空各一。"⟩,
      ⟨"SW56", 1145, "手太陽脈氣所發者，三十六穴。目內眥各一。目外各一。鼽骨下各一。耳郭上各一。耳中各一。巨骨穴各一。"⟩,
      ⟨"SW56", 1147, "手陽明脈氣所發者，二十二穴。鼻空外廉項上各二。大迎骨空各一。柱骨之會各一。髃骨之會各一。肘以下至手大指次指本，各六俞。"⟩,
      ⟨"SW56", 1148, "手少陽脈氣所發者，三十二穴，齀骨下各一。眉後各一。角上各一。下完骨後各一。項中足太陽之前各一。俠扶突各一。肩貞各一。肩貞下三寸分間各一。肘以下至手小指次指本，各六俞。"⟩,
      ⟨"SW56", 1149, "督脈氣所發者，二十八穴。項中央二。髮際後中八。面中三。"⟩,
      ⟨"SW56", 1151, "任脈之氣所發者，二十八穴。喉中央二。膺中骨陷中各一。鳩尾下三寸，胃脘五寸，胃脘以下至橫骨六寸半一。"⟩,
      ⟨"SW56", 1153, "衝脈氣所發者，二十二穴，俠鳩尾外各半寸，至齊寸一。俠齊下傍各五分，至橫骨寸一，腹脈法也。足少陰舌下，厥陰毛中急脈，各一。手少陰各一。陰陽蹻各一。手足諸魚際脈氣所發者，凡三百六十五穴也。"⟩]
    premises := ["气穴按行小计，头上五五计二十五，两旁各五计十，不再重复加总。目瞳子、浮白试共二或各二，大禁试不计或加二十五。",
      "气府只加九项脉首总数，未去重，不把它当作独立穴位数。"]
    result := "四种气穴读法依次得358、360、383、385。基数358若合365尚差7。气府九项名数和已达376，重合范围和分句归属仍待校。"
    status := .refuted
    proofs := [``alternatives, ``implied, ``sides]
    data := report }]

end MedicalHarness.Studies.SW56

