import MedicalHarness.Research

namespace MedicalHarness.Studies.LS71
open MedicalHarness.Research MedicalHarness.Export

def types := [("太陰","多陰而無陽"),("少陰","多陰少陽"),("太陽","多陽而少陰"),
  ("少陽","多陽少陰"),("陰陽和平","其陰陽之氣和")]

def abilities := [("明目","視色"),("聰耳","聽音"),("捷疾辭語","傳論"),
  ("語徐而安靜，手巧而心審諦","行鍼艾"),("緩節柔筋而心和調","導引行氣"),
  ("疾毒言語輕人","唾癰咒病"),("爪苦手毒，為事善傷","按積抑痹")]

theorem headings : (types.map Prod.fst).Nodup ∧ types.length = 5 ∧
    (abilities.map Prod.fst).Nodup ∧ abilities.length = 7 := by decide

def Assignment (five ordinary calm deft careful may : Prop) :=
  (five → ¬ordinary) ∧ (calm ∧ deft ∧ careful → may)

theorem compatible : Assignment True False True True True True ∧
    Assignment True False True False True False ∧
    Assignment False True True True True True := by simp [Assignment]

theorem forbidden_merger {a b c d e f : Prop} (rules : Assignment a b c d e f)
    (person : a) (mapAll : a → b) : False := rules.1 person (mapAll person)

/-- 厥气客于脏腑的解释链，常态昼行于阳不补上“不得入阴”。 -/
def Wake (guest staysOut noEntry deficient awake : Prop) :=
  (guest → staysOut ∧ noEntry) ∧ (noEntry → deficient) ∧ (deficient → awake)

theorem night : Wake True True True True True ∧ Wake False True False False False :=
  by simp [Wake]

theorem obstruction {g o n d a : Prop} (law : Wake g o n d a) (guest : g) : a :=
  law.2.2 (law.2.1 (law.1 guest).2)

def findings : List Finding := [
  { id := "LS71.people"
    question := "通天五态可否纳入二十五人，并由安静一项直接定官能？"
    evidence := [⟨"LS71", 2778, "黃帝問於少師曰：余嘗聞人有陰陽，何謂陰人，何謂陽人。少師曰：天地之間，六合之內，不離於五，人亦應之，非徒一陰一陽而已也，而略言耳，口弗能徧明也。黃帝曰：願略聞其意，有賢人聖人，心能備而行之乎。少師曰：蓋有太陰之人，少陰之人，太陽之人，少陽之人，陰陽和平之人。凡五人者，其態不同，其筋骨氣血各不等。"⟩,
      ⟨"LS71", 2779, "陰陽和平之人，居處安靜"⟩,
      ⟨"LS71", 2780, "古之善用鍼艾者，視人五態，乃治之，盛者寫之，虛者補之。黃帝曰：治人之五態奈何。少師曰：太陰之人，多陰而無陽，其陰血濁，其衛氣濇，陰陽不和，緩筋而厚皮，不之疾寫，不能移之。少陰之人，多陰少陽，小胃而大腸，六府不調，其陽明脈小，而太陽脈大，必審調之，其血易脫，其氣易敗也。太陽之人，多陽而少陰，必謹調之，無脫其陰，而寫其陽，陽重脫者，易狂，陰陽皆脫者，暴死不知人也。少陽之人，多陽少陰，經小而絡大，血在中而氣外，實陰而虛陽，獨寫其絡脈，則強氣脫而疾，中氣不足，病不起也。陰陽和平之人，其陰陽之氣和，血脈調，謹診其陰陽，視其邪正，安容儀，審有餘不足，盛則寫之，虛則補之，不盛不虛，以經取之。此所以調陰陽，別五態之人者也。"⟩,
      ⟨"LS71", 2781, "故五五二十五人，而五態之人不與焉。"⟩,
      ⟨"LS71", 2788, "黃帝曰：明目者，可使視色，聰耳者，可使聽音。捷疾辭語者，可使傳論。語徐而安靜，手巧而心審諦者，可使行鍼艾，理血氣而調諸逆順，察陰陽而兼諸方。緩節柔筋而心和調者，可使導引行氣。疾毒言語輕人者，可使唾癰咒病。爪苦手毒，為事善傷者，可使按積抑痹，各得其能，方乃可行，其名乃彰。"⟩]
    premises := ["五态之人不与焉按排除于二十五人名录读。官能所列可使表示可任用，语徐而安静、手巧、心审谛合取。",
      "即使将居处安静加强为语徐而安静，也不补手巧。"]
    result := "五态有实例时，全数纳入二十五人与排除句冲突。两类人都可有适任者，五态人安静而不具手巧时也可不适任。"
    status := .refuted
    proofs := [``headings, ``compatible, ``forbidden_merger]
    data := Json.obj [("types",.rows (types.map fun (a,b) => .strings [a,b])),
      ("abilities",.rows (abilities.map fun (a,b) => .strings [a,b]))] },
  { id := "LS71.wake"
    question := "卫气行于阳是否足以断目不瞑？"
    evidence := [⟨"LS71", 2769, "晝日行於陽，夜行於陰，常從足少陰之分間，行於五藏六府。今厥氣客於五藏六府，則衛氣獨衛其外，行於陽，不得入於陰，行於陽則陽氣盛，陽氣盛則陽蹻陷，不得入於陰，陰虛，故目不瞑。"⟩]
    premises := ["只比较行于阳与不得入阴的附加限定，常态行阳不自动带有阻滞。"]
    result := "厥气客于脏腑经不得入阴、阴虚可推目不瞑。只取行于阳时有不满足末项的模型。"
    status := .refuted
    proofs := [``night, ``obstruction]
    data := Json.strings ["行于阳","不得入阴","阴虚","目不瞑"] }]

end MedicalHarness.Studies.LS71
