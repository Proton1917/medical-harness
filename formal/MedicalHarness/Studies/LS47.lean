import MedicalHarness.Research

namespace MedicalHarness.Studies.LS47
open MedicalHarness.Research MedicalHarness.Export

def face : List (String × String) :=
  [("庭","首面"),("闕上","咽喉"),("闕中","肺"),("下極","心"),("直下","肝"),("肝左","膽"),("下","脾"),("方上","胃"),("中央","大腸"),("挾大腸","腎"),("當腎","臍"),("面王以上","小腸"),("面王以下","膀胱子處"),("顴","肩"),("顴後","臂"),("臂下","手"),("目內眥上","膺乳"),("挾繩而上","背"),("循牙車以下","股"),("中央","膝"),("膝以下","脛"),("當脛以下","足"),("巨分","股裏"),("巨屈","膝臏")]

theorem ambiguous : face.length = 24 ∧
    (face.filter (·.1 == "中央")).map Prod.snd = ["大腸","膝"] := by decide

def RedLaw (pair thumb red sudden : Prop) := pair ∧ thumb ∧ red → sudden

theorem comparison : RedLaw True True True True ∧ RedLaw False True True False ∧
    RedLaw False True True True := by simp [RedLaw]

/-- 本藏的皆坚有五个约束，不能拿单一外应代替。 -/
def Firm (h l s p k well : Prop) := h ∧ l ∧ s ∧ p ∧ k → well
theorem partial_organs : Firm True True True True True True ∧
    Firm True True True True False False ∧ Firm True True True True False True := by simp [Firm]

def levels (neck fast : Bool) (level : Nat) : Option String :=
  if neck then
    if fast then ["手少陽","手太陽","手陽明"][level - 1]?
    else ["足少陽","足太陽","足陽明"][level - 1]?
  else
    if fast then ["手心主","手少陰","手太陰"][level - 1]?
    else ["足厥陰","足少陰","足太陰"][level - 1]?

def pick (neck fast : Bool) (level : Nat) :=
  if level = 0 then none else levels neck fast level

theorem readings :
    [1,2,3].all (fun n => [true,false].all fun c =>
      (pick c true n).isSome && (pick c false n).isSome &&
      pick c true n != pick c false n && pick c true n != pick (!c) true n) ∧
    pick false true 1 = some "手心主" ∧ pick true true 1 = some "手少陽" ∧
    pick true true 0 = none ∧ pick true true 4 = none := by decide

theorem no_fourth {n : Nat} (h : 4 ≤ n) (c f : Bool) : pick c f n = none := by
  have hn : n ≠ 0 := by omega
  cases c <;> cases f <;> simp [pick, levels, hn] <;> omega

def findings : List Finding := [
  { id := "LS47.face"
    question := "病小愈时见同样大小赤色，离开两颧能照用原判断吗？"
    evidence := [⟨"LS47", 2609, "雷公問於黃帝曰：五色獨決於明堂乎，小子未知其所謂也。黃帝曰：明堂者，鼻也。闕者，眉間也。庭者，顏也。蕃者頰側也。蔽者，耳門也。其間欲方大，去之十步，皆見於外，如是者壽，必中百歲。雷公曰：五官之辨，奈何。黃帝曰：明堂骨高以起，平以直，五藏次於中央，六府挾其兩側，首面上於闕庭，王宮在於下極，五藏安於胸中，真色以致，病色不見，明堂潤澤以清，五官惡得無辨乎。雷公曰：其不辨者，可得聞乎。黃帝曰：五色之見也，各出其色部，部骨陷者，必不免於病矣。其色部乘襲者，雖病甚，不死矣。雷公曰：官五色奈何。黃帝曰：青黑為痛，黃赤為熱，白為寒，是謂五官。"⟩,
      ⟨"LS47", 2612, "雷公曰：小子聞風者，百病之始也，厥逆者，寒濕之起也，別之奈何。黃帝曰：常候闕中，薄澤為風，沖濁為痹，在地為厥，此其常也，各以其色言其病。雷公曰：人不病卒死，何以知之。黃帝曰：大氣入於藏府者，不病而卒死矣。雷公曰：病小愈而卒死者，何以知之。黃帝曰：赤色出兩顴，大如母指者，病雖小愈，必卒死。黑色出於庭，大如母指，必不病而卒死。雷公再拜曰：善哉，其死有期乎。黃帝曰：察色以言其時。"⟩,
      ⟨"LS47", 2613, "雷公曰：善乎，願卒聞之。黃帝曰：庭者，首面也。闕上者，咽喉也。闕中者，肺也。下極者，心也。直下者，肝也。肝左者，膽也。下者，脾也。方上者，胃也。中央者，大腸也。挾大腸者，腎也。當腎者，臍也。面王以上者，小腸也。面王以下者，膀胱子處也。顴者，肩也。顴後者，臂也。臂下者，手也。目內眥上者，膺乳也。挾繩而上者，背也。循牙車以下者，股也。中央者，膝也。膝以下者，脛也。當脛以下者，足也。巨分者，股裏也。巨屈者，膝臏也。此五藏六府肢節之部也。"⟩,
      ⟨"LS47", 2614, "沉濁為內，浮澤為外，黃赤為風，青黑為痛，白為寒"⟩]
    premises := ["只取雷公问病小愈而卒死一段，大小取如母指。中央按原次序保留。黄赤为热与黄赤为风分别依两处问答保留，不跨问替换。"]
    result := "两颧、大小、赤色合取方满足这条前提。换部位后卒死与否均有模型。面部投影表中中央还分别见于大肠、膝两段。"
    status := .insufficient
    proofs := [``ambiguous, ``comparison]
    data := Json.rows (face.map fun (a,b) => .strings [a,b]) },
  { id := "LS47.all"
    question := "四脏皆坚就可援用五脏皆坚的判断吗？"
    evidence := [⟨"LS47", 2588, "五藏皆堅者，無病。五藏皆脆者，不離於病。"⟩,
      ⟨"LS47", 2587, "耳堅者，腎堅。耳薄不堅者，腎脆。"⟩]
    premises := ["五脏分别赋值，末位为肾。无病仅作五脏皆坚的后件。"]
    result := "前四脏坚、肾不坚时无病与有病都符合此句。缺少肾坚的证据同样不能断言肾不坚。"
    status := .insufficient
    proofs := [``partial_organs]
    data := Json.strings ["心","肺","肝","脾","肾"] },
  { id := "LS47.pulse"
    question := "禁服中相同倍数的脉象是否总指同一经？"
    evidence := [⟨"LS47", 2599, "雷公再拜曰：細子受之。"⟩,
      ⟨"LS47", 2601, "黃帝曰：夫約方者，猶約囊也，囊滿而弗約，則輸泄，方成弗約，則神與弗俱。雷公曰：願為下材者，弗滿而約之。黃帝曰：未滿而知約之以為工，不可以為天下師。雷公曰：願聞為工。"⟩,
      ⟨"LS47", 2602, "黃帝曰：寸口主中，人迎主外，兩者相應，俱往俱來，若引繩大小齊等，春夏人迎微大，秋冬寸口微大，如是者名曰平人。"⟩,
      ⟨"LS47", 2603, "人迎大一倍於寸口，病在足少陽，一倍而躁，在手少陽。人迎二倍，病在足太陽，二倍而躁，病在手太陽。人迎三倍，病在足陽明，三倍而躁，病在手陽明。盛則為熱，虛則為寒，緊則為痛痹，代則乍甚乍問。盛則寫之，虛則補之，緊痛則取之分肉，代則取血絡，且飲藥，陷下則灸之，不盛不虛，以經取之，名曰經刺。人迎四倍者，且大且數，名曰溢陽，溢陽為外格，死不治。必審按其本末，察其寒熱，以驗其藏府之病。"⟩,
      ⟨"LS47", 2604, "寸口大於人迎一倍，病在足厥陰，一倍而躁，病在手心主。寸口二倍，病在足少陰，二倍而躁，在手少陰。寸口三倍，病在足太陰，三倍而躁，病在手太陰。盛則脹滿，寒中食不化，虛則熱中，出糜少氣，溺色變，緊則痛痹，代則乍痛乍止。盛則寫之，虛則補之，緊則先刺而後灸之，代則取血絡，而後調之，陷下則徒灸之，陷下者，脈血絡於中，中有著血，血寒，故宜灸之，不盛不虛，以經取之，名曰經刺。寸口四倍者，名曰內關，內關者，且大且數，死不治。必審察其本末之寒溫，以驗其藏府之病。"⟩]
    premises := ["雷公请教为工，黄帝述寸口主中、人迎主外。取一至三倍的列项，躁者优先读手，足项作其余分支。",
      "春夏秋冬微大常例及四倍另论。未记躁不当作不躁。"]
    result := "同为一倍而躁，人迎与寸口分指手少阳、手心主。一至三倍逐行改躁与否均改变手足，四倍及以上不从此表取值。"
    status := .refuted
    proofs := [``readings, ``no_fourth]
    data := Json.rows ([true,false].flatMap fun c => [true,false].flatMap fun f =>
      [1,2,3].map fun n => .obj [("neck",.flag c),("restless",.flag f),
        ("level",.num n),("raw",.optional Json.str (pick c f n))]) }]

end MedicalHarness.Studies.LS47
