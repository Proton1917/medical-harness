import MedicalHarness.Research

namespace MedicalHarness.Studies.LS56
open MedicalHarness.Research MedicalHarness.Export

def first := [("肝","酸"),("心","苦"),("脾","甘"),("肺","辛"),("腎","鹹")]
def forbidden := [("肝","辛"),("心","鹹"),("脾","酸"),("腎","甘"),("肺","苦")]
def byColor := [("肝","甘"),("心","酸"),("脾","鹹"),("肺","苦"),("腎","辛")]

theorem same_word : byColor.filter forbidden.contains = [("肺","苦")] ∧
    first.all (fun r => !forbidden.contains r && !byColor.contains r) := by decide

def Lung (ill pale should avoid : Prop) := (ill → avoid) ∧ (pale → should)

theorem separate_readings : Lung True False False True ∧ Lung False True True False ∧
    Lung True True True True := by simp [Lung]

theorem clash {i p s a : Prop} (rules : Lung i p s a) (ill : i) (white : p)
    (exclusive : ¬(s ∧ a)) : False := exclusive ⟨rules.2 white,rules.1 ill⟩

def masses := [("水",some true),("膚脹",some false),("鼓脹",none),("腸覃",none),("石瘕",none)]

theorem response : masses.lookup "水" = some (some true) ∧
    masses.lookup "膚脹" = some (some false) ∧ masses.lookup "鼓脹" = some none ∧
    masses.lookup "石水" = none := by decide

def Hidden (latent visible audible : Prop) := latent → ¬visible ∧ ¬audible

theorem not_observed : Hidden True False False ∧ Hidden False False False := by simp [Hidden]

def ageTerms := [(50,"老"),(20,"壯"),(18,"少"),(6,"小")]
def matchesAge (n : Nat) := ((ageTerms.filter (·.1 ≤ n)).map Prod.snd)

theorem thresholds : matchesAge 5 = [] ∧ matchesAge 18 = ["少","小"] ∧
    matchesAge 20 = ["壯","少","小"] ∧ matchesAge 50 = ["老","壯","少","小"] := by decide

def findings : List Finding := [
  { id := "LS56.taste"
    question := "五味先走、脏病禁味、按脏色宜味可否合并成同一表？"
    evidence := [⟨"LS56", 2652, "黃帝曰：願聞穀氣有五味，其入五藏，分別奈何。伯高曰：胃者，五藏六府之海也，水穀皆入於胃，五藏六府，皆稟氣於胃。五味各走其所喜，穀味酸，先走肝，穀味苦，先走心，穀味甘，先走脾，穀味辛，先走肺，穀味鹹，先走腎，穀氣津液已行，營衛大通，乃化糟粕，以次傳下。"⟩,
      ⟨"LS56", 2654, "黃帝曰：穀之五味，可得聞乎。伯高曰：請盡言之。五穀，秔米甘，麻酸，大豆鹹，麥苦，黃黍辛。五果，棗甘，李酸，栗鹹，杏苦，桃辛。五畜，牛甘，犬酸，豬鹹，羊苦，雞辛。五菜，葵甘，韭酸，藿鹹，薤苦，蔥辛。五色，黃色宜甘，青色宜酸，黑色宜鹹，赤色宜苦，白色宜辛。凡此五者，各有所宜。"⟩,
      ⟨"LS56", 2655, "所謂五色者，脾病者，宜食秔米飯牛肉棗葵。心病者，宜食麥羊肉杏薤。腎病者。宜食大豆黃卷豬肉栗藿。肝病者，宜食麻犬肉李韭。肺病者，宜食黃黍雞肉桃蔥。五禁，肝病禁辛，心病禁鹹，脾病禁酸，腎病禁甘，肺病禁苦。肝色青，宜食甘，秔米飯牛肉棗葵皆甘。心色赤，宜食酸，犬肉麻李韭皆酸。脾色黃，宜食鹹，大豆豕肉栗藿皆鹹。肺色白，宜食苦，麥羊肉杏薤皆苦。腎色黑，宜食辛，黃黍雞肉桃蔥皆辛。"⟩]
    premises := ["只比较五味先走、五禁和末段按脏色所宜三列。肺病与肺色白是独立条件。",
      "另试同一对象满足二者，并假定同一味宜与禁互斥。"]
    result := "先走列与后两列均不重合。肺病禁苦与肺色白宜苦在各自条件下相容，强加条件同现和宜禁互斥才冲突。"
    status := .conflict
    proofs := [``same_word, ``separate_readings, ``clash]
    data := Json.rows (first.map fun (o,t) => .obj [("raw",.str o),("first",.str t),
      ("ban",.optional Json.str (forbidden.lookup o)),("byColor",.optional Json.str (byColor.lookup o))]) },
  { id := "LS56.silence"
    question := "腹大而未记按之反应能否等同窅而不起？视听未见能否排除故邪？"
    evidence := [⟨"LS56", 2659, "黃帝問於歧伯曰：水與膚脹，鼓脹，腸覃，石瘕，石水，何以別之。歧伯答曰：水始起也，目窠上微腫，如新臥起之狀，其頸脈動，時欬，陰股間寒，足脛腫，腹乃大，其水已成矣。以手按其腹，隨手而起，如裹水之狀，此其候也。"⟩,
      ⟨"LS56", 2660, "黃帝曰：膚脹何以候之。歧伯曰：膚脹者，寒氣客於皮膚之間，𪔣𪔣然不堅，腹大，身盡腫，皮厚，按其腹。窅而不起，腹色不變，此其候也。"⟩,
      ⟨"LS56", 2661, "鼓脹何如。歧伯曰：腹脹身皆大，大與膚脹等也，色蒼黃，腹筋起，此其候也。"⟩,
      ⟨"LS56", 2662, "腸覃何如。歧伯曰：寒氣客於腸外，與衛氣相搏，氣不得營，因有所繫，癖而內著，惡氣乃起，瘜肉乃生。其始生也，大如雞卵，稍以益大，至其成如懷子之狀，久者離藏，按之則堅，推之則移，月事以時下，此其候也。"⟩,
      ⟨"LS56", 2663, "石瘕何如。歧伯曰：石瘕生於胞中，寒氣客於子門，子門閉塞，氣不得通，惡血當寫不寫，衃以留止，日以益大，狀如懷子，月事不以時下，皆生於女子，可導而下。"⟩,
      ⟨"LS56", 2669, "黃帝曰：夫子之所言者，皆病人之所自知也，其毋無所遇邪氣，又無怵愓之所志，卒然而病者，其故何也，唯因鬼神之事乎。歧伯曰：此亦有故，邪留而未發，因而志有所惡，及有所慕，血氣內亂，兩氣相搏，其所從來者微，視之不見，聽而不聞，故似鬼神。黃帝曰：其祝而已者，其故何也。歧伯曰：先巫者，因知百病之勝，先知其病之所從生者，可祝而已也。"⟩]
    premises := ["按腹是否随手而起分为明载起、明载不起、该项未记。石水只列在问中。",
      "贼风仅取来者微可以视听不见闻的解释，保留旧邪潜伏的可能。"]
    result := "肤胀明载不起，鼓胀虽同样大却未述此反应。肠覃另有按坚推移，石水在所录答句无独立项。既未见也未闻的模型仍可有故邪。"
    status := .refuted
    proofs := [``response, ``not_observed]
    data := Json.rows (masses.map fun (m,r) => .obj [("raw",.str m),("rebounds",.optional Json.flag r)]) },
  { id := "LS56.age"
    question := "卫气失常的四条已上能只凭下界读成互斥年龄段吗？"
    evidence := [⟨"LS56", 2675, "人年五十已上為老，二十已上為壯，十八已上為少，六歲已上為小。"⟩]
    premises := ["已上暂含本数。先不补上界，不以列表前后自动定优先级。"]
    result := "五十岁同时达到四个下界，十八岁已达两个。要得到互斥年龄段需增加优先顺序或上界。"
    status := .refuted
    proofs := [``thresholds]
    data := Json.rows ([5,18,20,50].map fun n => .obj [("age",.num n),("matches",.strings (matchesAge n))]) }]

end MedicalHarness.Studies.LS56
