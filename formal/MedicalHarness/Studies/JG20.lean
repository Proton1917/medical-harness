import MedicalHarness.Studies.JGReason

namespace MedicalHarness.Studies.JG20
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.JGCore MedicalHarness.Studies.JGReason

def q2818 : Quote := ⟨"JG20", 2818, "〔20.1〕師曰：婦人得平脈，陰脈小弱，其人渴，不能食，無寒熱，名妊娠，桂枝湯主之。（方見下利中）。於法六十日當有此證；設有醫治逆者，卻一月加吐下者，則絕之。"⟩
def q2820 : Quote := ⟨"JG20", 2820, "〔20.2〕婦人宿有癥病，經斷未及三月，而得漏下不止，胎動在臍上者，為癥痼害。妊娠六月動者，前三月經水利時，胎也。下血者，後斷三月衃也。所以血不止者，其癥不去故也，當下其癥，桂枝茯苓丸主之。"⟩
def q2825 : Quote := ⟨"JG20", 2825, "〔20.3〕婦人懷娠六七月，脈弦發熱，其胎愈脹，腹痛惡寒者，少腹如扇，所以然者，子臟開故也，當以附子湯溫其臟。（方未見。）"⟩
def q2827 : Quote := ⟨"JG20", 2827, "〔20.4〕師曰：婦人有漏下者，有半產後因續下血都不絕者，有妊娠下血者，假令妊娠腹中痛，為胞阻，膠艾湯主之。"⟩
def q2829 : Quote := ⟨"JG20", 2829, "〔20.5〕婦人懷妊，腹中㽲痛，當歸芍藥散主之。"⟩
def q2834 : Quote := ⟨"JG20", 2834, "〔20.6〕妊娠嘔吐不止，乾薑人參半夏丸主之。"⟩
def q2839 : Quote := ⟨"JG20", 2839, "〔20.7〕妊娠，小便難，飲食如故，當歸貝母苦參丸主之。"⟩
def q2844 : Quote := ⟨"JG20", 2844, "〔20.8〕妊娠有水氣，身重，小便不利，洒淅惡寒，起即頭眩，葵子茯苓散主之。"⟩
def q2849 : Quote := ⟨"JG20", 2849, "〔20.9〕婦人妊娠，宜常服當歸散主之。"⟩
def q2854 : Quote := ⟨"JG20", 2854, "〔20.10〕妊娠養胎，白朮散主之。"⟩
def q2859 : Quote := ⟨"JG20", 2859, "〔20.11〕婦人傷胎，懷身腹滿，不得小便，從腰以下重，如有水氣狀。懷身七月，太陰當養不養，此心氣實，當刺瀉勞宮及關元，小便微利則愈。（見《玉函》。）"⟩

def branches : List Branch := [
  ⟨q2818, ["妇人","得平脉","阴脉小弱","渴","不能食","无寒热"], "名妊娠，桂枝汤", "正文"⟩,
  ⟨q2818, ["妊娠","六十日"], "法当有此证", "正文"⟩,
  ⟨q2820, ["妇人","宿有癥病","经断未及三月","漏下不止","胎动在脐上"], "癥痼害", "正文"⟩,
  ⟨q2820, ["癥不去","下血不止"], "桂枝茯苓丸", "正文"⟩,
  ⟨q2825, ["妊娠","六七月","脉弦","发热","胎愈胀","腹痛","恶寒"], "少腹如扇，子脏开，附子汤", "正文"⟩,
  ⟨q2825, ["附子汤","本条"], "方未见", "方文说明"⟩,
  ⟨q2827, ["妊娠","腹中痛"], "胞阻，胶艾汤", "假令"⟩,
  ⟨q2829, ["妊娠","腹中㽲痛"], "当归芍药散", "正文"⟩,
  ⟨q2834, ["妊娠","呕吐不止"], "干姜人参半夏丸", "正文"⟩,
  ⟨q2839, ["妊娠","小便难","饮食如故"], "当归贝母苦参丸", "正文"⟩,
  ⟨q2844, ["妊娠","有水气","身重","小便不利","恶寒","起即头眩"], "葵子茯苓散", "正文"⟩,
  ⟨q2849, ["妊娠"], "当归散", "正文"⟩,
  ⟨q2854, ["妊娠","养胎"], "白术散", "正文"⟩,
  ⟨q2859, ["伤胎","怀身","腹满","不得小便","腰以下重"], "如有水气状", "正文"⟩,
  ⟨q2859, ["怀身七月","太阴当养不养"], "心气实", "玉函引文"⟩]

def trials : List Context := [
  ["小便难","饮食如故"],
  ["妊娠","小便难","饮食如故"],
  ["附子汤","本条"],
  ["妊娠","呕吐不止"],
  ["伤胎","怀身","腹满","不得小便","腰以下重"]]

theorem compatible (x : Context) : MedicalHarness.Evidence.Valid (rules branches) x (· ∈ outcomes branches x) := by
  unfold outcomes
  rw [← bridge]
  exact MedicalHarness.Evidence.witness _ _

theorem verified : branches.all test = true := all_tests branches

theorem comparisons : trials.map (outcomes branches) =
    [[],["当归贝母苦参丸","当归散"],["方未见"],["干姜人参半夏丸","当归散"],["如有水气状"]] := by decide

def Months (sinceStop gestation : Nat) := sinceStop < 3 ∧ (gestation = 6 ∨ gestation = 7)
theorem twoClocks : Months 2 6 := ⟨by decide,Or.inl rfl⟩
theorem equalClockConflict {m n : Nat} (bounds : Months m n) (same : m = n) : False := by
  unfold Months at bounds; omega
theorem missingContext :
    ¬Supports branches ["小便难","饮食如故"] "当归贝母苦参丸" := by
  rw [← exact_support]; decide

def findings : List Finding := [
  { id := "JG20.branches"
    question := "妊娠分支中，时间、既往史和当下症候能否省去？"
    evidence := [q2818, q2820, q2825, q2827, q2829, q2834, q2839, q2844, q2849, q2854, q2859]
    premises := ["逐条核对摘录中的条件，缺项表示没有该项依据。下列结论仅在本表给定读法中解释。","第二条按经断未及三月计，第三条按妊娠月份计。对第十一条的如字暂读为相似，不认定即有水气。"]
    result := "第七条三个前提缺一时该分支不命中。第三条方名可定位而组成未载。两种计时只有另加同一起点、同一时点才可以直接比较。"
    status := .proved
    proofs := [``verified, ``compatible, ``comparisons, ``exact_select, ``exact_support, ``withdraw, ``JGReason.exact, ``twoClocks, ``equalClockConflict, ``missingContext]
    data := report branches trials }
  , { id := "JG20.intervals"
      question := "经断未及三月与怀娠六七月必然冲突吗？"
      evidence := [q2820, q2825]
      premises := ["第二条按经断未及三月计，第三条按妊娠月份计。对第十一条的如字暂读为相似，不认定即有水气。","只有明定两者的月数相等才纳入同一尺度。"]
      result := "分开两种计时可以给出相容例。额外要求两个计数相等，且同时采用未及三月和六七月才会矛盾。"
      status := .refuted
      proofs := [``compatible, ``twoClocks, ``equalClockConflict]
      data := Json.array (trials.map (traceJson branches)) }]

end MedicalHarness.Studies.JG20
