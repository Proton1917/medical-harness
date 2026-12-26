import MedicalHarness.Studies.JGReason

namespace MedicalHarness.Studies.JG21
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.JGCore MedicalHarness.Studies.JGReason

def q2863 : Quote := ⟨"JG21", 2863, "〔21.1〕問曰：新產婦人有三病，一者病痙，二者病鬱冒，三者大便難，何謂也？師曰：新產血虛，多汗出，喜中風，故令病痙；亡血復汗，寒多，故令鬱冒；亡津液，胃燥，故大便難。"⟩
def q2865 : Quote := ⟨"JG21", 2865, "〔21.2〕產婦鬱冒，其脈微弱，嘔不能食，大便反堅，但頭汗出。所以然者，血虛而厥，厥而必冒。冒家欲解，必大汗出。以血虛下厥，孤陽上出，故頭汗出。所以產婦喜汗出者，亡陰血虛，陽氣獨盛，故當汗出，陰陽乃復。大便堅，嘔不能食，小柴胡湯主之。（方見嘔吐中。）"⟩
def q2867 : Quote := ⟨"JG21", 2867, "〔21.3〕病解能食，七八日更發熱者，此為胃實，大承氣湯主之。（方在痙病中。）"⟩
def q2869 : Quote := ⟨"JG21", 2869, "〔21.4〕產後腹中㽲痛，當歸生薑羊肉湯主之，并治腹中寒疝，虛勞不足。"⟩
def q2872 : Quote := ⟨"JG21", 2872, "〔21.5〕產後腹痛，煩滿不得臥，枳實芍藥散主之。"⟩
def q2877 : Quote := ⟨"JG21", 2877, "〔21.6〕產婦腹痛、法當以枳實芍藥散，假令不愈者，此為腹中有瘀血著臍下，宜下瘀血湯主之；亦主經水不利。"⟩
def q2882 : Quote := ⟨"JG21", 2882, "〔21.7〕產後七八日，無太陽證，少腹堅痛，此惡露不盡；不大便，煩躁發熱、切脈微實，再倍發熱，日晡時煩躁者，不食，食則譫語，至夜即愈，宜大承氣湯主之。熱在裏，結在膀胱也。（方見痙病中。）"⟩
def q2884 : Quote := ⟨"JG21", 2884, "〔21.8〕產後風，續之數十日不解，頭微痛，惡寒，時時有熱，心下悶，乾嘔，汗出，雖久，陽旦證續在耳，可與陽旦湯。（即桂枝湯，方見下利中。）"⟩
def q2886 : Quote := ⟨"JG21", 2886, "〔21.9〕產後中風，發熱，面正赤，喘而頭痛，竹葉湯主之。"⟩
def q2891 : Quote := ⟨"JG21", 2891, "〔21.10〕婦人乳中虛，煩亂嘔逆，安中益氣，竹皮大丸主之。"⟩
def q2896 : Quote := ⟨"JG21", 2896, "〔21.11〕產後下利虛極，白頭翁加甘草阿膠湯主之。"⟩
def q2902 : Quote := ⟨"JG21", 2902, "《千金》三物黃芩湯：治婦人在草蓐，自發露得風，四肢苦煩熱，頭痛者與小柴胡湯；頭不痛但煩者，此湯主之。"⟩
def q2905 : Quote := ⟨"JG21", 2905, "《千金》內補當歸建中湯：治婦人產後虛羸不足，腹中刺痛不止，吸吸少氣，或苦少腹急摩痛引腰背，不能食飲；產後一月，日得服四、五劑為善，令人強壯宜。"⟩

def branches : List Branch := [
  ⟨q2863, ["新产血虚","多汗出","喜中风"], "病痉", "正文"⟩,
  ⟨q2863, ["亡血复汗","寒多"], "郁冒", "正文"⟩,
  ⟨q2863, ["亡津液","胃燥"], "大便难", "正文"⟩,
  ⟨q2865, ["产妇郁冒"], "脉微弱、呕不能食、大便反坚、但头汗出", "正文"⟩,
  ⟨q2865, ["血虚","厥"], "冒", "正文"⟩,
  ⟨q2865, ["冒家欲解"], "大汗出", "正文"⟩,
  ⟨q2865, ["血虚下厥","孤阳上出"], "头汗出", "正文"⟩,
  ⟨q2865, ["产妇","大便坚","呕不能食"], "小柴胡汤", "正文"⟩,
  ⟨q2867, ["病解能食","七八日更发热"], "胃实，大承气汤", "正文"⟩,
  ⟨q2869, ["产后","腹中㽲痛"], "当归生姜羊肉汤", "正文"⟩,
  ⟨q2869, ["腹中寒疝","虚劳不足"], "当归生姜羊肉汤", "并治"⟩,
  ⟨q2872, ["产后","腹痛","烦满不得卧"], "枳实芍药散", "正文"⟩,
  ⟨q2877, ["产妇腹痛","枳实芍药散后","不愈"], "脐下瘀血，下瘀血汤", "假令"⟩,
  ⟨q2877, ["经水不利"], "下瘀血汤", "亦主"⟩,
  ⟨q2882, ["产后七八日","无太阳证","少腹坚痛"], "恶露不尽", "正文"⟩,
  ⟨q2882, ["产后七八日","无太阳证","少腹坚痛","不大便","烦躁发热","脉微实","再倍发热","日晡烦躁","不食","食则谵语","夜愈"], "大承气汤", "正文"⟩,
  ⟨q2884, ["产后风","数十日不解","头微痛","恶寒","时时有热","心下闷","干呕","汗出"], "阳旦证续在，阳旦汤", "正文"⟩,
  ⟨q2884, ["阳旦汤","本条"], "即桂枝汤", "方文说明"⟩,
  ⟨q2886, ["产后中风","发热","面正赤","喘而头痛"], "竹叶汤", "正文"⟩,
  ⟨q2891, ["乳中虚","烦乱呕逆"], "竹皮大丸", "正文"⟩,
  ⟨q2896, ["产后","下利虚极"], "白头翁加甘草阿胶汤", "正文"⟩,
  ⟨q2902, ["草蓐","风","四肢苦烦热","头痛"], "小柴胡汤", "千金"⟩,
  ⟨q2902, ["草蓐","风","四肢苦烦热","头不痛但烦"], "三物黄芩汤", "千金"⟩,
  ⟨q2905, ["产后","虚羸不足","腹中刺痛不止","少气"], "内补当归建中汤", "千金"⟩]

def trials : List Context := [
  ["新产血虚","多汗出","喜中风"],
  ["亡血复汗","寒多"],
  ["亡血复汗"],
  ["亡津液","胃燥"],
  ["产妇腹痛","枳实芍药散后"],
  ["产妇腹痛","枳实芍药散后","不愈"]]

theorem compatible (x : Context) : MedicalHarness.Evidence.Valid (rules branches) x (· ∈ outcomes branches x) := by
  unfold outcomes
  rw [← bridge]
  exact MedicalHarness.Evidence.witness _ _

theorem verified : branches.all test = true := all_tests branches

theorem comparisons : trials.map (outcomes branches) =
    [["病痉"],["郁冒"],[],["大便难"],[],["脐下瘀血，下瘀血汤"]] := by decide

def first := branches.take 3
theorem three : first.map (·.conclusion) = ["病痉","郁冒","大便难"] ∧
    first.map (fun b => outcomes first b.needs) = [["病痉"],["郁冒"],["大便难"]] := by decide
theorem coldOpen : ∃ m n, MedicalHarness.Evidence.Valid (rules first) ["亡血复汗"] m ∧
    MedicalHarness.Evidence.Valid (rules first) ["亡血复汗"] n ∧ m "郁冒" ∧ ¬n "郁冒" ∧
    ∀ x, x ≠ "郁冒" → (m x ↔ n x) :=
  openIfMissing first _ _ (by decide)
theorem coldEntails : ∀ m, MedicalHarness.Evidence.Valid (rules first) ["亡血复汗","寒多"] m → m "郁冒" :=
  (MedicalHarness.Evidence.derives_iff _ _ _).mp (by decide)

def findings : List Finding := [
  { id := "JG21.branches"
    question := "产后三病各由哪组条件支持，是否列尽全篇？"
    evidence := [q2863, q2865, q2867, q2869, q2872, q2877, q2882, q2884, q2886, q2891, q2896, q2902, q2905]
    premises := ["逐条核对摘录中的条件，缺项表示没有该项依据。下列结论仅在本表给定读法中解释。","取师答给出的三组条件，亡血复汗和寒多是郁冒分支的共同前提。所称三病仅限定于首问，不规定其他条文的病类总数。"]
    result := "三组条件逐项输出病痉、郁冒、大便难。第六条另有不愈等假设，第九条等并非首问的同层列项。不能用首问限定整篇。"
    status := .proved
    proofs := [``verified, ``compatible, ``comparisons, ``exact_select, ``exact_support, ``withdraw, ``JGReason.exact, ``three, ``coldOpen, ``coldEntails]
    data := report branches trials }
  , { id := "JG21.cold"
      question := "只给出亡血复汗，能否从首条推出郁冒？"
      evidence := [q2863]
      premises := ["取师答给出的三组条件，亡血复汗和寒多是郁冒分支的共同前提。所称三病仅限定于首问，不规定其他条文的病类总数。","从原文合取中去掉寒多，且无其他来源补充它。"]
      result := "只有亡血复汗时，郁冒的肯定和否定都与规则相容。增加寒多后，本表可以推出郁冒。"
      status := .insufficient
      proofs := [``compatible, ``three, ``coldOpen, ``coldEntails]
      data := Json.array (trials.map (traceJson branches)) }]

end MedicalHarness.Studies.JG21
