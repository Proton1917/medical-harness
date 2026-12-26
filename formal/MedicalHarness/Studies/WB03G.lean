import MedicalHarness.Research
import MedicalHarness.Studies.WBCore

namespace MedicalHarness.Studies.WB03G
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.WBCore

def paths : List Path := [
  ⟨1226, ["湿温久羁","三焦弥漫","神昏窍阻","少腹硬满","大便不下"], ["宣清导浊汤"]⟩,
  ⟨1231, ["湿凝气阻","三焦俱闭","二便不通"], ["半硫丸"]⟩,
  ⟨1236, ["浊湿久留","下注于肛","气闭肛门坠痛","胃不喜食","舌苔腐白"], ["术附汤"]⟩,
  ⟨1241, ["疟邪久羁","因疟成劳"], ["劳疟"]⟩,
  ⟨1241, ["劳疟","络虚而痛","阳虚而胀","胁有疟母","邪留正伤"], ["加味异功汤"]⟩,
  ⟨1246, ["疟久不解","胁下成块"], ["疟母、鳖甲煎丸"]⟩,
  ⟨1252, ["太阴三疟","腹胀不渴","呕水"], ["温脾汤"]⟩,
  ⟨1257, ["少阴三疟","久而不愈","形寒嗜卧","舌淡脉微","发时不渴","气血两虚"], ["扶阳汤"]⟩,
  ⟨1262, ["厥阴三疟","日久不已","劳则发热","气逆欲呕"], ["减味乌梅丸法"]⟩]

theorem checked : valid paths = true := by decide

theorem trials (r : Path) (h : r ∈ paths) :
    answers r r.needs ≠ [] ∧ ∀ x ∈ r.needs, answers r (r.needs.filter (· != x)) = [] :=
  trial checked r h

def withoutDuration : Path := { paths[5] with needs := ["胁下成块"] }

theorem weakened (g : List String) (a : String) (h : a ∈ answers paths[5] g) :
    a ∈ answers withoutDuration g := by
  obtain ⟨req,m⟩ := (answers_iff _ _ _).mp h
  apply (answers_iff _ _ _).mpr
  refine ⟨?_,m⟩
  intro x hx
  have k : x = "胁下成块" := List.mem_singleton.mp hx
  exact req x (k ▸ (by decide : "胁下成块" ∈ paths[5].needs))

theorem strictly_wider :
    answers withoutDuration ["胁下成块"] ≠ [] ∧ answers paths[5] ["胁下成块"] = [] ∧
    answers paths[5] ["疟久不解","胁下成块"] ≠ [] := by decide


def findings : List Finding := [
  { id := "WB03G.branches"
    question := "去掉疟久不解会不会改变第五十九条的适用范围？"
    evidence := [
      ⟨"WB03G", 1226, "五十五、濕溫久羈，三焦瀰漫，神昏竅阻，少腹硬滿，大便不下，宣清導濁湯主之。"⟩,
      ⟨"WB03G", 1231, "五十六、濕凝氣阻，三焦俱閉，二便不通，半硫丸主之。"⟩,
      ⟨"WB03G", 1236, "五十七、濁濕久留，下注於肛，氣閉肛門墜痛，胃不喜食，舌苔腐白，朮附湯主之。"⟩,
      ⟨"WB03G", 1241, "五十八、瘧邪久羈，因瘧成勞，謂之勞瘧；絡虛而痛，陽虛而脹，脅有瘧母，邪留正傷，加味異功湯主之。"⟩,
      ⟨"WB03G", 1246, "五十九、瘧久不解，脅下成塊，謂之瘧母，鱉甲煎丸主之。"⟩,
      ⟨"WB03G", 1252, "六十、太陰三瘧，腹脹不渴，嘔水，溫脾湯主之。"⟩,
      ⟨"WB03G", 1257, "六十一、少陰三瘧，久而不愈，形寒嗜臥，舌淡脈微，發時不渴，氣血兩虛，扶陽湯主之。"⟩,
      ⟨"WB03G", 1258, "《瘧論》篇：黃帝問曰：時有間二日，或至數日發，或渴或不渴，其故何也？岐伯曰：其間日者，邪氣客於六腑，而有時與衛氣相失，不能相得，故休數日乃作也。瘧者，陰陽更勝也。或甚或不甚，故或渴"⟩,
      ⟨"WB03G", 1262, "六十二、厥陰三瘧，日久不已，勞則發熱，或有痞結，氣逆欲嘔，減味烏梅丸法主之。"⟩,
      ⟨"WB03G", 1265, "（以下方中多無分量，以分量本難預定，用者臨時斟酌可也）"⟩,
      ⟨"WB03G", 1267, "按瘧痢兩門，日久不治，暑濕之邪，與下焦氣血混處者：或偏陰、偏陽、偏剛、偏柔；或宜補、宜瀉，宜通、宜澀；或從太陰、或從少陰、或從厥陰、或護陽明，其證至雜至多，不及備載。本論原為溫暑而"⟩]
    premises := [
      "取胁下成块相同，分别给出病程与不提供病程。另造删去病程条件的宽读法。",
      "太阴三疟不补少阴、厥阴条的久不愈。经引问答与作者解释分开，末按疟痢概括不代替分条。"]
    result := "原条每次命中在宽读法下仍命中。仅见胁下成块时宽读法新增结论，故删除病程严格扩大范围。原文未定久的具体日数。"
    status := .proved
    proofs := [``checked, ``trials, ``answers_iff, ``strictly_wider, ``weakened]
    data := describeAll paths }]

end MedicalHarness.Studies.WB03G
