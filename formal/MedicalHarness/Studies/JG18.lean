import MedicalHarness.Research
import MedicalHarness.Studies.JGCore

namespace MedicalHarness.Studies.JG18
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.JGCore

def q2752 : Quote := ⟨"JG18", 2752, "瘡癰腸癰浸淫病脈證并治第十八"⟩
def q2754 : Quote := ⟨"JG18", 2754, "〔18.1〕諸浮數脈，應當發熱，而反洒淅惡寒，若有痛處，當發其癰。"⟩
def q2756 : Quote := ⟨"JG18", 2756, "〔18.2〕師曰：諸癰腫，欲知有膿無膿，以手掩腫上，熱者為有膿，不熱者為無膿。"⟩
def q2758 : Quote := ⟨"JG18", 2758, "〔18.3〕腸癰之為病，其身甲錯，腹皮急，按之濡，如腫狀，腹無積聚，身無熱，脈數，此為腸內有癰膿，薏苡附子敗醬散主之。"⟩
def q2759 : Quote := ⟨"JG18", 2759, "薏苡附子敗醬散方："⟩
def q2760 : Quote := ⟨"JG18", 2760, "薏苡仁（十分）　附子（二分）　敗醬（五分）"⟩
def q2761 : Quote := ⟨"JG18", 2761, "右三味，杵為末，取方寸匕，以水二升，煎減半，頓服，小便當下。"⟩
def q2763 : Quote := ⟨"JG18", 2763, "〔18.4〕腸癰者，少腹腫痞，按之即痛如淋，小便自調，時時發熱，自汗出，復惡寒。其脈遲緊者，膿未成，可下之，當有血。脈洪數者，膿已成，不可下也，大黃牡丹湯主之。"⟩
def q2764 : Quote := ⟨"JG18", 2764, "大黃牡丹湯方："⟩
def q2765 : Quote := ⟨"JG18", 2765, "大黃（四兩）　牡丹（一兩）　桃仁（五十枚）　瓜子（半升）　芒硝（三合）"⟩
def q2766 : Quote := ⟨"JG18", 2766, "右五味，以水六升，煮取一升，去滓，內芒硝，再煎沸，頓服之，有膿當下，如無膿，當下血。"⟩
def q2768 : Quote := ⟨"JG18", 2768, "〔18.5〕問曰：寸口脈浮微而澀，法當亡血，若汗出，設不汗者云何？答曰：若身有瘡，被刀斧所傷，亡血故也。"⟩
def q2770 : Quote := ⟨"JG18", 2770, "〔18.6〕病金瘡，王不留行散主之。"⟩
def q2771 : Quote := ⟨"JG18", 2771, "王不留行散方："⟩
def q2772 : Quote := ⟨"JG18", 2772, "王不留行（十分，八月八日採）　蒴藋細葉（十分，七月七日採）　桑東南根白皮（十分，三月三日採）　甘草（十八分）　川椒（三分，除目及閉口，去汗黃芩二分）　乾薑（二分）　厚朴（二分）　芍藥（二分）"⟩
def q2773 : Quote := ⟨"JG18", 2773, "右九味，桑根皮以右三味燒灰存性，勿令灰過，各別杵篩，合治之為散，服方寸匕。小瘡即粉之，大瘡但服之，產後亦可服。如風寒，桑東根勿取之；前三物，皆陰乾百日。"⟩
def q2774 : Quote := ⟨"JG18", 2774, "排膿散方："⟩
def q2775 : Quote := ⟨"JG18", 2775, "枳實（十六枚）　芍藥（六分）　桔梗（二分）"⟩
def q2776 : Quote := ⟨"JG18", 2776, "右三味，杵為散，取雞子黃一枚，以藥散與雞黃相等，揉和令相得，飲和服之，日一服。"⟩
def q2777 : Quote := ⟨"JG18", 2777, "排膿湯方："⟩
def q2778 : Quote := ⟨"JG18", 2778, "甘草（二兩）　桔梗（三兩）　生薑（一兩）　大棗（十枚）"⟩
def q2779 : Quote := ⟨"JG18", 2779, "右四味，以水三升，煮取一升，溫服五合，日再服。"⟩
def q2781 : Quote := ⟨"JG18", 2781, "〔18.7〕浸淫瘡，從口流向四肢者，可治；從四肢流來入口者，不可治。"⟩
def q2783 : Quote := ⟨"JG18", 2783, "〔18.8〕浸淫瘡，黃連粉主之。（方未見。）"⟩

def branches : List Branch := [
  ⟨q2754, ["脉浮数"], "应当发热", "正文"⟩,
  ⟨q2754, ["脉浮数","反洒淅恶寒","有痛处"], "当发其痈", "正文"⟩,
  ⟨q2756, ["痈肿","手掩肿上","局部热"], "有脓", "正文"⟩,
  ⟨q2756, ["痈肿","手掩肿上","局部不热"], "无脓", "正文"⟩,
  ⟨q2758, ["身甲错","腹皮急","按之濡","如肿状","腹无积聚","身无热","脉数"], "肠内有痈脓，薏苡附子败酱散", "正文"⟩,
  ⟨q2761, ["薏苡附子败酱散"], "小便当下", "方后"⟩,
  ⟨q2763, ["肠痈"], "少腹肿痞，按痛如淋，小便自调，时热自汗复恶寒", "正文"⟩,
  ⟨q2763, ["肠痈","脉迟紧"], "脓未成，可下，当有血", "正文"⟩,
  ⟨q2763, ["肠痈","脉洪数"], "脓已成，不可下", "正文"⟩,
  ⟨q2763, ["肠痈","脉洪数","近承读"], "大黄牡丹汤", "近承读"⟩,
  ⟨q2763, ["肠痈","统承读"], "大黄牡丹汤", "统承读"⟩,
  ⟨q2766, ["大黄牡丹汤","有脓"], "有脓当下", "方后"⟩,
  ⟨q2766, ["大黄牡丹汤","无脓"], "当下血", "方后"⟩,
  ⟨q2768, ["寸口浮微涩"], "法当亡血或汗出", "问辞"⟩,
  ⟨q2768, ["寸口浮微涩","不汗","身有疮","刀斧所伤"], "亡血故也", "答辞"⟩,
  ⟨q2770, ["金疮"], "王不留行散", "正文"⟩,
  ⟨q2773, ["王不留行散","小疮"], "即粉之", "方后"⟩,
  ⟨q2773, ["王不留行散","大疮"], "但服之", "方后"⟩,
  ⟨q2773, ["王不留行散","产后"], "亦可服", "方后"⟩,
  ⟨q2773, ["王不留行散","风寒"], "桑东根勿取", "方后"⟩,
  ⟨q2776, ["排脓散"], "日一服", "方后"⟩,
  ⟨q2779, ["排脓汤"], "日再服", "方后"⟩,
  ⟨q2781, ["浸淫疮","从口向四肢"], "可治", "正文"⟩,
  ⟨q2781, ["浸淫疮","从四肢入口"], "不可治", "正文"⟩,
  ⟨q2783, ["浸淫疮"], "黄连粉主之", "正文"⟩,
  ⟨q2783, ["黄连粉"], "方未见", "括注"⟩]

def casesToCompare : List Context := [
  ["痈肿","手掩肿上"],
  ["痈肿","手掩肿上","局部不热"],
  ["痈肿","手掩肿上","局部热"],
  ["肠痈","脉迟紧","近承读"],
  ["肠痈","脉迟紧","统承读"],
  ["浸淫疮","从口向四肢"],
  ["浸淫疮","从四肢入口"],
  ["黄连粉"]]

theorem compatible : ∀ b ∈ branches, Applies b b.needs := fun b _ => witness b
theorem per_branch : branches.all test = true := all_tests branches

theorem comparisons :
    casesToCompare.map (fun x => (select branches x).map (·.conclusion)) =
    [[],
     ["无脓"],
     ["有脓"],
     ["少腹肿痞，按痛如淋，小便自调，时热自汗复恶寒","脓未成，可下，当有血"],
     ["少腹肿痞，按痛如淋，小便自调，时热自汗复恶寒","脓未成，可下，当有血","大黄牡丹汤"],
     ["可治","黄连粉主之"],
     ["不可治","黄连粉主之"],
     ["方未见"]] := by decide


/-- 存世的组成记录和假设中真实的味数分开，空缺不记成零味。 -/
structure Prescription where
  name : String
  listed : Option Context
  size : Nat

def recorded : Option Context := none

def Entry (p : Prescription) :=
  p.name = "黄连粉" ∧ p.listed = recorded ∧ 0 < p.size

theorem possible (n : Nat) : Entry ⟨"黄连粉",none,n+1⟩ :=
  ⟨rfl,rfl,Nat.succ_pos n⟩

theorem unrecorded (p : Prescription) (h : Entry p) : ∀ xs, p.listed ≠ some xs := by
  intro xs
  rw [h.2.1]
  simp [recorded]

theorem unknown_size :
    ∃ p q, Entry p ∧ Entry q ∧ p.name = q.name ∧ p.listed = q.listed ∧ p.size ≠ q.size :=
  ⟨_,_,possible 0, possible 1, rfl, rfl, by decide⟩

def catalog := Json.obj [("原词",.str "黃連粉"),("显示名",.str "黄连粉"),
  ("组成",.optional .strings recorded),
  ("味数",.null),("所据",.str "方未见")]

def evidence : List Quote := [q2752, q2754, q2756, q2758, q2759, q2760, q2761, q2763, q2764, q2765, q2766, q2768, q2770, q2771, q2772, q2773, q2774, q2775, q2776, q2777, q2778, q2779, q2781, q2783]
def readings : List String := ["〔18.2〕手掩局部热与〔18.3〕身无热分开。〔18.4〕方名近承洪数或统承肠痈两读并存，方后所下与正文可否下不合并。","排脓散、排脓汤仅记方后，不补所主。〔18.7〕预后和〔18.8〕方名可同时查到，不自动解除不可治判断。","各支独立检验明文条件，未记不等于否定。表中预后和方治只表示本段文献判断。"]

def findings : List Finding := [
  { id := "JG18.branches", question := "〔18.1–18.8〕局部冷热、肠痈脓成与浸淫疮流向应怎样分开？"
    evidence := evidence, premises := readings
    result := "局部未记冷热时不能判无脓。肠痈迟紧与洪数分属脓未成和已成，改变方名所承不改变原禁令。浸淫疮互换流向改变预后。"
    status := .proved
    proofs := [``compatible, ``per_branch, ``comparisons, ``exact_select, ``exact_support, ``withdraw, ``possible, ``unrecorded]
    data := report branches casesToCompare },
  { id := "JG18.contrast", question := "〔18.8〕方名能否确定黄连粉药物组成或味数？"
    evidence := [q2783], premises := readings
    result := "有方名而无组成记录。假设一味和两味可同样符合缺载条件，均不作原方。组成和味数在导出中保持未知。"
    status := .insufficient
    proofs := [``compatible, ``comparisons, ``possible, ``unrecorded, ``unknown_size]
    data := catalog }]

end MedicalHarness.Studies.JG18
