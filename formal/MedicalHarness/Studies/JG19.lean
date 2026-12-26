import MedicalHarness.Research
import MedicalHarness.Studies.JGCore

namespace MedicalHarness.Studies.JG19
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.JGCore

def q2785 : Quote := ⟨"JG19", 2785, "趺蹶手指臂腫轉筋陰狐疝蚘蟲病脈證治第十九"⟩
def q2787 : Quote := ⟨"JG19", 2787, "〔19.1〕師曰：病趺蹶，其人但能前，不能卻，刺腨入二寸，此太陽經傷也。"⟩
def q2789 : Quote := ⟨"JG19", 2789, "〔19.2〕病人常以手指臂腫動，此人身體瞤瞤者，藜蘆甘草湯主之。"⟩
def q2790 : Quote := ⟨"JG19", 2790, "藜蘆甘草湯方：（未見）"⟩
def q2792 : Quote := ⟨"JG19", 2792, "〔19.3〕轉筋之為病，其人臂腳直，脈上下行，微弦。轉筋入腹者，雞屎白散主之。"⟩
def q2793 : Quote := ⟨"JG19", 2793, "雞矢白散方："⟩
def q2794 : Quote := ⟨"JG19", 2794, "雞矢白"⟩
def q2795 : Quote := ⟨"JG19", 2795, "右一味，為散，取方寸匕，以水六合，和，溫服。"⟩
def q2797 : Quote := ⟨"JG19", 2797, "〔19.4〕陰狐疝氣者，偏有小大，時時上下，蜘蛛散主之。"⟩
def q2798 : Quote := ⟨"JG19", 2798, "蜘蛛散方："⟩
def q2799 : Quote := ⟨"JG19", 2799, "蜘蛛（十四枚，熬焦）　桂枝（半兩）"⟩
def q2800 : Quote := ⟨"JG19", 2800, "右二味，為散，取八分一匕，飲和服，日再服。蜜丸亦可。"⟩
def q2802 : Quote := ⟨"JG19", 2802, "〔19.5〕問曰：病腹痛有蟲，其脈何以別之？師曰：腹中痛，其脈當沉，若弦，反洪大，故有蚘蟲。"⟩
def q2804 : Quote := ⟨"JG19", 2804, "〔19.6〕蚘蟲之為病，令人吐涎，心痛，發作有時，毒藥不止，甘草粉蜜湯主之。"⟩
def q2805 : Quote := ⟨"JG19", 2805, "甘草粉蜜湯方："⟩
def q2806 : Quote := ⟨"JG19", 2806, "甘草（二兩）　粉（一兩）　蜜（四兩）"⟩
def q2807 : Quote := ⟨"JG19", 2807, "右三味，以水三升，先煮甘草，取二升，去滓，內粉、蜜，攪令和，煎如薄粥，溫服一升，差即止。"⟩
def q2809 : Quote := ⟨"JG19", 2809, "〔19.7〕蚘厥者，當吐蚘，令病者靜而復時煩，此為臟寒，蚘上入膈，故煩，須臾復止，得食而嘔，又煩者，蚘聞食臭出，其人當自吐蚘。"⟩
def q2811 : Quote := ⟨"JG19", 2811, "〔19.8〕蚘厥者，烏梅丸主之。"⟩
def q2812 : Quote := ⟨"JG19", 2812, "烏梅丸方："⟩
def q2813 : Quote := ⟨"JG19", 2813, "烏梅（三百個）　細辛（六兩）　乾薑（十兩）　黃連（一斤）　當歸（四兩）　附子（六兩，炮）　川椒（四兩，去汗）　桂枝（六兩）　人參（六兩）　黃柏（六兩）"⟩
def q2814 : Quote := ⟨"JG19", 2814, "右十味，異搗篩，合治之，以苦酒漬烏梅一宿，去核，蒸之五升米下，飯熟搗成泥，和藥令相得，內臼中，與蜜杵二千下，丸如梧子大。先食飲服十丸，日三服，稍加至二十丸。禁生冷滑臭等食。"⟩

def branches : List Branch := [
  ⟨q2787, ["趺蹶","但能前","不能却"], "太阳经伤，刺腨入二寸", "正文"⟩,
  ⟨q2789, ["常以手指臂肿动","身体瞤瞤"], "藜芦甘草汤", "正文"⟩,
  ⟨q2790, ["藜芦甘草汤"], "方未见", "方题"⟩,
  ⟨q2792, ["转筋"], "臂脚直，脉上下行而微弦", "正文"⟩,
  ⟨q2792, ["转筋","入腹"], "鸡屎白散", "正文"⟩,
  ⟨q2793, ["紧接转筋的方题"], "鸡矢白散", "方题"⟩,
  ⟨q2797, ["阴狐疝气","偏有小大","时时上下"], "蜘蛛散", "正文"⟩,
  ⟨q2800, ["蜘蛛散"], "蜜丸亦可", "方后"⟩,
  ⟨q2802, ["腹中痛"], "当沉或弦", "正文"⟩,
  ⟨q2802, ["腹中痛","脉反洪大"], "有蛔虫", "正文"⟩,
  ⟨q2804, ["蛔虫病","吐涎","心痛","发作有时","毒药不止"], "甘草粉蜜汤", "正文"⟩,
  ⟨q2807, ["甘草粉蜜汤","差"], "即止", "方后"⟩,
  ⟨q2809, ["蛔厥"], "当吐蛔，静而复时烦，属脏寒", "正文"⟩,
  ⟨q2809, ["蛔厥","蛔上入膈"], "烦，须臾复止", "正文"⟩,
  ⟨q2809, ["蛔厥","得食而呕","又烦"], "蛔闻食臭出，当自吐蛔", "正文"⟩,
  ⟨q2811, ["蛔厥"], "乌梅丸主之", "正文"⟩,
  ⟨q2814, ["本篇乌梅丸"], "先食十丸，日三服，稍加至二十丸，禁生冷滑臭等食", "方后"⟩]

def casesToCompare : List Context := [
  ["转筋"],
  ["转筋","入腹"],
  ["腹中痛"],
  ["腹中痛","脉反洪大"],
  ["蛔厥"],
  ["蛔厥","得食而呕","又烦"],
  ["乌梅丸"],
  ["藜芦甘草汤"]]

theorem compatible : ∀ b ∈ branches, Applies b b.needs := fun b _ => witness b
theorem per_branch : branches.all test = true := all_tests branches

theorem comparisons :
    casesToCompare.map (fun x => (select branches x).map (·.conclusion)) =
    [["臂脚直，脉上下行而微弦"],
     ["臂脚直，脉上下行而微弦","鸡屎白散"],
     ["当沉或弦"],
     ["当沉或弦","有蛔虫"],
     ["当吐蛔，静而复时烦，属脏寒","乌梅丸主之"],
     ["当吐蛔，静而复时烦，属脏寒","蛔闻食臭出，当自吐蛔","乌梅丸主之"],
     [],
     ["方未见"]] := by decide


def ingredients := ["乌梅","细辛","干姜","黄连","当归","附子","川椒","桂枝","人参","黄柏"]
theorem ten : ingredients.Nodup ∧ ingredients.length = 10 := by decide

/-- 外篇的附加条件是可替换的假设，不写回本篇记录。 -/
structure Use where
  name : String
  prerequisites : Context

def here : Use := ⟨"乌梅丸",["蛔厥"]⟩
def another (x : String) : Use := ⟨"乌梅丸",["蛔厥", x]⟩

def fits (u : Use) (x : Context) := u.prerequisites ⊆ x
theorem different (k : String) (distinct : k ≠ "蛔厥") :
    (another k).name = here.name ∧ fits here ["蛔厥"] ∧
    ¬fits (another k) ["蛔厥"] ∧ fits (another k) ["蛔厥",k] := by
  simp [fits, here, another, distinct]

theorem cannot_copy :
    ¬∀ a b : Use, a.name = b.name → ∀ facts, fits a facts → fits b facts := by
  intro h
  obtain ⟨same,ok,no,_⟩ := different "附加条件" (by decide)
  exact no (h here _ same.symm _ ok)

def names := Json.obj [("原词",.str "烏梅丸"),("显示名",.str here.name),
  ("本条所需",.strings here.prerequisites), ("正文方中十味",.strings ingredients),
  ("同名对照所需（假设）",.strings (another "附加条件").prerequisites)]

def evidence : List Quote := [q2785, q2787, q2789, q2790, q2792, q2793, q2794, q2795, q2797, q2798, q2799, q2800, q2802, q2804, q2805, q2806, q2807, q2809, q2811, q2812, q2813, q2814]
def readings : List String := ["臂脚与入腹分开。鸡屎白散与鸡矢白散按相邻方题关联，原字分别保留。蚘显示为蛔。","〔19.5〕当沉若弦暂读沉或弦，反见洪大才触发该例。〔19.7〕以静、复烦、须臾止、得食又烦分时。","同名只关联方名，不合并使用条件。反例的附加条件是形式化变量，未假定任何别篇的具体条文。","各支独立检验明文条件，未记不等于否定。表中预后和方治只表示本段文献判断。"]

def findings : List Finding := [
  { id := "JG19.branches", question := "〔19.1–19.8〕转筋是否入腹、腹痛反见洪大与蛔厥如何分开？"
    evidence := evidence, premises := readings
    result := "转筋加上入腹才得本条方名。腹痛反见洪大与蛔厥分支各异。藜芦甘草汤方未见，乌梅丸则可核对本篇十味。"
    status := .proved
    proofs := [``compatible, ``per_branch, ``comparisons, ``exact_select, ``exact_support, ``withdraw, ``ten, ``different]
    data := report branches casesToCompare },
  { id := "JG19.contrast", question := "〔19.8〕能否只凭同名乌梅丸移入另一处全部使用条件？"
    evidence := [q2811, q2812, q2813, q2814], premises := readings
    result := "同名且另一处多一个条件时，只记蛔厥已满足本条，却不满足多条件的假设记录。方名相同不支持条件等价。"
    status := .refuted
    proofs := [``compatible, ``comparisons, ``ten, ``different, ``cannot_copy]
    data := names }]

end MedicalHarness.Studies.JG19
