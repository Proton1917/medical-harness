import MedicalHarness.Studies.JGMoreNotes
import MedicalHarness.Studies.JG18
import MedicalHarness.Studies.JG19
import MedicalHarness.Studies.JG23

/-! 《金匮要略》方文的同名对照、缺载边界与原有表之间的核验。 -/
namespace MedicalHarness.Studies.JGMore
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.JGCore
open SHFormula (Drug)

def namedAt (fs : List Form) (line : Nat) : List String :=
  ((localList fs line).getD []).map Drug.raw

def wordingAt (fs : List Form) (line : Nat) (herb : String) : Option String := do
  let ds ← localList fs line
  let d ← ds.find? fun d => d.raw == herb
  pure d.wording

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1200000 in
theorem size :
    catalogue.length = 215 ∧ (catalogue.map (·.drugs.length)).sum = 943 ∧
    catalogue.countP (·.stated.isSome) = 195 ∧
    catalogue.countP (·.splitCount.isSome) = 9 ∧
    pointers.length = 106 := by decide

set_option maxRecDepth 5000 in
theorem allCompared : catalogue.all Form.consistent = true := by decide

theorem everyCount (f : Form) (hf : f ∈ catalogue) (n : Nat) (h : f.stated = some n) :
    f.drugs.length = n := by
  have ok := List.all_eq_true.mp allCompared f hf
  simp [Form.consistent, Form.matched, h, SHFormula.counts, Form.compare] at ok
  exact ok.1.1

/-- 以上文越婢汤作底，试读“于内加白术”为仅加一名。
此假设约束其余各味的原载文字，不推出另一附方的方后限制。 -/
def commonNames := ["麻黃", "石膏", "生薑", "甘草", "大棗"]
def plusShu := namedAt formsJG14B 2409 ++ ["白朮"]
def appendix := namedAt formsJG05 1787

theorem candidates :
    namedAt formsJG14B 2409 = commonNames ∧
    appendix = ["麻黃", "石膏", "生薑", "甘草", "白朮", "大棗"] ∧
    plusShu.Perm appendix := by
  refine ⟨rfl, rfl, ?_⟩
  change List.Perm ["麻黃", "石膏", "生薑", "甘草", "大棗", "白朮"]
    ["麻黃", "石膏", "生薑", "甘草", "白朮", "大棗"]
  exact .cons _ (.cons _ (.cons _ (.cons _ (.swap _ _ _))))

def Preserves (label : String → Option String) :=
  ∀ name ∈ commonNames, label name = wordingAt formsJG14B 2409 name

theorem preservationFits : Preserves (wordingAt formsJG14B 2409) := fun _ _ => rfl

theorem gingerDifference (label : String → Option String) (h : Preserves label) :
    label "生薑" ≠ wordingAt formsJG05 1787 "生薑" := by
  rw [h "生薑" (by decide)]
  decide

theorem literalDifference :
    wordingAt formsJG14B 2409 "生薑" = some "生薑（三兩）" ∧
    wordingAt formsJG05 1787 "生薑" = some "生薑（二兩）" := by decide

/-- 同名且名录文字相同，方后文本仍分属不同位置。 -/
def listed (fs : List Form) (n : Nat) :=
  (localList fs n).map (·.map Drug.wording)
def post (fs : List Form) (n : Nat) :=
  ((fs.find? (fun f => f.heading.line == n)).bind Form.tailText).map Quote.fragment

set_option maxRecDepth 4000 in
theorem guizhi :
    (formsJG10[10]?.map Form.title) = some "桂枝湯" ∧
    (formsJG17B[0]?.map Form.title) = some "桂枝湯" ∧
    listed formsJG10 2085 = listed formsJG17B 2699 ∧
    post formsJG10 2085 ≠ post formsJG17B 2699 := by decide

theorem wulingOriginal : namedAt formsJG12B 2266 = JG12B.names := by decide

theorem plumOriginal : namedAt formsJG19 2812 =
    ["烏梅","細辛","乾薑","黃連","當歸","附子","川椒","桂枝","人參","黃柏"] := by decide

#guard (localList formsJG19 2812).map (·.map Drug.display) == some JG19.ingredients

set_option maxRecDepth 3000 in
theorem missingAtSource :
    (localList formsJG18 2783).map (·.map Drug.raw) = JG18.recorded ∧
    localList formsJG19 2790 = none ∧ localList formsJG14B 2428 = none ∧
    localList formsJG20 2825 = none ∧ localList formsJG20 2827 = none ∧
    localList formsJG22 2947 = none := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem unknownIsNotEmpty {α : Type} (missing : Option (List α)) (h : missing = none) :
    ∀ xs, missing ≠ some xs := by simp [h]

/-- 同一原文中条件加文的数目和基本名录分开核对。 -/
def extra (loss continuing : Bool) : List String :=
  if loss && continuing then ["地黃", "阿膠"] else []

theorem addendumFits : (namedAt formsJG21 2905 ++ extra true true).length = 8 ∧
    (namedAt formsJG21 2905).length = 6 := by decide

theorem addendumOnly (loss continuing : Bool) :
    (namedAt formsJG21 2905 ++ extra loss continuing).length = 8 ↔
      loss = true ∧ continuing = true := by
  cases loss <;> cases continuing <;> decide

def refsFrom (lines : List Nat) : List Quote :=
  (pointers.filter fun r => lines.contains r.source.line).map Pointer.source

def textOf (fs : List Form) (line : Nat) :=
  (fs.filter (·.heading.line == line)).flatMap Form.sources

def findings : List Finding := chapters ++ [
  { id := "JG05.sameName"
    question := "脚气附方越婢加术汤和水气篇加术读法的药名、用量原字能否同时吻合？"
    evidence := textOf formsJG05 1787 ++ textOf formsJG14B 2409 ++ refsFrom [2419]
    premises := ["方见上暂指水气篇越婢汤。于内加白术只加一名，其余五名及量词原样保留。药名比较允许次序不同。",
      "将这条加文与脚气附方对读，不断定原作者采用哪个底方。"]
    result := "六个药名可一一配对。保留上方原字时生姜为三两，脚气附方为二两，故在这个前提下不能逐味同量。"
    status := .refuted
    proofs := [``candidates, ``preservationFits, ``gingerDifference, ``literalDifference]
    data := Json.obj [("added", .strings plusShu), ("appendix", .strings appendix),
      ("baseGinger", .optional Json.str (wordingAt formsJG14B 2409 "生薑")),
      ("appendixGinger", .optional Json.str (wordingAt formsJG05 1787 "生薑"))] },
  { id := "JG17B.samePost"
    question := "两处桂枝汤同名且所列五味原字相同，能否据此认定方后文字也相同？"
    evidence := textOf formsJG10 2085 ++ textOf formsJG17B 2699
    premises := ["名录比较逐项保留原字和次序。方后文字另按所在篇比较。"]
    result := "两处药名与紧接的量词、夹注相同。下利篇桂枝汤另述汗出病瘥等条件，不能把这些字当作寒疝篇该方的原载文字。"
    status := .refuted
    proofs := [``compareJG10, ``compareJG17B, ``guizhi]
    data := Json.obj [("first",.optional Json.strings (listed formsJG10 2085)),
      ("second",.optional Json.strings (listed formsJG17B 2699))] },
  { id := "JG18.localSilence"
    question := "方未见、校者猜测及本处未列组成能否当成空方或已知组成？"
    evidence := refsFrom [2428,2783,2790,2825,2827,2947]
    premises := ["仅检查当前题名或所在条是否有独立名录。未见与未列在来源字段分开，猜测不产生名录。"]
    result := "黄连粉等六处均未检得当地名录。胶艾汤有名未列组成，胶姜汤有想是之语。上述缺项既不能断为零味，也不能由别处候选方补足。"
    status := .insufficient
    proofs := [``JG18.possible, ``JG18.unknown_size, ``referenceOnly, ``missingAtSource, ``unknownIsNotEmpty]
    data := Json.array <| (pointers.filter fun r =>
      [2428,2783,2790,2825,2827,2947].contains r.source.line).map Pointer.json },
  { id := "JG21.addendum"
    question := "内补当归建中汤原称六味，方后又称八味，两句可以同时成立吗？"
    evidence := textOf formsJG21 2905
    premises := ["按去血过多、崩伤内衄不止合读。仅检验该句另加地黄、阿胶的分支，其他加减和替代分开。"]
    result := "基本名录为六味。两项条件均有时按这一加文合成八味。八味不能作为不带条件的基本数。"
    status := .proved
    proofs := [``addendumFits, ``addendumOnly]
    data := Json.obj [("base", .strings (namedAt formsJG21 2905)), ("extra", .strings (extra true true))] },
  { id := "JG19.lists"
    question := "逐处计数能否保留乌梅丸旧表，并核对所有明载总数的独立名录？"
    evidence := textOf formsJG19 2812 ++ [⟨"JG00",1497,"除重複合二百六十二方"⟩]
    premises := ["按本编各篇方文表中的题下名录和分读计数，见各批原文和备选读法。五苓散直接取第十二篇药名及原量，乌梅丸显示名与第十九篇旧表逐项比较。",
      "四时加减另见第二十三篇四季表。末三篇叙述中散见的做法、又方段、回指和缺方不一律拆成独立名录。"]
    result := "表内 215 处名录共计 943 项，195 处有原载总数，按所列读法均吻合。20 处未写总数，9 处另保留备选计数。序文的去重二百六十二方是另一统计口径，本表不能据以验证该总数。"
    status := .proved
    proofs := [``JG12B.wuling_complete, ``wulingOriginal, ``JG19.ten, ``plumOriginal, ``JG23.seasonCounts, ``size, ``allCompared, ``everyCount, ``omission]
    data := Json.obj [("lists", .num catalogue.length), ("ingredients", .num (catalogue.map (·.drugs.length)).sum),
      ("alternatives", .array <| (catalogue.filter (·.splitCount.isSome)).map (fun f => .num f.heading.line)),
      ("unreported", .array <| (catalogue.filter (·.stated.isNone)).map (fun f => .num f.heading.line)),
      ("plumDisplay", .strings JG19.ingredients), ("seasonal", .array (JG23.seasonRows.map Json.strings))] }]

end MedicalHarness.Studies.JGMore
