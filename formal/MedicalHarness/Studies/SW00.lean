import MedicalHarness.Research

namespace MedicalHarness.Studies.SW00
open MedicalHarness.Research MedicalHarness.Export

inductive Level where
  | editorial | preface | cited | canon
  deriving DecidableEq

structure Assertion where
  source : Nat
  level : Level
  topic : String
  deriving DecidableEq

def opening : List Assertion := [
  ⟨7,.preface,"外有寒暑，内有喜怒"⟩, ⟨9,.editorial,"正谬误六千余字，增注义二千余条"⟩,
  ⟨9,.preface,"治身可以消患于未兆"⟩, ⟨15,.cited,"孔安国序所说三坟"⟩,
  ⟨15,.cited,"班固书目所引卷数"⟩, ⟨18,.editorial,"八十一篇二十四卷"⟩,
  ⟨19,.editorial,"所加字朱书"⟩]

def admitText (xs : List Assertion) := xs.filter (fun r => r.level == .canon)

theorem criterion {xs : List Assertion} {a : Assertion} :
    a ∈ admitText xs ↔ a ∈ xs ∧ a.level = .canon := by
  simp [admitText]

theorem separate : admitText opening = [] ∧
    (opening.filter (fun a => a.source == 9)).length = 2 ∧
    (opening.filter (fun a => a.level == .cited)).length = 2 := by decide

/-- 卷与篇分别计数。旧目九卷与王冰整理的卷数不共享变量。 -/
structure Bibliography where
  oldSW : Nat
  oldLS : Nat
  whole : Nat
  editedSW : Nat

def Reading (b : Bibliography) :=
  b.oldSW = 9 ∧ b.oldLS = 9 ∧ b.whole = b.oldSW + b.oldLS ∧ b.editedSW = 24

theorem coherent : ∃ b, Reading b := ⟨⟨9,9,18,24⟩, by unfold Reading; decide⟩
theorem changed {b} (h : Reading b) : b.whole = 18 ∧ b.oldSW ≠ b.editedSW := by
  obtain ⟨a,c,d,e⟩ := h
  omega

def layers := Json.array (opening.map fun a => Json.obj [
  ("行", Json.num a.source), ("判断", Json.str a.topic),
  ("层次", Json.str (match a.level with
    | .editorial => "校订" | .preface => "序中陈述" | .cited => "序中引述" | .canon => "经文"))])

def findings : List Finding := [
  { id := "SW00.layers"
    question := "两序的论病、校书和转引能直接作为经文规则吗？"
    evidence := [⟨"SW00", 1, "《黃帝內經》"⟩,
      ⟨"SW00", 3, "《素問》"⟩,
      ⟨"SW00", 5, "重廣補注黃帝內經素問序"⟩,
      ⟨"SW00", 7, "外有寒暑之相盪，內有喜怒之交侵"⟩,
      ⟨"SW00", 9, "正繆誤者六千餘字，增注義者二千餘條"⟩,
      ⟨"SW00", 9, "以之治身，可以消患於未兆"⟩,
      ⟨"SW00", 10, "國子博士臣高保衡、光祿卿直秘閣臣林億等謹上。"⟩,
      ⟨"SW00", 12, "重廣補註黃帝內經素問序"⟩,
      ⟨"SW00", 14, "啟玄子王冰撰"⟩,
      ⟨"SW00", 15, "孔安國序《尚書》曰"⟩,
      ⟨"SW00", 15, "班固《漢書》〈藝文志〉曰"⟩,
      ⟨"SW00", 18, "合八十一篇二十四卷"⟩,
      ⟨"SW00", 19, "凡所加字，皆朱書其文"⟩,
      ⟨"SW00", 20, "將仕郎守殿中丞孫兆重改誤"⟩,
      ⟨"SW00", 21, "朝奉郎守國子博士同校正醫書，上騎都尉賜緋魚袋，高保衡"⟩,
      ⟨"SW00", 22, "朝奉郎守尚書屯田郎中同校正醫書，騎都尉賜緋魚袋，孫奇"⟩,
      ⟨"SW00", 23, "朝散大夫守光祿卿，直秘閣判登聞檢院上護軍，林億"⟩]
    premises := ["按署名和引述边界判定七项记录的层次。",
      "仅取经文层作为经文证据，章名相近时沿用各自位置。"]
    result := "所抽七项均不入经文层。同一行中校订数量和治身评价分开。两序篇题的“注”“註”字形与署名均各存。"
    status := .proved
    proofs := [``criterion, ``separate]
    data := layers },
  { id := "SW00.volumes"
    question := "王冰所记卷数与序引旧目可以共用一个《素问》卷数吗？"
    evidence := [⟨"SW00", 15, "《黃帝內經》十八卷，《素問》即其經之九卷也，兼《靈樞》九卷，迺其數焉。"⟩,
      ⟨"SW00", 16, "今之奉行，惟八卷爾"⟩,
      ⟨"SW00", 18, "合八十一篇二十四卷"⟩]
    premises := ["据王冰序所引书目相加。",
      "当时奉行本、整理本和旧目分开，篇数不与卷数加总。"]
    result := "旧目合十八卷，其中素问九卷，与整理本二十四卷数值不同。未校定转引归属的历史真伪。"
    status := .refuted
    proofs := [``coherent, ``changed]
    data := Json.obj [("旧目合计", Json.num (9+9)), ("奉行", Json.num 8), ("整理", Json.num 24)] }]

end MedicalHarness.Studies.SW00

