import MedicalHarness.Research
import MedicalHarness.Prevention

namespace MedicalHarness.Studies.JG01A
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Prevention

/-- “此法”近指治肝补脾诸味，远指还包括首段实脾。只比较明确肝虚或肝实者。 -/
structure Reading (broad deficient : Bool) (h : History Bool) (j : JinAdvice)
    (flavors : Prop) : Prop where
  first : Jingui h true 1 j
  near : flavors ↔ deficient = true
  far : broad = true → deficient = false → ¬j.fortify

theorem compatible :
    Reading false false liverOnly ordinary False ∧
    Reading true true liverOnly ordinary True ∧
    Reading true false liverOnly withhold False :=
  ⟨⟨jingui_model.1.1, by simp, by simp⟩, ⟨jingui_model.1.1, by simp, by simp⟩,
   ⟨jingui_model.2.1, by simp, fun _ _ => id⟩⟩

theorem scope_conflict {h j p} (r : Reading true false h j p) (ne : ¬Exception j) : False :=
  r.far rfl rfl (r.first.2.1 ne)

theorem narrow_preserves :
    Reading false false liverOnly ordinary False ∧ ¬Exception ordinary ∧ ordinary.fortify :=
  ⟨compatible.1, jingui_model.1.2⟩

theorem forecast_open_jin :
    (Reading false false liverOnly ordinary False ∧ ¬liverOnly.ill true .spleen 2) ∧
    (Reading false false laterEntry ordinary False ∧ laterEntry.ill true .spleen 2) :=
  ⟨⟨compatible.1, forecast_open.1.2.2⟩,
    ⟨⟨⟨forecast_open.2.1.1, jingui_model.1.1.2⟩, by simp, by simp⟩, forecast_open.2.2.2⟩⟩

/-- 五段“则”各按充分条件。脾能伤肾不等同于肾气已经微弱。 -/
structure Sequence (weak blocked fire lung metal liver : Prop) : Prop where
  kidney : weak → blocked
  water : blocked → fire
  heart : fire → lung
  injury : lung → metal
  arrest : metal → liver

theorem chain_models :
    Sequence True True True True True True ∧ Sequence False False False False False False :=
  ⟨⟨id,id,id,id,id⟩, ⟨id,id,id,id,id⟩⟩

theorem from_kidney {w b f l m v} (r : Sequence w b f l m v) (hw : w) : v :=
  r.arrest (r.injury (r.heart (r.water (r.kidney hw))))

def instructions := [("補","酸","肝"), ("助","焦苦","心"), ("益","甘","脾")]

def readings := Json.array (instructions.map fun (verb,taste,site) =>
  Json.obj [("verb", .str verb), ("taste", .str taste), ("enters", .str site)])

def textFirst : Quote := ⟨"JG01A",1502,"見肝之病，知肝傳脾，當先實脾，四季脾旺不受邪，即勿補之"⟩
def textLater : Quote := ⟨"JG01A",1503,"此治肝補脾之要妙也。肝虛則用此法，實則不在用之。"⟩
def assumptions := ["沿用首段见肝病、预见传脾且例外之外须实脾的读法。四季、脾旺、不受邪合取才触发勿补。","肝虚用法，肝实不用。限明确虚实，实脾与补脾分开。"]

def findings : List Finding := [
  { id := "JG01A.near", question := "肝实且无例外时，近指读法能否同时保留实脾和不用此法？"
    evidence := [textFirst, ⟨"JG01A",1503,"補用酸，助用焦苦，益用甘味之藥調之。酸入肝，焦苦入心，甘入脾。"⟩, textLater]
    premises := assumptions ++ ["此法只指近句诸味。"]
    result := "可以。常例模型仍实脾而不用近句之法。中工的行为不作为上工前提。"
    status := .proved, proofs := [``compatible, ``narrow_preserves], data := readings }
  , { id := "JG01A.far", question := "此法兼指先实脾时，肝实又无例外能否保持首段要求？"
      evidence := [textFirst,textLater], premises := assumptions ++ ["将不用此法也施于先实脾，同时保留首段一般要求。"]
      result := "肝实且无例外时既要求实脾又排除实脾。肝虚常例和肝实遇例外各有相容模型。"
      status := .conflict, proofs := [``compatible, ``scope_conflict], data := readings }
  , { id := "JG01A.forecast", question := "预见传脾能否确定下一时刻已经传脾？"
      evidence := [textFirst], premises := assumptions ++ ["固定同一近指读法、常例建议和肝实背景，只改变下一时刻是否及脾。"]
      result := "两种病程都满足前提，预见不能确定实际传变。"
      status := .insufficient, proofs := [``compatible, ``forecast_open_jin], data := .obj [("seen",.num 1),("forecast",.num 2)] }
  , { id := "JG01A.sequence", question := "从肾气微弱沿五段条件可推到何处？"
      evidence := [⟨"JG01A",1503,"脾能傷腎，腎氣微弱則水不行，水不行則心火氣盛，心火氣盛則傷肺，肺被傷則金氣不行，金氣不行則肝氣盛，故實脾則肝自愈"⟩,⟨"JG01A",1504,"補不足，損有餘"⟩]
      premises := ["各则句按同一病程单向充分条件，伤肺接肺被伤。肾气微弱另给。"]
      result := "可推至肝气盛。能伤不作已伤，肝气盛与自愈也未等同。文末引经按戒虚虚、实实读，余脏参照其原则，未给出的具体操作不类推。"
      status := .proved, proofs := [``chain_models, ``from_kidney], data := .strings ["肾气微弱","水不行","心火气盛","肺被伤","金气不行","肝气盛"] }
]

end MedicalHarness.Studies.JG01A
