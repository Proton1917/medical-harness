import MedicalHarness.Research
import MedicalHarness.Prevention

namespace MedicalHarness.Studies.NJ77
open MedicalHarness.Research MedicalHarness.Export
open MedicalHarness.Prevention

/-- 预见传变是医者的判断。病程的其他字段可以完全相同。 -/
def middle (h : History Bool) : History Bool :=
  { h with expects := fun _ _ _ _ _ => False }

def treatsLiver (o : Organ) := o = .liver

def MiddleCase (h : History Bool) (care : Organ → Prop) :=
  h.ill true .liver 1 ∧ (¬ ∃ j, 1 < j ∧ h.expects true .liver .spleen 1 j) ∧
  care .liver ∧ ∀ o, care o → o = .liver

theorem same_patient (h : History Bool) (n : NanAdvice) (book : Nanjing h true 1 n) :
    MiddleCase (middle h) treatsLiver ∧ (middle h).ill = h.ill ∧
    (middle h).enters = h.enters :=
  ⟨⟨book.1.1, fun ⟨_, _, no⟩ => no, rfl, fun _ e => e⟩, rfl, rfl⟩

theorem compatible :
    Nanjing liverOnly true 1 nan ∧ MiddleCase (middle liverOnly) treatsLiver :=
  ⟨nanjing_model, (same_patient _ _ nanjing_model).1⟩

theorem contrast {h : History Bool} {care : Organ → Prop} (m : MiddleCase h care) :
    ¬care .spleen ∧ ¬LiverCase h true 1 ∧ ¬Pending h 1 .whole := by
  refine ⟨fun c => ?_, fun lc => m.2.1 lc.2, fun p => p _ _ m.1⟩
  cases m.2.2.2 _ c

theorem both_futures :
    (Nanjing liverOnly true 1 nan ∧ MiddleCase (middle liverOnly) treatsLiver ∧
     Pending liverOnly 1 (.incoming true .spleen) ∧ ¬liverOnly.ill true .spleen 2) ∧
    (Nanjing laterEntry true 1 nan ∧ MiddleCase (middle laterEntry) treatsLiver ∧
     Pending laterEntry 1 (.incoming true .spleen) ∧ laterEntry.ill true .spleen 2) ∧
    liverOnly.expects = laterEntry.expects :=
  ⟨⟨forecast_open.1.1, compatible.2, forecast_open.1.2⟩,
    ⟨forecast_open.2.1, (same_patient _ _ forecast_open.2.1).1, forecast_open.2.2⟩, rfl⟩

def course (later : Bool) := if later then laterEntry else liverOnly

theorem encoded (b : Bool) :
    Nanjing (course b) true 1 nan ∧ MiddleCase (middle (course b)) treatsLiver ∧
    Pending (course b) 1 (.incoming true .spleen) ∧
    ((course b).ill true .spleen 2 ↔ b = true) := by
  cases b
  · obtain ⟨u,m,p,no⟩ := both_futures.1
    exact ⟨u,m,p,fun h => (no h).elim,fun h => by cases h⟩
  · obtain ⟨u,m,p,yes⟩ := both_futures.2.1
    exact ⟨u,m,p,fun _ => rfl,fun _ => yes⟩

def comparison := Json.array ([false, true].map fun later =>
  Json.obj [("已见肝病时点", .num 1), ("预期及脾时点", .num 2),
    ("上工原词", .str fortifySpleenQi.verb), ("上工限定", .optional .str fortifySpleenQi.qualifier),
    ("上工建议", .str "先实其脾气"), ("中工所治", .str "肝"), ("时点二本病及脾", .flag later)])

def findings : List Finding := [
  { id := "NJ77.contrast"
    question := "七十七难中上工、中工所见相同，判断和所治如何区分？"
    evidence := [⟨"NJ77", 421, "七十七難曰：經言上工治未病，中工治已病者，何謂也？"⟩,
      ⟨"NJ77", 422, "然，所謂治未病者，見肝之病，則知肝當傳之與脾，故先實其脾氣，無令得受肝之邪，故曰治未病焉。中工治已病者（或作「中工者」。），見肝之病，不曉相傳，但一心治肝，故曰治已病也。"⟩]
    premises := ["经言提出对照，答辞限定于见肝病的例子。","中工异文省去“治已病”，句末和但一心治肝仍在。两读均把不晓相传限于本例。","两位医者共用病程，预期按各人分别记录。"]
    result := "中工所治限肝，不能同时满足上工的预期条件。两者当下均已有肝病，全身无病读法与此相冲突。"
    status := .proved
    proofs := [``compatible, ``same_patient, ``contrast, ``nanjing_whole_conflict]
    data := comparison },
  { id := "NJ77.forecast"
    question := "七十七难的先实其脾气能否保证本病后来未传脾？"
    evidence := [⟨"NJ77", 421, "七十七難曰：經言上工治未病，中工治已病者，何謂也？"⟩,
      ⟨"NJ77", 422, "見肝之病，則知肝當傳之與脾，故先實其脾氣，無令得受肝之邪"⟩]
    premises := ["在时点一预见时点二可能传脾，本病此前尚未及脾。","无令得受指防治目的，另记实际病程。"]
    result := "同一预期、所见和建议下，时点二本病及脾与未及脾均相容。由防治目的无法判定结果。"
    status := .insufficient
    proofs := [``compatible, ``both_futures, ``forecast_open, ``encoded]
    data := comparison }]

end MedicalHarness.Studies.NJ77
