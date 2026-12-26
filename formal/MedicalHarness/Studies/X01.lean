import MedicalHarness.Research
import MedicalHarness.Studies.JG01A
import MedicalHarness.Studies.NJ77

namespace MedicalHarness.Studies.X01
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Export.Json
open MedicalHarness.Prevention

/-- 比较近句法与前段建议的适用范围。肝虚、肝实只取两种指定情形。
    这里的假值表示本读法不给出要求，不推成禁止。 -/
def indicated (wide deficient exception : Bool) : Bool :=
  !exception && (!wide || deficient)

def localMethod (deficient : Bool) := deficient

def meets (j : JinAdvice) (wide deficient exception : Bool) : Prop :=
  (MedicalHarness.Prevention.Exception j ↔ exception = true) ∧
  (j.fortify ↔ indicated wide deficient exception = true) ∧
  (MedicalHarness.Prevention.Exception j → ¬j.supplement)

def advice (w d e : Bool) : JinAdvice :=
  ⟨True, True, e = true, fun a => a = fortifySpleen ∧ indicated w d e = true⟩

theorem compatible (w d e : Bool) :
    Nanjing liverOnly true 1 nan ∧ LiverCase liverOnly true 1 ∧ meets (advice w d e) w d e := by
  refine ⟨nanjing_model, liver_example, ⟨fun h => h.2.2, fun h => ⟨trivial,trivial,h⟩⟩,
    ⟨fun h => h.2, fun h => ⟨rfl,h⟩⟩, ?_⟩
  exact fun _ h => (by decide : supplementSpleen ≠ fortifySpleen) h.1

theorem indication_iff (j : JinAdvice) (w d e : Bool) (h : meets j w d e) :
    j.fortify ↔ e = false ∧ (w = false ∨ d = true) := by
  rw [h.2.1]
  cases w <;> cases d <;> cases e <;> decide

theorem reading_difference (w d e : Bool) :
    indicated false d e ≠ indicated w d e ↔ w = true ∧ d = false ∧ e = false := by
  cases w <;> cases d <;> cases e <;> decide

theorem broad_blocks_transfer {j : JinAdvice} (m : meets j true false false)
    (transfer : nan.fortifyQi → j.fortify) : False := by
  have h := m.2.1.mp (transfer nanjing_model.2.1)
  cases h

/-- 保留前段要求时，近指可转用；肝实远指即便不转用也会冲突。 -/
theorem fixed_first :
    (Nanjing liverOnly true 1 nan ∧ JG01A.Reading false false liverOnly ordinary False ∧
      (nan.fortifyQi → ordinary.fortify)) ∧
    ¬∃ j p, JG01A.Reading true false liverOnly j p ∧ ¬MedicalHarness.Prevention.Exception j :=
  ⟨⟨NJ77.compatible.1,JG01A.narrow_preserves.1,fun _ => JG01A.narrow_preserves.2.2⟩,
    fun ⟨_,_,r,ne⟩ => JG01A.scope_conflict r ne⟩

def trials := rows ([false,true].flatMap fun w => [false,true].flatMap fun d =>
  [false,true].map fun e => obj [("extends_to_advice",flag w),("liver_deficient",flag d),
    ("exception",flag e),("near_method",flag (localMethod d)),
    ("earlier_advice",flag (indicated w d e))])

def findings : List Finding := [
  ⟨"X01.reference", "“此法”回指范围何时改变先实脾的要求？",
    [⟨"NJ77",422,"故先實其脾氣"⟩,⟨"JG01A",1502,"當先實脾，四季脾旺不受邪，即勿補之"⟩,
      ⟨"JG01A",1503,"此治肝補脾之要妙也。肝虛則用此法，實則不在用之"⟩],
    ["已见肝病且预期传脾。只比较肝虚、肝实两例。","近句治法按肝虚适用。宽读还把这一限制加到前段建议。","前段建议采用排除脾旺例外的读法。无要求不等于禁令。"],
    "只有肝实且例外不成立时，宽读才取消近读下的先实脾要求。此时无条件转用七十七难的建议会冲突。据《金匮要略浅注》《金匮要略心典》采用近指调补助益，远指保留作对照。",
    .proved,[``compatible,``indication_iff,``reading_difference,``broad_blocks_transfer], trials⟩,
  ⟨"X01.fixed","保留前段原要求，另加肝实时不用实脾，会怎样？",
    [⟨"NJ77",422,"先實其脾氣"⟩,JG01A.textFirst,JG01A.textLater],
    ["采用金匮单书读法，例外之外仍要求实脾。","肝实，且不在例外内。另加此法回指前段并禁止实脾。"],
    "近指时有可转用七十七难建议的模型。远指时即使不转用也矛盾。上题的相容模型另行缩限了前段要求。",
    .conflict,[``fixed_first],obj [("retain_first",flag true),("exception",flag false)]⟩,
  ⟨"X01.transfer","脾旺例外中仍跨书转用且将实推成补，能否相容？",
    [⟨"NJ77",422,"先實其脾氣"⟩,⟨"JG01A",1502,"四季脾旺不受邪，即勿補之"⟩],
    ["旧题的同人同病时点。四季适用、脾旺、不受邪同时成立。","额外要求实脾气推出实脾、实脾推出补脾。"],
    "两项对应与例外冲突。限制跨书转用范围或区分实与补，各有相容见证。缺四季条件时另有允许补的模型。",
    .conflict,[``scoped_same_action_model,``different_actions_model,``linked_conflict,``season_matters],
    obj [("verbs",strings [fortifySpleenQi.verb,fortifySpleen.verb,supplementSpleen.verb]),
      ("qualifier",optional str fortifySpleenQi.qualifier)]⟩]

end MedicalHarness.Studies.X01
