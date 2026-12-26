import MedicalHarness.Research
import MedicalHarness.Studies.JG01A
import MedicalHarness.Studies.NJ77
import MedicalHarness.Studies.SW02
import MedicalHarness.Studies.LS55

namespace MedicalHarness.Studies.X02
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Export.Json
open MedicalHarness.Prevention

/-- 两名患者可在同一时点分别无病、已见肝病。 -/
def history (p : Bool) := if p then liverOnly else well

theorem separate_people :
    Suwen (history false) 1 (· = .whole) ∧ Lingshu ranks ∧
    UpperReading (history false) 1 ranks .whole ∧ Nanjing (history true) true 1 nan ∧
    Jingui (history true) true 1 ordinary :=
  ⟨suwen_model, LS55.sequence.1, lingshu_model.2, nanjing_model, jingui_model.1.1⟩

theorem earlier_whole :
    Pending liverOnly 0 .whole ∧ Nanjing liverOnly true 1 nan ∧
    ¬Pending liverOnly 1 .whole := by
  refine ⟨?_, NJ77.compatible.1, SW02.limitedTarget.2.1⟩
  rintro _ _ ⟨_,_,bad⟩
  cases bad

/-- 四书在同一病程、同一时点按“尚未受此病”相接。 -/
def joint (h : History Bool) :=
  Suwen h 1 (· = .incoming true .spleen) ∧ Lingshu ranks ∧
  UpperReading h 1 ranks (.incoming true .spleen) ∧
  Nanjing h true 1 nan ∧ Jingui h true 1 ordinary

theorem align {h : History Bool} (n : Nanjing h true 1 nan)
    (p : Pending h 1 (.incoming true .spleen)) : joint h := by
  refine ⟨⟨⟨_,rfl⟩,?_⟩, lingshu_model.1, fun _ => p, n,
    n.1, fun _ => .inl rfl, fun e => e.2.1.elim⟩
  rintro _ rfl
  exact p

theorem prediction_open :
    (joint liverOnly ∧ ¬liverOnly.ill true .spleen 2) ∧
    (joint laterEntry ∧ laterEntry.ill true .spleen 2) :=
  ⟨⟨align NJ77.both_futures.1.1 NJ77.both_futures.1.2.2.1,JG01A.forecast_open_jin.1.2⟩,
   ⟨align NJ77.both_futures.2.1.1 NJ77.both_futures.2.1.2.2.1,JG01A.forecast_open_jin.2.2⟩⟩

theorem actual_closes {h : History Bool} {t : Nat} (a : h.ill true .spleen t) :
    ¬Pending h t (.incoming true .spleen) := fun p => p t (Nat.le_refl _) a

theorem other_disease :
    joint otherIllness ∧ ¬Pending otherIllness 1 (.organ .spleen) :=
  ⟨align incoming_not_organ.1 incoming_not_organ.2.1, incoming_not_organ.2.2⟩

def evidence : List Quote := [⟨"SW02",56,"聖人不治已病，治未病"⟩,
  ⟨"LS55",2648,"上工，刺其未病者也"⟩,⟨"NJ77",422,"則知肝當傳之與脾"⟩,
  ⟨"JG01A",1502,"見肝之病，知肝傳脾"⟩]

def findings : List Finding := [
  ⟨"X02.target","同人已见肝病时，哪种未病对象还相容？",evidence,
    ["每份病程属于一人。全身只看当下，其余目标回看到本时点。","将上工所刺时机对应到所防目标。跨书按同病同刻对照。"],
    "全身无病与见肝病冲突。分人或分时则可相容。改指脾、脾尚未受此病或本病及脾的未来阶段，各有四书相容见证。脾已患别病也可尚未受此病。",
    .proved,[``separate_people,``earlier_whole,``suwen_nanjing_conflict,``lingshu_jingui_conflict,
      ``joint_organ_model,``joint_phase_model,``align,``other_disease],
    obj [("targets",strings ["全身","脾","脾尚未受此病","本病首次及脾的阶段"]),("time",num 1)]⟩,
  ⟨"X02.forecast","同一预见与防治目的能决定下一时点已经传脾吗？",evidence,
    ["所防为本病及脾。预见不保证发生，目的不保证达成。","对照另加第二时点实际受病。"],
    "两种病程均满足四处读法，第二时点受病与否相反。补入实际受病后，该时点不能再说尚未受此病，先前的未病仍可成立。",
    .insufficient,[``prediction_open,``actual_closes],
    obj [("observed_at",num 1),("later",num 2),("spleen_ill",array
      [flag (@decide (liverOnly.ill true .spleen 2) (by dsimp only [laterEntry,liverOnly]; infer_instance)),
       flag (@decide (laterEntry.ill true .spleen 2) (by dsimp only [laterEntry,liverOnly]; infer_instance))])]⟩]

end MedicalHarness.Studies.X02
