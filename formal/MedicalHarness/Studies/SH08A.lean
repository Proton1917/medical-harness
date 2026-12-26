import MedicalHarness.Research
import MedicalHarness.Export.Yangming
import MedicalHarness.Export.Temporal

namespace MedicalHarness.Studies.SH08A
open MedicalHarness.Research MedicalHarness.Export Json
open MedicalHarness.Yangming MedicalHarness.Temporal

/-- 只讨论本条的转属依据。初、后为同一病程两次观察。 -/
structure Course where
  taiyang : Bool
  sweat : Bool
  purge : Bool
  diuresis : Bool
  fluidLoss : Bool
  dry : Bool
  atOnset : Bool
  incomplete : Bool
  coldDamage : Bool
  fever : Bool
  noSweat : Bool
  vomit : Bool
  cannotEat : Bool
  wetLater : Bool
  first : Nat
  later : Nat

def routes (p : Course) : List Bool :=
  [p.taiyang && (p.sweat || p.purge || p.diuresis) && p.fluidLoss && p.dry,
   p.taiyang && p.atOnset && p.sweat && p.incomplete,
   p.coldDamage && p.fever && p.noSweat && p.vomit && p.cannotEat &&
   decide (p.first < p.later) && p.wetLater]

def exampleCourse (day : Nat) : Course :=
  ⟨false,false,false,false,false,false,false,false,true,true,true,true,true,true,1,day⟩

theorem model : routes (exampleCourse 2) = [false,false,true] := by decide

theorem reversal (p : Course) (h : (routes p)[2]? = some true) :
    p.first < p.later ∧ p.noSweat ∧ p.wetLater := by
  simp [routes] at h
  exact ⟨h.1.2, h.1.1.1.1.2, h.2⟩

theorem merged : routes (exampleCourse 1) = [false,false,false] := by decide

theorem differentGrounds :
    routes {exampleCourse 1 with taiyang := true, coldDamage := false, purge := true, dry := true, fluidLoss := true} = [true,false,false] ∧
    routes {exampleCourse 1 with taiyang := true, coldDamage := false, sweat := true, noSweat := false, atOnset := true, incomplete := true} = [false,true,false] := by decide

/-- 同取第179条两种句法。第一种要求两项经过，第二种将两项拆作选支。 -/
def lesser (both sweat urine dryFull difficult : Bool) : Bool :=
  (if both then sweat && urine else sweat || urine) && dryFull && difficult

theorem bothModel : lesser true true true true true = true := by decide
theorem impliesEither (s u f d : Bool) (h : lesser true s u f d) :
    lesser false s u f d := by simp [lesser] at *; exact ⟨⟨.inl h.1.1.1,h.1.2⟩,h.2⟩
theorem oneOnly : lesser false true false true true ∧ ¬lesser true true false true true := by decide

def findings : List Finding := [
  ⟨"SH08A.scope", "三分名能否单凭列举保证阳明异于正阳阳明？",
   [⟨"SH08A", 761, "卷第五"⟩,
    ⟨"SH08A", 763, "辨陽明病脈證並治第八"⟩,
    ⟨"SH08A",765,"太陽陽明者，脾約是也；正陽陽明者，胃家實是也"⟩,
    ⟨"SH08A",767,"〔180〕陽明之為病，胃家實是也。"⟩],
   ["太阳阳明按脾约命名。三者归入阳明，胃家实先按同义读。甲取两句双向。",
    "乙删胃家实到正阳，丙删胃家实到阳明，丁删阳明到胃家实。另验三类非空、互斥与穷尽。"],
   "甲丙同范围，三名可重叠。乙丁均容许区别实例。另加三类互斥且各有实例与甲冲突。",
   .refuted, [``groupA_model,``other_groups_coincident,``groupA_scope,``groupC_scope,
    ``groupB_model,``groupD_model,``overlap_model,``groupA_distinct_conflict,``partition_model,
    ``separate_senses], MedicalHarness.Export.Yangming.data⟩,
  ⟨"SH08A.lesser","少阳阳明的两项处理经过能否任取其一？",
   [⟨"SH08A",765,"少陽陽明者，發汗利小便已，胃中燥煩實，大便難是也"⟩],
   ["发汗、利小便分别作已发生的前件，比较合取和任选。胃中燥烦实作为一组原文限定，大便难另记。"],
   "合取满足任选，单发汗保留后两项时仅任选读法触发。宋本校读取发汗、利小便均已行的合取解释。",
   .refuted,[``bothModel,``impliesEither,``oneOnly],
   obj [("display",str "少阳阳明"),("single_action",array ([true,false].map fun b => flag (lesser b true false true true)))]⟩,
  ⟨"SH08A.transfer","转属阳明的三路依据是否须同时满足？",
   [⟨"SH08A",769,"太陽病，若發汗，若下，若利小便，此亡津液，胃中乾燥，因轉屬陽明。不更衣，內實，大便難者，此名陽明也"⟩,
    ⟨"SH08A",777,"〔185〕本太陽，初得病時，發其汗，汗先出不徹，因轉屬陽明也。傷寒發熱，無汗，嘔不能食，而反汗出濈濈然者，是轉屬陽明也。"⟩],
   ["第181条保留太阳病、三种处理之一及亡津液、胃中干燥。不更衣、内实、大便难另作命名条件。",
    "第185条分别取初得发汗不彻、伤寒发热无汗呕不能食后反汗出两支。后支要求前后异时。"],
   "每路均有单独满足的输入。反汗出一支可推出两次观察有序，合并时点会失去这一依据。未从转属倒推特定处理。",
   .refuted,[``model,``reversal,``merged,``differentGrounds],
   obj [("display",str "转属阳明"),("order",strings ["181","185前","185后"]),
    ("examples",array ([1,2].map fun d => array ((routes (exampleCourse d)).map flag)))]⟩,
  ⟨"SH08A.stage","同一病程的恶寒与不恶寒能否合为同一时点？",
   [⟨"SH08A",771,"陽明病外證云何？答曰：身熱，汗自出，不惡寒，反惡熱也"⟩,
    ⟨"SH08A",773,"雖得之一日，惡寒將自罷，即自汗出而惡熱也"⟩,
    ⟨"SH08A",775,"陽明居中，主土也，萬物所歸，無所復傳，始雖惡寒，二日自止，此為陽明病也"⟩],
   ["同病程首日不发热而恶寒，次日恶寒止。身热与发热分记，外证限定在后时点。",
    "居中、主土等保留为答者解释。额外把两次观察合一，或将不恶寒扩至首日。"],
   "首日已属阳明或仅次日归属均可建模。强合同一时点的正反判断矛盾，分属两病程则可同日并存。",
   .conflict,[``two_day_model,``ordered_model,``late_only_model,``same_time_impossible,
    ``different_courses,``two_day_static_conflict],MedicalHarness.Export.Temporal.data⟩]

end MedicalHarness.Studies.SH08A
