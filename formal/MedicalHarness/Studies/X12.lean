import MedicalHarness.Research
import MedicalHarness.Studies.SH05A
import MedicalHarness.Studies.SH05B
import MedicalHarness.Studies.WB01A

namespace MedicalHarness.Studies.X12
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Export.Json
open SHCore MedicalHarness.Exceptions

def twelve : Branch :=
  ⟨193,[["太阳中风"],["阳浮"],["阴弱"],["恶寒"],["恶风"],["发热"],["鼻鸣"],["干呕"]],"桂枝汤"⟩

theorem source : twelve ∈ SH05B.readings := by
  exact List.Mem.head _

def Song (s : Supply) (warm guizhi : Prop) :=
  (SH05A.warmth true false true → warm) ∧ (fires twelve s → guizhi)

theorem open_formula (g : Prop) : Song (withoutGroup 3) True g ∧ SH05A.warmth true false true ∧
    ¬fires twelve (withoutGroup 3) :=
  let no := (SH05B.branchModels twelve source).2 3 (by decide)
  ⟨⟨fun _ => trivial,fun h => (no h).elim⟩,SH05A.cases3.2.2,no⟩

def Quotation (aversion : Bool) (chill : Option Bool) (thirst : Bool) :=
  aversion && chill == some false && thirst

theorem missing_aversion :
    SH05A.warmth true false true ∧ ¬Quotation false false true ∧ Quotation true false true ∧
    ¬SH05A.warmth false false true := by decide

theorem with_comment {g : Prop} {f c : Option Bool} {t : Bool}
    (h : SH05A.warmth f c t) (a : Bool) (add : a = true)
    (link : Quotation a c t → g) : g := by
  apply link
  simp [SH05A.warmth] at h
  simp [Quotation,add,h]

theorem opposite_chills (s : Supply) (hit : fires twelve s) : s 3 0 = true := by
  obtain ⟨j,h,t⟩ := (exactTest _ _).mp hit 3 (by decide)
  change j < 1 at h
  have : j = 0 := by omega
  exact this ▸ t

theorem separate_times :
    WB01A.Transition (fun n => n == 0) 0 1 ∧
    ByFourth (extend .silent) .both .windWarmth earlyCold .guizhi ∧
    ¬ByFourth (extend .silent) .both .windWarmth lateHeat .guizhi ∧
    ByFourth (extend .silent) .firstOnly .windWarmth lateHeat .yinqiao :=
  ⟨WB01A.compatible.2,named_guizhi WB01A.compatible.1 rfl trivial trivial trivial,
    initial_required (x := lateHeat) id,
    named_yinqiao WB01A.compatible.1 rfl trivial (by intro e; cases e) trivial id trivial⟩

def wbNames := (WB01A.formula .guizhi).map (·.1)

theorem ingredients : (SH05B.drugsAt 0).length = 5 ∧ wbNames.length = 5 ∧
    (SH05B.drugsAt 0)[2]? = some "甘草" ∧ wbNames[2]? = some "炙甘草" ∧
    SH05B.drugsAt 0 ≠ wbNames := by decide

def evidence : List Quote := [⟨"SH05A",181,"太陽病，發熱而渴，不惡寒者，為溫病"⟩,
  ⟨"SH05B",193,"嗇嗇惡寒，淅淅惡風，翕翕發熱，鼻鳴乾嘔者，桂枝湯主之"⟩,
  ⟨"WB01A",97,"初起惡風寒者，桂枝湯主之"⟩,
  ⟨"WB01A",98,"但惡熱不惡寒而渴者，名曰溫病，桂枝湯主之"⟩]

def findings : List Finding := [
  ⟨"X12.citation","后书按语中的桂枝汤方证能由宋本第六条推出吗？",evidence,
    ["限太阳病。第六条发热、渴、不恶寒成立。第十二条其余各组给足，唯缺恶寒。","按语的但恶热与第六条发热先分开。另试加入按语方证且确认符合按语全部条件。"],
    "第六条可判温病，第十二条的恶寒条件不齐。仅据二条，给桂枝汤与不给均相容。另加按语所述方证及其条件才有新的依据。",
    .insufficient,[``source,``open_formula,``opposite_chills,``missing_aversion,``with_comment],
    obj [("name_by_six",flag (SH05A.warmth true false true)),
      ("guizhi_by_twelve",flag (fires twelve (withoutGroup 3)))]⟩,
  ⟨"X12.timing","按语分先后能否与第四条的两个分支相接？",
    evidence ++ [⟨"WB01A",98,"其先亦惡風寒，迨既熱之後，乃不惡風寒耳"⟩,
      ⟨"WB01A",100,"桂枝（六錢）　芍藥（炒，三錢）　炙甘草（二錢）"⟩,
      ⟨"SH05B",195,"桂枝（三兩，去皮）　芍藥（三兩）　甘草（二兩，炙）"⟩],
    ["太阴风温，分别代入初起恶风寒与后期但热不恶寒而渴的两个模型。","不预设恶风寒和恶寒等义。银翘散分支试初起只限前句。"],
    "初起例可援引桂枝汤，后例不再满足其初起条件。初起只限前句时后例可援引银翘散。两处桂枝汤均五味，原药名和剂量写法有别。",
    .proved,[``separate_times,``WB01A.no_collapse,``ingredients],
    obj [("song",strings (SH05B.listed 0)),("later",WB01A.recipe .guizhi)]⟩]

end MedicalHarness.Studies.X12
