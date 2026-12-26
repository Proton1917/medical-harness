import MedicalHarness.Research
import MedicalHarness.Studies.NJ57
import MedicalHarness.Studies.WB01A

namespace MedicalHarness.Studies.X04
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Export.Json
open MedicalHarness.Exceptions NJ57

abbrev Cases := Kind → Nat → Prop
def filled (w : Cases) := ∀ k ∈ roster, ∃ i, w k i
def named (w : Cases) (i : Nat) := ∃ k ∈ roster, w k i
def dampLink (n : String → Nat → Prop) (w : Cases) := ∀ i, n "湿温" i → w .dampWarmth i
def levelLink (n : String → Nat → Prop) (w : Cases) := ∀ i, named w i → n "温病" i

def split (k : String) (i : Nat) := i = if k = "湿温" then 1 else 2
def allAt (t : Nat) : Cases := fun _ i => i = t

theorem members : Populated split ∧ ¬overlap split ∧ ∀ t, filled (allAt t) := by
  refine ⟨fun _ _ => ⟨_,rfl⟩,?_,fun t _ _ => ⟨t,rfl⟩⟩
  rintro ⟨i,h,g⟩
  simp [split] at h g
  omega

theorem links_open :
    (dampLink split (allAt 1) ∧ ¬levelLink split (allAt 1)) ∧
    (¬dampLink split (allAt 2) ∧ levelLink split (allAt 2)) ∧
    ∃ n w, Populated n ∧ filled w ∧ dampLink n w ∧ levelLink n w := by
  refine ⟨⟨fun _ h => h,fun f => ?_⟩,⟨fun f => ?_,?_⟩,
    fun _ i => i = 1,allAt 1,fun _ _ => ⟨1,rfl⟩,members.2.2 1,fun _ h => h,?_⟩
  · exact (by unfold split; decide : ¬ split "温病" 1) (f 1 ⟨.dampWarmth,by decide,rfl⟩)
  · exact (by decide : 1 ≠ 2) (f 1 rfl)
  · rintro i ⟨_,_,h⟩
    exact h
  · rintro i ⟨_,_,h⟩
    exact h

theorem forced_overlap {n : String → Nat → Prop} {w : Cases} (p : Populated n)
    (a : dampLink n w) (b : levelLink n w) : overlap n := by
  obtain ⟨i,h⟩ := p "湿温" (by decide)
  exact ⟨i,h,b i ⟨.dampWarmth,by decide,a i h⟩⟩

theorem not_a_ban : ¬ByFourth (extend .silent) .both .dampWarmth earlyCold .guizhi ∧
    ∃ p, Compatible (extend .silent) .both p ∧ ¬p.forbids .dampWarmth earlyCold .guizhi := by
  obtain ⟨p,h,_,_,no⟩ := (excluded_policy_models (k:=.dampWarmth)
    WB01A.compatible.1 rfl .both earlyCold .guizhi).1
  exact ⟨excluded_cannot_trigger WB01A.compatible.1 rfl,p,h,no⟩

def findings : List Finding := [
  ⟨"X04.levels","五类与九类并列能推出湿温和温病互斥吗？",
    [⟨"NJ57",335,"傷寒有五，有中風，有傷寒，有濕溫，有熱病，有溫病"⟩,
      ⟨"NJ57",336,"濕溫之脈，陽濡（或作「浮」。）而弱，陰小而急"⟩,
      ⟨"WB01A",88,"溫病者：有風溫、有溫熱、有溫疫、有溫毒、有暑溫、有濕溫、有秋燥、有冬溫、有溫瘧"⟩],
    ["各类至少一例，名录不同名不要求病例互斥。","分别试难经湿温归入后书湿温、后书九类实例归入难经温病两个方向。"],
    "仅凭并列，重叠与互斥各有模型。加两项对应则必有重叠，撤去任一项都有不重叠模型。湿温脉濡与浮的两种读法各自保留。",
    .proved,[``NJ57.five,``all_nine,``open_overlap,``members,``links_open,``forced_overlap,``pulses_cases],
    obj [("five",strings kinds),("nine",strings (roster.map MedicalHarness.Export.Exceptions.title)),
      ("readings",NJCore.tableData pulses [["湿温","正文"],["湿温","异读"]])]⟩,
  ⟨"X04.exclusion","后书湿温被排除是否意味着禁止？",
    [⟨"WB01A",97,"溫毒、暑溫、濕溫、溫瘧，不在此例"⟩],
    ["沿用第四条范围模型，取初起恶风寒例。仅把主之读作许可依据。"],
    "本条不可援用，仍有不禁止的相容模型。这一结论不依赖跨书对应。",
    .refuted,[``not_a_ban], obj [("in_scope",optional flag (statedScope .dampWarmth))]⟩]

end MedicalHarness.Studies.X04
