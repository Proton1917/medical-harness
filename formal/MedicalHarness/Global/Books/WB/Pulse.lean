import MedicalHarness.Global.Books.WB
import MedicalHarness.Global.Books.SH
import MedicalHarness.Studies.WB02A
import MedicalHarness.Studies.WB02B

/-! 《温病条辨》卷一第四、七、十六、二十二条及卷二首条、第十三、十四条。
    每个模型在同一次发汗决定上同时保留《伤寒论》的许可、禁例和温病禁例。
    病种的适用性须另行给定，既不假设不同病种互斥，也不假设同脉即同病。 -/
namespace MedicalHarness.Global.Books.WB.Pulse
open MedicalHarness.Studies MedicalHarness.Exceptions

/-- 共用原来的十二项伤寒观察。左右和诊次同指才可将两个脉候合读。 -/
abbrev Reading := Event × String
def combinedAt (s : Reading → SH.Signs) (x : Reading) :=
  (s x).floating ∧ (s x).rapid

theorem no_splicing {x y : Reading} (different : x ≠ y) :
    ∃ s : Reading → SH.Signs, (s x).floating ∧ (s y).rapid ∧ ∀ z, ¬combinedAt s z :=
  ⟨fun z => ⟨z = x,z = y,False,False,False,False,False,False,False,False,False,False⟩,
   rfl,rfl,fun _ h => different (h.1.symm.trans h.2)⟩

/-- song 表示伤寒条文本身适用于本次决定。借用第 51 或 52 条各自另设；
    直接适用时第 49、50 及其余禁令亦须同时满足。 -/
def fits (s : SH.Signs) (song warm borrow51 borrow52 : Prop) :=
  ∃ p b : Prop,
    (song → SH.permitAt s p ∧ SH.banAt s b) ∧
    (borrow51 → s.floating → p) ∧ (borrow52 → s.floating ∧ s.rapid → p) ∧
    (warm → b) ∧ (p → b → False)

theorem fits_iff (s : SH.Signs) (song warm borrow51 borrow52 : Prop) :
    fits s song warm borrow51 borrow52 ↔
    ¬((s.floating ∧ (song ∨ borrow51 ∨ (borrow52 ∧ s.rapid))) ∧
      (warm ∨ (song ∧ SH.blocked s))) := by
  constructor
  · rintro ⟨p,b,h,x,y,w,clash⟩ ⟨⟨f,hits⟩,ban⟩
    apply clash
    · exact hits.elim (fun hs => (h hs).1.1 f)
        (fun t => t.elim (fun a => x a f) (fun a => y a.1 ⟨f,a.2⟩))
    · rcases ban with hw | ⟨hs,blocked⟩
      · exact w hw
      · have bans := (h hs).2
        unfold SH.banAt at bans
        unfold SH.blocked at blocked
        grind
  · intro ok
    refine ⟨s.floating ∧ (song ∨ borrow51 ∨ (borrow52 ∧ s.rapid)),
      warm ∨ (song ∧ SH.blocked s), fun hs => ⟨?_,?_⟩,fun x f => ⟨f,.inr (.inl x)⟩,
      fun y h => ⟨h.1,.inr (.inr ⟨y,h.2⟩)⟩,Or.inl,fun p b => ok ⟨p,b⟩⟩
    · exact ⟨fun f => ⟨f,.inl hs⟩,fun h => ⟨h.1,.inl hs⟩⟩
    · unfold SH.banAt SH.blocked
      grind

theorem song_projection (s : SH.Signs) :
    fits s True False False False ↔ SH.fits s True := by
  rw [fits_iff,SH.sweating_iff]
  unfold SH.blocked SH.danger
  grind

/-- 对本次太阴温病观察逐项试借两个许可。不以药后出汗、要求解肌替代发汗。 -/
theorem warm_transfer (s : SH.Signs) (x y : Prop) :
    fits s False True x y ↔ ¬(s.floating ∧ (x ∨ (y ∧ s.rapid))) := by
  simp [fits_iff]

/-- 浮洪与浮数不是同一前件。浮、洪同见但未给数时可有相反的补全。 -/
def sample (rapid tight : Prop) : SH.Signs :=
  ⟨True,rapid,tight,False,False,False,False,False,False,False,False,False⟩

theorem different_licenses (t : Prop) :
    fits (sample False t) False True False False ∧
    ¬fits (sample False t) False True True False ∧
    fits (sample False t) False True False True ∧
    ¬fits (sample True t) False True False True := by
  simp [warm_transfer,sample]

theorem white_case :
    whitePositive ["脉浮洪","舌黄","渴甚","大汗","面赤","恶热"] ∧
    ¬whiteNegative ["脉浮洪","舌黄","渴甚","大汗","面赤","恶热"] := by
  simp [whitePositive,whiteNegative]

/-- “不浮而数”是明确的否定加肯定。只给数时，不能推出不浮。 -/
def afterBranch (s : SH.Signs) (noSweat : Prop) :=
  s.after ∧ noSweat ∧ ¬s.floating ∧ s.rapid

theorem not_floating {s : SH.Signs} {noSweat : Prop} (h : afterBranch s noSweat) :
    ¬s.floating ∧ s.rapid ∧ fits s False True True True :=
  ⟨h.2.2.1,h.2.2.2,(warm_transfer s _ _).mpr (fun p => h.2.2.1 p.1)⟩

theorem incomplete :
    ∃ s t : SH.Signs, s.rapid ∧ t.rapid ∧ s.after ∧ t.after ∧
      afterBranch s True ∧ ¬afterBranch t True :=
  ⟨{sample True False with after := True, floating := False},
   {sample True False with after := True},trivial,trivial,trivial,trivial,
   ⟨trivial,trivial,id,trivial⟩,fun h => h.2.2.1 trivial⟩

/-- 第四条与原模型对读。只限本次证候、所指病类，四项例外各自有效。 -/
theorem upper {w : X04.Cases} {i k x} (hit : applies w i k .firstOnly x .yinqiao) :
    x.taiyin ∧ x.heatOnly ∧ ¬x.chills ∧ x.thirst ∧
    ¬w .toxicWarmth i ∧ ¬w .summerHeat i ∧ ¬w .dampWarmth i ∧ ¬w .warmMalaria i :=
  ⟨hit.2.2.1,hit.2.2.2.2.1,hit.2.2.2.2.2.1,hit.2.2.2.2.2.2,
   hit.1.2 _ rfl,hit.1.2 _ rfl,hit.1.2 _ rfl,hit.1.2 _ rfl⟩

theorem lower_paths :
    ((WB02A.paths.take 7).drop 4).map WBCore.Path.needs =
      [["暑温"],["湿温"],["温疟"]] := by decide

theorem later_paths :
    ((WB02B.paths.drop 5).take 4).map WBCore.Path.needs =
      [["下后无汗","脉浮"],["下后无汗","脉浮洪"],["下后无汗","脉洪而芤"],["下后无汗","脉不浮而数"]] := by decide

/-! 复合概念的限定读法。以同一场合的两种要素及其“相搏”关系为参数。
    寒湿在中焦总纲依“者……也”作定义读。湿热取暑兼湿热这一组，
    原病篇“热与湿搏而为暑”限所说夏至后盛热湿动的情形。
    未将“热湿”“湿温”“湿热”设为同义词。 -/
structure Damp where
  moisture : Prop
  heat : Prop
  coldQi : Prop
  heatInteraction : Prop
  coldInteraction : Prop
  summer : Prop
  heatMix : Prop
  coldMix : Prop

def reading (x : Damp) :=
  (x.heatInteraction → x.moisture ∧ x.heat ∧ x.summer) ∧
  (x.summer → x.heatMix) ∧
  (x.heatMix → x.moisture ∧ x.heat) ∧
  (x.coldInteraction → x.moisture ∧ x.coldQi) ∧
  (x.coldMix ↔ x.coldInteraction)

theorem components {x : Damp} (h : reading x) :
    (x.heatMix → x.moisture ∧ x.heat) ∧
    (x.coldMix → x.moisture ∧ x.coldQi) ∧
    (x.heatInteraction → x.heatMix) ∧ (x.coldInteraction → x.coldMix) :=
  ⟨h.2.2.1,fun a => h.2.2.2.1 (h.2.2.2.2.mp a),fun a => h.2.1 (h.1 a).2.2,h.2.2.2.2.mpr⟩

/-- 一张表中有两种成立例和两种仅同见的反例。使用共享解释，
    不假设两个复合名彼此排斥，不推出任意给定的证候都可同时出现。 -/
def evidence : Nat → Damp
  | 0 => ⟨True,True,False,True,False,True,True,False⟩
  | 1 => ⟨True,True,False,False,False,False,False,False⟩
  | 2 => ⟨True,False,True,False,True,False,False,True⟩
  | _ => ⟨True,False,True,False,False,False,False,False⟩

theorem paired_models :
    (∀ i, reading (evidence i)) ∧
    (evidence 0).heatInteraction ∧ (evidence 0).heatMix ∧
    (evidence 1).moisture ∧ (evidence 1).heat ∧ ¬(evidence 1).heatMix ∧
    (evidence 2).coldInteraction ∧ (evidence 2).coldMix ∧
    (evidence 3).moisture ∧ (evidence 3).coldQi ∧ ¬(evidence 3).coldMix := by
  refine ⟨?_,trivial,trivial,trivial,trivial,id,trivial,trivial,trivial,trivial,id⟩
  intro i
  match i with
  | 0 | 1 | 2 | _ + 3 => simp [reading,evidence]

/-- 只在明示的两项补充前提下，才能由成分同见沿这条路径反推相搏。 -/
theorem converse_cost {x : Damp} (h : reading x)
    (hot : x.moisture ∧ x.heat → x.heatInteraction)
    (cold : x.moisture ∧ x.coldQi → x.coldInteraction) :
    (x.heatMix ↔ x.moisture ∧ x.heat) ∧ (x.coldMix ↔ x.moisture ∧ x.coldQi) :=
  ⟨⟨(components h).1,fun a => (components h).2.2.1 (hot a)⟩,
   ⟨(components h).2.1,fun a => (components h).2.2.2 (cold a)⟩⟩

/-- 中焦第十三条前两方在同一输入上的适用性。“脉浮”可按兼含洪，
    也可据注区分浮而不洪。后者要求确有不洪证据，不能从未记洪推出。
    这里只讨论两支主张能否并列，不询问实际是否合用。 -/
def twoBranches (background floating large covers exclusive : Prop) :=
  ∃ yin white : Prop,
    (background → floating → (covers ∨ ¬large) → yin) ∧
    (background → floating → large → white) ∧
    (exclusive → yin → white → False)

theorem two_branches_iff (background floating large covers exclusive : Prop) :
    twoBranches background floating large covers exclusive ↔
    ¬(background ∧ floating ∧ large ∧ covers ∧ exclusive) := by
  constructor
  · rintro ⟨y,w,a,b,c⟩ ⟨g,f,l,k,e⟩
    exact c e (a g f (.inl k)) (b g f l)
  · intro ok
    refine ⟨background ∧ floating ∧ (covers ∨ ¬large),background ∧ floating ∧ large,
      fun g f a => ⟨g,f,a⟩,fun g f l => ⟨g,f,l⟩,?_⟩
    rintro e ⟨g,f,k|n⟩ ⟨_,_,l⟩
    · exact ok ⟨g,f,l,k,e⟩
    · exact n l

theorem two_readings :
    twoBranches True True True True False ∧ twoBranches True True True False True ∧
    ¬twoBranches True True True True True ∧ twoBranches True True False False True := by
  simp [two_branches_iff]

end MedicalHarness.Global.Books.WB.Pulse
