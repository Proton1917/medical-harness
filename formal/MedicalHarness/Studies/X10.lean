import MedicalHarness.Research
import MedicalHarness.Studies.SH06B
import MedicalHarness.Studies.BC064
import MedicalHarness.Studies.BC181
import MedicalHarness.Studies.WBCore
import MedicalHarness.Studies.JG12B
import MedicalHarness.Studies.JG13

namespace MedicalHarness.Studies.X10
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Export.Json
open WBCore
def song := SH06B.formulas[9]'(by decide)
def songNames := song.drugs.map (·.raw)
def jin := JG12B.wuling
def jinNames := JG12B.names

theorem same_bag : songNames.Perm jinNames ∧ songNames ≠ jinNames ∧
    songNames.Nodup ∧ jinNames.length = 5 := by
  refine ⟨?_,by decide,by decide,JG12B.wuling_complete.1⟩
  exact (List.Perm.swap "澤瀉" "豬苓" ["白朮","茯苓","桂枝"]).trans
    ((List.Perm.swap "茯苓" "白朮" ["桂枝"]).cons "豬苓" |>.cons "澤瀉")

/-- 设两、分分别折合 l、f 个铢。每味按同名对应，半两交叉相乘。
    这里不采信任何历史换算常数。
    排成泽泻、猪苓、茯苓、白术、桂枝，统一乘二以消去半两。 -/
def doubledSong (l : Nat) := [2*(l+6),2*18,2*18,2*18,l]
def doubledJin (l f : Nat) := [2*(l+f),2*(3*f),2*(3*f),2*(3*f),2*(2*f)]
def SameDose (l f : Nat) := doubledSong l = doubledJin l f
theorem conversions (l f : Nat) : SameDose l f ↔ l = 24 ∧ f = 6 := by
  constructor
  · intro h
    simp [SameDose,doubledSong,doubledJin] at h
    omega
  · rintro ⟨rfl,rfl⟩
    rfl
theorem scale_open : SameDose 24 6 ∧ ¬SameDose 24 3 := by unfold SameDose; decide

def case31 := JG12B.branches[16]'(by decide)
def case4 := JG13.branches[14]'(by decide)
def case5 := JG13.branches[15]'(by decide)
def palpitation : Path := ⟨case31.source.line,case31.needs,["五苓散"]⟩
def common : Path := ⟨case4.source.line,case4.needs,["五苓散","宜利小便发汗"]⟩
def water : Path := ⟨case5.source.line,case5.needs,["水逆","五苓散"]⟩

theorem book_cases :
    (case31.source = JG12B.q2265 ∧ case31.layer = "假令举例" ∧ case31.conclusion = "水，五苓散") ∧
    (case4.source = JG13.q2319 ∧ case4.conclusion = "宜利小便发汗，五苓散") ∧
    (case5.source = JG13.q2321 ∧ case5.conclusion = "水逆，五苓散") := by decide

/-- 只在本组对照中把微热、消渴两项合并对应金匮的“微热消渴”条件。 -/
def alignedFacts (p u h t : Bool) :=
  [(p,"脉浮"),(u,"小便不利"),(h && t,"微热消渴")].filterMap fun (b,s) => if b then some s else none

theorem all_inputs (after p u h t : Bool) :
    SH06B.powder true after p u h t ↔ after ∧ JGCore.Applies case4 (alignedFacts p u h t) := by
  rw [SH06B.strict,← JGCore.exact_check]
  cases after <;> cases p <;> cases u <;> cases h <;> cases t <;> decide

theorem unlinked : ¬JGCore.Applies case4 ["脉浮","小便不利","微热","消渴"] := by
  rw [← JGCore.exact_check]
  decide

theorem contrasts :
    "五苓散" ∈ answers palpitation palpitation.needs ∧
    "五苓散" ∈ answers common common.needs ∧ "五苓散" ∈ answers water water.needs ∧
    answers palpitation common.needs = [] ∧ answers common water.needs = [] ∧
    "宜利小便发汗" ∉ answers water water.needs := by decide

theorem overlap (after : Bool) : SH06B.powder true after true true true true ↔
    after ∧ "五苓散" ∈ answers common common.needs := by
  rw [SH06B.strict]
  exact and_congr_right fun _ => iff_of_true (by cases after <;> decide) contrasts.2.1

def fu : BCCore.Claim := ⟨70,.main,"茯苓",.effect,"","利","小便"⟩
def zhu : BCCore.Claim := ⟨193,.main,"豬苓",.effect,"","利","水道"⟩
def other : BCCore.Claim := ⟨193,.main,"豬苓",.effect,"","利","小便"⟩

theorem components :
    "茯苓" ∈ songNames ∧ "豬苓" ∈ songNames ∧ "茯苓" ∈ jinNames ∧ "豬苓" ∈ jinNames ∧
    ∃ f z, BCCore.Fits BC064.rows f ∧ BCCore.Fits BC181.rows z ∧ f fu ∧ z zhu ∧ ¬z other := by
  obtain ⟨f,hf⟩ := BC064.consistent
  obtain ⟨z,hz,no⟩ := BC181.polyporeOpen1.2
  exact ⟨by decide,by decide,by decide,by decide,f,z,hf,hz,
    BC064.fulingRecorded1InModel _ hf,BC181.polyporeRecorded1InModel _ hz,no⟩

def evidenceForHerbs (allow : Bool) : List (String × Nat) :=
  if allow then songNames.filterMap fun n =>
    if n = "茯苓" then some (n,70) else if n = "豬苓" then some (n,193) else none
  else []

theorem referring :
    evidenceForHerbs true = [("豬苓",193),("茯苓",70)] ∧ evidenceForHerbs false = [] ∧
    songNames.Perm jinNames := ⟨rfl,rfl,same_bag.1⟩

def findings : List Finding := [
  ⟨"X10.formulas","同名五苓散是否同味且等量？",
    [⟨"SH06B",407,"五苓散方"⟩, ⟨"JG12B",2266,"五苓散方："⟩,
      ⟨"SH06B",408,"豬苓（十八銖，去皮）　澤瀉（一兩六銖）　白朮（十八銖）　茯苓（十八銖）　桂枝（半兩，去皮）"⟩,
      ⟨"SH06B",409,"右五味，搗為散，以白飲和服方寸匕"⟩,
      ⟨"JG12B",2268,"右五味，為末，白飲服方寸匕"⟩,
      ⟨"JG12B",2267,"澤瀉（一兩一分）　豬苓（三分，去皮）　茯苓（三分）　白朮（三分）　桂枝（二分，去皮）"⟩],
    ["按原名比较多重集，另核顺序与制法。","仅作条件换算，设两、分各折合固定整数铢，不主张历史比率。"],
    "五味多重集相同，顺序不同。按给定换算模型，逐味等量恰须一两折二十四铢且一分折六铢。未定换算时不能断言等量。",
    .insufficient,[``same_bag,``SH06B.amounts,``conversions,``scale_open],
    obj [("song",SHFormula.formulaData [song]),("jin_method",str "為末，白飲服方寸匕"),("jin",rows (jin.map fun (n,a) =>
      obj [("raw",str n),("display",str (MedicalHarness.Display.simplified n)),("amount",str a)]))]⟩,
  ⟨"X10.scope","同方是否必然同证，发汗后能省吗？",
    [⟨"SH06B",406,"太陽病，發汗後"⟩,⟨"SH06B",406,"若脈浮，小便不利，微熱消渴者，五苓散主之"⟩,
     ⟨"JG12B",2265,"假令瘦人臍下有悸，吐涎沫而癲眩，此水也，五苓散主之"⟩,
     ⟨"JG13",2319,"脈浮，小便不利，微熱消渴者，宜利小便發汗，五苓散主之"⟩,
     ⟨"JG13",2321,"渴欲飲水，水入則吐者，名曰水逆，五苓散主之"⟩],
    ["宋本限太阳病，比较若字是否承接发汗后。金匮第十二篇只取假令所举情形。","按各条前件独立核对，方见上另按回指五苓散读。另试把微热与消渴合取对应金匮的微热消渴。"],
    "同方有不同前件。撤去合取对应，单列两词不能直接满足金匮的合并条件。加上对应后，四项条件满足但未经发汗时，承接读法不触发，重新起句可触发。不能把第十三篇第四条的治法补到第五条。",
    .refuted,[``book_cases,``all_inputs,``unlinked,``contrasts,``overlap,``SH06B.noSweat],rows ([palpitation,common,water].map describe)⟩,
  ⟨"X10.drugs","两方同有茯苓与猪苓，能否互换两项功效？",
    [⟨"BC064",250,"利小便"⟩,⟨"BC181",621,"利水道"⟩,⟨"SH06B",408,"茯苓（十八銖）"⟩,⟨"JG12B",2267,"豬苓（三分，去皮）"⟩],
    ["按原药名关联主条，保留功效对象。单味与全方分开。"],
    "两方都有这两味，两主条明载的功效可同时成立而猪苓的利小便为假。不能据此互换或推成全方功效。",
    .refuted,[``referring,``components,``BC181.polyporeOpen1],
    obj [("fuling",BCCore.checkClaim BC064.rows fu),("zhuling",BCCore.checkClaim BC181.rows zhu),
      ("links",rows ([true,false].map fun a => array ((evidenceForHerbs a).map fun p => num p.2)))]⟩]

end MedicalHarness.Studies.X10
