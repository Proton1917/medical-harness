import MedicalHarness.Research

namespace MedicalHarness.Studies.LS66
open MedicalHarness.Research MedicalHarness.Export

def path := ["皮膚","絡脈","經","輸","伏衝之脈","腸胃","募原之間","成積"]

/-- 每一箭头仅在相应阶段留而不去时成立。 -/
def Spread (present stays : Nat → Prop) :=
  ∀ i, i+1 < path.length → present i → stays i → present (i+1)

theorem stopped (k : Nat) : Spread (· ≤ k) (· < k) := by
  intro i _ _ h
  exact h

theorem early_stop : Spread (· ≤ 3) (· < 3) ∧ (3 : Nat) ≤ 3 ∧ ¬(7 : Nat) ≤ 3 :=
  ⟨stopped 3, by decide, by decide⟩

theorem propagate {p s : Nat → Prop} (law : Spread p s) (beginning : p 0)
    {n : Nat} (inRange : n < path.length) (persistent : ∀ i, i < n → s i) : p n := by
  induction n with
  | zero => exact beginning
  | succ n ih =>
    exact law n inRange (ih (by omega) (fun i h => persistent i (by omega)))
      (persistent n (by omega))

theorem no_reversal : Spread (fun i => i = 7) (fun _ => True) ∧
    (7 : Nat) < path.length ∧ ¬(0 : Nat) = 7 := by
  refine ⟨?_, by decide, by decide⟩
  intro i bound eq
  simp [path] at bound
  omega

def Timing (doubleYang someYin early : Prop) :=
  (doubleYang ∧ ¬someYin → early) ∧ (doubleYang ∧ someYin → ¬early)

theorem exception : Timing True False True ∧ Timing True True False := by simp [Timing]

def Narrow (stays abscess tight : Prop) :=
  (stays → abscess) ∧ (abscess → tight)
def Voice (cold blocked silent : Prop) := (cold → blocked) ∧ (blocked → silent)

theorem later_only : Narrow False False True ∧ Voice False False True ∧
    Narrow True True True ∧ Voice True True True := by simp [Narrow,Voice]

def red (crosses : Bool) (halves : Nat) : Option Nat :=
  if crosses && [2,3,4,5,6].contains halves then some halves else none

theorem direction : [2,3,4,5,6].all (fun n => red true n == some n && red false n == none) ∧
    red true 7 = none := by decide

def findings : List Finding := [
  { id := "LS66.spread"
    question := "发于皮肤是否一定成积，成积能否唯一倒推整条来路？"
    evidence := [⟨"LS66", 2737, "黃帝問於歧伯曰：夫百病之始生也，皆生於風雨寒暑，清濕喜怒。喜怒不節則傷藏，風雨則傷上，清濕則傷下，三部之氣，所傷異類，願聞其會。歧伯曰：三部之氣各不同，或起於陰，或起於陽，請言其方。喜怒不節，則傷藏，藏傷則病起於陰也。清濕襲虛，則病起於下，風雨襲虛，則病起於上，是謂三部。至於其淫泆不可勝數。黃帝曰：余固不能數，故問先師，願卒聞其道。歧伯曰：風雨寒熱，不得虛邪，不能獨傷人，卒然逢疾風暴雨而不病者，蓋無虛，故邪不能獨傷人，此必因虛邪之風，與其身形，兩虛相得，乃客其形。兩實相逢，眾人肉堅。其中於虛邪也，因於天時，與其身形，參以虛實，大病乃成。氣有定舍，因處為名，上下中外，分為三員。"⟩,
      ⟨"LS66", 2738, "是故虛邪之中人也，始於皮膚，皮膚緩則腠理開，開則邪從毛髮入，入則抵深，深則毛髮立，毛髮立則淅然，故皮膚痛。留而不去，則傳舍於絡脈，在絡之時，痛於肌肉，其痛之時息，大經乃代。留而不去，傳舍於經，在經之時，洒淅喜驚。留而不去，傳舍於輸，在輸之時，六氣不通四肢，則肢節痛，腰脊乃強。留而不去，傳舍於伏衝之脈，在伏衝之時，體重身痛。留而不去，傳舍於腸胃，在腸胃之時，賁響腹脹，脹多寒則腸鳴飧泄，食不化，多熱則溏出麋。留而不出，傳舍於腸胃之外，募原之間，留著於脈，稽留而不去，息而成積，或著孫脈，或著絡脈，或著經脈，或著輸脈，或著於伏衝之脈，或著於膂筋，或著於腸胃之募原，上連於緩筋，邪氣淫泆，不可勝論。"⟩,
      ⟨"LS66", 2740, "黃帝曰：積之始生，至其已成，奈何。歧伯曰：積之始生，得寒乃生，厥乃成積也。黃帝曰：其成積奈何。歧伯曰：厥氣生足悗，悗生脛寒，脛寒則血脈凝濇，血脈凝濇則寒氣上入於腸胃，入於腸胃則䐜脹，䐜脹則腸外之汁沫迫聚不得散，日以成積。卒然多食飲，則腸滿，起居不節，用力過度，則絡脈傷，陽絡傷則血外溢。血外溢則衄血，陰絡傷則血內溢，血內溢則後血，腸胃之絡傷，則血溢於腸外，腸外有寒，汁沫與血相搏，則并合凝聚不得散，而積成矣。卒然外中於寒，若內傷於憂怒，則氣上逆，氣上逆則六輸不通，溫氣不行，凝血蘊裹而不散，津液濇滲，著而不去，而積皆成矣。黃帝曰：其生於陰者，奈何。歧伯曰：憂思傷心，重寒傷肺，忿怒傷肝，醉以入房，汗出當風傷脾，用力過度，若入房汗出浴，則傷腎，此內外三部之所生病者也。"⟩]
    premises := ["仅取虚邪从皮肤传入一条路径，逐站要求留而不去，末站含留著、稽留而成积。用站号表达传播先后。",
      "保留血溢、寒及忧怒等其他叙述，不要求一切成积都经过本路径。"]
    result := "任意前缀若逐站稽留则可达末站。止于输的模型不达成积，另可仅有成积而无该路径起点，所以两个方向都不能省略条件。"
    status := .refuted
    proofs := [``stopped, ``early_stop, ``propagate, ``no_reversal]
    data := Json.strings path },
  { id := "LS66.exception"
    question := "行针的重阳能无例外推先行吗？"
    evidence := [⟨"LS66", 2746, "歧伯曰：重陽之人其神易動，其氣易往也。黃帝曰：何謂重陽之人。歧伯曰：重陽之人，熇熇高高，言語善疾，舉足善高，心肺之藏氣有餘，陽氣滑盛而揚，故神動而氣先行。"⟩,
      ⟨"LS66", 2747, "黃帝曰：重陽之人而神不先行者，何也。歧伯曰：此人頗有陰者也。黃帝曰：何以知其頗有陰也。歧伯曰：多陽者，多喜，多陰者，多怒，數怒者，易解。故曰頗有陰，其陰陽之離合難，故其神不能先行也。"⟩]
    premises := ["把神动而气先行与后问神先行暂作同一时机对读，以颇有阴且离合难为例外。"]
    result := "同属重阳而例外条件不同，可分别先行和不先行。本题限于神气相随的解释，气先行和神先行的原句主语不改。"
    status := .refuted
    proofs := [``exception]
    data := Json.strings ["一般重阳","重阳而颇有阴"] },
  { id := "LS66.causes"
    question := "见下管约或无音能从所列因果链逆推起因吗？"
    evidence := [⟨"LS66", 2755, "積聚已留，留則癰成，癰成則下管約"⟩,
      ⟨"LS66", 2760, "寒氣客於厭，則厭不能發，發不能下至，其開闔不致，故無音。"⟩]
    premises := ["留、痈成、下管约按单向关系。寒客于厌至无音另取单向链，中间开阖失常合记。"]
    result := "末项成立既可与全链并存，也可在首两项不成立时出现。反推须另有必要条件。"
    status := .refuted
    proofs := [``later_only]
    data := Json.strings ["留而成痈","寒客于厌"] },
  { id := "LS66.red"
    question := "寒热篇所列目中赤脉只计数即可吗？"
    evidence := [⟨"LS66", 2765, "黃帝問於歧伯曰：寒熱瘰癧在於頸腋者，皆何氣使生。歧伯曰：此皆鼠瘻寒熱之毒氣也，留於脈而不去者也。黃帝曰：去之奈何。歧伯曰：鼠瘻之本，皆在於藏，其末上出於頸腋之間，其浮於脈中，而未內著於肌肉，而外為膿血者，易去也。黃帝曰：去之奈何。歧伯曰：請從其本引其末，可使衰去，而絕其寒熱。審按其道以予之，徐往徐來以去之，其小如麥者，一刺知，三刺而已。黃帝曰：決其生死奈何。歧伯曰：反其目視之，其中有赤脈，上下貫瞳子，見一脈，一歲死，見一脈半，一歲半死，見二脈，二歲死，見二脈半，二歲半死，見三脈，三歲而死，見赤脈不下貫瞳子，可治也。"⟩]
    premises := ["以半脉和半年各作一格，且限上下贯瞳子的五项。读出篇内数值不作现实预测。"]
    result := "明列的一至三脉每半脉一项，贯瞳子才命中数表。不下贯另言可治，超出三脉不延长数列。"
    status := .refuted
    proofs := [``direction]
    data := Json.rows ([2,3,4,5,6].map fun n =>
      .obj [("halfUnits",.num n),("halfYears",.optional Json.num (red true n))]) }]

end MedicalHarness.Studies.LS66
