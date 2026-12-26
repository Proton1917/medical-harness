import MedicalHarness.Research
import MedicalHarness.Studies.WBCore

namespace MedicalHarness.Studies.WB03B
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.WBCore

def paths : List Path := [
  ⟨1005, ["少阴温病","真阴欲竭","壮火复炽","心中烦","不得卧"], ["黄连阿胶汤"]⟩,
  ⟨1010, ["夜热早凉","热退无汗","热自阴来"], ["青蒿鳖甲汤"]⟩,
  ⟨1015, ["热邪深入下焦","脉沉数","舌干齿黑","手指蠕动"], ["急防痉厥、二甲复脉汤"]⟩,
  ⟨1019, ["下焦温病","热深厥甚","脉细促","心中憺憺大动"], ["三甲复脉汤"]⟩,
  ⟨1023, ["既厥且哕","脉细而劲"], ["小定风珠"]⟩,
  ⟨1028, ["热邪久羁","吸烁真阴","神倦瘛瘲","脉气虚弱","舌绛苔少","时时欲脱"], ["大定风珠"]⟩,
  ⟨1033, ["壮火尚盛"], ["不得用定风珠及复脉"]⟩,
  ⟨1033, ["邪少虚多"], ["不得用黄连阿胶汤"]⟩,
  ⟨1033, ["阴虚欲痉"], ["不得用青蒿鳖甲汤"]⟩,
  ⟨1035, ["痉厥神昏","舌短","烦躁","手少阴证未罢"], ["先牛黄紫雪辈开窍再复脉存阴三甲潜阳"]⟩]

theorem checked : valid paths = true := by decide

theorem trials (r : Path) (h : r ∈ paths) :
    answers r r.needs ≠ [] ∧ ∀ x ∈ r.needs, answers r (r.needs.filter (· != x)) = [] :=
  trial checked r h

def bans (g : List String) := ((paths.drop 6).take 3).flatMap (answers · g)

theorem independent :
    bans ["壮火尚盛"] = ["不得用定风珠及复脉"] ∧
    bans ["邪少虚多"] = ["不得用黄连阿胶汤"] ∧
    bans ["阴虚欲痉"] = ["不得用青蒿鳖甲汤"] ∧ bans [] = [] := by decide

def ordered (openTime preserveTime : Nat) := openTime < preserveTime
theorem stages : ordered 1 2 ∧ ∀ a b, ordered a b → ¬ordered b a :=
  ⟨Nat.lt_succ_self _,fun _ _ h => Nat.lt_asymm h⟩


def findings : List Finding := [
  { id := "WB03B.branches"
    question := "第十七条三禁是否要同时具备？第十八条开窍与存阴次序能否倒转？"
    evidence := [
      ⟨"WB03B", 1005, "十一、少陰溫病，真陰欲竭，壯火復熾，心中煩，不得臥者，黃連阿膠湯主之。"⟩,
      ⟨"WB03B", 1010, "十二、夜熱早涼，熱退無汗，熱自陰來者，青蒿鱉甲湯主之。"⟩,
      ⟨"WB03B", 1015, "十三、熱邪深入下焦，脈沉數，舌乾齒黑，手指但覺蠕動，急防痙厥，二甲復脈湯主之。"⟩,
      ⟨"WB03B", 1018, "即於加減復脈湯內，加生牡蠣五錢，生鱉甲八錢。"⟩,
      ⟨"WB03B", 1019, "十四、下焦溫病，熱深厥甚，脈細促，心中憺憺大動，甚則心中痛者，三甲復脈湯主之。"⟩,
      ⟨"WB03B", 1022, "即於二甲復脈湯內，加生龜板一兩。"⟩,
      ⟨"WB03B", 1023, "十五、既厥且噦（俗名呃忒），脈細而勁，小定風珠主之。"⟩,
      ⟨"WB03B", 1028, "十六、熱邪久羈，吸爍真陰，或因誤表，或因妄攻，神倦瘛瘲，脈氣虛弱，舌絳苔少，時時欲脫者，大定風珠主之。"⟩,
      ⟨"WB03B", 1033, "十七、壯火尚盛者，不得用定風珠、復脈。邪少虛多者，不得用黃連阿膠湯。陰虛欲痙者，不得用青蒿鱉甲湯。"⟩,
      ⟨"WB03B", 1034, "此諸方之禁也。前數方雖皆為存陰退熱而設，其中有以補陰之品，為退熱之用者；有一面補陰，一面搜邪者；有一面填陰，一面護陽者；各宜心領神會，不可混也。"⟩,
      ⟨"WB03B", 1035, "十八、痙厥神昏，舌短，煩躁，手少陰證未罷者，先與牛黃紫雪輩，開竅搜邪；再與復脈湯存陰，三甲潛陽，臨證細參，勿致倒亂。"⟩,
      ⟨"WB03B", 1036, "痙厥神昏，舌蹇煩躁，統而言之為厥陰證。然有手經足經之分，在上焦以清邪為主，清邪之後必繼以存陰；在下焦以存陰為主，存陰之先，若邪尚有餘，必先以搜邪。手少陰證未罷，如寸脈大，口氣重，顴"⟩]
    premises := [
      "三禁分别指向对应方法。欲痉、防痉和已发痉厥分开。误表或妄攻作为可能病史。",
      "先与、再与按严格时间先后，不补间隔，也不要求牛黄紫雪同用。"]
    result := "三项各能独立触发对应禁令。先开窍后存阴有相容时间实例，倒置不能同时满足该读法。方名定风珠所指范围仍保留原称。"
    status := .proved
    proofs := [``checked, ``trials, ``answers_iff, ``independent, ``stages]
    data := describeAll paths }]

end MedicalHarness.Studies.WB03B
