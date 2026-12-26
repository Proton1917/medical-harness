import MedicalHarness.Research
import MedicalHarness.Studies.WBCore

namespace MedicalHarness.Studies.WB02J
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.WBCore

def paths : List Path := [
  ⟨823, ["湿甚为热","疟邪痞结心下","舌白口渴","烦躁自利","先身痛后心下亦痛"], ["泻心汤"]⟩,
  ⟨826, ["疮家湿疟"], ["忌发散、苍术白虎汤加草果"]⟩,
  ⟨830, ["背寒","胸中痞结","疟来日晏","邪渐入阴"], ["草果知母汤"]⟩,
  ⟨837, ["疟伤胃阳","气逆不降","热劫胃液","不饥不饱","不食不便","渴不欲饮","味变酸浊"], ["加减人参泻心汤"]⟩,
  ⟨843, ["疟伤胃阴","不饥不饱","不便","潮热","食则烦热愈加","津液不复"], ["麦冬麻仁汤"]⟩,
  ⟨848, ["太阴脾疟","寒起四末","不渴多呕","热聚心胸"], ["黄连白芍汤"]⟩,
  ⟨848, ["本条脾疟","烦躁甚"], ["可另服牛黄丸"]⟩,
  ⟨853, ["太阴脾疟","脉濡寒热","疟来日迟","腹微满","四肢不暖"], ["露姜饮"]⟩,
  ⟨858, ["太阴脾疟","脉弦而缓","寒战"], ["不宜苦辛寒、加味露姜饮"]⟩,
  ⟨863, ["中焦疟","寒热久不止","气虚留邪"], ["补中益气汤"]⟩,
  ⟨868, ["脉左弦","暮热早凉","汗解渴饮","少阳疟偏热重"], ["青蒿鳖甲汤"]⟩,
  ⟨870, ["少阳疟","如伤寒证"], ["小柴胡汤"]⟩,
  ⟨870, ["少阳疟","如伤寒证","渴甚"], ["去半夏加栝蒌根"]⟩,
  ⟨870, ["少阳疟","如伤寒证","脉弦迟"], ["小柴胡加干姜陈皮汤"]⟩]

theorem checked : valid paths = true := by decide

theorem trials (r : Path) (h : r ∈ paths) :
    answers r r.needs ≠ [] ∧ ∀ x ∈ r.needs, answers r (r.needs.filter (· != x)) = [] :=
  trial checked r h

def fits (similar fever assigned : Prop) :=
  similar ∧ fever ∧ (similar → fever → "小柴胡汤" ∈ answers paths[11] paths[11].needs) ∧
    (assigned → similar)

theorem no_identification :
    (∃ p : Prop, fits True True p ∧ p) ∧ (∃ p : Prop, fits True True p ∧ ¬p) :=
  ⟨⟨True, ⟨trivial,trivial,fun _ _ => by decide,id⟩,trivial⟩,
    ⟨False, ⟨trivial,trivial,fun _ _ => by decide,False.elim⟩,id⟩⟩

theorem changed :
    answers paths[12] (paths[11].needs ++ ["脉弦迟"]) = [] ∧
    answers paths[13] (paths[11].needs ++ ["渴甚"]) = [] := by decide


def findings : List Finding := [
  { id := "WB02J.branches"
    question := "少阳疟如伤寒证能据此判为《伤寒论》中的同一病类吗？"
    evidence := [
      ⟨"WB02J", 823, "七四、濕甚為熱，瘧邪痞結心下，舌白口渴。煩躁自利，初身痛，繼則心下亦痛，瀉心湯主之。"⟩,
      ⟨"WB02J", 826, "七五、瘡家濕瘧，忌用發散，蒼朮白虎湯加草果主之。"⟩,
      ⟨"WB02J", 830, "七六、背寒，胸中痞結，瘧來日晏，邪漸入陰，草果知母湯主之。"⟩,
      ⟨"WB02J", 835, "按此方即吳又可之達原飲去檳榔，加半夏、烏梅、薑汁。治中焦熱結陽陷之證，最為合拍；吳氏乃以治不兼濕邪之溫疫初起，其謬甚矣。"⟩,
      ⟨"WB02J", 837, "七七、瘧傷胃陽，氣逆不降，熱劫胃液，不飢不飽，不食不便，渴不欲飲，味變酸濁，加減人參瀉心湯主之。"⟩,
      ⟨"WB02J", 843, "七八、瘧傷胃陰，不飢不飽，不便，潮熱，得食則煩熱愈加，津液不復者，麥冬麻仁湯主之。"⟩,
      ⟨"WB02J", 848, "七九、太陰脾瘧，寒起四末，不渴多嘔，熱聚心胸，黃連白芍湯主之，煩躁甚者，可另服牛黃丸一丸。"⟩,
      ⟨"WB02J", 853, "八十、太陰脾瘧，脈濡寒熱，瘧來日遲。腹微滿，四肢不暖，露姜飲主之。"⟩,
      ⟨"WB02J", 858, "八一、太陰脾瘧，脈弦而緩，寒戰，甚則嘔吐噫氣，腹鳴溏泄，苦辛寒法，不中與也；苦辛溫法，加味露姜飲主之。"⟩,
      ⟨"WB02J", 863, "八二、中焦瘧，寒熱久不止，氣虛留邪，補中益氣湯主之。"⟩,
      ⟨"WB02J", 868, "八三、脈左弦，暮熱早涼，汗解渴飲，少陽瘧偏於熱重者，青蒿鱉甲湯主之。"⟩,
      ⟨"WB02J", 870, "八四、少陽瘧如傷寒證者，小柴胡湯主之。渴甚者去半夏，加栝蔞根；脈弦遲者，小柴胡加乾薑陳皮湯主之。"⟩,
      ⟨"WB02J", 871, "少陽瘧如傷寒少陽證，乃偏於寒重而熱輕，故仍從小柴胡法。若內躁渴甚，則去半夏之燥，加栝蔞根生津止渴。脈弦遲則寒更重矣，金匱謂脈弦遲者，當溫之，故於小柴胡湯內，加乾薑、陳皮溫中，且能由"⟩]
    premises := [
      "如字只记录相似。即使附加同类者相似，也未假设其逆向。少阳疟、相似和本条方证固定。",
      "渴甚与脉弦迟分别触发变化，前条偏热重不移入本条。"]
    result := "同类与不同类均可满足相似和本条方证。两种加减缺各自条件时不能互推。各方药性和前人制方沿革未作证明。"
    status := .insufficient
    proofs := [``checked, ``trials, ``answers_iff, ``no_identification, ``changed]
    data := describeAll paths }]

end MedicalHarness.Studies.WB02J
