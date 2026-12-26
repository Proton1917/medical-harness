import MedicalHarness.Research
import MedicalHarness.Studies.WBCore

namespace MedicalHarness.Studies.WB02H
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.WBCore

def paths : List Path := [
  ⟨717, ["湿热上焦未清","里虚内陷","神识如蒙","舌滑","脉缓"], ["人参泻心汤加白芍"]⟩,
  ⟨722, ["湿热受自口鼻","由募原直走中道","不饥不食","机窍不灵"], ["三香汤"]⟩,
  ⟨727, ["吸受秽湿","三焦分布","热蒸头胀","身痛呕逆","小便不通","神识昏迷","舌白","渴不多饮"], ["先安宫牛黄丸续茯苓皮汤"]⟩,
  ⟨733, ["阳明湿温","气壅为哕"], ["新制桔皮竹茹汤"]⟩,
  ⟨738, ["三焦湿郁","升降失司","脘连腹胀","大便不爽"], ["一加减正气散"]⟩,
  ⟨744, ["三焦湿郁","脘闷","便溏","身痛","舌白","脉象模糊"], ["二加减正气散"]⟩,
  ⟨749, ["秽湿着里","舌黄脘闷","气机不宣"], ["三加减正气散"]⟩,
  ⟨754, ["秽湿着里","邪阻气分","舌白滑","脉右缓"], ["四加减正气散"]⟩,
  ⟨759, ["秽湿着里","脘闷便泄"], ["五加减正气散"]⟩,
  ⟨765, ["脉缓身痛","舌淡黄而滑","渴不多饮","汗出热解继而复热","内湿外湿相合"], ["黄芩滑石汤、发表攻里皆不可"]⟩,
  ⟨765, ["脉缓身痛","舌淡黄而滑","不渴","汗出热解继而复热","内湿外湿相合"], ["黄芩滑石汤、发表攻里皆不可"]⟩,
  ⟨770, ["阳明湿温","呕","不渴"], ["小半夏加茯苓汤"]⟩,
  ⟨770, ["阳明湿温","呕甚","痞"], ["半夏泻心汤去人参干姜大枣甘草加枳实生姜"]⟩,
  ⟨777, ["本条半夏泻心汤","虚"], ["复纳人参大枣"]⟩]

theorem checked : valid paths = true := by decide

theorem trials (r : Path) (h : r ∈ paths) :
    answers r r.needs ≠ [] ∧ ∀ x ∈ r.needs, answers r (r.needs.filter (· != x)) = [] :=
  trial checked r h

def withSevere := ["阳明湿温","呕","呕甚","痞"]
theorem two_models :
    answers paths[11] paths[11].needs ≠ [] ∧ answers paths[12] paths[11].needs = [] ∧
    answers paths[12] withSevere ≠ [] ∧ answers paths[11] withSevere = [] ∧
    answers paths[12] ("不渴" :: withSevere) ≠ [] ∧
    answers paths[11] ("不渴" :: withSevere) ≠ [] := by decide

theorem exact_second (g : List String) :
    answers paths[12] g ≠ [] ↔ "阳明湿温" ∈ g ∧ "呕甚" ∈ g ∧ "痞" ∈ g := by
  have h := matches_iff paths[12] g
  change (matchesPath paths[12] g = true ↔ ∀ x ∈ ["阳明湿温","呕甚","痞"], x ∈ g) at h
  simp at h
  unfold answers
  split
  · rename_i yes
    exact iff_of_true (by decide) (h.mp yes)
  · rename_i no
    exact iff_of_false (fun k => k rfl) (mt h.mpr no)


def findings : List Finding := [
  { id := "WB02H.branches"
    question := "第六十四条呕而不渴是否足以引出呕甚而痞支？"
    evidence := [
      ⟨"WB02H", 717, "五四、濕熱上焦未清，裡虛內陷，神識如蒙，舌滑脈緩，人參瀉心湯加白芍主之。"⟩,
      ⟨"WB02H", 718, "濕在上焦，若中陽不虛者，必始終在上焦，斷不內陷；或因中陽本虛，或因誤傷於藥，其勢必致內陷。濕之中人也，首如裹，目如蒙，熱能令人昏，故神識如蒙，此與熱邪直入包絡譫語神昏有間。裡虛故用"⟩,
      ⟨"WB02H", 722, "五五、濕熱受自口鼻，由募原直走中道，不飢不食，機竅不靈，三香湯主之。"⟩,
      ⟨"WB02H", 727, "五六、吸受穢濕，三焦分布，熱蒸頭脹，身痛嘔逆，小便不通，神識昏迷，舌白，渴不多飲，先宜芳香通神利竅，安宮牛黃丸；續用淡滲分消濁濕，茯苓皮湯。"⟩,
      ⟨"WB02H", 733, "五七、陽明濕溫，氣壅為噦者，新制桔皮竹茹湯主之。"⟩,
      ⟨"WB02H", 738, "五八、三焦濕鬱，升降失司，脘連腹脹，大便不爽，一加減正氣散主之。"⟩,
      ⟨"WB02H", 744, "五九、濕鬱三焦，脘悶，便溏，身痛，舌白，脈象模糊，二加減正氣散主之。"⟩,
      ⟨"WB02H", 749, "六十、穢濕著里，舌黃脘悶，氣機不宣，久則釀熱，三加減正氣散主之。"⟩,
      ⟨"WB02H", 754, "六一、穢濕著里，邪阻氣分，舌白滑，脈右緩，四加減正氣散主之。"⟩,
      ⟨"WB02H", 759, "六二、穢濕著里，脘悶便泄，五加減正氣散主之。"⟩,
      ⟨"WB02H", 764, "按今人以藿香正氣散，統治四時感冒，試問四時止一氣行令乎？抑各司一氣，且有兼氣乎？況受病之身軀臟腑，又各有不等乎？歷觀前五法，均用正氣散，而加法各有不同，亦可知用藥非絲絲入扣，不能中"⟩,
      ⟨"WB02H", 765, "六三、脈緩身痛，舌淡黃而滑，渴不多飲，或竟不渴，汗出熱解，繼而復熱，內不能運水穀之濕，外復感時令之濕，發表攻裡，兩不可施，誤認傷寒，必轉壞證，徒清熱則濕不退，徒祛濕則熱愈熾，黃芩滑"⟩,
      ⟨"WB02H", 770, "六四、陽明濕溫，嘔而不渴者，小半夏加茯苓湯主之；嘔甚而痞者，半夏瀉心湯去人參、乾薑、大棗、甘草加枳實、生薑主之。"⟩,
      ⟨"WB02H", 771, "嘔而不渴者，飲多熱少也，故主以小半夏加茯苓，逐其飲而嘔自止。嘔而兼痞，熱邪內陷，與飲相摶，有固結不通之患，故以半夏瀉心，去參、薑、甘、棗之補中，加枳實、生薑之宣胃也。"⟩,
      ⟨"WB02H", 777, "水八杯，煮取三杯，分三次服，虛者復納人參、大棗。"⟩]
    premises := [
      "按条文取呕甚且痞。注文呕而兼痞省略程度，不据此放宽。重例同时记录呕与呕甚以检验方向。",
      "五种正气散分列。汗出热解后复热保留先后，渴不多饮与不渴不互换。"]
    result := "只见呕而不渴不足。呕甚且痞未给不渴时只有第二支。补明不渴且记录呕时两支可以并存，原句没有给优先级。"
    status := .proved
    proofs := [``checked, ``trials, ``answers_iff, ``two_models, ``exact_second]
    data := describeAll paths }]

end MedicalHarness.Studies.WB02H
