import MedicalHarness.Studies.SWMoreCore

namespace MedicalHarness.Studies.SWMore01
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.SWCore
open MedicalHarness.Studies.SWMoreCore

def longevityRules : List Rule := [
  ⟨32, [⟨.context, "恬惔虚无"⟩], ⟨.effect, "真气从之"⟩⟩,
  ⟨32, [⟨.group, "上古人"⟩, ⟨.context, "德全不危"⟩], ⟨.effect, "度百岁"⟩⟩,
  ⟨32, [⟨.group, "上古人"⟩, ⟨.context, "德全不危"⟩], ⟨.effect, "动作不衰"⟩⟩,
  ⟨41, [⟨.group, "真人"⟩, ⟨.context, "提挈天地"⟩, ⟨.context, "把握阴阳"⟩, ⟨.context, "呼吸精气"⟩, ⟨.context, "独立守神"⟩, ⟨.context, "肌肉若一"⟩], ⟨.expected, "寿敝天地"⟩⟩,
  ⟨41, [⟨.group, "真人"⟩, ⟨.context, "提挈天地"⟩, ⟨.context, "把握阴阳"⟩, ⟨.context, "呼吸精气"⟩, ⟨.context, "独立守神"⟩, ⟨.context, "肌肉若一"⟩], ⟨.absence, "终时"⟩⟩,
  ⟨42, [⟨.group, "至人"⟩, ⟨.context, "淳德全道"⟩, ⟨.context, "和阴阳调四时"⟩, ⟨.context, "去世离俗"⟩, ⟨.context, "积精全神"⟩], ⟨.expected, "益寿而强"⟩⟩,
  ⟨42, [⟨.group, "至人"⟩, ⟨.context, "淳德全道"⟩, ⟨.context, "和阴阳调四时"⟩, ⟨.context, "去世离俗"⟩, ⟨.context, "积精全神"⟩], ⟨.relation, "亦归真人"⟩⟩,
  ⟨43, [⟨.group, "圣人"⟩, ⟨.context, "处天地之和"⟩, ⟨.context, "从八风"⟩, ⟨.context, "适嗜欲"⟩, ⟨.context, "无恚嗔"⟩, ⟨.context, "恬愉自得"⟩], ⟨.effect, "形体不敝"⟩⟩,
  ⟨43, [⟨.group, "圣人"⟩, ⟨.context, "处天地之和"⟩, ⟨.context, "从八风"⟩, ⟨.context, "适嗜欲"⟩, ⟨.context, "无恚嗔"⟩, ⟨.context, "恬愉自得"⟩], ⟨.effect, "精神不散"⟩⟩,
  ⟨43, [⟨.group, "圣人"⟩, ⟨.context, "处天地之和"⟩, ⟨.context, "从八风"⟩, ⟨.context, "适嗜欲"⟩, ⟨.context, "无恚嗔"⟩, ⟨.context, "恬愉自得"⟩], ⟨.expected, "可以百数"⟩⟩,
  ⟨44, [⟨.group, "贤人"⟩, ⟨.context, "法天地象日月"⟩, ⟨.context, "别星辰四时"⟩, ⟨.context, "从上古合同于道"⟩], ⟨.expected, "益寿"⟩⟩,
  ⟨44, [⟨.group, "贤人"⟩, ⟨.context, "法天地象日月"⟩, ⟨.context, "别星辰四时"⟩, ⟨.context, "从上古合同于道"⟩], ⟨.relation, "有极时"⟩⟩]

theorem longevityRows : Supports longevityRules := everyRow _

theorem longevityTest1 : Test longevityRules
    [⟨.group, "贤人"⟩, ⟨.context, "法天地象日月"⟩, ⟨.context, "别星辰四时"⟩, ⟨.context, "从上古合同于道"⟩]
    [⟨.group, "真人"⟩, ⟨.context, "提挈天地"⟩, ⟨.context, "把握阴阳"⟩, ⟨.context, "呼吸精气"⟩, ⟨.context, "独立守神"⟩, ⟨.context, "肌肉若一"⟩] ⟨.relation, "有极时"⟩ :=
  test (by decide) (by decide)

theorem longevityTest2 : Test longevityRules
    [⟨.group, "上古人"⟩, ⟨.context, "德全不危"⟩]
    [⟨.group, "圣人"⟩, ⟨.context, "处天地之和"⟩, ⟨.context, "从八风"⟩, ⟨.context, "适嗜欲"⟩, ⟨.context, "无恚嗔"⟩, ⟨.context, "恬愉自得"⟩] ⟨.effect, "动作不衰"⟩ :=
  test (by decide) (by decide)

def findings : List Finding := [
  { id := "SW01.longevity"
    question := "黄帝所述四种人能否都以百岁为同一终点？"
    premises := ["区分歧伯论古人、黄帝转述四类人。可能、极时、无终时分开。",
      "各条按列出的对象与条件单向读取。未载的判断不作否定，不跨表递推。"]
    evidence := [⟨"SW01", 32, "「夫上古聖人之教下也，皆謂之虛邪賊風，避之有時，恬惔虛无，真氣從之，精神內守，病安從來。是以志閑而少欲，心安而不懼，形勞而不倦。氣從以順，各從其欲，皆得所願。故美其食，任其服，樂其俗，高下不相慕，其民故曰朴。是以嗜欲不能勞其目，淫邪不能惑其心。愚智賢不肖，不懼於物，故合於道。所以能年皆度百歲，而動作不衰者，以其德全不危也。」"⟩,
      ⟨"SW01", 41, "黃帝曰：「余聞上古有真人者，提挈天地，把握陰陽。呼吸精氣，獨立守神，肌肉若一，故能壽敝天地，无有終時，此其道生。"⟩,
      ⟨"SW01", 42, "「中古之時，有至人者，淳德全道，和於陰陽，調於四時，去世離俗，積精全神。游行天地之間，視聽八達之外。此蓋益其壽命而強者也，亦歸於真人。"⟩,
      ⟨"SW01", 43, "「其次有聖人者，處天地之和，從八風之理，適嗜欲於世俗之間，无恚嗔之心，行不欲離於世，被服章，舉不欲觀於俗，外不勞形於事，內无思想之患，以恬愉為務，以自得為功，形體不敝，精神不散，亦可以百數。"⟩,
      ⟨"SW01", 44, "「其次有賢人者，法則天地，象似日月，辯列星辰，逆從陰陽，分別四時，將從上古，合同於道，亦可使益壽而有極時。」"⟩]
    status := .proved
    result := "贤人益寿有极，真人叙述无终时。圣人的可以百数不等于度百岁仍不衰。至人亦归真人未作双向同义。"
    proofs := [``SWCore.coherent, ``longevityRows, ``longevityTest1, ``longevityTest2]
    data := describe longevityRules [
      [⟨.group, "贤人"⟩, ⟨.context, "法天地象日月"⟩, ⟨.context, "别星辰四时"⟩, ⟨.context, "从上古合同于道"⟩],
      [⟨.group, "真人"⟩, ⟨.context, "提挈天地"⟩, ⟨.context, "把握阴阳"⟩, ⟨.context, "呼吸精气"⟩, ⟨.context, "独立守神"⟩, ⟨.context, "肌肉若一"⟩],
      [⟨.group, "上古人"⟩, ⟨.context, "德全不危"⟩],
      [⟨.group, "圣人"⟩, ⟨.context, "处天地之和"⟩, ⟨.context, "从八风"⟩, ⟨.context, "适嗜欲"⟩, ⟨.context, "无恚嗔"⟩, ⟨.context, "恬愉自得"⟩]] [
      (32,"病安从来是反问，未改写为绝无疾病。")] }]

end MedicalHarness.Studies.SWMore01

