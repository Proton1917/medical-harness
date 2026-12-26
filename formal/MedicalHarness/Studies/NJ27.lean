import MedicalHarness.Research
import MedicalHarness.Studies.NJCore

namespace MedicalHarness.Studies.NJ27
open MedicalHarness.Research MedicalHarness.Export
open MedicalHarness.Studies.NJCore

def overflow : Table := [
  (["络脉满溢"], ["诸经不能复拘"]),
  (["沟渠溢满","天雨"], ["不能复图"])]

theorem overflow_cases :
    applyTable overflow ["络脉满溢"] = ["诸经不能复拘"] ∧
    applyTable overflow ["天雨"] = [] := by decide

def routes : Table := [
  (["督"], ["下极之俞","脊里","风府","脑"]),
  (["任"], ["中极之下","毛际","腹里","关元","咽喉"]),
  (["冲"], ["气冲","足阳明","夹脐","胸中"]),
  (["带"], ["季胁","回身一周"]),
  (["阳蹻"], ["跟中","外踝","风池"]),
  (["阴蹻"], ["跟中","内踝","咽喉","交贯冲脉"]),
  (["阳维"], ["诸阳会","维络于身"]),
  (["阴维"], ["诸阴交","维络于身"]),
  (["人脉隆盛"], ["入八脉","不环周"]),
  (["受邪气","蓄"], ["肿热","砭射之"])]

theorem routes_cases :
    applyTable routes ["阳蹻"] = ["跟中","外踝","风池"] ∧
    applyTable routes ["阴蹻"] = ["跟中","内踝","咽喉","交贯冲脉"] ∧
    applyTable routes ["任"] = ["中极之下","毛际","腹里","关元","咽喉"] := by decide

def symptoms : Table := [
  (["阳维"], ["苦寒热"]),
  (["阴维"], ["苦心痛"]),
  (["阴蹻"], ["阳缓阴急"]),
  (["阳蹻"], ["阴缓阳急"]),
  (["冲"], ["逆气","里急"]),
  (["督"], ["脊强","厥"]),
  (["任"], ["内苦结"]),
  (["带"], ["腹满","腰溶溶若坐水中"]),
  (["任","男"], ["七疝"]),
  (["任","女"], ["瘕聚"]),
  (["阴阳不能相维"], ["怅然失志","不能自收持"])]

theorem symptoms_cases :
    applyTable symptoms ["阴蹻"] = ["阳缓阴急"] ∧
    applyTable symptoms ["阳蹻"] = ["阴缓阳急"] ∧
    applyTable symptoms ["任"] = ["内苦结"] ∧
    applyTable symptoms ["任","男"] = ["内苦结","七疝"] ∧
    applyTable symptoms ["任","女"] = ["内苦结","瘕聚"] := by decide


def names := ["阳维","阴维","阳蹻","阴蹻","冲","督","任","带"]
def mainEntries (t : Table) := (t.take 8).flatMap Prod.fst
theorem registry : names.length = 8 ∧ names.Nodup ∧ 12 + 15 = 27 ∧
    (mainEntries routes).Nodup ∧ names ⊆ mainEntries routes ∧ mainEntries routes ⊆ names ∧
    (mainEntries symptoms).Nodup ∧ names ⊆ mainEntries symptoms ∧ mainEntries symptoms ⊆ names :=
  by decide

theorem crossing :
    ∃ a ∈ names, ∃ b ∈ names, a ≠ b ∧
    "跟中" ∈ applyTable routes [a] ∧ "跟中" ∈ applyTable routes [b] ∧
    "外踝" ∈ applyTable routes [a] ∧ "外踝" ∉ applyTable routes [b] :=
  ⟨"阳蹻",by decide,"阴蹻",by decide,by decide⟩

def findings : List Finding := [
  { id := "NJ27.overflow"
    question := "二十七难的八脉名录与二十七气能否直接合并？"
    evidence := [⟨"NJ27", 174, "二十七難曰：脈有奇經八脈者，不拘於十二經，何也？"⟩,
      ⟨"NJ27", 175, "然，有陽維，有陰維，有陽蹻，有陰蹻，有衝，有督，有任，有帶之脈，凡此八脈者，皆不拘於經，故曰奇經八脈也。"⟩,
      ⟨"NJ27", 176, "經有十二，絡有十五，凡二十七氣，相隨上下，何獨不拘於經也？"⟩,
      ⟨"NJ27", 177, "然，聖人圖設溝渠，通利水道，以備不然，天雨降下，溝渠溢滿，當此之時，霶霈妄行（或作「作」。），聖人不能復圖也。此絡脈滿溢，諸經不能復拘也。"⟩]
    premises := ["十二经、十五络按原文合计二十七气。以沟渠满溢解释不拘，妄行和作保留异读。"]
    result := "八名互异，和路径、病候名录双向核对相合。原计数没有再加八。沟渠譬喻未转成独立生理定律。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``overflow_cases, ``registry]
    data := Json.obj [("判断",tableData overflow [["络脉满溢"],["天雨"]]),("八脉",.strings names)] },
  { id := "NJ27.routes"
    question := "二十八难路径相交能否判为同脉？"
    evidence := [⟨"NJ27", 180, "二十八難曰：其奇經八脈者，既不拘於十二經，皆何起何繼也？"⟩,
      ⟨"NJ27", 181, "然，督脈者，起於下極之俞，並於脊裏，上至風府，入屬於腦。任脈者，起於中極之下，以上毛際，循腹裏，上關元，至咽喉（或作「喉咽」。）。衝脈者，起於氣衝，並足陽明之經，夾齊上行，至胸中而散也。帶脈者，起於季脇，迴身一周。陽蹻脈者，起於跟中，循外踝上行，入風池。陰蹻脈者，亦起於跟中，循內踝上行，至咽喉，交貫衝脈。陽維、陰維者，維絡於身，溢畜不能環流灌溉諸經者也。故陽維起於諸陽會也，陰維起於諸陰交也。比於聖人圖設溝渠，溝渠滿溢，流於深湖，故聖人不能拘通也，而人脈隆盛，入於八脈而不環周，故十二經亦不能拘之。其受邪氣，畜則腫熱，砭射之也。"⟩]
    premises := ["只据所列路径，起处也作为节点。吸收多处简称时只省本题脉字。任脉咽喉异作喉咽，另用共同起处检验。"]
    result := "阳蹻与阴蹻同起跟中，所循外踝、内踝不同，名亦不同。任脉与阴蹻还可在正文咽喉相交。"
    status := .refuted
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``routes_cases, ``registry, ``crossing]
    data := tableData routes [["阳蹻"],["阴蹻"],["任"]] },
  { id := "NJ27.symptoms"
    question := "二十九难八脉为病各有什么条件？"
    evidence := [⟨"NJ27", 184, "二十九難曰：奇經之為病何如？"⟩,
      ⟨"NJ27", 185, "然，陽維維於陽，陰維維於陰，陰陽不能自相維，則悵然失志，溶溶不能自收持。陽維為病苦寒熱，陰維為病苦心痛。陰蹻為病，陽緩而陰急。陽蹻為病，陰緩而陽急。衝之為病，逆氣而裏急。督之為病，脊強而厥。任之為病，其內苦結，男子為七疝，女子為瘕聚。帶之為病，腹滿，腰溶溶若坐水中。此奇經八脈之為病也。"⟩]
    premises := ["以脉名为该脉为病的缩写。任脉男女条加于内苦结。阴阳不能相维另列。"]
    result := "八脉均有病候。阴阳蹻交换缓急，任脉只在相应附加条件下列七疝或瘕聚。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``symptoms_cases, ``registry]
    data := tableData symptoms [["阴蹻"],["阳蹻"],["任"],["任","男"],["任","女"]] }]

end MedicalHarness.Studies.NJ27
