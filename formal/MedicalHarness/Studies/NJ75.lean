import MedicalHarness.Research
import MedicalHarness.Studies.NJCore

namespace MedicalHarness.Studies.NJ75
open MedicalHarness.Research MedicalHarness.Export
open MedicalHarness.Studies.NJCore

def balance : Table := [
  (["木欲实"], ["金当平"]),
  (["火欲实"], ["水当平"]),
  (["土欲实"], ["木当平"]),
  (["金欲实"], ["火当平"]),
  (["水欲实"], ["土当平"]),
  (["东方实"], ["肝实"]),
  (["西方虚"], ["肺虚"]),
  (["东方实","西方虚"], ["泻南火","补北水","欲令金不得平木"]),
  (["南火"], ["木之子"]),
  (["北水"], ["木之母","水胜火"]),
  (["子"], ["能令母实"]),
  (["母"], ["能令子虚"])]

theorem balance_cases :
    applyTable balance ["东方实","西方虚"] = ["肝实","肺虚","泻南火","补北水","欲令金不得平木"] ∧
    applyTable balance ["东方虚","西方实"] = [] ∧
    applyTable balance ["木欲实"] = ["金当平"] := by decide

def sequence : Table := [
  (["当补"], ["从卫取气"]),
  (["当泻"], ["从营置气"]),
  (["阳不足","阴有余"], ["补阳","泻阴"]),
  (["阴不足","阳有余"], ["补阴","泻阳"])]

theorem sequence_cases :
    applyTable sequence ["阳不足","阴有余"] = ["补阳","泻阴"] ∧
    applyTable sequence ["阴不足","阳有余"] = ["补阴","泻阳"] ∧
    applyTable sequence ["阴不足"] = [] ∧
    applyTable sequence ["当补"] = ["从卫取气"] ∧
    applyTable sequence ["当泻"] = ["从营置气"] := by decide


theorem five : (balance.take 5).length = 5 ∧ ((balance.take 5).map Prod.fst).Nodup ∧
    ((balance.take 5).map Prod.snd).Nodup := by decide

def condition (yangLow : Bool) :=
  if yangLow then ["阳不足","阴有余"] else ["阴不足","阳有余"]
def plan (yangLow : Bool) :=
  if yangLow then ["补阳","泻阴"] else ["补阴","泻阳"]

theorem swapped (x : Bool) :
    applyTable sequence (condition x) = plan x ∧
    applyTable sequence (condition (!x)) ≠ plan x ∧
    applyTable sequence (condition x) ≠ (plan x).reverse := by cases x <;> decide

def findings : List Finding := [
  { id := "NJ75.balance"
    question := "七十五难东方实、西方虚互换后，泻南补北仍有同一依据吗？"
    evidence := [⟨"NJ75", 413, "七十五難曰：經言東方實，西方虛，瀉南方，補北方，何謂也？"⟩,
      ⟨"NJ75", 414, "然，金木水火土，當更相平。東方木也，西方金也。木欲實，金當平之；火欲實，水當平之；土欲實，木當平之；金欲實，火當平之；水欲實，土當平之。東方肝也，則知肝實；西方肺也，則知肺虛。瀉南方火，補北方水。南方火，火者木之子也；北方水，水者木之母也，水勝火。子能令母實，母能令子虛，故瀉火補水，欲令金不得平木也。經曰不能治其虛，何問其餘，此之謂也。"⟩]
    premises := ["木欲实等五项是应当相平。东方肝木、西方肺金另按实虚对应。","南火木子、北水木母、水胜火为解释。欲令金不得平木照原句记目的，未改字或视为已实现。"]
    result := "五项所平与当平者各不重复。原方位实虚触发肝实肺虚和泻火补水，互换后本问条件不再满足。这是保留不字的原读。另按滑寿校读，见本批目的与结果的对照。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``balance_cases, ``five]
    data := tableData balance [["东方实","西方虚"],["东方虚","西方实"],["木欲实"]] },
  { id := "NJ75.sequence"
    question := "七十六难交换阴阳有余不足，先后和对象各怎样变化？"
    evidence := [⟨"NJ75", 417, "七十六難曰：何謂補瀉？當補之時，何所取氣？當瀉之時，何所置氣？"⟩,
      ⟨"NJ75", 418, "然，當補之時，從衛取氣；當瀉之時，從榮置氣。其陽氣不足，陰氣有餘，當先補其陽，而後瀉其陰。陰氣不足，陽氣有餘，當先補其陰，而後瀉其陽。榮衛通行，此其要也。"⟩]
    premises := ["补与泻分别配从卫取气、从营置气。每支须一方明确不足且另一方有余。先后按列表顺序检验。"]
    result := "两支均先补不足方，再泻有余方。交换后保留旧对象或颠倒步骤均不合。只见一方不足不能推出另一方有余。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``sequence_cases, ``swapped]
    data := tableData sequence [["阳不足","阴有余"],["阴不足","阳有余"],["阴不足"],["当补"],["当泻"]] }]

end MedicalHarness.Studies.NJ75
