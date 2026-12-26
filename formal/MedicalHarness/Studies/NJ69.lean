import MedicalHarness.Research
import MedicalHarness.Studies.NJCore

namespace MedicalHarness.Studies.NJ69
open MedicalHarness.Research MedicalHarness.Export
open MedicalHarness.Studies.NJCore

def mother : Table := [
  (["虚"], ["补其母"]),
  (["实"], ["泻其子"]),
  (["不实","不虚"], ["正经自病","不中他邪","自取其经"]),
  (["补泻均适用"], ["先补后泻"])]

theorem mother_cases :
    applyTable mother ["不实","不虚"] = ["正经自病","不中他邪","自取其经"] ∧
    applyTable mother ["不实"] = [] ∧
    applyTable mother [] = [] ∧
    applyTable mother ["虚"] = ["补其母"] ∧
    applyTable mother ["实"] = ["泻其子"] := by decide

def depth : Table := [
  (["春夏"], ["阳气人气在上","浅取","初沉至肾肝","致一阴"]),
  (["秋冬"], ["阳气人气在下","深取","初浅浮至心肺","致一阳"]),
  (["春夏","得气","正文"], ["引持之阳"]),
  (["秋冬","得气","正文"], ["推内之阴"]),
  (["春夏","得气","对调"], ["引持之阴"]),
  (["秋冬","得气","对调"], ["推内之阳"])]

theorem depth_cases :
    applyTable depth ["春夏","得气","正文"] = ["阳气人气在上","浅取","初沉至肾肝","致一阴","引持之阳"] ∧
    applyTable depth ["春夏","得气","对调"] = ["阳气人气在上","浅取","初沉至肾肝","致一阴","引持之阴"] ∧
    applyTable depth ["秋冬","得气","正文"] = ["阳气人气在下","深取","初浅浮至心肺","致一阳","推内之阴"] ∧
    applyTable depth ["秋冬","得气","对调"] = ["阳气人气在下","深取","初浅浮至心肺","致一阳","推内之阳"] := by decide

def avoid : Table := [
  (["刺营"], ["要求无伤卫"]),
  (["刺卫"], ["要求无伤营"]),
  (["针阳"], ["卧针"]),
  (["刺阴"], ["先左手摄按营俞"]),
  (["刺阴","已摄按","气散"], ["乃内针"])]

theorem avoid_cases :
    applyTable avoid ["刺营"] = ["要求无伤卫"] ∧
    applyTable avoid ["刺阴","已摄按"] = ["先左手摄按营俞"] ∧
    applyTable avoid ["刺阴","已摄按","气散"] = ["先左手摄按营俞","乃内针"] := by decide

def follow : Table := [
  (["知营卫流行","知经脉往来"], ["随逆顺取之"]),
  (["知内外表里"], ["随阴阳调之"])]

theorem follow_cases :
    applyTable follow ["知营卫流行"] = [] ∧
    applyTable follow ["知营卫流行","知经脉往来"] = ["随逆顺取之"] ∧
    applyTable follow ["知内外表里"] = ["随阴阳调之"] := by decide

def well : Table := [
  (["当刺井","井木","荥火","火为木子"], ["以荥泻之"]),
  (["补"], ["不可作泻"]),
  (["泻"], ["不可作补"])]

theorem well_cases :
    applyTable well ["当刺井","井木","荥火","火为木子"] = ["以荥泻之"] ∧
    applyTable well ["当刺井","井金","荥火","火为木子"] = [] ∧
    applyTable well ["补"] = ["不可作泻"] := by decide

def times : Table := [
  (["春"], ["井","肝"]),
  (["夏"], ["荥","心"]),
  (["季夏"], ["俞","脾"]),
  (["秋"], ["经","肺"]),
  (["冬"], ["合","肾"]),
  (["肝病假令"], ["色青","臊臭","喜酸","喜呼","喜泣"])]

theorem times_cases :
    applyTable times ["夏"] = ["荥","心"] ∧
    applyTable times ["季夏"] = ["俞","脾"] ∧
    applyTable times ["肝病假令"] = ["色青","臊臭","喜酸","喜呼","喜泣"] := by decide


def facts (weak full : Option Bool) : Terms :=
  (match weak with | some true => ["虚"] | some false => ["不虚"] | none => []) ++
  (match full with | some true => ["实"] | some false => ["不实"] | none => [])

theorem explicitOnly (a b : Option Bool) :
    "自取其经" ∈ applyTable mother (facts a b) ↔ a = some false ∧ b = some false := by
  cases a with
  | none => cases b with
    | none => decide
    | some x => cases x <;> decide
  | some y =>
    cases b with
    | none => cases y <;> decide
    | some x => cases x <;> cases y <;> decide

theorem unknown_open :
    facts none none ⊆ facts (some false) (some false) ∧
    facts none none ⊆ facts (some true) (some false) ∧
    "自取其经" ∈ applyTable mother (facts (some false) (some false)) ∧
    "自取其经" ∉ applyTable mother (facts (some true) (some false)) ∧
    "补其母" ∈ applyTable mother (facts (some true) (some false)) := by decide

theorem outcome_open :
    ∃ a b : Terms × Bool, a.1 = applyTable avoid ["刺营"] ∧ b.1 = a.1 ∧
    "要求无伤卫" ∈ a.1 ∧ a.2 = true ∧ b.2 = false :=
  ⟨(applyTable avoid ["刺营"],true),(applyTable avoid ["刺营"],false),by decide⟩

theorem four : (((times.take 5).flatMap Prod.fst).map fun k =>
    if k = "季夏" then "夏" else k).eraseDups.length = 4 ∧
    (applyTable times ["肝病假令"]).length = 5 := by decide

def findings : List Finding := [
  { id := "NJ69.mother"
    question := "六十九难虚实未记可否比照不实不虚取本经？"
    evidence := [⟨"NJ69", 385, "六十九難曰：經言虛者補之，實者瀉之，不實不虛（或作「不虛不實」。），以經取之，何謂也？"⟩,
      ⟨"NJ69", 386, "然，虛者補其母，實者瀉其子，當先補之，然後瀉之。不實不虛（或作「不虛不實」。），以經取之者，是正經自病（或作「自生病」。），不中他邪也，當自取其經，故言以經取之。"⟩]
    premises := ["虚实各自可记真、假或未知。不实不虚及倒序异文都要求明确双否定。自病或自生病均保留不中他邪的解释。","先补后泻只规定两者均有适用对象时的顺序，不强制对同一对象兼施。"]
    result := "明确双否定才进入取本经支。未知状态可以补录为双否定，也可补录为虚，故原记录不足以决定取本经。"
    status := .insufficient
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``mother_cases, ``unknown_open, ``explicitOnly]
    data := tableData mother [["不实","不虚"],["不实"],[],["虚"],["实"]] },
  { id := "NJ69.depth"
    question := "七十难四时浅深与初下针的层次是否相同？"
    evidence := [⟨"NJ69", 389, "七十難曰：春夏刺淺，秋冬刺深者，何謂也？"⟩,
      ⟨"NJ69", 390, "然，春夏者，陽氣在上，人氣亦在上，故當淺取之。秋冬者，陽氣在下，人氣亦在下，故當深取之。"⟩,
      ⟨"NJ69", 391, "春夏必（或作「各」。）致一陰，秋冬必（或作「各」。）致一陽者，何謂也？"⟩,
      ⟨"NJ69", 392, "然，春夏溫，必致一陰者，初下針，沉之至腎肝之部，得氣，引持之陽（或作「陰」，與下文「陽」字倒。）也；秋冬寒，必致一陽者，初內針，淺而浮之，至心肺之部，得氣，推內之陰（或作「陽」，與上倒。）也。是謂春夏必致一陰，秋冬必致一陽。"⟩]
    premises := ["分所当取、初至之部、得气后方向三层。必与各均暂按各季处理。后段阴阳互倒另表。"]
    result := "春夏浅取而初沉，秋冬深取而初浅。对调末字只改得气后的方向，不能消除前两层的区别。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``depth_cases]
    data := tableData depth [["春夏","得气","正文"],["春夏","得气","对调"],["秋冬","得气","正文"],["秋冬","得气","对调"]] },
  { id := "NJ69.avoid"
    question := "七十一难无伤的要求能否充当未受伤的事实？"
    evidence := [⟨"NJ69", 395, "七十一難曰：經言刺榮無傷衛，刺衛無傷榮，何謂也？"⟩,
      ⟨"NJ69", 396, "然，鍼陽者，臥鍼而刺之；刺陰者，先以左手攝按所針榮俞之處，氣散乃內針，是謂刺榮無傷衛，刺衛無傷榮也。"⟩]
    premises := ["经言作避伤要求。答辞按阴阳分法记次序。"]
    result := "避伤要求没有给出操作结果。针阴时只有先摄按而未记气散，也未达到所述后一步条件。"
    status := .insufficient
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``avoid_cases, ``outcome_open]
    data := tableData avoid [["刺营"],["刺阴","已摄按"],["刺阴","已摄按","气散"]] },
  { id := "NJ69.follow"
    question := "七十二难迎随和调气所据是否相同？"
    evidence := [⟨"NJ69", 399, "七十二難曰：經言能知迎隨之氣，可令調之。調氣之方，必在陰陽。何謂也？"⟩,
      ⟨"NJ69", 400, "然，所謂迎隨者，知榮衛之流行，經脈之往來也，隨其逆順而取之，故曰迎隨。調氣之方，必在陰陽者，知其內外表裏，隨其陰陽而調之，故曰調氣之方，必在陰陽。"⟩]
    premises := ["按答辞分别记营卫流行、经脉往来及内外表里。"]
    result := "迎随所据要求前两项，调气之方另据内外表里、阴阳。单知营卫流行不等于兼知经脉往来。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``follow_cases]
    data := tableData follow [["知营卫流行"],["知营卫流行","知经脉往来"],["知内外表里"]] },
  { id := "NJ69.well"
    question := "七十三难以荥泻之依赖什么母子前提？"
    evidence := [⟨"NJ69", 403, "七十三難曰：諸井者，肌肉淺薄，氣少，不足使也，刺之奈何？"⟩,
      ⟨"NJ69", 404, "然，諸井者，木也；滎者，火也，火者，木之子。當刺井者，以滎瀉之。故經言補者不可以為瀉，瀉者不可以為補，此之謂也。"⟩]
    premises := ["只在所问肌肉浅薄、气少的井例内取井木、荥火，不外推到六十四难阳井金。"]
    result := "当刺井和木火母子关系共同给以荥泻。把井木改为井金，原支不再触发。补泻互不可代为禁则。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``well_cases]
    data := tableData well [["当刺井","井木","荥火","火为木子"],["当刺井","井金","荥火","火为木子"],["补"]] },
  { id := "NJ69.times"
    question := "七十四难四时为何列五项，肝病例的五与色如何处理？"
    evidence := [⟨"NJ69", 407, "七十四難曰：經言春刺井，夏刺滎，季夏刺俞，秋刺經，冬刺合者，何謂也？"⟩,
      ⟨"NJ69", 408, "然，春刺井者，邪在肝；夏刺滎者，邪在心；季夏刺俞者，邪在脾；秋刺經者，邪在肺；冬刺合者，邪在腎。"⟩,
      ⟨"NJ69", 409, "其肝、心、脾、肺、腎而繫於春、夏、秋、冬者，何也？"⟩,
      ⟨"NJ69", 410, "然，五藏一病輒有五也（或作「色」。），假令肝病，色青者肝也，臊臭者肝也，喜酸者肝也，喜呼者肝也，喜泣者肝也。其病眾多，不可盡言也。四時有數，而並繫於春夏秋冬者也。針之要妙，在於秋毫者也。"⟩]
    premises := ["季夏在夏内另列。引经列刺所，答指邪所在。假令肝病列五种表现，五或色分别保留，不据色字只取第一种。"]
    result := "五个时段映射到四季。假令所列色青、臊臭、喜酸、喜呼、喜泣计五项，未据此限制每病只能有五种表现。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``times_cases, ``four]
    data := tableData times [["夏"],["季夏"],["肝病假令"]] }]

end MedicalHarness.Studies.NJ69
