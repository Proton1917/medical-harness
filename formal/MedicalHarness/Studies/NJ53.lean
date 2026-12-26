import MedicalHarness.Research
import MedicalHarness.Studies.NJCore

namespace MedicalHarness.Studies.NJ53
open MedicalHarness.Research MedicalHarness.Export
open MedicalHarness.Studies.NJCore

def transfer : Table := [
  (["传所胜"], ["经言七传者死"]),
  (["传其子"], ["经言间脏者生"])]

theorem transfer_cases :
    applyTable transfer ["传所胜"] = ["经言七传者死"] ∧
    applyTable transfer ["传其子"] = ["经言间脏者生"] := by decide

def ease : Table := [
  (["脏病"], ["传所胜","难治"]),
  (["腑病"], ["传其子","易治"])]

theorem ease_cases :
    applyTable ease ["脏病"] = ["传所胜","难治"] ∧
    applyTable ease ["腑病"] = ["传其子","易治"] ∧
    applyTable ease ["难治"] = [] := by decide

def masses : Table := [
  (["积"], ["阴气","沉伏","五脏所生","始发有常处","痛不离部","上下终始左右穷处"]),
  (["聚"], ["阳气","浮动","六腑所成","始发无根本","上下无留止","痛无常处"])]

theorem masses_cases :
    applyTable masses ["积"] = ["阴气","沉伏","五脏所生","始发有常处","痛不离部","上下终始左右穷处"] ∧
    applyTable masses ["聚"] = ["阳气","浮动","六腑所成","始发无根本","上下无留止","痛无常处"] ∧
    applyTable masses ["痛"] = [] := by decide

def blocked : Table := [
  (["来传","当传者适王不受","欲还","来者不受"], ["留结为积"]),
  (["肥气","久不愈"], ["咳逆","疟连岁"]),
  (["伏梁","久不愈"], ["烦心"]),
  (["痞气","久不愈"], ["四肢不收","黄疸","饮食不为肌肤"]),
  (["息贲","久不已"], ["洒淅寒热","喘咳","肺壅"]),
  (["贲豚","久不已"], ["喘逆","骨痿","少气"])]

theorem blocked_cases :
    applyTable blocked ["来传","当传者适王不受","欲还","来者不受"] = ["留结为积"] ∧
    applyTable blocked ["来传","当传者适王不受","欲还"] = [] ∧
    applyTable blocked ["贲豚"] = [] ∧
    applyTable blocked ["贲豚","久不已"] = ["喘逆","骨痿","少气"] := by decide


abbrev Edges := List (String × String)
def overcomes : Edges := [("心","肺"),("肺","肝"),("肝","脾"),("脾","肾"),("肾","心")]
def nourishes : Edges := [("心","脾"),("脾","肺"),("肺","肾"),("肾","肝"),("肝","心")]

def walk (e : Edges) (s : String) : Nat → Terms
  | 0 => [s]
  | n+1 => s :: ((e.lookup s).map (fun t => walk e t n)).getD []

theorem only_edge {e : Edges} {s t : String} {n : Nat} {rest : Terms}
    (p : walk e s (n+1) = s :: t :: rest) : e.lookup s = some t := by
  cases h : e.lookup s with
  | none => simp [walk,h] at p
  | some a =>
    cases n <;> simp [walk,h] at p <;> exact congrArg some p.1

def checkCycle (e : Edges) (s : String) :=
  (walk e s 5).getLast? == some s && decide (walk e s 4).Nodup &&
    !(decide (walk e s 7).Nodup)

theorem cycles :
    ([overcomes,nourishes].all fun e => (e.map Prod.fst).all (checkCycle e)) = true ∧
    ¬(walk overcomes "心" 7).Nodup := by decide
theorem shifted :
    walk overcomes "心" 1 = ["心","肺"] ∧ walk nourishes "心" 1 = ["心","脾"] ∧
    walk overcomes "肝" 1 = ["肝","脾"] ∧ walk nourishes "肝" 1 = ["肝","心"] := by decide
def paths := Json.array ([overcomes,nourishes].map fun e =>
  .array ((e.map Prod.fst).map fun x => .strings (walk e x 7)))

def entries : List Terms := [
  ["肺","肝","脾","肥气","左胁下如覆杯","季夏戊己"],
  ["肾","心","肺","伏梁","起脐上至心下","秋庚辛"],
  ["肝","脾","肾","痞气","胃脘覆大如盘","冬壬癸"],
  ["心","肺","肝","息贲","右胁下覆大如杯","春甲乙"],
  ["脾","肾","心","贲豚","少腹上至心下或上或下","夏丙丁"]]

theorem edgesOk : entries.length = 5 ∧ (entries.map List.getLast?).Nodup ∧
    (entries.all fun r => walk overcomes (r.headD "") 2 == r.take 3) = true := by decide

def findings : List Finding := [
  { id := "NJ53.transfer"
    question := "五十三难所列边是否给出七次互不重复的传变？"
    evidence := [⟨"NJ53", 309, "五十三難曰：經言七傳（或曰「七」為「次」之誤。）者死，間藏者生，何謂也？"⟩,
      ⟨"NJ53", 310, "然，七傳者，傳其所勝也。間藏者，傳其子也。何以言之？假令心病傳肺，肺傳肝，肝傳脾，脾傳腎，腎傳心，一藏不再傷，故言七傳者死也。假令心病傳脾，脾傳肺，肺傳腎，腎傳肝，肝傳心，是子母相傳，竟而復始，如環無端，故曰生也。"⟩]
    premises := ["假令心病的两条路分别按传所胜和传其子。以一步一边试读七传。七或为次的异读不固定步数。","沿明载边迭代，换起点是模型试验。回到起点不等于规定同脏再伤。"]
    result := "两路均在第五步回到起点，前五处互异。心传所胜首及肺，传子首及脾，换肝为起点则分别及脾、心。按七步且不重访的读法失败，未裁决七字。"
    status := .refuted
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``transfer_cases, ``cycles, ``shifted, ``only_edge]
    data := Json.obj [("判断",tableData transfer [["传所胜"],["传其子"]]),("路径",paths)] },
  { id := "NJ53.ease"
    question := "五十四难同法是否把难治直接改为死？"
    evidence := [⟨"NJ53", 313, "五十四難曰：藏病難治，府病易治，何謂也？"⟩,
      ⟨"NJ53", 314, "然，藏病所以難治者，傳其所勝也；府病易治者，傳其子也。與七傳、間藏同法也。"⟩]
    premises := ["仅复用所胜与传子两类边，治之难易取本难答辞。"]
    result := "脏病按所胜解释难治，腑病按传子解释易治。本表未由难治产生死亡结论。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``ease_cases]
    data := tableData ease [["脏病"],["腑病"],["难治"]] },
  { id := "NJ53.masses"
    question := "五十五难积与聚的病位可以互换吗？"
    evidence := [⟨"NJ53", 317, "五十五難曰：病有積有聚，何以別之？"⟩,
      ⟨"NJ53", 318, "然，積者，陰氣也；聚者，陽氣也。故陰沉而伏，陽浮而動。氣之所積名曰積，氣之所聚名曰聚。故積者，五藏所生；聚者，六府所成也。積者陰氣也，其始發有常處，其痛不離其部，上下有所終始，左右有所窮處。聚者陽氣也，其始發無根本，上下無所留止，其痛無常處，謂之聚。故以是別知積聚也。"⟩]
    premises := ["按始发、痛处、上下左右的原有范围分别记。"]
    result := "积有常处，聚无常处。仅见痛不含痛处是否固定这一条件。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``masses_cases]
    data := tableData masses [["积"],["聚"],["痛"]] },
  { id := "NJ53.blocked"
    question := "五十六难五积的来路、当传和留结条件如何对应？"
    evidence := [⟨"NJ53", 321, "五十六難曰：五藏之積，各有名乎？以何月何日得之？"⟩,
      ⟨"NJ53", 322, "然，肝之積名曰肥氣，在左脇下，如覆杯，有頭足。久不愈，令人發咳逆、㾬（或作「痎」。）瘧，連歲不已。以季夏戊己日得之。何以言之？肺病傳於肝，肝當傳脾，脾季夏適王，王者不受邪，肝復欲還肺，肺不肯受，故留結為積。故知肥氣以季夏戊己日得之。"⟩,
      ⟨"NJ53", 323, "心之積名曰伏梁，起齊上，大如臂，上至心下。久不愈，令人病煩心，以秋庚辛日得之。何以言之？腎病傳心，心當傳肺，肺以秋適王，王者不受邪，心復欲還腎，腎不肯受，故留結為積。故知伏梁以秋庚辛日得之。"⟩,
      ⟨"NJ53", 324, "脾之積名曰痞氣，在胃脘，覆大如盤。久不愈，令人四肢不收，發黃疸，飲食不為肌膚。以冬壬癸日得之。何以言之？肝病傳脾，脾當傳腎，腎以冬適王，王者不受邪，脾復欲還肝，肝不肯受，故留結為積。故知痞氣以冬壬癸日得之。"⟩,
      ⟨"NJ53", 325, "肺之積名曰息賁，在右脇下，覆大如杯。久不已，令人洒淅寒熱，喘咳，發肺壅。以春甲乙日得之。何以言之？心病傳肺，肺當傳肝，肝以春適王，王者不受邪，肺復欲還心，心不肯受，故留結為積。故知息賁以春甲乙日得之。"⟩,
      ⟨"NJ53", 326, "腎之積，名曰賁豚，發於少腹，上至心下，若豚狀，或上或下無時。久不已，令人喘逆，骨痿，少氣，以夏丙丁日得之。何以言之？脾病傳腎，腎當傳心，心以夏適王，王者不受邪，腎復欲還脾，脾不肯受，故留結為積，故知賁豚以夏丙丁日得之。"⟩,
      ⟨"NJ53", 327, "此是五積之要法也。"⟩]
    premises := ["分已传、当传和欲还。王不受、原来者不肯受共同阻断去路。按当传之脏配时日。","久不愈后果另列。㾬或痎不据此合并病名。贲豚或上或下保留，未一概释为位置绝不动。"]
    result := "五行的来路和拟去处都符合所胜边，时日各异。去掉原来者不受的条件，本表不推出留结。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``blocked_cases, ``edgesOk]
    data := Json.obj [("判断",tableData blocked [["来传","当传者适王不受","欲还","来者不受"],["来传","当传者适王不受","欲还"],["贲豚"],["贲豚","久不已"]]),("五积",records ["来传","留结","当传","积名","位置","时日"] entries)] }]

end MedicalHarness.Studies.NJ53
