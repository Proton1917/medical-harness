import MedicalHarness.Research
import MedicalHarness.Studies.NJCore

namespace MedicalHarness.Studies.NJ16
open MedicalHarness.Research MedicalHarness.Export
open MedicalHarness.Studies.NJCore

def opposite : Table := [
  (["闭目不欲见人"], ["当肝脉强急长"]),
  (["闭目不欲见人","肺脉浮短涩"], ["死候"]),
  (["开目而渴","心下牢"], ["当紧实数"]),
  (["开目而渴","心下牢","沉涩微"], ["死候"]),
  (["吐血","鼽衄血"], ["当沉细"]),
  (["吐血","鼽衄血","浮大牢"], ["死候"]),
  (["谵言妄语"], ["身当有热","当洪大"]),
  (["谵言妄语","手足厥逆","沉细微"], ["死候"]),
  (["大腹而泄"], ["当微细涩"]),
  (["大腹而泄","紧大滑"], ["死候"])]

theorem opposite_cases :
    applyTable opposite ["沉细微"] = [] ∧
    applyTable opposite ["谵言妄语","沉细微"] = ["身当有热","当洪大"] ∧
    applyTable opposite ["谵言妄语","手足厥逆","沉细微"] = ["身当有热","当洪大","死候"] := by decide

def sections : Table := [
  (["上部"], ["足厥阴","足少阳","手太阳","手少阴"]),
  (["中部"], ["手心主","手少阳","足太阴","足阳明"]),
  (["下部"], ["手太阴","手阳明","足少阴","足太阳"]),
  (["上部"], ["木生火","法天","胸以上至头"]),
  (["中部"], ["火生土","法人","膈以下至脐"]),
  (["下部"], ["金生水","法地","脐以下至足"])]

theorem sections_cases :
    applyTable sections ["中部"] = ["手心主","手少阳","足太阴","足阳明","火生土","法人","膈以下至脐"] := by decide

def knots : Table := [
  (["右胁积气","得肺脉结","结甚"], ["积甚"]),
  (["右胁积气","得肺脉结","结微"], ["气微"]),
  (["右胁积气","不得肺脉"], ["右手脉当沉伏"]),
  (["来去时一止","无常数"], ["结"]),
  (["筋下行"], ["伏"]),
  (["肉上行"], ["浮"]),
  (["结伏","内无积聚"], ["不应死病"]),
  (["伏结","外无痼疾"], ["不应死病"]),
  (["有积聚","不结伏"], ["不应死病"]),
  (["有痼疾","不浮结"], ["不应死病"])]

theorem knots_cases :
    applyTable knots ["右胁积气","不得肺脉"] = ["右手脉当沉伏"] ∧
    applyTable knots ["有积聚"] = [] ∧
    applyTable knots ["有积聚","不结伏"] = ["不应死病"] ∧
    applyTable knots ["伏结","内无积聚"] = [] ∧
    applyTable knots ["结伏","内无积聚"] = ["不应死病"] := by decide


/-- 每行从左至右为所假脉、外证、内证、病。齐按底本说明读脐。 -/
def patterns : List Terms := [
  ["肝脉","善洁","面青","善怒","脐左动气","按之牢若痛","四肢满","闭癃","溲便难","转筋"],
  ["心脉","面赤","口干","喜笑","脐上动气","按之牢若痛","烦心","心痛","掌中热而啘"],
  ["脾脉","面黄","善噫","善思","善味","当脐动气","按之牢若痛","腹胀满","食不消","体重","节痛","怠惰","嗜卧","四肢不收"],
  ["肺脉","面白","善嚏","悲愁不乐","欲哭","脐右动气","按之牢若痛","喘咳","洒淅寒热"],
  ["肾脉","面黑","善恐","善欠","脐下动气","按之牢若痛","逆气","少腹急痛","泄如下重","足胫寒而逆"]]

def verdict (p seen denied : Terms) : Option Bool :=
  if p ⊆ seen then some true
  else if p.take 1 ⊆ seen ∧ p.drop 1 ⊆ denied then some false
  else none

theorem unknown (p seen : Terms) (miss : ¬ p ⊆ seen) (other : p.drop 1 ≠ []) :
    verdict p seen [] = none := by
  simp only [List.drop_one] at other
  simp [verdict,miss,other]

def dropTest (p : Terms) :=
  verdict p p [] == some true &&
  verdict p (p.take 1) (p.drop 1) == some false &&
  p.all fun x => verdict p (p.erase x) [] == none

theorem every_organ : patterns.length = 5 ∧ patterns.all dropTest = true := by decide

def variants := patterns.map fun p => p.map fun x =>
  if x = "闭癃" then "淋" else if x = "少腹急痛" then "小腹急痛" else x

theorem readings : variants.all dropTest = true ∧
    verdict (patterns.headD []) (variants.headD []) [] = none := by decide

theorem five :
    (opposite.filter fun r => r.2.contains "死候").length = 5 ∧
    (opposite.all fun r => !(r.2.contains "死候") || r.1.length ≥ 2) = true := by decide

def places := ["寸","关","尺"].flatMap fun x => ["浮","中","沉"].map fun y => [x,y]
theorem positions :
    places.Nodup ∧ places.length = 9 ∧
    ((sections.take 3).flatMap Prod.snd).Nodup ∧
    ((sections.take 3).map fun r => r.2.length) = [4,4,4] := by decide

def findings : List Finding := [
  { id := "NJ16.opposite"
    question := "十七难五个反脉例是否只凭反脉即作死候？"
    evidence := [⟨"NJ16", 109, "十七難曰：經言病或有死，或有不治自癒，或連年月不已。其死生存亡，可切脈而知之耶？"⟩,
      ⟨"NJ16", 110, "然，可盡知也。診病若閉目不欲見人者，脈當得肝脈強急而長，而反得肺脈浮短而濇者，死也。"⟩,
      ⟨"NJ16", 111, "病若開目而渴，心下牢者，脈當得緊實而數，反得沉濇而微者，死也。"⟩,
      ⟨"NJ16", 112, "病若吐血，復鼽衄血者，脈當沉細，而反浮大而牢者，死也。"⟩,
      ⟨"NJ16", 113, "病若譫言妄語，身當有熱，脈當洪大，而反手足厥逆，脈沉細而微者，死也。"⟩,
      ⟨"NJ16", 114, "病若大腹而泄者，脈當微細而濇，反緊大而滑者，死也。"⟩]
    premises := ["按各病状给出应见，再把病状和反见合用。谵言一例另需手足厥逆。"]
    result := "五例均保留病状。仅有沉细而微，或谵言兼沉细而微而未记手足厥逆，均不能触发该支。五例不足以检验可尽知的普遍预后主张。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``opposite_cases, ``five]
    data := tableData opposite [["沉细微"],["谵言妄语","沉细微"],["谵言妄语","手足厥逆","沉细微"]] },
  { id := "NJ16.sections"
    question := "十八难每部四经与三部九候怎样分别计数？"
    evidence := [⟨"NJ16", 117, "十八難曰：脈有三部，部有四經，手有太陰、陽明，足有太陽、少陰，為上下部，何謂也？"⟩,
      ⟨"NJ16", 118, "然，手太陰、陽明金也，足少陰、太陽水也，金生水，水流下行而不能上，故在下部也。足厥陰、少陽木也，生手太陽、少陰火，火炎上行而不能下，故為上部。手心主、少陽火，生足太陰、陽明土，土主中官，故在中部也。此皆五行子母更相生養者也。"⟩,
      ⟨"NJ16", 119, "脈有三部九候，各何主之？"⟩,
      ⟨"NJ16", 120, "然，三部者，寸關尺也，九候者，浮中沉也。上部法天，主胸以上至頭之有疾也；中部法人，主膈以下至齊之有疾也；下部法地，主齊以下至足之有疾也。審而刺之者也。"⟩]
    premises := ["三部按上中下配寸关尺。各部四经与浮中沉三层分别计算。"]
    result := "按经别合十二，按部位和深度组合得九，两者不能混为同一计数。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``sections_cases, ``positions]
    data := Json.obj [("判断",tableData sections [["中部"]]),("候",.array (places.map Json.strings))] },
  { id := "NJ16.knots"
    question := "十八难右胁积气而不得肺脉，如何承接前问？"
    evidence := [⟨"NJ16", 121, "人病有沉滯久積聚，可切脈而知之耶？"⟩,
      ⟨"NJ16", 122, "然，診在右脇有積氣，得肺脈結，脈結甚則積甚，結微則氣微。"⟩,
      ⟨"NJ16", 123, "診不得肺脈，而右脇有積氣者，何也？"⟩,
      ⟨"NJ16", 124, "然，肺脈雖不見，右手脈當沉伏。"⟩,
      ⟨"NJ16", 125, "其外痼疾同法耶？將異也？"⟩,
      ⟨"NJ16", 126, "然，結者，脈來去時一止，無常數，名曰結也。伏者，脈行筋下也。浮者，脈在肉上行也。左右表裏，法皆如此。假令脈結伏者，內無積聚；脈伏結者，外無痼疾；有積聚，脈不結伏；有痼疾，脈不浮結。為脈不應病，病不應脈，是為死病也。"⟩]
    premises := ["把得与不得肺脉按分支处理。结伏、伏结、浮结保留原次序，未记与明确无分开。","末段按脉与病不相应的并列例读，不把无积聚当作结伏的必然后果。"]
    result := "不得肺脉时仍有右手当沉伏的答辞。积聚与明确脉不结伏合用才触发本例不应，单有积聚不够。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``knots_cases]
    data := tableData knots [["右胁积气","不得肺脉"],["有积聚"],["有积聚","不结伏"],["伏结","内无积聚"],["结伏","内无积聚"]] },
  { id := "NJ16.patterns"
    question := "十六难五个假令中少记一项是否等于无是？"
    evidence := [⟨"NJ16", 99, "十六難曰：脈有三部九候，有陰陽，有輕重，有六十首，一脈變為四時。離聖久遠，各自是其法，何以別之？"⟩,
      ⟨"NJ16", 100, "然，是其病有內外證。"⟩,
      ⟨"NJ16", 101, "其病為之奈何？"⟩,
      ⟨"NJ16", 102, "然，假令得肝脈，其外證：善潔，面青善怒，其內證：齊（意通「臍」，下同。）左有動氣，按之牢若痛；其病：四肢滿，閉癃（或作「淋」。），溲便難，轉筋。有是者肝也。無是者非也。"⟩,
      ⟨"NJ16", 103, "假令得心脈，其外證：面赤，口乾，喜笑；其內證：齊上有動氣，按之牢若痛，其病：煩心，心痛，掌中熱而啘。有是者心也，無是者非也。"⟩,
      ⟨"NJ16", 104, "假令得脾脈，其外證：面黃，善噫，善思，善味；其內證：當齊有動氣，按之牢若痛，其病：腹脹滿，食不消，體重，節痛，怠墮，嗜臥，四肢不收。有是者脾也，無是者非也。"⟩,
      ⟨"NJ16", 105, "假令得肺脈，其外證：面白，善嚏，悲愁不樂，欲哭；其內證：齊右有動氣，按之牢若痛；其病：喘欬，洒淅寒熱。有是者肺也，無是者非也。"⟩,
      ⟨"NJ16", 106, "假令得腎脈，其外證面黑，善恐，善欠（或作「善恐欠」。），其內證：齊下有動氣，按之牢若痛，其病：逆氣，少（或作「小」。）腹急痛，泄如下重，足脛寒而逆。有是者腎也，無是者非也。"⟩]
    premises := ["以全组具备作为有是的充分条件，得该脉且其余全被明确否认为无是的充分条件。其间不判。","齐依注读脐。闭癃与淋、少与小另表试读。据本义与经释分记善恐、善欠。"]
    result := "五组均经全有、明确无及逐项删除核对。删除任一项均为未定。用淋替换闭癃后，不能仍按正文全有。"
    status := .proved
    proofs := [``every_organ, ``unknown, ``readings]
    data := Json.obj [("正文",.array (patterns.map Json.strings)),("异读",.array (variants.map Json.strings)),("逐项缺记检查",.array (patterns.map (Json.flag ∘ dropTest)))] }]

end MedicalHarness.Studies.NJ16
