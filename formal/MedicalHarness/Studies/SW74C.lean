import MedicalHarness.Research
import MedicalHarness.Studies.SWCore

namespace MedicalHarness.Studies.SW74C
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.SWCore

def rules : List Rule := [
  ⟨1907, [⟨.stage, "胜"⟩, ⟨.degree, "微"⟩], ⟨.advice, "随之"⟩⟩,
  ⟨1907, [⟨.stage, "胜"⟩, ⟨.degree, "甚"⟩], ⟨.advice, "制之"⟩⟩,
  ⟨1907, [⟨.stage, "复"⟩, ⟨.degree, "和"⟩], ⟨.advice, "平之"⟩⟩,
  ⟨1907, [⟨.stage, "复"⟩, ⟨.degree, "暴"⟩], ⟨.advice, "夺之"⟩⟩,
  ⟨1925, [⟨.context, "汗"⟩], ⟨.ban, "奇"⟩⟩,
  ⟨1925, [⟨.context, "下"⟩], ⟨.ban, "偶"⟩⟩,
  ⟨1926, [⟨.context, "近"⟩], ⟨.advice, "小其服"⟩⟩,
  ⟨1926, [⟨.context, "远"⟩], ⟨.advice, "大其服"⟩⟩,
  ⟨1926, [⟨.context, "奇不去"⟩], ⟨.advice, "偶"⟩⟩,
  ⟨1926, [⟨.context, "偶不去"⟩], ⟨.advice, "反佐"⟩⟩,
  ⟨1937, [⟨.subject, "少阳"⟩], ⟨.relation, "从本"⟩⟩,
  ⟨1937, [⟨.subject, "太阴"⟩], ⟨.relation, "从本"⟩⟩,
  ⟨1937, [⟨.subject, "少阴"⟩], ⟨.relation, "从本从标"⟩⟩,
  ⟨1937, [⟨.subject, "太阳"⟩], ⟨.relation, "从本从标"⟩⟩,
  ⟨1937, [⟨.subject, "阳明"⟩], ⟨.relation, "从中"⟩⟩,
  ⟨1937, [⟨.subject, "厥阴"⟩], ⟨.relation, "从中"⟩⟩]

theorem source :
    (∀ m, Valid rules [⟨.subject, "少阳"⟩] m → m ⟨.relation, "从本"⟩) ∧
    OpenAt rules [⟨.subject, "少阳"⟩] ⟨.advice, "治本"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem middle :
    (∀ m, Valid rules [⟨.subject, "阳明"⟩] m → m ⟨.relation, "从中"⟩) ∧
    OpenAt rules [⟨.subject, "太阳"⟩] ⟨.relation, "从中"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem range :
    (∀ m, Valid rules [⟨.context, "近"⟩] m → m ⟨.advice, "小其服"⟩) ∧
    OpenAt rules [⟨.context, "远"⟩] ⟨.advice, "小其服"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem recover :
    (∀ m, Valid rules [⟨.stage, "复"⟩, ⟨.degree, "暴"⟩] m → m ⟨.advice, "夺之"⟩) ∧
    OpenAt rules [⟨.stage, "复"⟩, ⟨.degree, "和"⟩] ⟨.advice, "夺之"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

def examples := records rules [
  [⟨.subject, "少阳"⟩],
  [⟨.subject, "阳明"⟩],
  [⟨.subject, "太阳"⟩],
  [⟨.context, "近"⟩],
  [⟨.context, "远"⟩],
  [⟨.stage, "复"⟩, ⟨.degree, "暴"⟩],
  [⟨.stage, "复"⟩, ⟨.degree, "和"⟩]]


structure Pattern where
  guestHost : Prop
  victory : Prop
  returnLater : Prop
def Reading (p : Pattern) :=
  (¬p.guestHost → (p.victory ↔ p.returnLater)) ∧
  (p.guestHost → p.victory → ¬p.returnLater)

theorem variants :
    Reading ⟨False,True,True⟩ ∧ Reading ⟨False,False,False⟩ ∧
    Reading ⟨True,True,False⟩ := by simp [Reading]

theorem ordinary {p} (h : Reading p) (o : ¬p.guestHost) :
    (p.victory → p.returnLater) ∧ (¬p.victory → ¬p.returnLater) :=
  ⟨(h.1 o).mp, fun a b => a ((h.1 o).mpr b)⟩

theorem collapsed {p} (h : Reading p) (g : p.guestHost) (v : p.victory)
    (allCases : p.victory → p.returnLater) : False :=
  h.2 g v (allCases v)

def typical (step : Nat) := if 1 ≤ step ∧ step ≤ 3 then some "胜"
  else if 4 ≤ step ∧ step ≤ 6 then some "复" else none
theorem boundary : typical 3 ≠ typical 4 ∧ typical 7 = none := by decide
theorem parity : ([(1+2),(2+4),(2+3),(2+6)] : List Nat).map (· % 2) = [1,0,1,0] := by decide
def periods := Json.array ((List.range 6).map fun n => Json.optional Json.str (typical (n+1)))

def findings : List Finding := [
  { id := "SW74C.source"
    question := "从本与治本能否通用，奇偶大小是否同轴？"
    evidence := [⟨"SW74C", 1907, "歧伯曰：「夫氣之勝也，微者隨之，甚者制之。氣之復也，和者平之，暴者奪之，皆隨勝氣，安其屈伏，無問其數，以平為期，此其道也。」"⟩,
      ⟨"SW74C", 1925, "歧伯曰：「氣有高下，病有遠近，證有中外，治有輕重，適其至所為故也。〈大要〉曰：「君一臣二，奇之制也。君二臣四，偶之制也。君二臣三，奇之制也。君二臣六，偶之制也。」故曰：「近者奇之，遠者偶之，汗者不以奇，下者不以偶，補上治上，制以緩，補下治下，制以急，急則氣味厚，緩則氣味薄，適其至所。」此之謂也。病所遠，而中道氣味之者，食而過之，無越其制度也。"⟩,
      ⟨"SW74C", 1926, "是故平氣之道，近而奇偶制小其服也，遠而奇偶制大其服也。大則數少，小則數多，多則九之，少則二之。奇之不去則偶之，是謂重方。偶之不去，則反佐以取之。所謂寒熱溫涼，反從其病也。」"⟩,
      ⟨"SW74C", 1934, "帝曰：「六氣標本，所從不同，奈何？」"⟩,
      ⟨"SW74C", 1935, "歧伯曰：「氣有從本者，有從標本者，有不從標本者也。」"⟩,
      ⟨"SW74C", 1937, "歧伯曰：「少陽太陰從本，少陰太陽從本從標，陽明厥陰不從標本，從乎中也。故從本者，化生於本。從標本者，有標本之化。從中者，以中氣為化也。」"⟩]
    premises := ["标本指六气所从，治本是另一类处置。近远取服量，不把奇偶换成大小。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "少阳从本不推出治本，阳明从中不移太阳。近小远大，暴复与和复分别取夺和平。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``source, ``middle, ``range, ``recover]
    data := examples },
  { id := "SW74C.time"
    question := "有胜则复能否不分客主而通用？"
    evidence := [⟨"SW74C", 1898, "帝曰：「勝復之動，時有常乎？氣有必乎？」"⟩,
      ⟨"SW74C", 1899, "歧伯曰：「時有常位而氣無必也。」"⟩,
      ⟨"SW74C", 1901, "歧伯曰：「初氣，終三氣，天氣主之，勝之常也。四氣，盡終氣，地氣主之，復之常也。有勝則復，無勝則否。」"⟩,
      ⟨"SW74C", 1902, "帝曰：「善。復已而勝，何如？」"⟩,
      ⟨"SW74C", 1903, "歧伯曰：「勝至則復無常數也，衰乃止耳。復已而勝，不復則害，此傷生也。」"⟩,
      ⟨"SW74C", 1908, "帝曰：「善。客主之勝復奈何？」"⟩,
      ⟨"SW74C", 1909, "歧伯曰：「客主之氣，勝而無復也。」"⟩,
      ⟨"SW74C", 1943, "歧伯曰：「夫所勝者，勝至已病，病已慍慍，而復已萌也。夫所復者，勝盡而起，得位而甚，勝有微甚，復有少多，勝和而和，勝虛而虛，天之常也。」"⟩]
    premises := ["胜先复后，前三气后三气仅作常位。一般命题中的无胜则否按无复读。客主之胜单列例外，不据时段推断已发生。"]
    result := "普通有胜、有胜而属客主、普通无胜均可各自相容。强令客主有胜也必复则矛盾。"
    status := .conflict
    proofs := [``variants, ``ordinary, ``collapsed, ``boundary]
    data := periods },
  { id := "SW74C.parity"
    question := "四种君臣配比的奇偶与所列总数奇偶相合吗？"
    evidence := [⟨"SW74C", 1925, "歧伯曰：「氣有高下，病有遠近，證有中外，治有輕重，適其至所為故也。〈大要〉曰：「君一臣二，奇之制也。君二臣四，偶之制也。君二臣三，奇之制也。君二臣六，偶之制也。」故曰：「近者奇之，遠者偶之，汗者不以奇，下者不以偶，補上治上，制以緩，補下治下，制以急，急則氣味厚，緩則氣味薄，適其至所。」此之謂也。病所遠，而中道氣味之者，食而過之，無越其制度也。"⟩,
      ⟨"SW74C", 1926, "是故平氣之道，近而奇偶制小其服也，遠而奇偶制大其服也。大則數少，小則數多，多則九之，少則二之。奇之不去則偶之，是謂重方。偶之不去，則反佐以取之。所謂寒熱溫涼，反從其病也。」"⟩]
    premises := ["只加君、臣实列数，暂不把佐使计入。"]
    result := "总数三、六、五、八依次奇偶奇偶，合于原次。不由奇偶推出大小。"
    status := .proved
    proofs := [``parity]
    data := Json.array ([1+2,2+4,2+3,2+6].map Json.num) }]

end MedicalHarness.Studies.SW74C

