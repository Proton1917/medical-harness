import MedicalHarness.Research
import MedicalHarness.Studies.SHMoreReadings
import MedicalHarness.Studies.SHMoreDoses
import MedicalHarness.Studies.SHMoreSteps
import MedicalHarness.Studies.SHMoreCatalogue
import MedicalHarness.Studies.SHMoreChains

namespace MedicalHarness.Studies.SHMore
open MedicalHarness.Research MedicalHarness.Export Json
open MedicalHarness.Studies

/-- 一作之文分条件层、结论层。两读各自的证据位与原文词形分离。
仅审查替换位置，不由异读推同义，也不把不同脉象强设互斥。 -/
structure Variant where
  line : Nat
  context : String
  original : String
  other : String
  primaryDisplay : String
  otherDisplay : String
  inputSide : Bool

def variants : List Variant := [
  ⟨27,"阳脉，另有阴脉弱","浮","微","浮","微",true⟩,
  ⟨28,"脉如车盖","陽結","秋脈","阳结","秋脉",false⟩,
  ⟨29,"脉如循长竿","陰結","夏脈","阴结","夏脉",false⟩,
  ⟨31,"脉如蜘蛛丝，所论气衰","陽氣","陰氣","阳气","阴气",false⟩,
  ⟨33,"来数时止复来","促","縱","促","纵",false⟩,
  ⟨45,"立夏得大脉，首句","洪","浮","洪","浮",true⟩,
  ⟨48,"少阴脉弦","浮","沈","浮","沉",true⟩,
  ⟨48,"反滑数，玉函作溺，仅存字位","屎","溺","屎","溺",false⟩,
  ⟨98,"气填于膈","上","下","上","下",false⟩,
  ⟨130,"阳濡弱、阴弦紧、更遇温气，温字之后","疫","瘧","疫","疟",false⟩]

def gate (v : Variant) (alternative context primary other : Bool) :=
  context && (!v.inputSide || (if alternative then other else primary))

def term (v : Variant) (alternative : Bool) : Option String :=
  if v.inputSide then none else some (if alternative then v.other else v.original)

theorem textual :
    (variants.filter (·.inputSide)).map (·.line) = [27,45,48] ∧
    (variants.filter (fun v => !v.inputSide)).length = 7 ∧
    variants.all (fun v => v.original != v.other) := by decide

theorem variantModes (v : Variant) :
    gate v false true true true ∧ gate v true true true true ∧
    ((gate v false true true false ≠ gate v true true true false) ↔ v.inputSide) ∧
    (term v false = term v true ↔ v.inputSide ∨ v.original = v.other) := by
  cases h : v.inputSide <;> simp [gate,term,h]

def variantData := rows <| variants.map fun v =>
  obj [("line",num v.line),("context",str v.context),("raw",str v.original),
       ("alternative",str v.other),("display",str v.primaryDisplay),
       ("alternative_display",str v.otherDisplay),("condition",flag v.inputSide),
       ("primary_only",array ([false,true].map fun a => flag (gate v a true true false))),
       ("outputs",array ([false,true].map fun a => optional str (term v a)))]

/-- 伤寒例的两感例外，先作分域，再试让一般规则兼及两感。 -/
def premise (broad dual dies : Prop) :=
  ((broad ∨ ¬dual) → ¬dies) ∧ (dual → dies)

theorem disjoint :
    premise False False False ∧ premise False True True :=
  ⟨⟨fun _ => id,False.elim⟩,⟨fun h => h.elim False.elim (fun n => (n trivial).elim),id⟩⟩

theorem broader (d y : Prop) (h : premise True d y) : ¬d :=
  fun hd => h.1 (.inl trivial) (h.2 hd)

/-- 第32、33条若同一层叙述事实，必须明确是否保留一般判断的例外。 -/
def joint (predicts v noDiarrhea hasDiarrhea plus : Prop) :=
  predicts ∧ (noDiarrhea → ¬hasDiarrhea) ∧
    ((v ∧ noDiarrhea) → plus)

theorem bothPredictions : joint True True True False True ∧ joint True False False True False :=
  ⟨⟨trivial,fun _ => id,fun _ => trivial⟩,⟨trivial,False.elim,fun h => h.1.elim⟩⟩

theorem exceptionConflict {p v n h a : Prop} (r : joint p v n h a) (no : n)
    (fact : p → h) : False := r.2.1 no (fact r.1)

/-- 第223、224条。若同属阳明，一般方证是否与局部禁令兼有条件？ -/
def pig (floating fever thirst wantsWater urine sweat : Bool) :=
  (floating && fever && thirst && wantsWater && urine, sweat && thirst)

theorem drinkModels :
    pig true true true true true true = (true,true) ∧
    pig true true true true true false = (true,false) ∧
    pig false true true true true true = (false,true) := by decide

theorem overlap (f h t w u s : Bool) :
    ((pig f h t w u s).1 ∧ (pig f h t w u s).2) ↔ f ∧ h ∧ t ∧ w ∧ u ∧ s := by
  simp [pig]; grind

theorem conflictPig (permit : Prop) (affirm : (pig true true true true true true).1 → permit)
    (forbid : (pig true true true true true true).2 → ¬permit) : False :=
  forbid rfl (affirm rfl)

/-- 第172条“若呕”是否还需自下利。 -/
def vomiting (inheritDiarrhea diarrhea vomit : Bool) :=
  vomit && (!inheritDiarrhea || diarrhea)

theorem combined : vomiting true true true ∧ vomiting false false true ∧
    ¬vomiting true false true := by decide

theorem twoScopes (d v : Bool) : vomiting true d v ↔ vomiting false d v ∧ d := by
  simp [vomiting]

/-- 第334条“必自止”与“若不止”。预期独立于实际停止。 -/
def course334 (expectStop stopped blood throat : Prop) :=
  expectStop ∧ (¬stopped → blood) ∧ (blood → ¬throat)

theorem persistence : course334 True False True False ∧ course334 True True False True :=
  ⟨⟨trivial,fun _ => trivial,fun _ => id⟩,
   ⟨trivial,fun h => h trivial,False.elim⟩⟩

theorem noThroat {e s b t : Prop} (r : course334 e s b t) (n : ¬s) : ¬t :=
  r.2.2 (r.2.1 n)

theorem alwaysStop {e s b t : Prop} (r : course334 e s b t) (n : ¬s)
    (actual : e → s) : False := n (actual r.1)

def doubleData := rows <| [false,true].flatMap fun broad =>
  [false,true].flatMap fun dual => [false,true].map fun dies =>
    obj [("broad",flag broad),("dual",flag dual),("dies",flag dies),
      ("compatible",flag (by exact @decide (premise broad dual dies) (by unfold premise; infer_instance)))]

def jointData := rows <| [false,true].map fun d =>
  obj [("expected",flag true),("vomit_only",flag (!d)),("diarrhea",flag d),
    ("compatible",flag (@decide (joint True (!d) (!d) d (!d)) (by unfold joint; infer_instance)))]

def persistenceData := rows <| [false,true].flatMap fun s =>
  [false,true].flatMap fun b => [false,true].map fun t =>
    obj [("stopped",flag s),("blood",flag b),("throat",flag t),
      ("compatible",flag (@decide (course334 True s b t) (by unfold course334; infer_instance)))]

/-- 校序计数的一个可重算口径。仅比较卷尾以前有连续列味的方题。 -/
def earlier := SHMoreCatalogue.allLists.filter (fun f => f.headingLine < 1422)

def titles (merge : Bool) :=
  (earlier.filter fun f => !(merge && f.headingLine == 1121)).map (·.title)

set_option maxRecDepth 3000 in
theorem sameListing :
    SH06C.formulas[2].title = "真武湯方" ∧
    SH11B.formulas[12].title = "真武湯方（附加減法）" ∧
    SH06C.formulas[2].drugs.map (·.wording) = SH11B.formulas[12].drugs.map (·.wording) ∧
    SH06C.formulas[2].directions ≠ SH11B.formulas[12].directions := by decide

set_option maxRecDepth 2000 in
set_option maxHeartbeats 1200000 in
theorem prefaceCounts :
    earlier.length = 113 ∧ (titles false).length = 113 ∧ (titles true).length = 112 := by decide

def findings : List Finding := SHMoreReadings.findings ++ SHMoreDoses.findings ++ SHMoreSteps.findings ++ SHMoreCatalogue.findings ++ SHMoreChains.findings ++ [
  ⟨"SH00.roster", "校序所报一百一十二方，在何种列方口径下可复现？",
   [⟨"SH00",8,"總二十二篇，證外合三百九十七法，除重複，定有一百一十二方"⟩,
    ⟨"SH06C",450,"真武湯方"⟩,⟨"SH06C",451,"茯苓　芍藥　生薑（切，各三兩）"⟩,
    ⟨"SH11B",1121,"真武湯方（附加減法）"⟩,⟨"SH11B",1122,"茯苓　芍藥　生薑（切，各三兩）"⟩,
    ⟨"SH11B",1123,"若小便利者，去茯苓"⟩,⟨"SH22",1426,"今復校勘，備列於後"⟩],
   ["先限定卷尾重列之前，方题、列药与右若干味连续的方段。缺方、另述方及仅见于加减中的方未并入。",
    "对照完整题名与仅将第316条真武汤题中附加减法移到注记两种口径。以两段方题合并计一次，其余仍按出现位置计，保留两套方后文。"],
   "原有113段，按方题出现位置计113次。真武汤两处所列原药文完全相同，方后文字不同。仅在计题时并这两题，可得112。数量相符不能证明校书者采用了这一口径，也不能把法数当作条数。",
   .proved,[``sameListing,``prefaceCounts,``SHMoreCatalogue.catalogue],
   obj [("display",str "校序计方"),("positions",num earlier.length),("literal",num (titles false).length),
     ("merged",num (titles true).length),("lines",array (earlier.map fun f => lineNumber f.headingLine))]⟩,
  ⟨"SH01.words", "从辨脉法到伤寒例的十处异文，都只是改换病名吗？",
   [⟨"SH01", 27, "陽脈浮（一作微）陰脈弱者，則血虛"⟩,
    ⟨"SH01", 28, "脈藹藹，如車蓋者，名曰陽結也。（一云秋脈）"⟩,
    ⟨"SH01", 29, "脈纍纍，如循長竿者，名曰陰結也。（一云夏脈）"⟩,
    ⟨"SH01", 31, "脈縈縈，如蜘蛛絲者，陽氣衰也。（一云陰氣）"⟩,
    ⟨"SH01", 33, "脈來緩，時一止復來者，名曰結。脈來數，時一止復來者，名曰促（一作縱）。脈陽盛則促，陰盛則結，此皆病脈。"⟩,
    ⟨"SH01", 45, "立夏得洪（一作浮）大脈，是其本位。其人病身體苦疼重者，須發其汗。若明日身不疼不重者，不須發汗。若汗濈濈自出者，明日便解矣。何以言之？立夏得洪大脈，是其時脈，故使然也。四時倣此。"⟩,
    ⟨"SH01", 48, "趺陽脈浮而濇，少陰脈如經也，其病在脾，法當下利。何以知之？若脈浮大者，氣實血虛也。今趺陽脈浮而濇，故知脾氣不足，胃氣虛也。以少陰脈弦而浮（一作沈），才見此為調脈，故稱如經也。若反滑而數者，故知當屎膿也（玉函作溺）。"⟩,
    ⟨"SH02", 98, "寸口脈弱而緩，弱者陽氣不足，緩者胃氣有餘，噫而吞酸，食卒不下，氣填於膈上也（一作下）。"⟩,
    ⟨"SH03", 130, "陽脈濡弱，陰脈弦緊者，更遇溫氣，變為溫疫（一本作瘧）"⟩],
   ["把引文异读分别放在前提位置或判断文字位置。第45行只换首处洪字，未改后文。第48行“玉函作溺”只对照单字，未将“屎膿”释成同义词。",
    "正文与异文条件各有单独证据位。保留前提时只换结论文字，换前提时比较仅给正文一侧与两侧均给的结果。"],
   "三处替换脉象条件，七处替换病名、主体、部位或判断原词。两读的触发一致不等于字义一致。第130行只试疫字换疟的范围。",
   .refuted, [``textual, ``variantModes],
   variantData⟩,
  ⟨"SH03.double", "“热虽甚，不死”若无条件覆盖两感，会不会矛盾？",
   [⟨"SH03", 127, "凡傷於寒，則為病熱，熱雖甚，不死。若兩感於寒而病者，必死。"⟩,
    ⟨"SH03", 130, "若兩感於寒者，一日太陽受之，即與少陰俱病"⟩],
   ["限伤于寒而病。窄读不死只管非两感，宽读覆盖两感。两感必死和不死在同人同程指相反结局。"],
   "窄读下两感与非两感各有相容实例。宽读成立则排除一切两感实例，另给两感实际发生即矛盾。",
   .conflict, [``disjoint, ``broader],
   obj [("display",str "两感"),("cases",doubleData)]⟩,
  ⟨"SH06A.joint", "太阳阳明合病“必自下利”与“不下利但呕”在何种读法下冲突？",
   [⟨"SH06A", 282, "〔32〕太陽與陽明合病者，必自下利，葛根湯主之。"⟩,
    ⟨"SH06A", 284, "〔33〕太陽與陽明合病，不下利，但嘔者，葛根加半夏湯主之。"⟩],
   ["限定同一合病。将必自下利暂记预期，不下利记相反事实，另将但呕与不下利合起来作为加半夏方的依据。",
    "再令预期必成为同一阶段的事实。"],
   "预期层可同时容纳下利的实例及不利但呕的实例。另加必然兑现时，后例冲突。",
   .conflict, [``bothPredictions, ``exceptionConflict],
   obj [("display",str "合病下利"),("examples",jointData)]⟩,
  ⟨"SH07C.inherit", "黄芩加半夏生姜汤的“若呕”是否兼承“自下利”？",
   [⟨"SH07C", 723, "〔172〕太陽與少陽合病，自下利者，與黃芩湯；若嘔者，黃芩加半夏生薑湯主之。"⟩],
   ["限太阳少阳合病，比较只承合病与兼承自下利。两读均须呕，未给自下利不指明确无下利。"],
   "兼承读法恰是只承合病再加自下利。只给呕时两读有别，按校读采用承自下利而兼呕的分支。",
   .proved, [``combined, ``twoScopes],
   obj [("display",str "合病若呕"),("without_diarrhea",array ([true,false].map fun a => flag (vomiting a false true)))]⟩,
  ⟨"SH08D.pig", "猪苓汤主之与不可与猪苓汤是否存在条件交集？",
   [⟨"SH08D", 859, "〔223〕若脈浮，發熱，渴欲飲水，小便不利者，豬苓湯主之。"⟩,
    ⟨"SH08D", 864, "〔224〕陽明病，汗出多而渴者，不可與豬苓湯，以汗多胃中燥，豬苓湯復利其小便故也。"⟩],
   ["暂让第223条若字只承阳明病。渴欲饮水暂拆为渴和欲饮水，两句的渴按同一观察。",
    "先比较条件，再试把主之与不可与强作同一时点许可的正反事实。"],
   "浮、热、渴、欲饮水、小便不利和汗多齐备时两支都有依据，撤去汗多或脉浮分别只剩一侧。只有附加许可正反的读法才矛盾。",
   .proved, [``drinkModels, ``overlap, ``conflictPig],
   obj [("display",str "猪苓汤"),("cases",array ([pig true true true true true true,pig true true true true true false,pig false true true true true true].map fun p => array [flag p.1,flag p.2]))]⟩,
  ⟨"SH12A.persist", "第334条若利不止，何以能接喉不痹？",
   [⟨"SH12A", 1167, "〔334〕傷寒，先厥後發熱，下利必自止。而反汗出，咽中痛者，其喉為痹。發熱無汗，而利必自止；若不止，必便膿血。便膿血者，其喉不痹。"⟩],
   ["限伤寒先厥后热、发热无汗的支路，将必自止先读成预期。若不止是另给未止事实。便脓血到喉不痹取文中方向。",
    "汗出咽痛的喉痹支不自动并入。另把预期当成无例外已然才比较冲突。"],
   "利未止经便脓血可推出喉不痹。预计自止与实际未止能并存，强令预期一律兑现则冲突。",
   .proved, [``persistence, ``noThroat, ``alwaysStop],
   obj [("display",str "厥热后利"),("cases",persistenceData)]⟩]

end MedicalHarness.Studies.SHMore
