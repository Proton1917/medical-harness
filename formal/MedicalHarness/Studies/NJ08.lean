import MedicalHarness.Research
import MedicalHarness.Studies.NJCore

namespace MedicalHarness.Studies.NJ08
open MedicalHarness.Research MedicalHarness.Export
open MedicalHarness.Studies.NJCore

def origin : Table := [
  (["寸口脉平","死"], ["生气独绝于内"]),
  (["生气之原"], ["肾间动气","十二经之根","五脏六腑之本","呼吸之门","三焦之原","守邪之神"])]

theorem origin_cases :
    applyTable origin ["寸口脉平"] = [] ∧
    applyTable origin ["寸口脉平","死"] = ["生气独绝于内"] := by decide

def speed : Table := [
  (["数"], ["腑","热"]),
  (["迟"], ["脏","寒"]),
  (["阳"], ["热"]),
  (["阴"], ["寒"])]

theorem speed_cases :
    applyTable speed ["数"] = ["腑","热"] ∧
    applyTable speed ["迟"] = ["脏","寒"] ∧
    applyTable speed ["阳"] = ["热"] ∧
    applyTable speed ["热"] = [] := by decide

def changes : Table := [
  (["急","甚"], ["肝","干心"]),
  (["急","微"], ["胆","干小肠"]),
  (["大","甚"], ["心","自干心"]),
  (["大","微"], ["小肠","自干小肠"]),
  (["缓","甚"], ["脾","干心"]),
  (["缓","微"], ["胃","干小肠"]),
  (["涩","甚"], ["肺","干心"]),
  (["涩","微"], ["大肠","干小肠"]),
  (["沉","甚"], ["肾","干心"]),
  (["沉","微"], ["膀胱","干小肠"])]

theorem changes_cases :
    applyTable changes ["急","甚"] = ["肝","干心"] ∧
    applyTable changes ["急","微"] = ["胆","干小肠"] ∧
    applyTable changes ["急"] = [] := by decide

def stop : Table := [
  (["未满五十动一止"], ["一脏无气"]),
  (["未满五十动一止","吸不能至肾","至肝而还"], ["肾气先尽"])]

theorem stop_cases :
    applyTable stop ["未满五十动一止"] = ["一脏无气"] ∧
    applyTable stop ["未满五十动一止","吸不能至肾","至肝而还"] = ["一脏无气","肾气先尽"] ∧
    applyTable stop ["五十动一止"] = [] := by decide

def inverse : Table := [
  (["内绝"], ["肾肝气绝"]),
  (["外绝","正文"], ["心肺气绝"]),
  (["外绝","异读"], ["心肺脉绝"]),
  (["内绝","反补心肺"], ["损不足益有余"]),
  (["外绝","反补肾肝"], ["损不足益有余"]),
  (["如此死者"], ["归责于医"])]

theorem inverse_cases :
    applyTable inverse ["内绝"] = ["肾肝气绝"] ∧
    applyTable inverse ["内绝","反补心肺"] = ["肾肝气绝","损不足益有余"] ∧
    applyTable inverse ["外绝","异读","反补肾肝"] = ["心肺脉绝","损不足益有余"] := by decide

def color : Table := [
  (["色青"], ["当弦急"]),
  (["色赤"], ["当浮大散"]),
  (["色黄"], ["当中缓大"]),
  (["色白"], ["当浮涩短"]),
  (["色黑"], ["当沉濡滑"]),
  (["色青","浮涩短"], ["相胜"]),
  (["色青","大缓"], ["相胜"]),
  (["色青","浮大散"], ["相生"]),
  (["色青","小滑"], ["相生"]),
  (["不相应"], ["病"]),
  (["不得其脉","相胜"], ["经言即死"]),
  (["相生"], ["经言病自已"]),
  (["脉数"], ["尺肤数"]),
  (["脉急"], ["尺肤急"]),
  (["脉缓"], ["尺肤缓"]),
  (["脉涩"], ["尺肤涩"]),
  (["脉滑"], ["尺肤滑"]),
  (["知一"], ["下工","十全六"]),
  (["知二"], ["中工","十全七"]),
  (["知三"], ["上工","十全九"])]

theorem color_cases :
    applyTable color ["色青","大缓"] = ["当弦急","相胜"] ∧
    applyTable color ["色青","浮涩短"] = ["当弦急","相胜"] ∧
    applyTable color ["色青","浮大散"] = ["当弦急","相生"] ∧
    applyTable color ["色青","小滑"] = ["当弦急","相生"] ∧
    applyTable color ["不相应"] = ["病"] ∧
    applyTable color ["尺肤滑"] = [] := by decide


structure Case where
  regular : Prop
  dead : Prop
  exhausted : Prop

def Account (x : Case) := x.regular ∧ x.dead ∧ (x.regular → x.dead → x.exhausted)

theorem counterexample : ∃ x : Case, Account x ∧ x.regular ∧ ¬ (¬x.exhausted) :=
  ⟨⟨True, True, True⟩, ⟨trivial,trivial,fun _ _ => trivial⟩, trivial, fun h => h trivial⟩

theorem ten : (changes.map Prod.fst).Nodup ∧ changes.length = 10 ∧
    (changes.filter fun r => r.1.contains "甚").map (fun r => r.2.drop 1) =
      [["干心"],["自干心"],["干心"],["干心"],["干心"]] ∧
    (changes.filter fun r => r.1.contains "微").map (fun r => r.2.drop 1) =
      [["干小肠"],["自干小肠"],["干小肠"],["干小肠"],["干小肠"]] := by decide

theorem limit (n : Nat) : n < 50 ↔ n ≤ 49 := by omega

def findings : List Finding := [
  { id := "NJ08.origin"
    question := "八难寸口脉平能否排除生气内绝？"
    evidence := [⟨"NJ08", 40, "八難曰：寸口脈平而死者，何謂也？"⟩,
      ⟨"NJ08", 41, "然，諸十二經脈者，皆係於生氣之原。所謂生氣之原者，謂十二經之根本也，謂腎間動氣也。此五藏六府之本，十二經脈之根，呼吸之門，三焦之原，一名守邪之神。故氣者，人之根本也，根絕則莖葉枯矣。寸口脈平而死者，生氣獨絕於內也。"⟩]
    premises := ["问例按可成立的情形处理。无异常要求生气未绝。","答辞以肾间动气为根本，不能反由根本之名推定脉象。"]
    result := "问例同时满足脉平、死亡和生气内绝，反驳脉平必无异常。根与茎叶只记譬喻。"
    status := .refuted
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``origin_cases, ``counterexample]
    data := tableData origin [["寸口脉平"],["寸口脉平","死"]] },
  { id := "NJ08.speed"
    question := "九难如何据数迟分别脏腑寒热？"
    evidence := [⟨"NJ08", 44, "九難曰：何以別知藏府之病耶？"⟩,
      ⟨"NJ08", 45, "然，數者府也；遲者藏也。數則為熱，遲則為寒。諸陽為熱，諸陰為寒。故以別知藏府之病也。"⟩]
    premises := ["数迟和阴阳是两组正向条件。"]
    result := "数、阳都能对应热，只有数这一路同时列出腑。不能把热径直倒推为数。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``speed_cases]
    data := tableData speed [["数"],["迟"],["阳"],["热"]] },
  { id := "NJ08.changes"
    question := "十难心脉假令中的十变如何生成？"
    evidence := [⟨"NJ08", 48, "十難曰：一脈為十變者，何謂也？"⟩,
      ⟨"NJ08", 49, "然，五邪剛柔相逢之意也。假令心脈急甚者，肝邪干心也；心脈微急者，膽邪干小腸也；心脈大甚者，心邪自干心也；心脈微大者，小腸邪自干小腸也；心脈緩甚者，脾邪干心也；心脈微緩者，胃邪干小腸也；心脈濇甚者，肺邪干心也；心脈微濇者，大腸邪干小腸也；心脈沉甚者，腎邪干心也；心脈微沉者，膀胱邪干小腸也。五藏各有剛柔邪，故令一脈輒變為十也。"⟩]
    premises := ["只在心脉例内配急、大、缓、涩、沉和甚、微。自干时仍记录施受双方。"]
    result := "五种各有甚微，十个输入互异。甚的受者全为心，微的受者全为小肠。不补其他四脏的细目。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``changes_cases, ``ten]
    data := tableData changes [["急","甚"],["急","微"],["急"]] },
  { id := "NJ08.stop"
    question := "十一难何以定位一脏无气？"
    evidence := [⟨"NJ08", 52, "十一難曰：經言脈不滿五十動而一止，一藏無氣者，何藏也？"⟩,
      ⟨"NJ08", 53, "然，人吸者隨陰入，呼者因陽出。今吸不能至腎，至肝而還，故知一藏無氣者，腎氣先盡也。"⟩]
    premises := ["经言不满五十动一止，答辞另据吸随阴入、不能至肾而至肝即还。"]
    result := "不足五十与恰五十有别。定位肾气先尽须保留吸的路径前提。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``stop_cases, ``limit]
    data := tableData stop [["未满五十动一止"],["未满五十动一止","吸不能至肾","至肝而还"],["五十动一止"]] },
  { id := "NJ08.inverse"
    question := "十二难内外已绝时何为反补？"
    evidence := [⟨"NJ08", 56, "十二難曰：經言五藏脈已絕於內，用針者反實其外；五藏脈已絕於外，用針者反實其內。內外之絕，何以別之？"⟩,
      ⟨"NJ08", 57, "然，五藏脈已絕於內者，腎肝氣已絕於內也，而醫反補其心肺。五藏脈已絕於外者，其心肺氣（或作「脈」。）已絕於外也，而醫反補其腎肝。陽絕補陰，陰絕補陽，是謂實實虛虛，損不足益有餘，如此死者，醫殺之耳。"⟩]
    premises := ["内绝所指肾肝气，外绝有心肺气与心肺脉两读。反补为批评对象。"]
    result := "内绝反补心肺、外绝反补肾肝均列为损不足益有余。单有内绝并不能断定反补已经发生。死亡归责限定于如此死者。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``inverse_cases]
    data := tableData inverse [["内绝"],["内绝","反补心肺"],["外绝","异读","反补肾肝"]] },
  { id := "NJ08.color"
    question := "十三难青色配脉怎样分相应、相胜和相生？"
    evidence := [⟨"NJ08", 60, "十三難曰：經言見其色而不得其脈，反得相勝之脈者，即死；得相生之脈者，病即自已。色之與脈當參相應，為之奈何？"⟩,
      ⟨"NJ08", 61, "然，五藏有五色，皆見於面，亦當與寸口、尺內相應。假令色青，其脈當弦而急；色赤，其脈浮大而散；色黃，其脈中緩而大；色白，其脈浮濇而短；色黑，其脈沉濡而滑。此所謂五色之與脈，當參相應也。"⟩,
      ⟨"NJ08", 62, "脈數，尺之皮膚亦數；脈急，尺之皮膚亦急；脈緩，尺之皮膚亦緩；脈濇，尺之皮膚亦濇；脈滑，尺之皮膚亦滑。"⟩,
      ⟨"NJ08", 63, "五藏各有聲色臭味，當與寸口、尺內相應。其不相應者，病也。假令色青，其脈浮濇而短，若大而緩為相勝，浮大而散，若小而滑，為相生也。"⟩,
      ⟨"NJ08", 64, "經言知一為下工，知二為中工，知三為上工；上工者十全九，中工者十全七，下工者十全六，此之謂也。"⟩]
    premises := ["假令色青时分开当见脉和实见脉。若按并列举例读。相胜、相生的预后另取自经言。","尺肤对应只沿脉到尺肤。知一至知三的十全之数作引文记数。"]
    result := "青色当见弦急。所举两种相胜脉和两种相生脉结果不同，不能从不相应一概推出相胜。十全六、七、九仅为文内分级。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``color_cases]
    data := tableData color [["色青","大缓"],["色青","浮涩短"],["色青","浮大散"],["色青","小滑"],["不相应"],["尺肤滑"]] }]

end MedicalHarness.Studies.NJ08
