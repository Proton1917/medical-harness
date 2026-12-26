import MedicalHarness.Studies.JG01B
import MedicalHarness.Studies.WBMoreRecipes1
import MedicalHarness.Studies.WBPassagesMiddle
import MedicalHarness.Studies.WB01E
import MedicalHarness.Studies.WB01I
import MedicalHarness.Studies.WB06C
import MedicalHarness.Studies.Conflict

/-! 校读对条件、计数和正文与注文的影响。传本依据另见逐处校读表。 -/
namespace MedicalHarness.Studies.VariantChecks
open MedicalHarness.Research MedicalHarness.Export WBCore WBMoreCore

/-- 两列分别统计。若想报告不同病名的并集数，必须知道重合数。 -/
def unionCount (overlap total : Nat) := overlap ≤ 90 ∧ total + overlap = 5*18 + 6*18

theorem range (n : Nat) : (∃ d, unionCount d n) ↔ 108 ≤ n ∧ n ≤ 198 := by
  unfold unionCount
  constructor
  · rintro ⟨d,h,e⟩
    omega
  · intro h
    exact ⟨198-n,by omega⟩

theorem two_counts : unionCount 0 198 ∧ unionCount 90 108 ∧
    ∀ d n, unionCount d n → (n = 108 ↔ d = 90) := by
  unfold unionCount
  refine ⟨by decide,by decide,?_⟩
  intro d n h
  omega

def dan := WBMoreRecipes1.form01I[2]
def ingredients := names dan

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem listed : dan.heading = 410 ∧ dan.title = "化癥回生丹方" ∧
    ingredients.length = 35 ∧ ingredients.Nodup ∧
    "高米醋" ∉ ingredients ∧ "煉蜜" ∉ ingredients ∧
    "大黃" ∈ ingredients ∧ "鱉甲膠" ∈ ingredients ∧ "益母膏" ∈ ingredients := by decide

def total (vinegar honey : Bool) := ingredients.length + vinegar.toNat + honey.toNat

theorem count_iff (v h : Bool) : total v h = 36 ↔ v ≠ h := by
  unfold total
  rw [listed.2.2.1]
  cases v <;> cases h <;> decide

theorem no_unique :
    total true true = 37 ∧ total false false = 35 ∧ total true false = 36 ∧ total false true = 36 := by
  unfold total
  rw [listed.2.2.1]
  decide

def trials := Json.array ([false,true].flatMap fun v => [false,true].map fun h =>
  Json.obj [("另计醋",.flag v),("另计蜜",.flag h),("合计",.num (total v h))])

/-- 题句的“不痛”固定在一个位置和时点。注文描述的是类比对象，
要引出矛盾，还需把它落实到同一病程、同一部位和同一时点。 -/
structure Record where
  pain : Bool → Bool → Bool → Prop
  person : Bool
  region : Bool
  time : Bool

def background (x : Record) :=
  ¬ x.pain false false false ∧ x.pain x.person x.region x.time

inductive Alignment | person | region | time deriving DecidableEq
def align (x : Record) : Alignment → Prop
  | .person => x.person = false
  | .region => x.region = false
  | .time => x.time = false

def separated (i : Alignment) : Record :=
  ⟨fun p r t => p = true ∨ r = true ∨ t = true,
    decide (i = .person),decide (i = .region),decide (i = .time)⟩

theorem separated_ok (i : Alignment) :
    background (separated i) ∧ ∀ j, j ≠ i → align (separated i) j := by
  cases i <;> constructor
  all_goals first | solve | simp [background,separated] | intro j h; cases j <;> simp_all [align,separated]

theorem incompatible : Conflict.Minimal background align := by
  refine ⟨?_,fun i => ⟨_,separated_ok i⟩⟩
  intro x h same
  have hp : x.person = false := same .person
  have hr : x.region = false := same .region
  have ht : x.time = false := same .time
  exact h.1 (by simpa only [hp,hr,ht] using h.2)

def alignments : List Alignment := [.person,.region,.time]

theorem align_iff (keep : Alignment → Bool) :
    Conflict.conflict alignments keep = true ↔
    ¬Conflict.feasible background align (fun i => keep i = true) :=
  Conflict.check_iff incompatible alignments (by intro i; cases i <;> decide) keep

/-- 在底本两片中移读一段文字，字符不增不减，允许按原边界拆回。 -/
def move (a mid b c d : List Char) := (a ++ b,c ++ mid ++ d)

theorem recover (a mid b c d : List Char) :
    (move a mid b c d).1.take a.length ++
      (((move a mid b c d).2.drop c.length).take mid.length) ++
      (move a mid b c d).1.drop a.length = a ++ mid ++ b ∧
    (move a mid b c d).2.take c.length ++
      ((move a mid b c d).2.drop c.length).drop mid.length = c ++ d := by
  simp [move,List.append_assoc]

def moved := "不可發汗，即不發汗之辛甘，亦在所當禁也。且傷"
def joinText := move "有五".toList moved.toList "志過極之臟氣".toList
  "此溫暑之斷".toList "寒門中，兼風而自汗者，即禁汗".toList

set_option maxRecDepth 4096 in
theorem joins : joinText.1 = "有五志過極之臟氣".toList ∧
    joinText.2 = "此溫暑之斷不可發汗，即不發汗之辛甘，亦在所當禁也。且傷寒門中，兼風而自汗者，即禁汗".toList := by
  decide

def placed : List Path := [
  ⟨1576,["痫证"],["病因之一为五志过极之脏气"]⟩,
  ⟨1580,["温暑"],["禁汗","禁不发汗之辛甘"]⟩,
  ⟨1580,["伤寒","兼风","自汗"],["禁汗"]⟩]

def answersFor (paths : List Path) (xs : List String) := paths.flatMap (answers · xs)

theorem guarded :
    valid placed = true ∧ answersFor placed ["痫证"] = ["病因之一为五志过极之脏气"] ∧
    answersFor placed ["温暑"] = ["禁汗","禁不发汗之辛甘"] ∧
    answersFor placed ["伤寒","兼风"] = [] ∧ answersFor placed ["伤寒","兼风","自汗"] = ["禁汗"] :=
  by decide

def pulse : List Path := [
  ⟨479,["温病三焦俱急","大热大渴","舌燥","脉不浮而躁甚","舌色金黄","痰涎壅甚","不可单行承气"],["承气合小陷胸汤"]⟩,
  ⟨515,["阳明温病","下后二三日","下证复现","脉不甚沉"],["只可增液","不可与承气"]⟩,
  ⟨515,["阳明温病","下后二三日","下证复现","脉沉而无力"],["只可增液","不可与承气"]⟩]

theorem pulse_checks :
    valid pulse = true ∧
    answersFor pulse WB02B.paths[0].needs = [] ∧
    answersFor pulse ["阳明温病","下后二三日","下证复现"] = [] ∧
    answersFor pulse pulse[1].needs = answersFor pulse pulse[2].needs ∧
    answersFor pulse pulse[1].needs = ["只可增液","不可与承气"] ∧
    answersFor pulse ["阳明温病","下证复现","脉不甚沉"] = [] := by decide

def equalMix : Path := ⟨268,["暑兼湿热","湿热平等"],["两解"]⟩
theorem balanced :
    answers equalMix equalMix.needs = ["两解"] ∧
    answers equalMix WB01E.paths[0].needs = [] ∧
    answers equalMix WB01E.paths[1].needs = [] ∧
    answers equalMix WB01E.paths[2].needs = [] ∧
    answers equalMix ["湿热平等"] = [] := by decide

def findings : List Finding := [
  ⟨"JG01B.tallies","把六微读为六腑后，九十和一百八能否直接相加得不同病名数？",
   [JG01B.q1529],["依《金匮悬解》等将六微读为六腑，按每脏每腑各十八分别累计。原列之外的五劳等不计。",
    "另设每列内部病名不重复。若比较两列并集，须从合数减去两列共有的病名数。"],
   "两列各合九十、一百八。即使各列内部无重名，重合数从零到九十都合乎计数条件，并集可从一百零八到一百九十八。原文没有给出这个重合数。",
   .insufficient,[``JG01B.counts,``range,``two_counts],
   .obj [("五脏",.num (5*18)),("六腑",.num (6*18)),("并集",.array ((List.range 91).map fun n =>
     .obj [("重合",.num n),("病名数",.num (198-n))]))]⟩,
  ⟨"WB01I.count","化癥回生丹主列加醋、蜜各一，能否与方论的三十六味相合？",
   [⟨"WB01I",409,"此方合醋與蜜共三十六味，得四九之數"⟩,⟨"WB01I",410,"化癥回生丹方"⟩,
    ⟨"WB01I",411,"大黃（八兩，共為細末，以高米醋一斤半"⟩,⟨"WB01I",412,"以鱉甲、益母、大黃三膠和勻，再加煉蜜為丸"⟩],
   ["按药表主列原名逐项计。醋及蜜各自可以另计一项或归入制法，试遍四种取值。"],
   "主列三十五项，醋蜜各另计一项得三十七。只另计其中之一可得三十六，两种取法都符合数字。作者本意仍未决，不改药表。",
   .refuted,[``WBMoreRecipes1.check01I,``listed,``count_iff,``no_unique],
   .obj [("主列原词",.strings ingredients),("原称",.num 36),("比较",trials)]⟩,
  ⟨"WB01I.minimum","伤燥条的“不痛”和注文的头痛、身痛在什么条件下冲突？",
   [⟨"WB01I",395,"如傷寒太陽證，有汗，不咳，不嘔，不痛者"⟩,
    ⟨"WB01I",396,"如傷寒太陽證者，指頭痛、身痛、惡風寒而言也"⟩],
   ["条文读作不痛，注文类比读作有痛。对其中一处痛候，分别要求类比落实到同一人、否定覆盖该部位、对应同一时点。",
    "两点取值只用于构造区分见证，原文没有明说在两个时点或两个部位。"],
   "三个对应都加入才矛盾。任去一项都有相容见证。这个检验不能推定实际部位或先后，也不把类比中的痛增列为主条必要条件。",
   .proved,[``separated_ok,``incompatible,``align_iff,``Conflict.proper_iff,``Conflict.subsets_cover],
   Conflict.encode alignments (fun | .person => "同一对象" | .region => "同一痛处" | .time => "同一时点")⟩,
  ⟨"WB06C.displacement","对照异本把禁汗语移读后，如何区分痫、温暑和伤寒兼风三者？",
   [⟨"WB06C",1576,"有五不可發汗，即不發汗之辛甘，亦在所當禁也。且傷志過極之臟氣"⟩,
    ⟨"WB06C",1580,"此溫暑之斷寒門中，兼風而自汗者，即禁汗"⟩],
   ["按 CM069 的两个完整句子移读一段，校验移动前后能按原边界复原。只就这两段比较，不把其他条文的禁令混入。"],
   "痫证段读为五志过极。禁汗和禁不发汗的辛甘药属温暑。伤寒门中这一禁汗分支还须兼风且自汗。",
   .proved,[``recover,``joins,``guarded,``answers_iff,``trial],
   .obj [("移读原词",.str moved),("复原两处",.strings [String.ofList joinText.1,String.ofList joinText.2]),
     ("校读",describeAll placed)]⟩,
  ⟨"WB02B.pulseReading","中焦第十、十六条的两个脉候校读会改变哪些前提？",
   [⟨"WB02B",479,"脈不浮而燥甚"⟩,⟨"WB02B",480,"脈躁苔焦"⟩,
    ⟨"WB02B",515,"下後二、三日，下證復現，脈下甚沉，或沉而無力"⟩],
   ["第十条脉候取躁甚，舌燥另记。第十六条按不甚沉和沉而无力分支，各支仍保留下后二三日、下证复现。"],
   "第十条只给原表的燥甚不足以命中校读。第十六条任一脉候加齐共同条件都有据，脉候和观察时点不能省去。",
   .proved,[``pulse_checks,``answers_iff,``trial],describeAll pulse⟩,
  ⟨"WB01E.equalMix","第三十五条校作湿热平等，能否把偏湿或偏热直接用作两解的依据？",
   [⟨"WB01E",268,"暑兼濕熱"⟩,⟨"WB01E",268,"溫熱平等者兩解之"⟩],
   ["按前两偏及异本把平等限于暑兼湿热的语境。保持偏热、偏湿两个分支。"],
   "两种偏胜均不能单独触发这一分支。原表中温热平等的记号也不自动推出湿热平等。",
   .refuted,[``balanced,``answers_iff,``missing],describe equalMix⟩]

end MedicalHarness.Studies.VariantChecks
