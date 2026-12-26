import MedicalHarness.Studies.LSMorePartA
import MedicalHarness.Studies.LSMorePartB
import MedicalHarness.Studies.LSMorePartC
import MedicalHarness.Studies.LSMorePartD
import MedicalHarness.Studies.LSMorePartE
import MedicalHarness.Studies.LSMorePartF
import MedicalHarness.Studies.LSMorePartG
import MedicalHarness.Studies.LSMorePartH

namespace MedicalHarness.Studies.LSMore
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Evidence

/-- 每个表的行都可代入同一个全模型命题。行数与医学概念数无关。 -/
def tables : List (List Case) := [
  needleScope, transport, pulseSigns, heartPulse, lungPulse, liverPulse, spleenPulse, kidneyPulse, fuAndPulse, gates, bodyOrder, spirit, ending, exhaustion, measureDomain, widths, orifices, fourSeasons, fiveEvils, mania, feverBans, stool, mixedSymptoms, reasoning, alternateFilling, disturbance, distention, orientation, fullDreams, lodgedDreams, seasonalForms, heartForm, lungForm, liverForm, spleenForm, kidneyForm, viscera, pulseDirection, constitution, guardQi, engraving, calendar, hairAndPulse, handsAndSigns, deposits, sequenceNeedle, guestPaths, instruction, inspection, techniques, omens, bodyCalendar, annualWind, vision, channelOrder]

theorem all_checked {rows : List Case} (inBook : rows ∈ tables) {c : Case} (listed : c ∈ rows) :
    (∀ m, Valid (rows.map Case.rule) c.full m → m c.result) ∧
    (∃ m n, Valid (rows.map Case.rule) c.changed m ∧ Valid (rows.map Case.rule) c.changed n ∧
      m c.result ∧ ¬n c.result ∧ ∀ x, x ≠ c.result → (m x ↔ n x)) := by
  apply checked _ listed
  have book : tables.all audited = true := by
    unfold tables
    simp only [List.all_cons,List.all_nil,needleScope_audited, transport_audited, pulseSigns_audited, heartPulse_audited, lungPulse_audited, liverPulse_audited, spleenPulse_audited, kidneyPulse_audited, fuAndPulse_audited, gates_audited, bodyOrder_audited, spirit_audited, ending_audited, exhaustion_audited, measureDomain_audited, widths_audited, orifices_audited, fourSeasons_audited, fiveEvils_audited, mania_audited, feverBans_audited, stool_audited, mixedSymptoms_audited, reasoning_audited, alternateFilling_audited, disturbance_audited, distention_audited, orientation_audited, fullDreams_audited, lodgedDreams_audited, seasonalForms_audited, heartForm_audited, lungForm_audited, liverForm_audited, spleenForm_audited, kidneyForm_audited, viscera_audited, pulseDirection_audited, constitution_audited, guardQi_audited, engraving_audited, calendar_audited, hairAndPulse_audited, handsAndSigns_audited, deposits_audited, sequenceNeedle_audited, guestPaths_audited, instruction_audited, inspection_audited, techniques_audited, omens_audited, bodyCalendar_audited, annualWind_audited, vision_audited, channelOrder_audited,Bool.and_true]
  exact List.all_eq_true.mp book _ inBook

/-- 刻意漏去汗不出，新增一条同结论的宽规则，对照应拒绝。 -/
def rash : Case := ⟨2416,["热病","大颧发赤","哕"],"汗不出","汗出",("禁令","不可刺")⟩
def widened : Case := ⟨2416,["热病","大颧发赤"],"哕","不哕",("禁令","不可刺")⟩

theorem mutation : rash ∈ feverBans ∧ audited (widened :: feverBans) ≠ true := by
  have h : rash ∈ feverBans := by unfold feverBans; exact List.Mem.head _
  refine ⟨h, competing_rule (List.Mem.tail _ h) (List.Mem.head _) rfl ?_⟩
  exact (applies_iff _ _).mp (by decide)

/-- 反向对照。删去皮厚与脉厚之间的中介关联，外应推理在第二步中断。 -/
def Outer (skin pulse large small : Prop) :=
  (skin → large) ∧ (skin → pulse) ∧ (pulse → small)
theorem skin_model : Outer True True True True := by simp [Outer]
theorem paired {s p l a : Prop} (h : Outer s p l a) (skin : s) : l ∧ a :=
  ⟨h.1 skin,h.2.2 (h.2.1 skin)⟩
def Short (skin large pulse small : Prop) := (skin → large) ∧ (pulse → small)
theorem omitted : Short True True False True ∧ Short True True False False := by simp [Short]

/-- 宛与腕是否一处会影响相邻区间的拼接。 -/
def hand (join : Bool) : Option Nat :=
  if join then some (170 + 125 + 40 + 45) else none
theorem hand_readings : hand true = some 380 ∧ hand false = none := by decide
theorem hand_total {a b c d : Nat} (ab : b = a + 170) (bc : c = b + 125)
    (cd : d = c + 40 + 45) : d = a + 380 := by omega

/-- 按底本逐项计痏。暂不把痏数直接等同于刺次。 -/
def countMarks (feet : Nat) :=
  12 + 8 + feet + 6 + 10 + 6 + 1 + 1 + 1 + 1 + 2 + 2
theorem two_scopes : countMarks (12+8) = 70 ∧ countMarks 8 = 58 := by decide
theorem required_feet (n : Nat) : countMarks n = 59 ↔ n = 9 := by unfold countMarks; omega
theorem no_exact {n : Nat} (scope : n = 20 ∨ n = 8) (literal : countMarks n = 59) : False := by
  have := (required_feet n).mp literal
  omega

/-- “未可”和“已不可”在同一不可刺判断下分别依赖未来、过去的可刺时点。 -/
def NotYet (allowed : Nat → Prop) (t : Nat) :=
  (∀ i, i ≤ t → ¬allowed i) ∧ ∃ j, t < j ∧ allowed j
def NoLonger (allowed : Nat → Prop) (t : Nat) :=
  (∃ i, i < t ∧ allowed i) ∧ ∀ j, t ≤ j → ¬allowed j
theorem windows : NotYet (· = 1) 0 ∧ (fun i : Nat => i = 1) 1 ∧ NoLonger (· = 1) 2 := by
  refine ⟨⟨?_,1,by decide,rfl⟩,rfl,⟨1,by decide,rfl⟩,?_⟩ <;> intro i h <;> omega
theorem different {a : Nat → Prop} {t : Nat} (h : NotYet a t) (k : NoLonger a t) : False := by
  obtain ⟨i,hi,p⟩ := k.1
  exact h.1 i (Nat.le_of_lt hi) p
theorem outside : ¬NotYet (fun _ => False) 0 ∧ ¬NoLonger (fun _ => False) 0 := by
  simp [NotYet,NoLonger]

def ages := [7,16,25,34,43,52,61]
theorem ages_by_step : ages = (List.range 7).map (fun i => 7+9*i) ∧ (70 : Nat) ∉ ages := by decide
theorem finite_age (n : Nat) : n ∈ ages ↔ ∃ i, i < 7 ∧ n = 7 + 9*i := by
  rw [ages_by_step.1]
  simp [List.mem_map, eq_comm]

def amounts65 := [("太陽","多血少氣"),("少陽","多氣少血"),("陽明","多血多氣"),
  ("厥陰","多氣少血"),("少陰","多氣少血"),("太陰","多血少氣")]
def amounts78 := [("陽明","多血多氣"),("太陽","多血少氣"),("少陽","多氣少血"),
  ("太陰","多血少氣"),("厥陰","多血少氣"),("少陰","多氣少血")]
theorem separate_amounts : (amounts65.filter fun p => !amounts78.contains p) =
    [("厥陰","多氣少血")] ∧ (amounts78.filter fun p => !amounts65.contains p) =
    [("厥陰","多血少氣")] ∧ (amounts65.map Prod.fst).Nodup ∧
    (amounts78.map Prod.fst).Nodup := by decide
theorem merged_amounts {f : String → String}
    (first : ∀ x ∈ amounts65, f x.1 = x.2)
    (second : ∀ x ∈ amounts78, f x.1 = x.2) : False := by
  have a := first ("厥陰","多氣少血") (by decide)
  have b := second ("厥陰","多血少氣") (by decide)
  exact (by decide : "多氣少血" ≠ "多血少氣") (a.symm.trans b)

def SleepReading (retained blocked excess deficient eye awake : Prop) :=
  (retained → excess) ∧ (excess → eye) ∧ (blocked → deficient) ∧ (deficient → awake)
theorem both_eyes :
    ∃ r b x y d trapped full w : Prop, r ∧ b ∧
    SleepReading r b x d trapped w ∧ SleepReading r b y d full w :=
  ⟨True,True,True,True,True,True,True,True,trivial,trivial,
   by simp [SleepReading],by simp [SleepReading]⟩
theorem common_effect {r b x y d trapped full w : Prop}
    (guest : SleepReading r b x d trapped w) (confusion : SleepReading r b y d full w)
    (stays : r) (fails : b) : trapped ∧ full ∧ w :=
  ⟨guest.2.1 (guest.1 stays), confusion.2.1 (confusion.1 stays),
    guest.2.2.2 (guest.2.2.1 fails)⟩

def additional : List Finding := [
  { id := "LS13.forearm"
    question := "肩至中指末的四段能无条件接成一条长度吗？"
    evidence := [⟨"LS13", 2342, "肩至肘長一尺七寸。肘至腕長一尺二寸半，宛至中指本節，長四寸。本節至其末，長四寸半。"⟩]
    premises := ["尺、寸、分十进。原文第三段起点作宛，暂试与腕对应，且四段连续无重叠。","撤掉对应时不从断开的测量路径返回合计。"]
    result := "若腕与宛相接，则任意起点至中指末相差三百八十分，未取该释读时没有连续路径的合计。"
    status := .proved
    proofs := [``hand_readings, ``hand_total]
    data := Json.obj [("connectedFen",.optional Json.num (hand true)),("unlinked",.optional Json.num (hand false))] },
  { id := "LS19.marks"
    question := "五十九刺的分项痏数按两种足亦如是读法能否恰合五十九？"
    evidence := [⟨"LS19", 2416, "所謂五十九刺者，兩手外內側各三，凡十二痏，五指間各一，凡八痏，足亦如是。頭入髮一寸傍三分各三，凡六痏。更入髮三寸邊五，凡十痏。耳前後口下者各一，項中一，凡六痏。巔上一，顖會一，髮際一。廉泉一，風池二，天柱二。"⟩]
    premises := ["先按明列痏数相加。足亦如是一读兼取十二及八，一读只承接指间八。","再试每痏计一刺、项目无重叠而且恰好五十九，不据冲突改底本。"]
    result := "两种分项合计分别七十和五十八。若总数恰为五十九，足部须单计九，两种承接范围均与此冲突。两种原读保留。足计八、前后发际二的校读另见本批五十九痏复算。"
    status := .conflict
    proofs := [``two_scopes, ``required_feet, ``no_exact]
    data := Json.obj [("fullFoot",.num (countMarks 20)),("lastClause",.num (countMarks 8))] },
  { id := "LS19.perturbation"
    question := "若漏掉第一禁刺项的汗不出，原来对照会不会仍被判通过？"
    evidence := [⟨"LS19", 2416, "熱病不可刺者有九，一曰，汗不出，大顴發赤噦者，死"⟩,
      ⟨"LS19", 2416, "凡此九者，不可刺也。"⟩]
    premises := ["遵循九项表的局部条件，另加入只有热病、大颧发赤、哕的较宽禁令。","只换成汗出，其余三项不变。"]
    result := "原表在此对照下不能判定原结论，宽规则却能触发，检查因此拒绝。该检查对补编各表中的全部行都有相同的全模型解释。"
    status := .proved
    proofs := [``consistent, ``checked, ``all_checked, ``competing_rule, ``mutation]
    data := Json.obj [("normal",.flag (audited feverBans)),("widened",.flag (audited (widened::feverBans)))] },
  { id := "LS47.skin"
    question := "皮厚能否同时推大肠厚和小肠厚？"
    evidence := [⟨"LS47", 2590, "肺應皮，皮厚者，大腸厚"⟩,
      ⟨"LS47", 2591, "心應脈，皮厚者，脈厚，脈厚者，小腸厚"⟩]
    premises := ["两处皮厚暂指同一人相同时点。皮厚推脉厚、脉厚推小肠厚分别作为可撤换前提。"]
    result := "三条并用时大肠厚和小肠厚均可推出。删除皮厚推脉厚后，固定皮厚和大肠厚，小肠厚与否都有模型。"
    status := .proved
    proofs := [``skin_model, ``paired, ``omitted]
    data := Json.strings ["皮厚到大肠厚","皮厚经脉厚到小肠厚"] },
  { id := "LS55.windows"
    question := "未可刺和已不可刺同为当下不可，能否由此互换？"
    evidence := [⟨"LS55", 2647, "刺之大約者，必明知病之可刺，與其未可刺，與其已不可剌也。"⟩]
    premises := ["同一病程内，未可暂读为此前至今都不可且未来有可刺时，已不可读为曾可刺且今后都不可。","时间为自然数，不把这组三分与上工、其次、下工的评语一一对应。"]
    result := "若只在第一刻可刺，第零刻符合未可，第二刻符合已不可。两项不能在同一时点同时成立。始终不可刺时两项都不满足。"
    status := .refuted
    proofs := [``windows, ``different, ``outside]
    data := Json.strings ["未可","可","已不可"] },
  { id := "LS64.ages"
    question := "年忌七项可否按同一步长复算并继续外推？"
    evidence := [⟨"LS64", 2716, "黃帝曰：得其形，不得其色，何如。歧伯曰：形勝色，色勝形者，至其勝時年加，感則病行，失則憂矣。形色相得者，富貴大樂。黃帝曰：其形色相勝之時，年加可知乎。歧伯曰：凡年忌下上之人，大忌常加七歲，十六歲，二十五歲，三十四歲，四十三歲，五十二歲，六十一歲，皆人之大忌，不可不自安也。感則病行，失則憂矣，當此之時，無為姦事，是謂年忌。"⟩]
    premises := ["按明列七项取有限年序，只核原文集合。"]
    result := "七岁起每九年一项、序号零至六正好覆盖七点。七十岁虽同余，未列于此。"
    status := .proved
    proofs := [``ages_by_step, ``finite_age]
    data := Json.array (ages.map Json.num) },
  { id := "LS78.amounts"
    question := "五音五味与九针论的六经血气多少能否共用一个无篇别函数？"
    evidence := [⟨"LS64", 2733, "太陽常多血少氣，少陽常多氣少血，陽明常多血多氣，厥陰常多氣少血，少陰常多氣少血，太陰常多血少氣，此天之常數也。"⟩,
      ⟨"LS78", 2849, "陽明多血多氣，太陽多血少氣，少陽多氣少血，太陰多血少氣，厥陰多血少氣，少陰多氣少血"⟩]
    premises := ["按经名对齐，将常字暂取作常数条目的语境，不删去原文。另试每经在两篇必须同一值。"]
    result := "两表分别无重名。厥阴在五音五味作多气少血，九针论作多血少气。强制同经同值才发生冲突。"
    status := .conflict
    proofs := [``separate_amounts, ``merged_amounts]
    data := Json.obj [("chapter65",.rows (amounts65.map fun (a,b) => .strings [a,b])),("chapter78",.rows (amounts78.map fun (a,b) => .strings [a,b]))] },
  { id := "LS78.awake"
    question := "邪客与大惑论的目不瞑推导依赖阳蹻陷和阳蹻盛同义吗？"
    evidence := [⟨"LS71", 2769, "行於陽則陽氣盛，陽氣盛則陽蹻陷，不得入於陰，陰虛，故目不瞑。"⟩,
      ⟨"LS78", 2862, "黃帝曰：病而不得臥者，何氣使然。歧伯曰：衛氣不得入於陰，常留於陽，留於陽則陽氣滿，陽氣滿則陽蹻盛，不得入於陰則陰氣虛，故目不瞑矣。"⟩]
    premises := ["同一模型并置两篇，留阳与行阳、不得入阴、阴虚及目不瞑按本段对读。阳蹻陷和阳蹻盛分别赋值。","把不得入阴推阴虚、阴虚推目不瞑作为独立分支，不假定阳蹻两词互斥。"]
    result := "在该读法下，两篇都可从不得入阴经阴虚推出目不瞑。阳蹻两项各有其上游条件，共同后件不足以裁定异文或同义。"
    status := .proved
    proofs := [``both_eyes, ``common_effect]
    data := Json.strings ["阳蹻陷","阳蹻盛","不得入阴","阴虚","目不瞑"] }]

def findings : List Finding :=
  partPartA ++ partPartB ++ partPartC ++ partPartD ++ partPartE ++ partPartF ++ partPartG ++ partPartH ++ additional

end MedicalHarness.Studies.LSMore
