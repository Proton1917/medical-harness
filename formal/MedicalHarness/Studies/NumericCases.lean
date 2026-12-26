import MedicalHarness.Studies.NumericReadings
import MedicalHarness.Studies.SW56
import MedicalHarness.Studies.NJMore
import MedicalHarness.Studies.LS74

namespace MedicalHarness.Studies.NumericCases
open MedicalHarness.Research MedicalHarness.Export NumericReadings

/-- 仍以 1/24 合为一格。两条传文的分项不互相替代。 -/
def mainParts (grain : Nat) :=
  [350*24, grain + NJMore.single 16, 175*24, 93*24+3]
def otherParts := [300*24,103*24+16,175*24,93*24+3]
def alternative := 666*24+3

theorem rearReading :
    NJMore.single 16 = 63*24+16 ∧ mainParts (240*24) = X15.regroup ∧
    (mainParts (240*24)).sum = NJ42.stated 19 := by decide

theorem grainNeeded (v : Nat) :
    (mainParts v).sum = NJ42.variantTotal ↔ v = 194*24+8 := by
  simp [mainParts, NJ42.variantTotal, NJMore.single, NJMore.rearWater]
  omega

theorem independentEditions :
    (mainParts (240*24)).sum = NJ42.variantTotal + (45*24+16) ∧
    (mainParts (240*24)).sum = 921*24+3+16 ∧
    otherParts.sum = 671*24+19 ∧ otherParts.sum = alternative + (5*24+16) :=
  by decide

def rear : Finding :=
  ⟨"NJ42.parallelWater","后段水量中重出的三字按哪一种分读，能与前段小计相合？",
    [⟨"NJ42",248,"水六升三合合之太（或作「大」。）半"⟩,
     ⟨"NJ42",250,"水六升三合三合之大半"⟩],
    ["计算采用《难经本义》《难经经释》以一合为末项基数的读法。大半取三分之二，每合二十四格。",
     "分开八斗本、九斗本和《太素》的各自分项。核算八斗本所需的谷量是反推条件，不改度量原文。"],
    "推荐水量为 63 又 2/3 合。加谷量 240 合后与首段对应。若保持八斗异文总量，单改谷量必须取 194 又 1/3 合。《太素》的另组分项与其总数仍差 5 又 2/3 合。",
    .proved,[``NJMore.corresponding,``NJMore.waterCases,``rearReading,``grainNeeded,``independentEditions],
    choice "后段按一合为分数基数，《太素》另列，不混合两种分项"
      [note "难经本义" "四十二难" "水六升三合合之大半" "難經本義",
       note "难经经释" "四十二难" "水六升三合、合之大半" "難經經釋",
       note "难经古义" "四十二难" "予私疑小腸二斗四升當是一斗九升強" "難經古義",
       note "黄帝内经太素" "卷十三·肠度" "受水穀六斗六升六合八分合之一" "黃帝內經太素"]
      NJMore.waterData
      (.obj [("per_he",.num 24),("water",.num (NJMore.single 16)),("grain",.num (240*24)),
        ("sum",.num (mainParts (240*24)).sum),("taisu_parts",.array (otherParts.map Json.num)),
        ("taisu_stated",.num alternative),("taisu_gap",.num (otherParts.sum-alternative))])⟩

/-- 逐宫累计，第二宫从首宫最后一日的次日开始。 -/
def endpoints (periods : List Nat) : List Nat :=
  (List.range periods.length).map fun i => (periods.take (i+1)).sum

def periods := LS77.stays.map Prod.snd
theorem endDates : endpoints periods = [46,92,138,183,229,275,321,366] ∧
    periods.sum = 6*46 + 2*45 ∧ (periods.set 3 46).sum = 367 := by decide

theorem dayInside (days : List Nat) (i : Nat) (h : i < days.length)
    (pos : 0 < days[i]) :
    (days.take i).sum + 1 ≤ (days.take (i+1)).sum := by
  have total (ys : List Nat) (t : Nat) : (ys ++ [t]).sum = ys.sum + t := by
    induction ys with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.add_assoc]
  rw [List.take_succ_eq_append_getElem h, total]
  exact Nat.add_le_add_left pos _

theorem separateCycles : LS77.dayNumber 0 = 1 ∧ LS77.dayNumber periods.sum = 7 ∧
    LS77.dayNumber (periods.sum + 3) = 1 := by decide

def calendar : Finding :=
  ⟨"LS77.calendar","明日是否应在两宫各计一天，日游九宫能否与岁居同时回到起点？",
   [⟨"LS77",2837,"居叶蟄之宮四十六日，明日居天留四十六日"⟩,
    ⟨"LS77",2837,"明日居陰洛四十五日"⟩,⟨"LS77",2837,"明日居新洛四十五日"⟩,
    ⟨"LS77",2837,"至九日，復反於一"⟩],
   ["取原书从冬至起的八段天数。依注家所说，次宫第一天紧接前宫最后一天。另验日游不重置时的九日循环。"],
   "保留 366 日。第二宫从第 47 日开始，若把阴洛的 45 日改为 46 日则全年合计 367 日。连续日游经过 366 天时到第七位，是否逢岁重置须另有前提。",
   .proved,[``LS77.year,``LS77.periodic,``endDates,``dayInside,``separateCycles],
   choice "保留本地读数，区分岁居和日游"
     [note "类经" "卷二十七第三十五" "惟乾巽天門地戶兩宮止四十五日，共紀三百六十六日" "類經",
      note "灵枢识" "卷六·九宫八风" "謂起於四十七日也" "靈樞識"]
     (.array (periods.map Json.num)) (.obj [("inclusive_ends",.array ((endpoints periods).map Json.num)),
       ("total",.num periods.sum),("day_after",.num (LS77.dayNumber periods.sum))])⟩

/-- 下列计数按各注的基数和重出表分别验算。保留未指定的重合映射。 -/
def major := ((SW56.vessels.take 6).map Prod.snd).sum
def other := ((SW56.vessels.drop 6).map Prod.snd).sum
def zhangGross := major + other + 10 + 4
def gaoGross := major - 78 + 76 + 90
def zhangShared := [5,10,2,2,2,2,2]
def gaoShared := [8,6,2,2,2,1]
def reconciles (gross : Nat) (dups : List Nat) := gross = 365 + dups.sum

theorem rawSums : major = 298 ∧ other = 78 ∧ major + other = 376 := by decide

theorem twoCounts : zhangGross = 390 ∧ gaoGross = 386 ∧
    reconciles zhangGross zhangShared ∧ reconciles gaoGross gaoShared ∧
    ¬reconciles zhangGross gaoShared ∧ ¬reconciles gaoGross zhangShared := by
  unfold reconciles; decide

theorem notUnique :
    ¬∀ (x y : Nat) (a b : List Nat), reconciles x a → reconciles y b → x = y := by
  intro unique
  exact (by decide : zhangGross ≠ gaoGross)
    (unique _ _ _ _ twoCounts.2.2.1 twoCounts.2.2.2.1)

theorem baseChange (foot : Nat) :
    reconciles (major - 78 + foot + 90) gaoShared ↔ foot = 76 := by
  unfold reconciles; rw [rawSums.1]
  have : gaoShared.sum = 21 := by decide
  rw [this]; omega

def countTable (name : String) (n : Nat) (dup : List Nat) := Json.obj [
    ("reading",.str name),("gross",.num n),("repeated",.array (dup.map Json.num)),
    ("net",.num (n-dup.sum)),("matches",.flag (n == 365+dup.sum))]

def qiFu : Finding :=
  ⟨"SW56.duplicated","两家都算得三百六十五，是否说明他们采用了同一套原始计数和扣重？",
   [⟨"SW56",1135,"足太陽脈氣所發者，七十八穴"⟩,⟨"SW56",1149,"督脈氣所發者，二十八穴"⟩,
    ⟨"SW56",1151,"任脈之氣所發者，二十八穴"⟩,⟨"SW56",1153,"衝脈氣所發者，二十二穴"⟩,
    ⟨"SW56",1153,"凡三百六十五穴也"⟩],
   ["先按本地九组明列数统计。张志聪等另加十和四，扣重按原注的七项。高士宗将足太阳改计七十六，后段合九十，扣重用六项。",
    "这里只验各注列出的算式，未证明所说的每一处重合在所有传本下成立。"],
   "同数不能证明同一名录。张注 390 减 25 与高注 386 减 21 都为 365。交换两份扣重表均不成立，高注若沿用本地的 78 也不合。",
   .refuted,[``rawSums,``twoCounts,``notUnique,``baseChange],
   choice "九组小计保留为 376，另列两个可复算口径，不指定唯一去重名录"
     [note "黄帝内经素问集注" "气府论" "共重二十五穴。除去所重。實三百六十五穴也。" "黃帝內經素問集註",
      note "黄帝素问直解" "气府论" "手足三陽計二百九十六穴，督脈至魚際計九十穴，共三百八十六穴" "黃帝素問直解",
      note "素问识" "气府论" "簡按志高強合三百六十五穴之數。不可憑焉。" "素問識",
      note "黄帝内经太素" "卷十一·气府" "有三百八十四穴。此言三百六十五穴者，舉大數為言" "黃帝內經太素"]
     (.num (major+other))
     (.array [countTable "张志聪等" zhangGross zhangShared,countTable "高士宗" gaoGross gaoShared,
        countTable "张介宾" 386 [12],countTable "杨上善另计" 384 []])⟩

def annotated (previous : Nat) := SW56.count 2 + previous

theorem prefixRequired (extra : Nat) : annotated extra = 365 ↔ extra = 5 := by
  unfold annotated
  have h := SW56.alternatives.2.2.1
  rw [h]; omega

theorem competing : SW56.count 2 = 360 ∧ annotated 4 = 364 ∧
    annotated 5 = 365 ∧ 365+4-27 = 342 ∧ 360+4-27 ≠ 342 := by decide

/-- 张注止于厌中，高注并计左右五里。计一只是算数上的插值。 -/
def withWuli (places : Nat) := annotated 4 + places

theorem locationRange : withWuli 0 = 364 ∧ withWuli 2 = 366 ∧
    (∀ k, withWuli k = 365 ↔ k = 1) := by
  refine ⟨by decide,by decide,fun k => ?_⟩
  rw [withWuli,competing.2.1]
  omega

theorem cannotInterpolate {k : Nat} (known : k = 0 ∨ k = 2) :
    withWuli k ≠ 365 :=
  fun h => by have := (locationRange.2.2 _).mp h; omega

def qiXue : Finding :=
  ⟨"SW56.preceding","新校正的三百六十加上前文四个名称，能否不另加假设就复原三百六十五？",
   [⟨"SW56",1117,"天突與十椎及上紀"⟩,⟨"SW56",1117,"下紀者，關元也"⟩,
    ⟨"SW56",1120,"目瞳子、浮白二穴"⟩,⟨"SW56",1126,"大禁二十五"⟩,
    ⟨"SW56",1126,"凡三百六十五穴"⟩],
   ["取目瞳子、浮白各二的分支，按新校正复算三百六十。大禁二十五依注家释义另存，不自动加作二十五个新穴。",
    "前文四名先各算一，再问哪一项能够重计，原文未定时不补造第五处。"],
   "四名各一得 364，与张志聪等的计数相符。若再计左右五里，得 366，与高士宗的计数相符。只加一处虽能得到 365，但这两种解释都不提供这种计法。原文总称另存。",
   .refuted,[``SW56.alternatives,``prefixRequired,``competing,``locationRange,``cannotInterpolate],
   choice "保留小计 360，按范围分列 364 与 366，原称 365 待校"
     [note "重广补注黄帝内经素问" "气穴论·新校正" "共得三百六十穴，通前天突十椎上紀下紀共三百六十五穴" "重廣補注黃帝內經素問",
      note "黄帝内经素问集注" "气穴论" "自天突、十椎、上紀、關元至厭中二穴。共計三百六十四穴。" "黃帝內經素問集註",
      note "黄帝素问直解" "气穴论" "左右五里穴也" "黃帝素問直解",
      note "黄帝素问直解" "气穴论" "自天突至天府下五寸，共三百六十六穴" "黃帝素問直解"]
     SW56.report (.obj [("subtotal",.num (SW56.count 2)),("with_four",.num (annotated 4)),
       ("with_both_sides",.num (withWuli 2)),("required_extra",.num 5),("unidentified",.num 1)])⟩

/-- 分数采用本题中能满足所引乘式的解。原注仍可照原读法检验。 -/
def largeHalf : Finding :=
  ⟨"X15.fraction","四十二难中大半的计算值是否可由括注所引的乘式确定？",
    [⟨"NJ42",248,"少半乘大半，九分之二也"⟩,⟨"NJ42",248,"大（太）半」為1/2"⟩,
     ⟨"LS30",2485,"水六升三合合之大半"⟩],
    ["少半取三分之一，按原文所引乘式解释大半。计量基数为一合，区分今人括注和经文。"],
    "在本题单位下，大半唯一为十六格，即三分之二合。分数取值有古注支持，不能把这个解释用到泛称多数的大半。",
    .proved,[``X15.annotation_iff,``X15.annotation_models],
    choice "校正电子本括注的分数释值"
      [note "难经集注" "四十二难，杨注" "三分有二為太半。有一為少半。" "難經集註",
       note "黄帝内经太素" "卷十三·肠度" "一二為三，則二為大半，一為少半也。" "黃帝內經太素"]
      (.obj [("numerator",.num 1),("denominator",.num 2)])
      (.obj [("numerator",.num 2),("denominator",.num 3)])⟩

/-- 每舍按十八个十分之一周，与十四舍均分二十五周两种算法。
统一成七十分之一周作比较，不预设昼行和夜行是同一种周。 -/
def printedTicks (stations : Nat) := stations * 18 * 7
def uniformTicks (stations : Nat) := stations * 25 * 5

theorem stationGap (n : Nat) :
    printedTicks n = uniformTicks n + n ∧
    (printedTicks n = uniformTicks n ↔ n = 0) := by
  unfold printedTicks uniformTicks
  omega

theorem stationCases :
    LS74.day.all (fun p => p.2 * 7 == printedTicks p.1) ∧
    printedTicks 14 = 2 * printedTicks 7 ∧
    uniformTicks 14 = 25 * 70 ∧ printedTicks 14 ≠ (25*10+4)*7 := by decide

theorem uniqueRemainder (r : Nat) :
    printedTicks 14 = (25*10 + r) * 7 ↔ r = 2 := by
  unfold printedTicks
  omega

/-- 合计的四已含夜行的二。此命题仅在按同一份额相加的解释下使用。 -/
theorem remainderSum {d n : Nat}
    (day : printedTicks 14 = (25*10+d)*7)
    (night : printedTicks 14 = (25*10+n)*7) :
    d = 2 ∧ n = 2 ∧ d+n = 4 ∧ d+n+n ≠ 4 := by
  rw [(uniqueRemainder d).mp day,(uniqueRemainder n).mp night]
  decide

def stationReading : Finding :=
  ⟨"LS74.remainders","卫气行十四舍所余的二和昼夜合计的四，是否应在同一步相加？",
    [⟨"LS74",2820,"晝日行於陽二十五周，夜行於陰二十五周"⟩,
     ⟨"LS74",2821,"日行一舍，人氣行一周與十分身之八"⟩,
     ⟨"LS74",2821,"日行十四舍，人氣二十五周於身有奇分與十分身之二"⟩,
     ⟨"LS74",2822,"夜行一舍，人氣行於陰藏一周與十分藏之八"⟩,
     ⟨"LS74",2822,"陰陽一日一夜，合有奇分十分身之四。與十分藏之二"⟩],
    ["昼夜各十四舍，分开计身和藏。各自按每舍 18/10 周累加，另算恰好十四舍二十五周的均分值。",
     "《太素》分别报告两段余分。《灵枢悬解》另把两段各自一周的相同分数相加，以四表示合计。仅在后一读法下合算。"],
    "每舍 18/10 比 25/14 多 1/70 周。十四舍余 2/10，与《太素》杨注的校数相合。夜行同率也余 2/10。按《灵枢悬解》合计 4/10 已含夜行的 2/10，不能再加一次。",
    .proved,[``LS74.checkpoints,``LS74.residual,``stationGap,``stationCases,``uniqueRemainder,``remainderSum],
    choice "保留昼间余二，分别列两段余分和有条件的合计"
      [note "黄帝内经太素" "卷十二·卫五十周，杨注" "人氣晝日行陽，二十五周於身有奇分十分身之二，言四誤也。" "黃帝內經太素",
       note "黄帝内经太素" "卷十二·卫五十周，杨注" "行陽奇分十分身之二，行陰奇分亦有十分藏之二，其數同也。" "黃帝內經太素",
       note "类经" "卷八·卫气运行之次" "合十四舍而計之，共得十分身之二，是為一晝之奇分也。" "類經",
       note "灵枢悬解" "卫气行（三十五）" "合有奇分十分身之二與十分臟之二，總而計之，是十分身之四也" "靈樞懸解"]
      (.obj [("day_tenths",.num 2),("closing_body_tenths",.num 4),("closing_organ_tenths",.num 2)])
      (.obj [("per_round",.num 70),("stations",.array (LS74.day.map fun (n,v) =>
               .obj [("n",.num n),("stated_tenths",.num v),("by_station",.num (printedTicks n)),
                 ("uniform",.num (uniformTicks n))])),
             ("day_body_tenths",.num ((printedTicks 14 / 7) % 10)),
             ("night_organ_tenths",.num ((14*18)%10)),
             ("combined_tenths_if_commensurate",.num ((printedTicks 14 / 7) % 10 + (14*18)%10))])⟩

/-- 本义所引纪氏与经释把起点计入七项。起病本身不算接受一次传递。 -/
def received (start : String) (n : Nat) := (NJ53.walk NJ53.overcomes start n).tail

theorem seventhPosition :
    (NJMore.itinerary 6).length = 7 ∧ (NJMore.itinerary 6).getLast? = some "肺" ∧
    (NJMore.itinerary 7).getLast? = some "肝" ∧
    (received "心" 5).count "心" = 1 ∧ (received "心" 5).count "肺" = 1 ∧
    (received "心" 6).count "肺" = 2 := by decide

/-- 轮换五个起点，第一轮受传者不重，第六次受传者和第一次相同。 -/
theorem repeatedRecipient :
    (NJ53.overcomes.all fun (start,next) =>
      let first := received start 5
      let second := received start 6
      first.length == 5 && decide first.Nodup && first.head? == some next &&
      second == first ++ [next] && second.count next == 2) = true := by decide

def yuOrder := ["木","火","土","金","水","木","火"]
theorem yuPositions :
    yuOrder.length = 7 ∧ yuOrder[4]? = some "水" ∧ yuOrder[5]? = some "木" ∧
    yuOrder[6]? = some "火" ∧ yuOrder[1]? = yuOrder[6]? := by decide

def sevenReading : Finding :=
  ⟨"NJ53.seventh","若七传数到第七个位置，返心与肺再次受传各在何时？",
    [NJMore.q309,NJMore.q310],
    ["按《难经本义》引纪氏及《难经经释》，起点计一个位置，只有传入才计一次受传。原例至返心为止，按同一后继规则再续一步。",
     "另存吕氏的次字说与虞氏的五行序号说。传入、起病、受伤分开，模型不从传递次数推定死亡。"],
    "正文五次传递到第六位心，心只受传一次。续到第七位肺为第六次传递，肺第二次受传。若数七次传递则到肝。虞氏以相生次序中第五位水克第七位火解释七，吕氏则不把七当定数。",
    .proved,[``NJMore.quotedPath,``NJMore.unspecifiedSteps,``NJMore.countsHeart,
      ``seventhPosition,``repeatedRecipient,``yuPositions],
    choice "按位置计七可以解释复传至肺，保留次字与五行次序异说"
      [note "难经本义" "下卷·五十三难引纪氏" "自心而始，以次相傳，至肺之再，是七傳也。" "難經本義",
       note "难经经释" "卷下·五十三难" "七傳，謂心病復傳至心，已歷六臟，至肺共七臟也。" "難經經釋",
       note "难经集注" "卷四·五十三难，吕注" "七當為次字之誤也。" "難經集註",
       note "难经集注" "卷四·五十三难，虞注" "數木火土金水木火。第五水字。隔第六木字。來克第七火字。" "難經集註"]
      (.strings NJMore.named)
      (.obj [("seven_positions",.strings (NJMore.itinerary 6)),
             ("seven_transfers",.strings (NJMore.itinerary 7)),("yu_order",.strings yuOrder),
             ("successive_fixed_length",.flag false),
             ("recipients",.array (NJ53.overcomes.map fun (start,_) =>
               .obj [("start",.str start),("first_five",.strings (received start 5)),
                 ("six",.strings (received start 6))]))])⟩

def findings : List Finding := [largeHalf,rear,calendar,qiFu,qiXue,stationReading,sevenReading]
end MedicalHarness.Studies.NumericCases
