import MedicalHarness.Studies.X15
import MedicalHarness.Studies.LS15
import MedicalHarness.Studies.LS19
import MedicalHarness.Studies.LS77
import MedicalHarness.Studies.LSMore
import MedicalHarness.Studies.SW60

/-! 有文献依据的算术读法。原始赋值仍供复验，不由目标数反填原文。
各分数用整数交叉相乘，独立列出异文、注家分读和严格计数的假设。 -/
namespace MedicalHarness.Studies.NumericReadings
open MedicalHarness.Research MedicalHarness.Export

structure BookNote where
  work : String
  sectionName : String
  excerpt : String
  url : String

def note (name chapter excerpt : String) (textId : String) : BookNote :=
  ⟨name,chapter,excerpt,"https://jicheng.tw/tcm/book/" ++ textId ++ "/index.html"⟩

def choice (basis : String) (sources : List BookNote) (raw corrected : Json) : Json :=
  .obj [("basis",.str basis),("witnesses",.array (sources.map fun w =>
    .obj [("book",.str w.work),("section",.str w.sectionName),
      ("quote",.str w.excerpt), ("url",.str w.url)])),
    ("original",raw),("adopted",corrected)]

/-- “日行分”与长度的分不是同一单位。一天一万三千五百息。
不做浮点截断，也不把日行数解释成现代天文观测。 -/
def fit (day n numerator denominator : Nat) : Prop :=
  0 < denominator ∧ n * day * denominator = numerator * 13500

def exactRate (day n : Nat) := n * day

/-- 以 1/13500 分为一格。加法与全天总额共同固定每一息的位置。 -/
theorem rateUnique {f : Nat → Nat} {day : Nat}
    (add : ∀ i j, f (i+j) = f i + f j) (d : f 13500 = 13500 * day) :
    ∀ n, f n = exactRate day n := by
  have multiple (n : Nat) : f n = n * f 1 := by
    induction n with
    | zero => have h := add 0 0; simp only [Nat.zero_add,Nat.zero_mul] at *; omega
    | succ n ih => rw [add,ih,Nat.succ_mul]
  have step := multiple 13500
  have first : f 1 = day := by omega
  intro n
  rw [multiple,first]
  rfl

theorem exactModel (day : Nat) :
    (∀ i j, exactRate day (i+j) = exactRate day i + exactRate day j) ∧
    exactRate day 13500 = 13500 * day :=
  ⟨fun i j => Nat.add_mul i j day,rfl⟩

theorem standardRate :
    fit (28*36) 10 56 75 ∧ fit (28*36) 270 504 25 ∧
    fit (28*36) 540 1008 25 ∧ fit (28*36) 2700 (5*36*5+108) 5 ∧
    fit (28*36) 13500 1008 1 := by unfold fit; decide

theorem thousandRate :
    fit 1000 10 20 27 ∧ fit 1000 270 20 1 ∧ fit 1000 540 40 1 ∧
    fit 1000 2700 200 1 ∧ fit 1000 13500 1000 1 := by unfold fit; decide

/-- 一十周加一分又十分之六。先按每周二十分估算，再在十周的整组上补余分。 -/
theorem decade (k : Nat) :
    fit (28*36) (k*2700) (k*(200*5+8)) 5 := by
  unfold fit
  omega

theorem extraPerTen (fifths : Nat) : fit 1008 2700 (200*5+fifths) 5 ↔ fifths = 8 := by
  unfold fit
  omega

theorem noMix :
    ¬fit 1008 10 2 1 ∧ ¬fit 1008 270 25 1 ∧ ¬fit 1008 540 40 1 ∧
    ¬fit 1008 2700 200 1 ∧ ¬fit 1000 2700 (5*250+20*7) 7 := by unfold fit; decide

/-- 篇首的昼夜一周和下文二百七十息的周身一次，不能共用同一日行数。 -/
theorem twoPeriods {day : Nat} (positive : 0 < day) :
    fit day 13500 day 1 ∧ ¬fit day 270 day 1 ∧ fit day 270 day 50 := by
  unfold fit
  omega

theorem conjectured27 : LS15.distance 27 = 162 ∧ fit 1008 27 252 125 ∧
    fit 1000 27 2 1 ∧ ¬fit 1008 27 2 1 := by unfold fit; decide

def fractions (n day : Nat) : Json :=
  let denom := 13500
  let value := exactRate day n
  let g := Nat.gcd denom value
  .obj [("numerator",.num (value/g)),("denominator",.num (denom/g)),
    ("whole",.num (value/denom)),("residual",.num (value%denom/g))]

def solarData := Json.array <| [10,270,540,2700,13500].map fun n =>
  .obj [("breaths",.num n), ("day1008",fractions n 1008),("day1000",fractions n 1000)]

/-- 将原始表明列的其余数值按息数联接，不改脉动和行度。 -/
def solar : Finding :=
  ⟨"LS15.reckoning","五十营的日行分数按周天总额和等增量核算，哪些数值需要分读？",
    [⟨"LS15",2347,"天周二十八宿，宿三十六分，人氣行一周，千八分"⟩,
     ⟨"LS15",2348,"十息氣行六尺，日行二分"⟩,⟨"LS15",2348,"日行二十五分"⟩,
     ⟨"LS15",2348,"日行四十分"⟩,⟨"LS15",2348,"日行五宿二十分"⟩,
     ⟨"LS15",2348,"一萬三千五百息，氣行五十營於身"⟩,
     ⟨"SW25",549,"星辰者，所以制日月之行也"⟩],
    ["篇首一周依杨注读作一昼夜，即一万三千五百息。周身一次则为二百七十息。等息数段日行增量相等，全天二十八宿，每宿三十六分。",
     "另验《太素》杨注的千分口径。楼英所说二十七息是校补假设，不能标为此底本原句。"],
    "按一昼夜 1008 分，10、270、540、2700 息分别取 56/75、20.16、40.32、201.6 分。王冰注每十周加 1.6 分恰好补足差额。千分口径下后面三数为 20、40、200。两个口径都不能把十息精确写成二分。",
    .proved,[``exactModel,``rateUnique,``twoPeriods,``standardRate,``thousandRate,``decade,``extraPerTen,
      ``noMix,``conjectured27,``LS15.counts,``LS15.solar_conflict],
    choice "按正文的昼夜总额计算，另保留千分读法与底本原数"
      [note "黄帝内经太素" "卷十二·营五十周" "人氣行一周，（謂晝夜周。）" "黃帝內經太素",
       note "重广补注黄帝内经素问" "八正神明论·王冰注" "細而言之，則常以一十周加之一分又十分分之六，乃奇分盡矣。" "重廣補注黃帝內經素問",
       note "类经" "一万三千五百息五十营气脉之数" "上文言二十五分者太多，本節言四十分者太少" "類經",
       note "针灸甲乙经" "气息周身五十营四时十分漏刻第九" "日行二十分有奇" "針灸甲乙經",
       note "黄帝内经太素" "卷十二·营五十周" "故知五十周以一千分為實也" "黃帝內經太素",
       note "医学纲目" "五十营引文按语" "當有「二十七息氣行一丈六尺二寸」十二字" "醫學綱目"]
      (.array ((([(10,2)] : List (Nat × Nat)) ++
         (LS15.observations.map (fun p => (p.1,p.2.2.2)))).map
        fun p => Json.obj [("breaths",.num p.1),("parts",.num p.2)])) solarData⟩

/-- 同一数字在不同篇中有不同的加数。先作逐篇计算，再问合计。 -/
def suwenTotal (newGroup : Nat) := SW60.heat 3 + newGroup
def lingshuTotal (feet margins : Nat) :=
  LSMore.countMarks feet - 1 + margins

theorem missingTen (n : Nat) : suwenTotal n = 59 ↔ n = 10 := by
  unfold suwenTotal SW60.heat; omega

theorem markBoundary (feet margins : Nat) (fp : feet = 8 ∨ feet = 20)
    (hp : margins = 1 ∨ margins = 2) :
    lingshuTotal feet margins = 59 ↔ feet = 8 ∧ margins = 2 := by
  unfold lingshuTotal LSMore.countMarks
  omega

theorem twoLists :
    suwenTotal (2*5) = 59 ∧ lingshuTotal 8 2 = 59 ∧
    [25,8,8,8,10] ≠ [12,8,8,6,10,6,1,1,2,1,2,2] ∧
    lingshuTotal 20 1 - (1+1+1+2+2) = 63 := by
  unfold suwenTotal SW60.heat lingshuTotal LSMore.countMarks; decide

theorem missingOne : 25 + 8 + 8 + 7 + 10 = 58 := by decide

def heatCorrected : Finding :=
  ⟨"SW60.parallel","所据水热穴论只列四组，别本多出的第五组能否补足五十九？",
    [⟨"SW60",1193,"五十九俞"⟩,⟨"SW60",1194,"頭上五行，行五者"⟩,
     ⟨"SW60",1194,"此八者以寫胸中之熱也"⟩,⟨"SW60",1195,"此八者以寫胃中之熱也"⟩,
     ⟨"SW60",1195,"此八者以寫四支之熱也"⟩,⟨"SW60",1195,"凡此五十九穴者"⟩],
    ["按各组明载的小计相加。在四肢之热一组与总数之间，校读采用《四部丛刊》本另载的五脏十项。",
     "这里核对列数。若重新考辨具体名称、重合或单复侧，须另建实数表。"],
    "本地四组为 25、8、8、8，合 49。《四部丛刊》本多出的十项有正文依据，《针灸甲乙经》引文也有。按列数合 59。若把第四组另计为七，则只得 58。",
    .proved,[``SW60.mismatch,``missingTen,``twoLists,``missingOne],
    choice "按独立传本补读五脏组，保留底本的四组复算"
      [⟨"重广补注黄帝内经素问","四部丛刊本卷十六水热穴论，叶十背",
        "五藏俞傍五此十者以冩五藏之熱也","https://www.kanripo.org/text/KR3e0001/016#016-10b"⟩,
       note "针灸甲乙经" "卷七·六经受病发伤寒热病第一中" "五臟俞傍五，此十者，以瀉五臟之熱。" "針灸甲乙經"]
      (.obj [("groups",.array ([25,8,8,8].map Json.num)),("total",.num (suwenTotal 0))])
      (.obj [("groups",.array ([25,8,8,8,10].map Json.num)),("total",.num (suwenTotal 10))])⟩

def marksCorrected : Finding :=
  ⟨"LS19.margin","热病篇的足亦如是和发际各取哪种范围，才能按痏数合五十九？",
    [⟨"LS19",2416,"凡十二痏，五指間各一，凡八痏，足亦如是"⟩,
     ⟨"LS19",2416,"巔上一，顖會一，髮際一。廉泉一，風池二，天柱二"⟩],
    ["足项取八或二十，发际按一处或前后两处试算。各痏分开计数。只在这四种解释的范围内讨论唯一性。"],
    "按《类经》足项八、前后发际共二，合五十九。《灵枢悬解》正文也写发际二。《太素》所引较短，若止于巅上一并把足项计二十，合六十三。三种文本分开保留。",
    .proved,[``LSMore.two_scopes,``LSMore.required_feet,``markBoundary,``twoLists],
    choice "采用足项八、发际前后各一的计数分支，原录发际一另存"
      [note "类经" "诸热病死生刺法" "左右四經止共八穴，故曰足亦如是。" "類經",
       note "类经" "诸热病死生刺法" "俱督脈穴，凡二痏。" "類經",
       note "灵枢悬解" "卷九·热病" "巔上一，囟會一，髮際二，廉泉一，風池二，天柱二。" "靈樞懸解",
       note "黄帝内经太素" "卷二十五·热病说" "又數刺處，乃有六十三處" "黃帝內經太素"]
      (.array ([LSMore.countMarks 8,LSMore.countMarks 20].map Json.num))
      (.obj [("foot",.num 8),("margins",.num 2),("total",.num (lingshuTotal 8 2)),
         ("trials",.array ([8,20].flatMap fun f => [1,2].map fun h =>
           .obj [("foot",.num f),("margins",.num h),("total",.num (lingshuTotal f h))]))])⟩

/-- 容量沿用 X15 的分组与二十四格，胃肠长沿用 LS30 的十分为一寸。 -/
def correctedVolume := X15.regroup.sum
def correctedLength := LS30.gut 3200
def fromLips := LS30.total 3200

theorem volume :
    correctedVolume = NJ42.stated 19 ∧ correctedVolume = 921*24+19 ∧
    correctedVolume = LS30.capacity.sum ∧ correctedVolume = NJ42.stated 16 + 3 := by
  refine ⟨?_,?_,X15.same_parts.2,?_⟩
  · unfold correctedVolume; rw [X15.same_parts.1]
    exact (X15.fits_iff 16 19).mpr rfl
  · decide
  · rw [show correctedVolume = LS30.capacity.sum from X15.same_parts.2]
    exact X15.common_gap.2.1

theorem uniqueFraction (n : Nat) :
    (NJ42.capacities 16).sum = NJ42.stated n ↔ n = 19 :=
  X15.fits_iff 16 n

theorem lengthMatch : correctedLength = 5840 ∧ fromLips = 6044 ∧
    fromLips - correctedLength = 204 ∧ LS30.total 3300 - fromLips = 100 :=
  by decide

def volumeReading : Finding :=
  ⟨"X15.emended","四十二难《难经集注》按语所列校数，能否同时与两书明列的各项相合？",
    X15.markers,["按正文各项、斗升合十进及大半取三分之二。每合二十四格。胃、肠各段的容量取可加的精确值。",
      "《难经集注》按语针对八斗七升六合八分合之一的异文，今以该按语的校数复核这里的分项。"],
    "推荐计算总量为九斗二升一合又二十四分之十九合，即 22,123 格。原文取大半时是 22,120 格，少三格。固定分项和单位后，校数唯一。按语没有直接评点本地《灵枢》版本。",
    .proved,[``X15.same_parts,``X15.annotation_iff,``volume,``uniqueFraction],
    choice "采用《难经集注》校数，保留原文总量与另载异文"
      [note "难经集注" "四十二难，杨注" "三分有二為太半。有一為少半。" "難經集註",
       note "难经集注" "四十二难，按语" "按此數誤。依上文計之。當云九斗二升一合又二十四分合之十九。" "難經集註"]
      (.obj [("printed",.num (NJ42.stated 16)),("other_edition",.num NJ42.variantTotal)])
      (.obj [("parts",.array (X15.regroup.map Json.num)),("per_he",.num 24),
        ("total",.num correctedVolume),("whole_he",.num (correctedVolume/24)),
        ("remainder",.num (correctedVolume%24))])⟩

def smallIntestine : Finding :=
  ⟨"LS30.parallel","两种小肠长度用哪一种可以同时恢复两段合计？",
    [⟨"LS30",2479,"長三丈三尺"⟩,⟨"LS30",2480,"長六丈四寸四分"⟩,
     ⟨"LS30",2485,"長三丈二尺"⟩,⟨"LS30",2486,"凡五丈八尺四寸"⟩,⟨"NJ42",248,"長三丈二尺"⟩],
    ["小肠按《太素》与《针灸甲乙经》主文选三丈二尺。分别计算唇齿起与胃起两种全长。各段无重叠，单位均换成长度的分。"],
    "小肠取三丈二尺，胃至广肠共 5840 分，连上入口各段为 6044 分。三丈三尺会多出一尺，这一异读仍按原字存录。",
    .proved,[``X15.same_segment,``LS30.required_length,``lengthMatch],
    choice "计算采用三丈二尺，保留三尺异读和不同起点"
      [note "黄帝内经太素" "卷十三·肠度" "長三丈二尺" "黃帝內經太素",
       note "针灸甲乙经" "骨度肠度肠胃所受第七" "長三丈二尺（一作三尺）" "針灸甲乙經",
       note "灵枢识" "肠胃篇第三十一" "難經、甲乙。作二尺。" "靈樞識"]
      (.obj [("small",.num 3300),("sum",.num (LS30.total 3300))])
      (.obj [("small",.num 3200),("from_stomach",.num correctedLength),("from_lips",.num fromLips)])⟩

def findings : List Finding := [solar,heatCorrected,marksCorrected,volumeReading,smallIntestine]
end MedicalHarness.Studies.NumericReadings
