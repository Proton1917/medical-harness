import MedicalHarness.Research

namespace MedicalHarness.Studies.LS30
open MedicalHarness.Research MedicalHarness.Export

def six := ["精","氣","津","液","血","脈"]
def losses := [("精","耳聾"),("氣","目不明"),("津","汗大泄"),("液","骨屬屈伸不利"),("血","其脈空虛")]

theorem scope : six.filter (fun s => !(losses.map Prod.fst).contains s) = ["脈"] ∧
    ("血","其脈空虛") ∈ losses := by decide

/-- 以分为单位，变量为小肠长度。 -/
def gut (small : Nat) := 260 + small + 2100 + 280
def total (small : Nat) := 9 + 35 + 160 + gut small

theorem two_lengths : gut 3200 = 5840 ∧ total 3300 = 6144 ∧ total 3200 = 6044 ∧
    16 + 16 = 32 := by decide

theorem required_length (small : Nat) : total small = 6044 ↔ small = 3200 := by
  unfold total gut
  omega

theorem mismatch (s : Nat) (text : s = 3300) (sum : total s = 6044) : False :=
  (by decide : 3300 ≠ 3200) (text.symm.trans ((required_length _).mp sum))

/-- 一合分作二十四份，保留三分之二和八分之一。 -/
def capacity := [350*24,240*24,63*24+16,100*24,75*24,93*24+3]
theorem capacity_gap : capacity.sum = (921*24+16)+3 ∧ capacity.sum ≠ 921*24+16 := by decide

/-- 以半升为单位，首次耗尽须此前仍有余量。 -/
def FirstEmpty (initial cost days : Nat) :=
  initial ≤ days * cost ∧ ∀ n, n < days → n * cost < initial

theorem exhaustion : FirstEmpty (40+30) (2*5) 7 ∧ FirstEmpty 70 5 14 := by
  unfold FirstEmpty
  constructor <;> constructor <;> intros <;> omega

theorem unique {i c a b : Nat} (ha : FirstEmpty i c a) (hb : FirstEmpty i c b) : a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact False.elim (Nat.not_lt.mpr ha.1 (hb.2 a h))
  · exact h
  · exact False.elim (Nat.not_lt.mpr hb.1 (ha.2 b h))

theorem changed_rate : ¬FirstEmpty 70 5 7 := fun h =>
  (by decide : 7 ≠ 14) (unique h exhaustion.2)

def findings : List Finding := [
  { id := "LS30.names"
    question := "六名是否逐名另列了六条脱候？"
    evidence := [⟨"LS30", 2471, "黃帝曰：余聞人有精氣津液血脈，余意以為一氣耳，今乃辨為六名，余不知其所以然。歧伯曰：兩神相搏，合而成形，常先身生，是謂精。何謂氣。歧伯曰：上焦開發，宣五穀味，熏膚，充身，澤毛，若霧露之溉，是謂氣。何謂津。歧伯曰：腠理發泄，汗出溱溱，是謂津。何謂液。歧伯曰：穀入氣滿，淖澤注於骨，骨屬屈伸，洩澤補益腦髓，皮膚潤澤，是謂液。何謂血。歧伯曰：中焦受氣，取汁變化而赤，是謂血。何謂脈。歧伯曰：壅遏營氣，令無所避，是謂脈。"⟩,
      ⟨"LS30", 2472, "黃帝曰：六氣者，有餘不足，氣之多少，腦髓之虛實，血脈之清濁，何以知之。歧伯曰：精脫者，耳聾。氣脫者，目不明。津脫者，腠理開，汗大泄，。液脫者，骨屬屈伸不利，色夭，腦髓消，脛痠，耳數鳴。血脫者，色白，夭然不澤，其脈空虛，此其候也。"⟩,
      ⟨"LS30", 2473, "黃帝曰：六氣者，貴賤何如。歧伯曰：六氣者，各有部主也，其貴賤善惡，可為常主，然五穀與胃為大海也。"⟩]
    premises := ["按脱字主语定位，脉空虚在血脱句中作表现。"]
    result := "六名中脉未另列脉脱条。不能因血脱句提及脉便补作第六条，也不推断脉不会有脱候。"
    status := .refuted
    proofs := [``scope]
    data := Json.obj [("terms",.strings six),("losses",.rows (losses.map fun (a,b) => .strings [a,b]))] },
  { id := "LS30.length"
    question := "两篇小肠长度与各自总长能在同一组加法前提下成立吗？"
    evidence := [⟨"LS30", 2477, "黃帝問於伯高曰：余願聞六府傳穀者，腸胃之小大長短，受穀之多少奈何。伯高曰：請盡言之，穀所從出入淺深遠近長短之度，唇至齒，長九分，口廣二寸半，齒以後至會厭，深三寸半，大容五合，舌重十兩，長七寸，廣二寸半。咽門重十兩，廣二寸半，至胃長一尺六寸。"⟩,
      ⟨"LS30", 2478, "胃紆曲屈伸之，長二尺六寸，大一尺五寸徑五寸，大容三斗五升。"⟩,
      ⟨"LS30", 2479, "小腸後附脊左環，迴周疊積，其注於迴腸者，外附於臍，上迴運環十六曲，大二寸半，徑八分分之少半，長三丈三尺。迴腸當臍左環，迴周葉積而下，迴運環反十六曲，大四寸，徑一寸寸之少半，長二丈一尺。廣腸傳脊，以受迴腸，左環葉脊上下辟，大八寸，徑二寸寸之大半，長二尺八寸。"⟩,
      ⟨"LS30", 2480, "腸胃所入至所出，長六丈四寸四分，迴曲環反，三十二曲也。"⟩,
      ⟨"LS30", 2484, "黃帝曰：願聞人之不食，七日而死，何也。伯高曰：臣請言其故。胃大一尺五寸，徑五寸，長二尺六寸，橫屈受水穀三斗五升，其中之穀，常留二斗，水一斗五升而滿，上焦泄氣，出其精微，慓悍滑疾，下焦下溉諸腸。"⟩,
      ⟨"LS30", 2485, "小腸大二寸半，徑八分分之少半，長三丈二尺，受穀二斗四升，水六升三合合之大半。迴腸大四寸，徑一寸寸之少半，長二丈一尺，受穀一斗，水七升半。廣腸大八寸，徑二寸寸之大半，長二尺八寸，受穀九升三合八分合之一。"⟩,
      ⟨"LS30", 2486, "腸胃之長，凡五丈八尺四寸"⟩]
    premises := ["丈、尺、寸、分逐级十进。肠胃篇按唇至齿九分、齿至会厌三寸半、至胃一尺六寸连续相加，舌长和各径不入纵程。",
      "平人绝谷只算胃及三肠。各段连续且无重叠是研究假设。"]
    result := "小肠三丈二尺可合胃肠五丈八尺四寸，连上入口可合六丈四寸四分。肠胃篇小肠明列三丈三尺，按同一算法超出一尺，不能据此改原文。"
    status := .conflict
    proofs := [``two_lengths, ``required_length, ``mismatch]
    data := Json.obj [("gutFen",.num (gut 3200)),("fullFen",.array [.num (total 3300),.num (total 3200)])] },
  { id := "LS30.capacity"
    question := "逐项容量精确相加是否等于篇末总量？"
    evidence := [⟨"LS30", 2484, "黃帝曰：願聞人之不食，七日而死，何也。伯高曰：臣請言其故。胃大一尺五寸，徑五寸，長二尺六寸，橫屈受水穀三斗五升，其中之穀，常留二斗，水一斗五升而滿，上焦泄氣，出其精微，慓悍滑疾，下焦下溉諸腸。"⟩,
      ⟨"LS30", 2485, "小腸大二寸半，徑八分分之少半，長三丈二尺，受穀二斗四升，水六升三合合之大半。迴腸大四寸，徑一寸寸之少半，長二丈一尺，受穀一斗，水七升半。廣腸大八寸，徑二寸寸之大半，長二尺八寸，受穀九升三合八分合之一。"⟩,
      ⟨"LS30", 2486, "受水穀九斗二升一合合之大半"⟩]
    premises := ["斗升合逐级十进。大半按三分之二，广肠余数按八分之一合。每合分二十四份。"]
    result := "分项比所载总量多八分之一合。若原数取近似值，需另给精度，不能沿用精确等式。"
    status := .refuted
    proofs := [``capacity_gap]
    data := Json.obj [("parts",.array (capacity.map Json.num)),("sum",.num capacity.sum),("stated",.num (921*24+16))] },
  { id := "LS30.days"
    question := "日再后、每次二升半是否足以推出七日首次耗尽？"
    evidence := [⟨"LS30", 2486, "腸胃之長，凡五丈八尺四寸，受水穀九斗二升一合合之大半，此腸胃所受水穀之數也。平人則不然，胃滿則腸虛，腸滿則胃虛，更虛更滿，故氣得上下，五藏安定，血脈和則精神乃居，故神者水穀之精氣也。故腸胃之中，當留穀二斗，水一斗五升，故平人日再後，後二升半，一日中五升，七日五七三斗五升，而留水穀盡矣。故平人不食飲七日而死者，水穀精氣津液皆盡故也。"⟩]
    premises := ["平人初留谷二斗、水一斗五升，不取各段满容量。另假定无补入、无其他损耗且每天两次等量计入，单位为半升。"]
    result := "此模型下每日五升，七日首次耗尽且日数唯一。改为每日一次则十四日。这里只核算留量耗尽，不能据算式推出真实生存期限。"
    status := .proved
    proofs := [``exhaustion, ``unique, ``changed_rate]
    data := Json.obj [("initialHalfSheng",.num 70),("dailyHalfSheng",.num 10),("days",.num 7)] }]

end MedicalHarness.Studies.LS30
