import Std

/-! 《神农本草经》卷一〈序录〉与卷四下品。计数单位是原有编号的主条。
毒性措辞与题名、附药等疑点分别记录，后者不自动抹去原文明文。 -/
namespace MedicalHarness.MateriaMedica

inductive Mark where
  | toxic | high | slight | nonToxic | unrecorded
  deriving DecidableEq, BEq

def Mark.wording : Mark → String
  | .toxic => "有毒"
  | .high => "有大毒"
  | .slight => "有小毒"
  | .nonToxic => "無毒"
  | .unrecorded => ""

/-- 五个标签是主条措辞。肯否与程度分别导出，未记没有肯否值。 -/
def Mark.assertion : Mark → Option Bool
  | .toxic | .high | .slight => some true
  | .nonToxic => some false
  | .unrecorded => none

def Mark.degree : Mark → Option String
  | .high => some "high"
  | .slight => some "slight"
  | .toxic | .nonToxic | .unrecorded => none

/-- 只回答“主条是否有肯定记载”，用于计数。 -/
def Mark.affirmative (m : Mark) : Bool := m.assertion == some true

inductive Review where
  | regular | differentName | multipleMentions
  deriving DecidableEq, BEq

/-- line 是标题行，正文在下一行。evidence 是主条原文中的连续短句。 -/
structure Entry where
  number : Nat
  title : String
  line : Nat
  evidence : String
  mark : Mark
  review : Review
  deriving DecidableEq

def entries : List Entry := [
  ⟨241, "附子", 766, "味辛，溫，有大毒。", .high, .regular⟩,
  ⟨242, "烏頭", 769, "味辛，溫，有大毒。", .high, .regular⟩,
  ⟨243, "天雄", 772, "味辛，溫，有大毒。", .high, .regular⟩,
  ⟨244, "半夏", 775, "味辛，平，有毒。", .toxic, .regular⟩,
  ⟨245, "虎掌", 778, "味苦，溫，有大毒。", .high, .regular⟩,
  ⟨246, "鳶尾", 781, "味苦，平，有毒。", .toxic, .regular⟩,
  ⟨247, "大黃", 784, "味苦，寒，無毒。", .nonToxic, .regular⟩,
  ⟨248, "葶藶", 787, "味辛，寒，無毒。", .nonToxic, .regular⟩,
  ⟨249, "草蒿", 790, "味苦，寒，無毒。", .nonToxic, .regular⟩,
  ⟨250, "旋覆花", 793, "味鹹，溫，有小毒。", .slight, .regular⟩,
  ⟨251, "藜蘆", 796, "味辛，寒，有毒。", .toxic, .regular⟩,
  ⟨252, "鉤吻", 799, "味辛，溫，有大毒。", .high, .regular⟩,
  ⟨253, "射干", 802, "味苦，平，有毒。", .toxic, .regular⟩,
  ⟨254, "蛇含", 805, "味苦，微寒，無毒。", .nonToxic, .regular⟩,
  ⟨255, "恆山", 808, "味苦，寒，有毒。", .toxic, .regular⟩,
  ⟨256, "蜀漆", 811, "味辛，平，有毒。", .toxic, .regular⟩,
  ⟨257, "甘遂", 814, "味苦，寒，有毒。", .toxic, .regular⟩,
  ⟨258, "白蘝", 817, "味苦，平，無毒。", .nonToxic, .regular⟩,
  ⟨259, "青葙子", 820, "味苦，微寒，無毒。", .nonToxic, .regular⟩,
  ⟨260, "雚菌", 823, "味鹹，平，有小毒。", .slight, .regular⟩,
  ⟨261, "白及", 826, "味苦，平，無毒。", .nonToxic, .regular⟩,
  ⟨262, "大戟", 829, "味苦，寒，有小毒。", .slight, .regular⟩,
  ⟨263, "澤漆", 832, "味苦，微寒，無毒。", .nonToxic, .regular⟩,
  ⟨264, "茵芋", 835, "味苦，溫，有毒。", .toxic, .regular⟩,
  ⟨265, "貫眾", 838, "味苦，微寒，有毒。", .toxic, .regular⟩,
  ⟨266, "蕘花", 841, "味苦，寒，有毒。", .toxic, .regular⟩,
  ⟨267, "牙子", 844, "味苦，寒，有毒。", .toxic, .regular⟩,
  ⟨268, "羊躑躅", 847, "味辛，溫，有大毒。", .high, .regular⟩,
  ⟨269, "芫花", 850, "味辛，溫，有小毒。", .slight, .regular⟩,
  ⟨270, "商陸", 853, "味辛，平，有毒。", .toxic, .regular⟩,
  ⟨271, "羊蹄", 856, "味苦，寒，無毒。", .nonToxic, .regular⟩,
  ⟨272, "萹蓄", 859, "味苦，平，無毒。", .nonToxic, .regular⟩,
  ⟨273, "狼毒", 862, "味辛，平，有大毒。", .high, .regular⟩,
  ⟨274, "鬼臼", 865, "味辛，溫，有毒。", .toxic, .regular⟩,
  ⟨275, "白頭翁", 868, "味苦，溫，有毒。", .toxic, .regular⟩,
  ⟨276, "羊桃", 871, "味苦，寒，有毒。", .toxic, .regular⟩,
  ⟨277, "女青", 874, "味辛，平，有毒。", .toxic, .regular⟩,
  ⟨278, "連翹", 877, "味苦，平，無毒。", .nonToxic, .regular⟩,
  ⟨279, "石下長卿", 880, "味鹹，平，有毒。", .toxic, .regular⟩,
  ⟨280, "䕡茹", 883, "味辛，寒，有小毒。", .slight, .regular⟩,
  ⟨281, "烏韮", 886, "味甘，寒，無毒。", .nonToxic, .regular⟩,
  ⟨282, "鹿藿", 889, "味苦，平，無毒。", .nonToxic, .regular⟩,
  ⟨283, "蚤休", 892, "味苦，微寒，有毒。", .toxic, .regular⟩,
  ⟨284, "石長生", 895, "味鹹，微寒，有毒。", .toxic, .regular⟩,
  ⟨285, "藎草", 898, "味苦，平，無毒。", .nonToxic, .differentName⟩,
  ⟨286, "牛扁", 901, "味苦，微寒，無毒。", .nonToxic, .regular⟩,
  ⟨287, "夏枯草", 904, "味苦，辛，寒，無毒。", .nonToxic, .regular⟩,
  ⟨288, "敗醬", 907, "味苦，平，無毒。", .nonToxic, .regular⟩,
  ⟨289, "白薇", 910, "味苦，平，無毒。", .nonToxic, .regular⟩,
  ⟨290, "積雪草", 913, "味苦，寒，無毒。", .nonToxic, .regular⟩,
  ⟨291, "蜀羊泉", 916, "味苦，微寒，無毒。", .nonToxic, .regular⟩,
  ⟨292, "巴豆", 919, "味辛，溫，有大毒。", .high, .regular⟩,
  ⟨293, "蜀椒", 922, "味辛，溫，有毒。", .toxic, .regular⟩,
  ⟨294, "皂莢", 925, "味辛，鹹，溫，有小毒。", .slight, .regular⟩,
  ⟨295, "楝實", 928, "味苦，寒，有小毒。", .slight, .regular⟩,
  ⟨296, "郁李仁", 931, "味酸，平，無毒。", .nonToxic, .regular⟩,
  ⟨297, "莽草", 934, "味辛，溫，有毒。", .toxic, .regular⟩,
  ⟨298, "雷丸", 937, "味苦，寒，有小毒。", .slight, .regular⟩,
  ⟨299, "梓白皮", 940, "味苦，寒，無毒。", .nonToxic, .regular⟩,
  ⟨300, "桐葉", 943, "味苦，寒，無毒。", .nonToxic, .regular⟩,
  ⟨301, "藥實根", 946, "味辛，溫，無毒。", .nonToxic, .regular⟩,
  ⟨302, "黃環", 949, "味苦，平，有毒。", .toxic, .regular⟩,
  ⟨303, "溲疏", 952, "味辛，寒，無毒。", .nonToxic, .regular⟩,
  ⟨304, "鼠李", 955, "治寒熱，瘰癧瘡。", .unrecorded, .regular⟩,
  ⟨305, "桃核仁", 958, "味苦，平，無毒。", .nonToxic, .regular⟩,
  ⟨306, "杏核仁", 961, "味甘，溫，有毒。", .toxic, .regular⟩,
  ⟨307, "假蘇", 964, "味辛，溫，無毒。", .nonToxic, .regular⟩,
  ⟨308, "苦瓠", 967, "味苦，寒，有毒。", .toxic, .regular⟩,
  ⟨309, "大豆黃卷", 970, "味甘，平，無毒。", .nonToxic, .regular⟩,
  ⟨310, "腐", 973, "味辛，平，無毒。", .nonToxic, .differentName⟩,
  ⟨311, "石膽", 976, "味酸，寒，有毒。", .toxic, .regular⟩,
  ⟨312, "雄黃", 979, "味苦，平，有毒。", .toxic, .regular⟩,
  ⟨313, "雌黃", 982, "味辛，平，有毒。", .toxic, .regular⟩,
  ⟨314, "水銀", 985, "味辛，寒，有毒。", .toxic, .regular⟩,
  ⟨315, "膚", 988, "味辛，平，無毒。", .nonToxic, .differentName⟩,
  ⟨316, "凝水石", 991, "味辛，寒，無毒。", .nonToxic, .regular⟩,
  ⟨317, "鐵落", 994, "味辛，平，無毒。", .nonToxic, .regular⟩,
  ⟨318, "鉛丹", 997, "味辛，微寒，治吐逆", .unrecorded, .regular⟩,
  ⟨319, "粉錫", 1000, "味辛，寒，無毒。", .nonToxic, .regular⟩,
  ⟨320, "代赭", 1003, "味苦，寒，無毒。", .nonToxic, .regular⟩,
  ⟨321, "鹵鹹", 1006, "味苦，寒，無毒。", .nonToxic, .multipleMentions⟩,
  ⟨322, "青琅玕", 1009, "味辛，平，無毒。", .nonToxic, .regular⟩,
  ⟨323, "礜石", 1012, "味辛，大熱，有毒。", .toxic, .regular⟩,
  ⟨324, "石灰", 1015, "味辛，溫。", .unrecorded, .regular⟩,
  ⟨325, "白堊", 1018, "味苦，溫，無毒。", .nonToxic, .regular⟩,
  ⟨326, "冬灰", 1021, "味辛，微溫。", .unrecorded, .regular⟩,
  ⟨327, "六畜毛蹄甲", 1024, "味鹹，平，有毒。", .toxic, .regular⟩,
  ⟨328, "犀角", 1027, "味苦，寒，無毒。", .nonToxic, .regular⟩,
  ⟨329, "豚卵", 1030, "味甘，溫，無毒。", .nonToxic, .regular⟩,
  ⟨330, "麋脂", 1033, "味辛，溫，無毒。", .nonToxic, .regular⟩,
  ⟨331, "鼺（鼯）鼠", 1036, "微溫。主墮胎，令產易。", .unrecorded, .differentName⟩,
  ⟨332, "燕屎", 1039, "味辛，平，有毒。", .toxic, .regular⟩,
  ⟨333, "龜甲", 1042, "味鹹，平，有毒。", .toxic, .regular⟩,
  ⟨334, "蝦蟇", 1045, "味辛，寒，有毒。", .toxic, .regular⟩,
  ⟨335, "鮀魚甲", 1048, "味辛，微溫，有毒。", .toxic, .regular⟩,
  ⟨336, "鱉甲", 1051, "味鹹，平，無毒。", .nonToxic, .regular⟩,
  ⟨337, "蚱蟬", 1054, "味鹹，寒，無毒。", .nonToxic, .regular⟩,
  ⟨338, "露蜂房", 1057, "味苦，平，有毒。", .toxic, .regular⟩,
  ⟨339, "馬刀", 1060, "味辛，微寒，有毒。", .toxic, .regular⟩,
  ⟨340, "蟹", 1063, "味鹹，寒，有毒。", .toxic, .regular⟩,
  ⟨341, "蛇蛻", 1066, "味鹹，平，無毒。", .nonToxic, .regular⟩,
  ⟨342, "蝟皮", 1069, "味苦，平，無毒。", .nonToxic, .regular⟩,
  ⟨343, "蠮螉", 1072, "味辛，平，無毒。", .nonToxic, .regular⟩,
  ⟨344, "蜣螂", 1075, "味鹹，寒，有毒。", .toxic, .differentName⟩,
  ⟨345, "蛞蝓", 1078, "味鹹，寒，無毒。", .nonToxic, .regular⟩,
  ⟨346, "白頸蚯蚓", 1081, "味鹹，寒，無毒。", .nonToxic, .regular⟩,
  ⟨347, "蠐螬", 1084, "味鹹，微溫，有毒。", .toxic, .regular⟩,
  ⟨348, "石蠶", 1087, "味鹹，寒，有毒。", .toxic, .regular⟩,
  ⟨349, "雀甕", 1090, "味甘，平，無毒。", .nonToxic, .regular⟩,
  ⟨350, "樗雞", 1093, "味苦，平，有小毒。", .slight, .regular⟩,
  ⟨351, "斑蝥（貓）", 1096, "味辛，寒，有毒。", .toxic, .differentName⟩,
  ⟨352, "螻蛄", 1099, "味鹹，寒，無毒。", .nonToxic, .regular⟩,
  ⟨353, "蜈蚣", 1102, "味辛，溫，有毒。", .toxic, .regular⟩,
  ⟨354, "馬陸", 1105, "味辛，溫，有毒。", .toxic, .regular⟩,
  ⟨355, "地膽", 1108, "味辛，寒，有毒。", .toxic, .regular⟩,
  ⟨356, "螢火", 1111, "味辛，微溫，無毒。", .nonToxic, .regular⟩,
  ⟨357, "衣魚", 1114, "味鹹，溫，無毒。", .nonToxic, .regular⟩,
  ⟨358, "鼠婦", 1117, "味酸，溫，無毒。", .nonToxic, .regular⟩,
  ⟨359, "水蛭", 1120, "味鹹，平，有毒。", .toxic, .regular⟩,
  ⟨360, "木䖟", 1123, "味苦，平，有毒。", .toxic, .differentName⟩,
  ⟨361, "蜚䖟", 1126, "味苦，微寒，有毒。", .toxic, .regular⟩,
  ⟨362, "蜚蠊", 1129, "味鹹，寒，有毒。", .toxic, .regular⟩,
  ⟨363, "⿸庶䖵蟲", 1132, "味鹹，寒，有毒。", .toxic, .regular⟩,
  ⟨364, "貝子", 1135, "味鹹，平，有毒。", .toxic, .regular⟩,
  ⟨365, "彼子", 1138, "味甘，溫，有毒。", .toxic, .regular⟩
]

/-- 编号、行号逐项吻合连续区间，比只核对总条数更强。 -/
theorem catalogue_order :
    entries.length = 125 ∧ entries.map Entry.number = List.range' 241 125 ∧
    entries.map Entry.line = List.range' 766 125 3 := ⟨rfl, rfl, rfl⟩

def countMark (m : Mark) : Nat := entries.countP (fun e => e.mark == m)

def listedNumbers (p : Entry → Bool) : List Nat := (entries.filter p).map Entry.number

theorem wording_counts :
    countMark .toxic = 51 ∧ countMark .high = 8 ∧ countMark .slight = 9 ∧
    countMark .nonToxic = 52 ∧ countMark .unrecorded = 5 := by decide

theorem unrecorded_entries :
    listedNumbers (fun e => e.mark == .unrecorded) = [304, 318, 324, 326, 331] := by decide

theorem review_entries :
    listedNumbers (fun e => e.review == .differentName) = [285, 310, 315, 331, 344, 351, 360] ∧
    listedNumbers (fun e => e.review == .multipleMentions) = [321] := by decide

/-- 第 247 条以题名、行号及原句定位。 -/
def dahuang : Entry := ⟨247, "大黃", 784, "味苦，寒，無毒。", .nonToxic, .regular⟩

theorem dahuang_record : dahuang ∈ entries ∧ dahuang.mark = .nonToxic :=
  ⟨List.mem_of_getElem? (i := 6) rfl, rfl⟩

def AllRecorded := ∀ e ∈ entries, e.mark.affirmative = true

theorem not_all_recorded : ¬AllRecorded := by
  intro all
  exact Bool.false_ne_true (all dahuang dahuang_record.1)

/-- 主分析只留空未记项目。敏感性分析连同需辨析项目一律暂缓归类。 -/
inductive Reading where
  | byEntry | setAside

def unresolved (reading : Reading) (e : Entry) : Bool :=
  e.mark == .unrecorded || match reading with
  | .byEntry => false
  | .setAside => e.review != .regular

/-- fill 仅在待定处使用，不能覆盖已定文字。 -/
def complete (reading : Reading) (fill : Entry → Bool) (e : Entry) : Bool :=
  if unresolved reading e then fill e else e.mark.affirmative

def total (reading : Reading) (fill : Entry → Bool) : Nat :=
  entries.countP (complete reading fill)

def lower (reading : Reading) := total reading (fun _ => false)
def upper (reading : Reading) := total reading (fun _ => true)

theorem fixed_survives (r : Reading) (fill : Entry → Bool) (e : Entry)
    (fixed : unresolved r e = false) : complete r fill e = e.mark.affirmative := by
  unfold complete
  rw [fixed]
  rfl

theorem dahuang_refutes_every_completion (r : Reading) (fill : Entry → Bool) :
    ¬(∀ e ∈ entries, complete r fill e = true) := by
  intro all
  have h := all dahuang dahuang_record.1
  have fixed : unresolved r dahuang = false := by cases r <;> rfl
  rw [fixed_survives r fill dahuang fixed] at h
  exact Bool.false_ne_true h

/-- 对每一种逐项补值证明界限，两端本身也对应补值函数。 -/
theorem bounds (r : Reading) (fill : Entry → Bool) :
    lower r ≤ total r fill ∧ total r fill ≤ upper r := by
  constructor
  · apply List.countP_mono_left
    intro e _ h
    unfold complete at *
    cases hu : unresolved r e <;> rw [hu] at h
    · exact h
    · exact (Bool.false_ne_true h).elim
  · apply List.countP_mono_left
    intro e _ h
    unfold complete at *
    cases hu : unresolved r e <;> rw [hu] at h
    · exact h
    · rfl

theorem exact_endpoints :
    lower .byEntry = 68 ∧ upper .byEntry = 73 ∧
    lower .setAside = 65 ∧ upper .setAside = 77 := by decide

def StrictMajority (count size : Nat) := size < 2 * count

theorem threshold (n : Nat) : StrictMajority n entries.length ↔ 63 ≤ n := by
  unfold StrictMajority
  rw [catalogue_order.1]
  constructor
  · intro majority
    apply Nat.le_of_not_lt
    intro small
    have atMost : n ≤ 62 := Nat.lt_succ_iff.mp small
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left 2 atMost)
      (by decide : 2 * 62 ≤ 125)) majority
  · exact fun enough => Nat.lt_of_lt_of_le (by decide : 125 < 2 * 63)
      (Nat.mul_le_mul_left 2 enough)

def recorded : Nat := entries.countP (fun e => e.mark.affirmative)

theorem recorded_majority : recorded = 68 ∧ StrictMajority recorded entries.length := by
  have count : recorded = 68 := by decide
  exact ⟨count, (threshold _).mpr (by rw [count]; decide)⟩

theorem majority_stable (r : Reading) (fill : Entry → Bool) :
    StrictMajority (total r fill) entries.length := by
  apply (threshold _).mpr
  apply Nat.le_trans _ (bounds r fill).1
  cases r <;> decide

/-- 程度实验只试验明文阈值，未标程度的“有毒”不自动升级为“大毒”。 -/
def MeetsDegree (minimum : Nat) := minimum ≤ countMark .high

theorem degree_threshold (n : Nat) : MeetsDegree n ↔ n ≤ 8 := by
  unfold MeetsDegree
  rw [wording_counts.2.1]

theorem degree_examples : MeetsDegree 1 ∧ ¬MeetsDegree 63 := by
  exact ⟨(degree_threshold _).mpr (by decide),
    fun h => (by decide : ¬63 ≤ 8) ((degree_threshold _).mp h)⟩

/-- 两个导出字段合起来能区分所有措辞，单看是否计入肯定数则不行。 -/
theorem exported_fields_iff (a b : Mark) :
    (a.assertion = b.assertion ∧ a.degree = b.degree) ↔ a = b := by
  cases a <;> cases b <;> decide

end MedicalHarness.MateriaMedica
