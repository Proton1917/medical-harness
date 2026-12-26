import MedicalHarness.Research
import MedicalHarness.Studies.SWCore

namespace MedicalHarness.Studies.SW31
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.SWCore

def rules : List Rule := [
  ⟨663, [⟨.time, "第1日"⟩, ⟨.context, "顺次受病"⟩], ⟨.subject, "巨阳受"⟩⟩,
  ⟨664, [⟨.time, "第7日"⟩, ⟨.absence, "两感"⟩], ⟨.expected, "巨阳病衰"⟩⟩,
  ⟨663, [⟨.time, "第2日"⟩, ⟨.context, "顺次受病"⟩], ⟨.subject, "阳明受"⟩⟩,
  ⟨664, [⟨.time, "第8日"⟩, ⟨.absence, "两感"⟩], ⟨.expected, "阳明病衰"⟩⟩,
  ⟨663, [⟨.time, "第3日"⟩, ⟨.context, "顺次受病"⟩], ⟨.subject, "少阳受"⟩⟩,
  ⟨664, [⟨.time, "第9日"⟩, ⟨.absence, "两感"⟩], ⟨.expected, "少阳病衰"⟩⟩,
  ⟨664, [⟨.time, "第4日"⟩, ⟨.context, "顺次受病"⟩], ⟨.subject, "太阴受"⟩⟩,
  ⟨664, [⟨.time, "第10日"⟩, ⟨.absence, "两感"⟩], ⟨.expected, "太阴病衰"⟩⟩,
  ⟨664, [⟨.time, "第5日"⟩, ⟨.context, "顺次受病"⟩], ⟨.subject, "少阴受"⟩⟩,
  ⟨664, [⟨.time, "第11日"⟩, ⟨.absence, "两感"⟩], ⟨.expected, "少阴病衰"⟩⟩,
  ⟨664, [⟨.time, "第6日"⟩, ⟨.context, "顺次受病"⟩], ⟨.subject, "厥阴受"⟩⟩,
  ⟨664, [⟨.time, "第12日"⟩, ⟨.absence, "两感"⟩], ⟨.expected, "厥阴病衰"⟩⟩,
  ⟨674, [⟨.time, "第1日"⟩, ⟨.context, "两感"⟩], ⟨.subject, "巨阳少阴俱病"⟩⟩,
  ⟨674, [⟨.time, "第2日"⟩, ⟨.context, "两感"⟩], ⟨.subject, "阳明太阴俱病"⟩⟩,
  ⟨674, [⟨.time, "第3日"⟩, ⟨.context, "两感"⟩], ⟨.subject, "少阳厥阴俱病"⟩⟩,
  ⟨674, [⟨.context, "两感"⟩, ⟨.sign, "水浆不入"⟩, ⟨.sign, "不知人"⟩], ⟨.expected, "六日死"⟩⟩,
  ⟨675, [⟨.context, "伤寒成温"⟩, ⟨.time, "夏至前"⟩], ⟨.kind, "病温"⟩⟩,
  ⟨675, [⟨.context, "伤寒成温"⟩, ⟨.time, "夏至后"⟩], ⟨.kind, "病暑"⟩⟩,
  ⟨684, [⟨.context, "热病"⟩, ⟨.stage, "病未发"⟩, ⟨.sign, "见赤色"⟩], ⟨.advice, "刺之"⟩⟩,
  ⟨697, [⟨.sign, "汗出身热"⟩, ⟨.sign, "汗出烦满不解"⟩], ⟨.title, "风厥"⟩⟩,
  ⟨729, [⟨.sign, "不得卧"⟩, ⟨.sign, "息有音"⟩], ⟨.cause, "阳明之逆"⟩⟩,
  ⟨729, [⟨.context, "起居如故"⟩, ⟨.sign, "息有音"⟩], ⟨.cause, "肺络脉逆"⟩⟩,
  ⟨729, [⟨.sign, "不得卧"⟩, ⟨.sign, "卧则喘"⟩], ⟨.cause, "水气之客"⟩⟩]

theorem decline7 :
    (∀ m, Valid rules [⟨.time, "第7日"⟩, ⟨.absence, "两感"⟩] m → m ⟨.expected, "巨阳病衰"⟩) ∧
    OpenAt rules [⟨.time, "第7日"⟩] ⟨.expected, "巨阳病衰"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem decline8 :
    (∀ m, Valid rules [⟨.time, "第8日"⟩, ⟨.absence, "两感"⟩] m → m ⟨.expected, "阳明病衰"⟩) ∧
    OpenAt rules [⟨.time, "第8日"⟩] ⟨.expected, "阳明病衰"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem decline9 :
    (∀ m, Valid rules [⟨.time, "第9日"⟩, ⟨.absence, "两感"⟩] m → m ⟨.expected, "少阳病衰"⟩) ∧
    OpenAt rules [⟨.time, "第9日"⟩] ⟨.expected, "少阳病衰"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem decline10 :
    (∀ m, Valid rules [⟨.time, "第10日"⟩, ⟨.absence, "两感"⟩] m → m ⟨.expected, "太阴病衰"⟩) ∧
    OpenAt rules [⟨.time, "第10日"⟩] ⟨.expected, "太阴病衰"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem decline11 :
    (∀ m, Valid rules [⟨.time, "第11日"⟩, ⟨.absence, "两感"⟩] m → m ⟨.expected, "少阴病衰"⟩) ∧
    OpenAt rules [⟨.time, "第11日"⟩] ⟨.expected, "少阴病衰"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem decline12 :
    (∀ m, Valid rules [⟨.time, "第12日"⟩, ⟨.absence, "两感"⟩] m → m ⟨.expected, "厥阴病衰"⟩) ∧
    OpenAt rules [⟨.time, "第12日"⟩] ⟨.expected, "厥阴病衰"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem dual :
    (∀ m, Valid rules [⟨.time, "第2日"⟩, ⟨.context, "两感"⟩] m → m ⟨.subject, "阳明太阴俱病"⟩) ∧
    OpenAt rules [⟨.time, "第2日"⟩, ⟨.context, "顺次受病"⟩] ⟨.subject, "阳明太阴俱病"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem solstice :
    (∀ m, Valid rules [⟨.context, "伤寒成温"⟩, ⟨.time, "夏至前"⟩] m → m ⟨.kind, "病温"⟩) ∧
    OpenAt rules [⟨.context, "伤寒成温"⟩, ⟨.time, "夏至日"⟩] ⟨.kind, "病温"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem red :
    (∀ m, Valid rules [⟨.context, "热病"⟩, ⟨.stage, "病未发"⟩, ⟨.sign, "见赤色"⟩] m → m ⟨.advice, "刺之"⟩) ∧
    OpenAt rules [⟨.context, "热病"⟩, ⟨.stage, "病未发"⟩] ⟨.advice, "刺之"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem breath :
    (∀ m, Valid rules [⟨.sign, "不得卧"⟩, ⟨.sign, "息有音"⟩] m → m ⟨.cause, "阳明之逆"⟩) ∧
    OpenAt rules [⟨.context, "起居如故"⟩, ⟨.sign, "息有音"⟩] ⟨.cause, "阳明之逆"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem wind :
    (∀ m, Valid rules [⟨.sign, "汗出身热"⟩, ⟨.sign, "汗出烦满不解"⟩] m → m ⟨.title, "风厥"⟩) ∧
    OpenAt rules [⟨.sign, "汗出身热"⟩] ⟨.title, "风厥"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

def examples := records rules [
  [⟨.time, "第7日"⟩, ⟨.absence, "两感"⟩],
  [⟨.time, "第7日"⟩],
  [⟨.time, "第8日"⟩, ⟨.absence, "两感"⟩],
  [⟨.time, "第8日"⟩],
  [⟨.time, "第9日"⟩, ⟨.absence, "两感"⟩],
  [⟨.time, "第9日"⟩],
  [⟨.time, "第10日"⟩, ⟨.absence, "两感"⟩],
  [⟨.time, "第10日"⟩],
  [⟨.time, "第11日"⟩, ⟨.absence, "两感"⟩],
  [⟨.time, "第11日"⟩],
  [⟨.time, "第12日"⟩, ⟨.absence, "两感"⟩],
  [⟨.time, "第12日"⟩],
  [⟨.time, "第2日"⟩, ⟨.context, "两感"⟩],
  [⟨.time, "第2日"⟩, ⟨.context, "顺次受病"⟩],
  [⟨.context, "伤寒成温"⟩, ⟨.time, "夏至前"⟩],
  [⟨.context, "伤寒成温"⟩, ⟨.time, "夏至日"⟩],
  [⟨.context, "热病"⟩, ⟨.stage, "病未发"⟩, ⟨.sign, "见赤色"⟩],
  [⟨.context, "热病"⟩, ⟨.stage, "病未发"⟩],
  [⟨.sign, "不得卧"⟩, ⟨.sign, "息有音"⟩],
  [⟨.context, "起居如故"⟩, ⟨.sign, "息有音"⟩],
  [⟨.sign, "汗出身热"⟩, ⟨.sign, "汗出烦满不解"⟩],
  [⟨.sign, "汗出身热"⟩]]


structure Recovery where
  single : Prop
  noFurther : Prop
  noOther : Prop
def sw (s : Recovery) := s.single
def sh (s : Recovery) := s.single ∧ s.noFurther ∧ s.noOther
theorem together : ∃ s, sw s ∧ sh s := ⟨⟨True,True,True⟩,trivial,trivial,trivial,trivial⟩
theorem narrower (s : Recovery) : sh s → sw s := fun h => h.1
theorem change :
    ∃ a b, sw a ∧ ¬sh a ∧ sw b ∧ ¬sh b :=
  ⟨⟨True,False,True⟩,⟨True,True,False⟩,trivial,fun h => h.2.1,trivial,fun h => h.2.2⟩

def findings : List Finding := [
  { id := "SW31.course"
    question := "两感、顺受和七日至十二日病衰是否以日数为唯一条件？"
    evidence := [⟨"SW31", 661, "歧伯對曰：「巨陽者，諸陽之屬也。其脈連於風府，故為諸陽主氣也。人之傷於寒也，則為病熱，熱雖甚不死。其兩感於寒而病者，必不免於死。」"⟩,
      ⟨"SW31", 663, "歧伯曰：「傷寒一日，巨陽受之，故頭項痛，腰脊強。二日，陽明受之，陽明主肉，其脈俠鼻絡於目，故身熱、目疼而鼻乾、不得臥也。三日，少陽受之，少陽主膽，其脈循脇，絡於耳，故胸脇痛而耳聾。三陽經絡皆受其病，而未入於藏者，故可汗而已。"⟩,
      ⟨"SW31", 664, "四日，太陰受之。太陰脈布胃中，絡於嗌，故腹滿而嗌乾。五日，少陰受之，少陰脈貫腎，絡於肺，繫舌本，故口燥舌乾而渴。六日，厥陰受之，厥陰脈循陰器而絡於肝，故煩滿而囊縮，三陰三陽五藏六府皆受病，榮衛不行，五藏不通則死矣。其不兩感於寒者，七日，巨陽病衰，頭痛少愈。八日，陽明病衰，身熱少愈。九日，少陽病衰，耳聾微聞。十日，太陰病衰，腹減如故則思飲食。十一日，少陰病衰，渴止不滿，舌乾已而嚏。十二日，厥陰病衰，囊縱，少腹微下，大氣皆去，病日已矣。」"⟩,
      ⟨"SW31", 673, "帝曰：「其病兩感於寒者，其脈應與其病形何如？」"⟩,
      ⟨"SW31", 674, "歧伯曰：「兩感於寒者，病一日則巨陽與少陰俱病，則頭痛口乾而煩滿。二日則陽明與太陰俱病，則腹滿、身熱、不欲食、譫言。三日則少陽與厥陰俱病，則耳聾、囊縮而厥、水漿不入、不知人，六日死。」"⟩,
      ⟨"SW31", 675, "歧伯曰：「陽明者，十二經脈之長也，其血氣盛，故不知人。三日，其氣乃盡，故死矣。凡病傷寒而成溫者，先夏至日者為病溫，後夏至日者為病暑，暑當與汗皆出勿止。」"⟩]
    premises := ["一般分经段按顺次受病记。病衰承接不两感，两感另立分支。不把未载两感当作明言不两感。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "二日俱病与顺受不同。逐日删除不两感条件，六项病衰均不再由表确定。夏至当日另无前后归类。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``decline7, ``decline8, ``decline9, ``decline10, ``decline11, ``decline12, ``dual, ``solstice]
    data := examples },
  { id := "SW31.conditions"
    question := "未发、身热、息有音各自足以触发对应判断吗？"
    evidence := [⟨"SW31", 684, "肝熱病者，左頰先赤。心熱病者，顏先赤。脾熱病者，鼻先赤。肺熱病者，右頰先赤。腎熱病者，頤先赤。病雖未發，見赤色者刺之，名曰治未病。熱病從部所起者，至期而已。其刺之反者，三周而已。重逆則死。"⟩,
      ⟨"SW31", 697, "歧伯曰：「汗出而身熱者，風也。汗出而煩滿不解者，厥也。病名曰風厥。」"⟩,
      ⟨"SW31", 728, "帝曰：「人有逆氣，不得臥，而息有音者。有不得臥，而息無音者。有起居如故，而息有音者。有得臥，行而喘者。有不得臥，不能行而喘者。有不得臥，臥而喘者。皆何藏使然？願聞其故。」"⟩,
      ⟨"SW31", 729, "歧伯曰：「不得臥而息有音者，是陽明之逆也。足三陽者下行，今逆而上行，故息有音也。陽明者，胃脈也。胃者，六府之海，其氣亦下行。陽明逆，不得從其道，故不得臥也。《下經》曰：『胃不和則臥不安。』此之謂也。夫起居如故而息有音者，此肺之絡脈逆也，絡脈不得隨經上下，故留經而不行，絡脈之病人也微，故起居如故而息有音也。夫不得臥，臥則喘者，是水氣之客也。夫水者，循津液而流也，腎者，水藏，主津液，主臥與喘也。」"⟩]
    premises := ["刺热限本段见赤，评热病论风厥合读风与厥，逆调论保留起居条件。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "未发另需见赤，汗出身热另需烦满不解，息有音须区分能否照常起居。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``red, ``wind, ``breath]
    data := examples },
  { id := "SW31.later"
    question := "后书相应段落是否逐字且同条件？"
    evidence := [⟨"SW31", 664, "其不兩感於寒者，七日，巨陽病衰，頭痛少愈。"⟩,
      ⟨"SH03", 130, "其不兩感於寒，更不傳經，不加異氣者，至七日太陽病衰，頭痛少愈也；"⟩,
      ⟨"SW31", 675, "凡病傷寒而成溫者，先夏至日者為病溫，後夏至日者為病暑，暑當與汗皆出勿止。"⟩,
      ⟨"WB00B", 33, "凡病傷寒而成溫者，先夏至日者為病溫；後夏至日者為病暑，暑當與汗出，勿止。"⟩]
    premises := ["固定七日，仅比较两个病衰分支的明列条件，巨阳、太阳原词分存。温病引文另按字面对照。"]
    result := "伤寒例多不传经、不加异气两项。删任一即有只满足素问条件的实例。原病篇第四条夏至前后分法相同，汗出句少皆字。"
    status := .refuted
    proofs := [``together, ``narrower, ``change]
    data := Json.strings ["不两感","更不传经","不加异气"] }]

end MedicalHarness.Studies.SW31

