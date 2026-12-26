import MedicalHarness.Research
import MedicalHarness.Studies.LS15

namespace MedicalHarness.Studies.LS74
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies

/-- 五十营以息推气行，卫气行另列日舍，以下按十分身记。 -/
def day : List (Nat × Nat) :=
  [(1,18),(2,36),(3,54),(4,72),(5,90),(6,108),(7,126),(14,252)]
def night := ["腎","心","肺","肝","脾","腎"]

theorem checkpoints : day.all (fun (s,d) => d == 18*s) ∧ night.head? = night.getLast? ∧
    (night.take 5).Nodup ∧ 252 / 10 = 25 ∧ 252 % 10 = 2 := by decide

theorem nominal : LS15.distance 13500 = (25+25)*LS15.circuit :=
  LS15.daily.2.2.1

theorem residual (body : Nat) (rate : body = 14 * 18)
    (noFraction : body = 25 * 10) : False := by omega

def ticks := ["太陽","少陽","陽明","陰分","太陽","少陽","陽明","陰分","太陽","少陽","陽明","陰分","太陽","少陽","陽明","陰分","太陽","少陽","陽明","陰分","太陽","少陽","陽明","陰分","太陽"]

def location (n : Nat) := ["太陽","少陽","陽明","陰分"][(n-1)%4]?

theorem tick_register :
    (List.range 25).map (fun k => location (k+1)) = ticks.map some ∧
    14 * (3*7+4) = 50*7 ∧ location 25 = some "太陽" := by decide

theorem period {n : Nat} (h : 1 ≤ n) : location (n+4) = location n := by
  have eq : (n+4-1)%4 = (n-1)%4 := by omega
  unfold location
  rw [eq]

def observation (severe restless warm : Prop) := severe ∧ restless → warm
theorem one_sign : observation True False False ∧ observation True True True ∧
    observation True False True := by simp [observation]

def five := ["振埃","發矇","去爪","徹衣","解惑"]
def evils := ["持癰","容大","狹小","熱","寒"]
theorem different : five.length = evils.length ∧ five.all (fun x => !evils.contains x) :=
  by decide

def findings : List Finding := [
  { id := "LS74.cycles"
    question := "昼夜各二十五周与按日舍计的数字能否视为没有余分的严格等式？"
    evidence := [⟨"LS15", 2348, "一萬三千五百息，氣行五十營於身，水下百刻"⟩,
      ⟨"LS74", 2820, "黃帝問於歧伯曰：願聞衛氣之行，出入之合，何如。歧伯曰：歲有十二月，日有十二辰，子午為經，卯酉為緯，天周二十八宿，而一面七星，四七二十八星，房昴為緯，虛張為經，是故房至畢為陽，昴至心為陰，陽主晝，陰主夜。故衛氣之行，一日一夜五十周於身，晝日行於陽二十五周，夜行於陰二十五周，周於五藏。是故平旦陰盡，陽氣出於目，目張則氣上行於頭，循項下足太陽，循背下至小指之端。其散者，別於目銳眥，下手太陽，下至手小指之間外側。其散者，別於目銳眥，下足少陽，注小指次指之間，以上循手少陽之分，側下至小指之間，別者以上至耳前，合於頷脈，注足陽明以下行，至跗上，入五指之間。其散者，從耳下下手陽明，入大指之間，入掌中。其至於足也，入足心，出內踝，下行陰分，復合於目，故為一周。"⟩,
      ⟨"LS74", 2821, "是故日行一舍，人氣行一周與十分身之八。日行二舍，人氣行三周於身與十分身之六。日行三舍，人氣行於身五周與十分身之四。日行四舍，人氣行於身七周與十分身之二。日行五舍，人氣行於身九周。日行六舍，人氣行於身十周與十分身之八。日行七舍，人氣行於身十二周在身與十分身之六。日行十四舍，人氣二十五周於身有奇分與十分身之二，陽盡於陰，陰受氣矣。"⟩,
      ⟨"LS74", 2822, "其始入於陰，常從足少陰注於腎，腎注於心，心注於肺，肺注於肝，肝注於脾，脾復注於腎為周。是故夜行一舍，人氣行於陰藏一周與十分藏之八，亦如陽行之二十五周，而復合於目。陰陽一日一夜，合有奇分十分身之四。與十分藏之二。是故人之所以臥起之時有早晏者，奇分不盡故也。"⟩]
    premises := ["五十营按息数算气行周身。卫气行昼按十分身，夜按十分藏，先不合并单位。",
      "昼行每舍按十分之十八身，另试把二十五周理解成无余分的精确等式。"]
    result := "昼夜所列整周数相加与五十营的周数相合。昼行八个观测点按舍复算均合，十四舍另余十分身之二，若同时要求无余分才矛盾。夜行依肾心肺肝脾复归肾，另一项复算把逐舍余分和昼夜合计分开，合并需另假定可通约。"
    status := .conflict
    proofs := [``checkpoints, ``nominal, ``residual]
    data := Json.obj [("day",.rows (day.map fun (s,d) =>
        .obj [("stations",.num s),("bodyTenths",.num d)])),("night",.strings night)] },
  { id := "LS74.clock"
    question := "卫气行的二十五刻逐刻所在可按四刻重复核对吗？"
    evidence := [⟨"LS74", 2823, "黃帝曰：衛氣之在於身也，上下往來不以期，候氣而刺之，奈何。伯高曰：分有多少，日有長短，春秋冬夏，各有分理，然後常以平旦為紀，以夜盡為始。是故一日一夜，水下百刻，二十五刻者，半日之度也，常如是無已。日入而止，隨日之長短，各以為紀而刺之，謹候其時，病可與期。失時反候者，百病不治。故曰：刺實者，刺其來也。刺虛者，刺其去也。此言氣存亡之時，以候虛實而刺之。是故謹候氣之所在而刺之，是謂逢時。在於三陽，必候其氣在於陽而刺之。病在於三陰，必候其氣在陰分而刺之。水下一刻，人氣在太陽。水下二刻，人氣在少陽。水下三刻，人氣在陽明。水下四刻，人氣在陰分。水下五刻，人氣在太陽。水下六刻，人氣在少陽。水下七刻，人氣在陽明。水下八刻，人氣在陰分。水下九刻，人氣在太陽。水下十刻，人氣在少陽。水下十一刻，人氣在陽明。水下十二刻，人氣在陰分。水下十三刻，人氣在太陽。水下十四刻，人氣在少陽。水下十五刻，人氣在陽明。水下十六刻，人氣在陰分。水下十七刻，人氣在太陽。水下十八刻，人氣在少陽。水下十九刻，人氣在陽明。水下二十刻，人氣在陰分。水下二十一刻，人氣在太陽。水下二十二刻，人氣在少陽。水下二十三刻，人氣在陽明。水下二十四刻，人氣在陰分。水下二十五刻，人氣在太陽。此半日之度也。從房至畢一十四舍水下五十刻，日行半度。迴行一舍，水下三刻與七分刻之四。大要曰：常以日之加於宿上也，人氣在太陽，是故日行一舍，人氣行三陽行與陰分，常如是無已，天與地同紀，紛紛𤽉𤽉，終而復始，一日一夜，水下百刻而盡矣。"⟩]
    premises := ["水下一刻起算，取太阳、少阳、阳明、阴分依次循环。每舍三又七分之四刻另以七分之一刻计。"]
    result := "二十五个明列时点逐一符合，第二十五刻回到太阳。十四舍得五十刻。四刻周期可数学外推，逐刻原文只核至二十五。"
    status := .proved
    proofs := [``tick_register, ``period]
    data := Json.strings ticks },
  { id := "LS74.diagnosis"
    question := "只凭尺肤热甚能从该句推出病温吗？"
    evidence := [⟨"LS74", 2792, "尺膚熱甚，脈盛躁者，病溫也。"⟩,
      ⟨"LS74", 2800, "黃帝問於歧伯曰：余聞刺有五節，奈何。歧伯曰：固有五節，一曰振埃，二曰發矇，三曰去爪，四曰徹衣，五曰解惑。黃帝曰：夫子言五節，余未知其意。歧伯曰：振埃者，刺外，去陽病也。發矇者，刺府輸，去府病也。去爪者，刺關節支絡也。徹衣者，盡刺諸陽之奇輸也。解惑者，盡知調陰陽，補寫有餘不足，相傾移也。"⟩,
      ⟨"LS74", 2806, "黃帝曰：余聞刺有五邪，何謂五邪。歧伯曰：病有持癰者，有容大者，有狹小者，有熱者，有寒者，是謂五邪。黃帝曰：刺五邪奈何。歧伯曰：凡刺五邪之方，不過五章，癉熱消滅，腫聚散亡，寒痹益溫。小者益陽，大者必去，請道其方。"⟩]
    premises := ["按尺肤热甚与脉盛躁合取。刺节真邪五节、五邪分别记所列名称，不拿五邪之热补作脉象。"]
    result := "有尺肤热甚而未给脉象时可构造病温和非病温两例。五节五邪虽同数，所列名目均不同。"
    status := .insufficient
    proofs := [``one_sign, ``different]
    data := Json.obj [("sections",.strings five),("evils",.strings evils)] }]

end MedicalHarness.Studies.LS74
