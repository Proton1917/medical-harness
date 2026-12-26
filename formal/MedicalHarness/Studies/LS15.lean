import MedicalHarness.Research

namespace MedicalHarness.Studies.LS15
open MedicalHarness.Research MedicalHarness.Export

def cun (zhang chi inches : Nat) := zhang * 100 + chi * 10 + inches
def pulses (breaths : Nat) := breaths * (2+2)
def distance (breaths : Nat) := breaths * (3+3)

def measures : List (String × Nat × Nat) :=
  [("手之六陽",6,cun 0 5 0), ("手之六陰",6,cun 0 3 5), ("足之六陽",6,cun 0 8 0),
   ("足之六陰",6,cun 0 6 5), ("蹻脈",2,cun 0 7 5), ("督脈任脈",2,cun 0 4 5)]

def subtotals := measures.map fun (_,n,d) => n * d
def circuit := subtotals.sum

theorem parts : subtotals = [300,210,480,390,150,90] ∧
    (measures.map (·.2.1)).sum = 28 ∧ circuit = cun 16 2 0 ∧ circuit = 1620 := by decide

/-- 息数、周身数、漏刻和日行分数。十息段未给刻数，另验。 -/
def observations : List (Nat × Nat × Nat × Nat) :=
  [(270,1,2,25), (540,2,4,40), (2700,10,20,5*36+20), (13500,50,100,28*36)]

theorem consistent : distance 10 = cun 0 6 0 ∧ observations.all (fun (b,n,k,_) =>
    b == 270*n && distance b == n*circuit && k == 2*n) := by decide

theorem counts (rounds : Nat) : distance (rounds * 270) = rounds * circuit ∧
    pulses (rounds * 270) = rounds * 1080 := by
  rw [parts.2.2.2]
  unfold distance pulses
  omega

theorem exact_rounds (b n : Nat) : distance b = n*circuit ↔ b = n*270 := by
  rw [parts.2.2.2]
  unfold distance
  omega

theorem daily : distance 13500 = cun 810 0 0 ∧ pulses 13500 = 54000 ∧
    distance 13500 = 50*circuit ∧ 50*2 = 100 := by decide

/-- 日行只取经文两个观测点，另加等长时段增量相同才冲突。 -/
def Solar (s : Nat → Nat) := s 270 = 25 ∧ s 540 = 40
theorem solar_model : Solar (fun i => if i = 270 then 25 else 40) := by simp [Solar]

theorem solar_conflict {s : Nat → Nat} (obs : Solar s)
    (equalRate : s (270+270) = s 270 + s 270) : False := by
  obtain ⟨a,b⟩ := obs
  change s 540 = _ at equalRate
  omega

def itinerary := ["太陰","手陽明","足陽明","太陰","手少陰","手太陽","足太陽",
  "足少陰","心主脈","手少陽","足少陽","足厥陰","督脈","太陰"]

theorem cycle : itinerary.head? = itinerary.getLast? ∧ itinerary.length = 14 ∧
    itinerary[0]? = itinerary[3]? ∧ itinerary[1]? ≠ itinerary[4]? := by decide

theorem scales {yin yang reunion : Nat} (a : yin = 25) (b : yang = 25)
    (c : reunion = yin + yang) : reunion = 50 ∧ reunion ≠ 1 := by omega

def findings : List Finding := [
  { id := "LS15.counts"
    question := "五十营的息数、脉动、气行及刻数能否与脉度分项相合？"
    evidence := [⟨"LS15", 2347, "黃帝曰：余願聞五十營，奈何。歧伯答曰：天周二十八宿，宿三十六分，人氣行一周，千八分，日行二十八宿，人經脈上下左右前後二十八脈，周身十六丈二尺，以應二十八宿。"⟩,
      ⟨"LS15", 2348, "漏水下百刻，以分晝夜。故人一呼，脈再動，氣行三寸，一吸，脈亦再動，氣行三寸，呼吸定息，氣行六寸，十息氣行六尺，日行二分，二百七十息，氣行十六丈二尺，氣行交通於中一周於身，下水二刻，日行二十五分，五百四十息，氣行再周於身，下水四刻，日行四十分，二千七百息，氣行十周於身，下水二十刻，日行五宿二十分，一萬三千五百息，氣行五十營於身，水下百刻，日行二十八宿，漏水皆盡脈終矣。"⟩,
      ⟨"LS15", 2349, "所謂交通者，并行一數也，故五十營備，得盡天地之壽矣，凡行八百一十丈也。"⟩,
      ⟨"LS15", 2357, "黃帝曰：願聞脈度。歧伯答曰：手之六陽，從手至頭，長五尺，五六三丈。手之六陰，從手至胸中，三尺五寸，三六一丈八尺，五六三尺，合二丈一尺。足之六陽，從足上至頭八尺，六八四丈八尺。足之六陰，從足至胸中，六尺五寸，六六三丈六尺，五六三尺，合三丈九尺。蹻脈從足至目，七尺五寸，二七一丈四尺，二五一尺，合一丈五尺。督脈任脈，各四尺五寸，二四八尺，二五一尺，合九尺。凡都合一十六丈二尺。此氣之大經隧也，經脈為裏，支而橫者為絡，絡之別者為孫，盛而血者，疾誅之，盛者寫之，虛者飲藥以補之。"⟩,
      ⟨"LS15", 2361, "黃帝曰：蹻脈有陰陽，何脈當其數。歧伯答曰：男子數其陽，女子數其陰，當數者為經，其不當數者為絡也。"⟩]
    premises := ["一丈十尺，一尺十寸。一呼一吸合一息，脉动和气行分别按两段相加。每息行度固定，同段不重复计。",
      "按脉度乘数计入两蹻，不把男女取经不同另加为四条。周身为气行一周，刻数用明列四点核对。"]
    result := "二十八脉合一千六百二十寸。任意整周数对应每周二百七十息、脉动一千零八十次。一昼夜一万三千五百息为五十周、百刻、气行八百一十丈、脉动五万四千次。"
    status := .proved
    proofs := [``parts, ``consistent, ``counts, ``exact_rounds, ``daily]
    data := Json.obj [("partsCun",.array (subtotals.map Json.num)),
      ("observations",.rows (observations.map fun (b,n,k,s) =>
        .obj [("breaths",.num b),("circuits",.num n),("ke",.num k),("solarFen",.num s),
          ("pulses",.num (pulses b)),("travelCun",.num (distance b))]))] },
  { id := "LS15.solar"
    question := "日行分数是否也能按息数严格成比例累加？"
    evidence := [⟨"LS15", 2348, "二百七十息，氣行十六丈二尺，氣行交通於中一周於身，下水二刻，日行二十五分，五百四十息，氣行再周於身，下水四刻，日行四十分"⟩]
    premises := ["两次日行分数先读作同起点的精确累计值。另加第二个二百七十息的增量与第一个相同。"]
    result := "两次观测本身相容。等增量会要求两倍二十五分等于四十分，矛盾。原文分数保留，未裁定舍入或异文。"
    status := .conflict
    proofs := [``solar_model, ``solar_conflict]
    data := Json.obj [("observed",.num 40),("equalIncrements",.num (2*25))] },
  { id := "LS15.cycle"
    question := "营气路径同名节点和阴阳各二十五度的一周能否直接按周身次数读？"
    evidence := [⟨"LS15", 2353, "黃帝曰：營氣之道，內穀為寶，穀入於胃，乃傳之肺，流溢於中，布散於外，精專者，行於經隧，常營無已，終而復始，是謂天地之紀。故氣從太陰出注手陽明，上行注足陽明，下行至跗上，注大指間，與太陰合，上行抵髀，從髀注心中，循手少陰，出腋下臂，注小指，合手太陽，上行乘腋，出䪼內，注目內眥，上巔下項，合足太陽，循脊，下尻，下行注小指之端，循足心，注足少陰，上行注腎，從腎注心，外散於胸中，循心主脈，出腋，下臂，出兩筋之間，入掌中，出中指之端，還注小指次指之端，合手少陽，上行注膻中，散於三焦，從三焦注膽，出脇，注足少陽，下行至跗上，復從跗注大指間，合足厥陰，上行至肝，從肝上注肺，上循喉嚨，入頏顙之竅，究於畜門。其支別者，上額，循巔，下項中，循脊，入骶，是督脈也，絡陰器，上過毛中，入臍中，上循腹裏，入缺盆，下注肺中，復出太陰，此營氣之所行也，逆順之常也。"⟩,
      ⟨"LS15", 2365, "黃帝問於歧伯曰：人焉受氣，陰陽焉會，何氣為營，何氣為衛，營安從生，衛於焉會，老壯不同氣，陰陽異位，願聞其會。歧伯答曰：人受氣於穀，穀入於胃，以傳與肺，五藏六府，皆以受氣，其清者為營，濁者為衛，營在脈中，衛在脈外，營周不休，五十而復大會，陰陽相貫，如環無端。衛氣行於陰二十五度，行於陽二十五度，分為晝夜。故氣至陽而起，至陰而止，故曰：日中而陽隴為重陽。夜半而陰隴為重陰。故太陰主內，太陽主外，各行二十五度，分為晝夜，夜半為陰隴，夜半後而為陰衰，平旦陰盡，而陽受氣矣，日中而陽隴，日西而陽衰，日入陽盡而陰受氣矣，夜半而大會，萬民皆臥，命曰合陰。平旦陰盡而陽受氣，如是無已，與天地同紀。"⟩,
      ⟨"LS15", 2367, "營出於中焦，衛出於下焦。"⟩,
      ⟨"LS15", 2367, "常與營俱行於陽二十五度，行於陰亦二十五度，一周也，故五十度而復大會於手太陰矣。"⟩]
    premises := ["路径只按所列经名摘取，督脉记支别。两处太阴原词不补手足。",
      "营在脉中、卫在脉外分别保留。大会的一周取阴阳两段相合，度数不直接等同大会次数。"]
    result := "路径首尾太阴同字，中间太阴后继却不同。阴阳两段合五十度才记一次大会，单凭数字不能把这一周换成一次周身。"
    status := .proved
    proofs := [``cycle, ``scales]
    data := Json.obj [("channels",.strings itinerary),("parts",.array [.num 25,.num 25])] }]

end MedicalHarness.Studies.LS15
