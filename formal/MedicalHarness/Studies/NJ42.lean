import MedicalHarness.Research
import MedicalHarness.Studies.NJCore

namespace MedicalHarness.Studies.NJ42
open MedicalHarness.Research MedicalHarness.Export
open MedicalHarness.Studies.NJCore

def gates : Table := [
  (["唇"], ["飞门"]),
  (["齿"], ["户门"]),
  (["会厌"], ["吸门"]),
  (["胃"], ["贲门"]),
  (["太仓下口"], ["幽门"]),
  (["大肠小肠会"], ["阑门"]),
  (["下极"], ["魄门"])]

theorem gates_cases :
    applyTable gates ["胃"] = ["贲门"] ∧
    applyTable gates ["太仓下口"] = ["幽门"] := by decide

def meetings : Table := [
  (["腑"], ["大仓"]),
  (["脏"], ["季胁"]),
  (["筋"], ["阳陵泉"]),
  (["髓"], ["绝骨"]),
  (["血"], ["鬲俞"]),
  (["骨"], ["大杼"]),
  (["脉"], ["太渊"]),
  (["气"], ["三焦"]),
  (["热病","在内"], ["取其会之气穴"])]

theorem meetings_cases :
    applyTable meetings ["气"] = ["三焦"] ∧
    applyTable meetings ["热病"] = [] ∧
    applyTable meetings ["热病","在内"] = ["取其会之气穴"] := by decide

def sleep : Table := [
  (["少壮","血气盛","肌肉滑","气道通","营卫行常"], ["昼精","夜不寤"]),
  (["老人","血气衰","肌肉不滑","营卫道涩"], ["昼不能精","夜不得寐"])]

theorem sleep_cases :
    applyTable sleep ["少壮","血气盛","肌肉滑","气道通","营卫行常"] = ["昼精","夜不寤"] ∧
    applyTable sleep ["老人","血气盛","肌肉滑","气道通","营卫行常"] = [] ∧
    applyTable sleep ["老人","血气衰","肌肉不滑","营卫道涩"] = ["昼不能精","夜不得寐"] := by decide

def face : Table := [
  (["头为诸阳之会","阴脉至颈胸而还","阳脉上头"], ["面耐寒"])]

theorem face_cases :
    applyTable face ["阴脉至颈胸而还"] = [] ∧
    applyTable face ["头为诸阳之会","阴脉至颈胸而还","阳脉上头"] = ["面耐寒"] := by decide


/-- 长度、容量、重量各有单位，分表相加。容量以合的二十四分之一为一格。 -/
def lengths := [26,320,210,28]
def capacities (fraction : Nat) := [350*24,303*24+fraction,175*24,93*24+3]
def stated (fraction : Nat) := 921*24+fraction
def variantTotal := 876*24+3
def weights (jin : Nat) := [jin*16+4,12,2*16+3,3*16+3,16+1]

theorem length_ok : lengths.sum = 5*100 + 8*10 + 4 := by decide

theorem capacity_gap (fraction : Nat) :
    (capacities fraction).sum = stated fraction + 3 := by
  simp [capacities,stated]
  omega

theorem comparison : (capacities 12).sum = 22119 ∧ (capacities 16).sum = 22123 ∧
    variantTotal = 21027 ∧ variantTotal < (capacities 12).sum ∧
    variantTotal < (capacities 16).sum := by decide

theorem conflict (n k : Nat) (parts : n = (capacities k).sum)
    (printed : n = stated k) : False := by
  have := capacity_gap k
  omega

theorem liver_weight :
    weights 4 = [68,12,35,51,17] ∧ weights 2 = [36,12,35,51,17] ∧
    (weights 4).sum = 183 ∧ (weights 2).sum = 151 ∧
    (weights 4).sum = (weights 2).sum + 32 ∧ 3+4 = 7 ∧ 6+2 = 8 := by decide

def drained (n : Nat) := n * 2 * 25
theorem reserve (n : Nat) : drained n ≥ 350 ↔ n ≥ 7 := by unfold drained; omega
theorem last : drained 6 = 300 ∧ drained 7 = 350 := by decide

theorem lists :
    gates.length = 7 ∧ (gates.map Prod.fst).Nodup ∧ (gates.flatMap Prod.snd).Nodup ∧
    (meetings.take 8).length = 8 ∧ ((meetings.take 8).map Prod.fst).Nodup ∧
    ((meetings.take 8).flatMap Prod.snd).Nodup := by decide

def comparisonData := Json.array ([12,16].map fun k =>
  .obj [("每合格数",.num 24),("大半折格",.num k),("分项格",.array ((capacities k).map Json.num)),
    ("合计格",.num (capacities k).sum),("正文格",.num (stated k)),("异文格",.num variantTotal)])

/-- 保留分母为 24 的细分。长度以分、重量以两、容量以合为基准。
同一行的列有固定量纲，缺项不补零。 -/
structure Quantity where
  site : String
  lengthsInFen : List Nat
  weightInZhu : Option Nat
  volumeInUnits : Option Nat
  deriving DecidableEq

def organs (throat : Nat) : List Quantity := [
  ⟨"胆",[],some (3*24+3),some (3*24)⟩,
  ⟨"胃",[260],some ((2*16+2)*24),some (350*24)⟩,
  ⟨"小肠",[3200],some ((2*16+14)*24),none⟩,
  ⟨"大肠",[2100],some ((2*16+12)*24),some (175*24)⟩,
  ⟨"膀胱",[],some (9*24+2),some (99*24)⟩,
  ⟨"唇至齿",[9],none,none⟩,⟨"齿后至会厌深",[35],none,some (5*24)⟩,
  ⟨"舌",[70],some (10*24),none⟩,⟨"咽门至胃",[160],some (throat*24),none⟩,
  ⟨"喉咙",[120],some (12*24),none⟩,⟨"肛门",[280],some (12*24),some (93*24+3)⟩]

def mass (x : List Quantity) := (x.filterMap Quantity.weightInZhu).sum
def measures (x : List Quantity) := x.flatMap Quantity.lengthsInFen

theorem independent_units (a b : Nat) :
    measures (organs a) = measures (organs b) ∧
    (organs a).map Quantity.volumeInUnits = (organs b).map Quantity.volumeInUnits ∧
    mass (organs a) + b*24 = mass (organs b) + a*24 := by
  refine ⟨rfl, rfl, ?_⟩
  simp [mass,organs]
  omega

theorem throat_variants : mass (organs 12) = mass (organs 10) + 48 ∧
    measures (organs 10) = [260,3200,2100,9,35,70,160,120,280] ∧
    ((organs 10).take 4).flatMap Quantity.lengthsInFen ++ [280] =
      lengths.map (· * 10) := by decide

def organData := Json.array ([10,12].map fun n =>
  .obj [("咽门两",.num n), ("分项",.array ((organs n).map fun x =>
    .obj [("位置",.str x.site),("长或深的分数",.array (x.lengthsInFen.map Json.num)),
      ("重量铢",.optional .num x.weightInZhu),("容量格",.optional .num x.volumeInUnits)]))])

def findings : List Finding := [
  { id := "NJ42.gates"
    question := "四十四难七冲门的处所与门名能否一一核对？"
    evidence := [⟨"NJ42", 258, "四十四難曰：七衝門何在？"⟩,
      ⟨"NJ42", 259, "然，唇為飛門，齒為戶門，會厭為吸門，胃為賁門，太倉下口為幽門，大腸小腸會為闌門，下極為魄門，故曰七衝門也。"⟩]
    premises := ["大肠小肠会算一处。只核本表的名称对应。"]
    result := "七个处所和七个门名各不重复。太仓下口与胃分列。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``gates_cases, ``lists]
    data := tableData gates [["胃"],["太仓下口"]] },
  { id := "NJ42.meetings"
    question := "四十五难八会是否等于无条件取穴？"
    evidence := [⟨"NJ42", 262, "四十五難曰：經言八會者，何也？"⟩,
      ⟨"NJ42", 263, "然，腑會大倉，藏會季脇，筋會陽陵泉，髓會絕骨，血會鬲俞，骨會大杼，脈會太淵，氣會三焦（外一筋直兩乳內也。）（前注或作正文。）。熱病在內，取其會之氣穴也。"⟩]
    premises := ["八会依正文。气会三焦后小注作注或正文均不另增会数。热病在内作为取会条件。"]
    result := "八类各得一会。只见热病而未记在内，本条件表不推出取其会。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``meetings_cases, ``lists]
    data := tableData meetings [["气"],["热病"],["热病","在内"]] },
  { id := "NJ42.sleep"
    question := "四十六难少壮与老人两支可否共用同一前提？"
    evidence := [⟨"NJ42", 266, "四十六難曰：老人臥而不寐，少壯寐而不寤者，何也？"⟩,
      ⟨"NJ42", 267, "然，經言少壯者，血氣盛，肌肉滑，氣道通，榮衛之行不失於常，故晝日精，夜不寤也。老人血氣衰，肌肉不滑，榮衛之道濇，故晝日不能精，夜不得寐也，故知老人不得寐也。"⟩]
    premises := ["把答引经言中的人群、血气、肌肉、营卫之道合用。年龄不另划数值阈限。"]
    result := "互换人群且其余条件不变，原支不能再触发。夜不得寐和夜不寤不可互代。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``sleep_cases]
    data := tableData sleep [["少壮","血气盛","肌肉滑","气道通","营卫行常"],["老人","血气盛","肌肉滑","气道通","营卫行常"],["老人","血气衰","肌肉不滑","营卫道涩"]] },
  { id := "NJ42.face"
    question := "四十七难面耐寒的解释限定何处？"
    evidence := [⟨"NJ42", 270, "四十七難曰：人面獨能耐寒者，何也？"⟩,
      ⟨"NJ42", 271, "然，人頭者，諸陽之會也，諸陰脈皆至頸、胸中而還，獨諸陽脈皆上至頭耳，故令面耐寒也。"⟩]
    premises := ["按头为诸阳之会和两组脉行止处合用。"]
    result := "原解释以面为对象，仅有阴脉还止或改作全身均不在所列推断之内。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``face_cases]
    data := tableData face [["阴脉至颈胸而还"],["头为诸阳之会","阴脉至颈胸而还","阳脉上头"]] },
  { id := "NJ42.distance"
    question := "四十二难肠胃长度合计与后段复见数如何处理？"
    evidence := [⟨"NJ42", 247, "四十二難曰：人腸胃長短，受水穀多少，各幾何？"⟩,
      ⟨"NJ42", 248, "然，胃大一尺五寸，徑五寸，長二尺六寸，橫屈受水穀三斗五升，其中常留穀二斗，水一斗五升。小腸大二寸半，徑八分分之少半（中國迄今發現最早的數學文本《筭數書》，成書於西漢初，距今2193年，云：「少半乘少半，九分之一也；半步乘半步，四分之一也；半步乘少半步，六分之一也；少半乘大半，九分之二也。」。知「少半」為1/3，「大（太）半」為1/2。），長三丈二尺，受穀二斗四升，水六升三合合之太（或作「大」。）半。迴腸大四寸，徑一寸寸之少半（或作「徑一寸半」。），長二丈一尺，受穀一斗，水七升半。廣腸大八寸，徑二寸寸之大半（或作「二寸半」。），長二尺八寸，受穀九升三合八分合之一。故腸胃凡長五丈八尺四寸，合受水穀九斗二升一合合之大半（或作「八斗七升六合八分合之一」。），此腸胃長短，受水穀之數也。"⟩,
      ⟨"NJ42", 250, "膽在肝之短葉間，重三兩三銖，盛精汁三合。胃重二斤二兩，紆曲屈伸，長二尺六寸，大一尺五寸，徑五寸，盛穀二斗，水一斗五升。小腸重二斤十四兩，長三丈二尺，廣二寸半，徑八分分之少半，左迴疊積十六曲，盛穀二斗四升，水六升三合三合之大半。大腸重二斤十二兩，長二丈一尺，廣四寸，徑一寸寸之少半（或作「徑一寸」。），當齊右迴十六曲，盛穀一斗，水七升半。膀胱重九兩二銖，縱廣九寸，盛溺九升九合。"⟩,
      ⟨"NJ42", 251, "口廣二寸半，唇至齒長九分，齒以後至會厭深三寸半，大容五合。舌重十兩，長七寸，廣二寸半。咽門重十兩（或作「十二兩」。），廣二寸半，至胃長一尺六寸。喉嚨重十二兩，廣二寸，長一尺二寸，九節。肛門重十二兩，大八寸，徑二寸大半，長二尺八寸，受穀九升三合八分合之一。"⟩]
    premises := ["按首答胃、小肠、回肠、广肠四段，丈尺寸逐级十进。后段大肠、肛门另记，未据数值相等判同义。"]
    result := "四项总长五百八十四寸，合五丈八尺四寸。径、广、曲数及口舌咽喉尺寸不入总长。"
    status := .proved
    proofs := [``length_ok]
    data := Json.obj [("胃小肠回肠广肠寸",.array (lengths.map Json.num)),("总长寸",.num lengths.sum)] },
  { id := "NJ42.volume"
    question := "四十二难分项能否精确等于所列容量总数？"
    evidence := [⟨"NJ42", 247, "四十二難曰：人腸胃長短，受水穀多少，各幾何？"⟩,
      ⟨"NJ42", 248, "然，胃大一尺五寸，徑五寸，長二尺六寸，橫屈受水穀三斗五升，其中常留穀二斗，水一斗五升。小腸大二寸半，徑八分分之少半（中國迄今發現最早的數學文本《筭數書》，成書於西漢初，距今2193年，云：「少半乘少半，九分之一也；半步乘半步，四分之一也；半步乘少半步，六分之一也；少半乘大半，九分之二也。」。知「少半」為1/3，「大（太）半」為1/2。），長三丈二尺，受穀二斗四升，水六升三合合之太（或作「大」。）半。迴腸大四寸，徑一寸寸之少半（或作「徑一寸半」。），長二丈一尺，受穀一斗，水七升半。廣腸大八寸，徑二寸寸之大半（或作「二寸半」。），長二尺八寸，受穀九升三合八分合之一。故腸胃凡長五丈八尺四寸，合受水穀九斗二升一合合之大半（或作「八斗七升六合八分合之一」。），此腸胃長短，受水穀之數也。"⟩]
    premises := ["一斗十升，一升十合，以一合二十四格计。先随底本括注把太半、大半同取二分之一，再假设同取三分之二。","仅用首段，胃三斗五升已含所留水谷。假定分项、总数均精确且同一口径。"]
    result := "两读分项各比正文多八分之一合，亦均不等于异文八斗七升六合八分之一合。加上同一精确总数的要求才矛盾，未据此校改底本。"
    status := .conflict
    proofs := [``comparison, ``capacity_gap, ``conflict]
    data := comparisonData },
  { id := "NJ42.weight"
    question := "四十二难肝重两读怎样影响五脏合重？"
    evidence := [⟨"NJ42", 249, "肝重四斤（或作「二斤」。）四兩，左三葉，右四葉，凡七葉，主藏魂。心重十二兩，中有七孔三毛，盛精汁三合，主藏神。脾重二斤三兩，扁廣三寸，長五寸，有散膏半斤，主裹血，溫五藏，主藏意。肺重三斤三兩，六葉兩耳，凡八葉，主藏魄。腎有兩枚，重一斤一兩，主藏志。"⟩,
      ⟨"NJ42", 250, "膽在肝之短葉間，重三兩三銖，盛精汁三合。胃重二斤二兩，紆曲屈伸，長二尺六寸，大一尺五寸，徑五寸，盛穀二斗，水一斗五升。小腸重二斤十四兩，長三丈二尺，廣二寸半，徑八分分之少半，左迴疊積十六曲，盛穀二斗四升，水六升三合三合之大半。大腸重二斤十二兩，長二丈一尺，廣四寸，徑一寸寸之少半（或作「徑一寸」。），當齊右迴十六曲，盛穀一斗，水七升半。膀胱重九兩二銖，縱廣九寸，盛溺九升九合。"⟩,
      ⟨"NJ42", 251, "口廣二寸半，唇至齒長九分，齒以後至會厭深三寸半，大容五合。舌重十兩，長七寸，廣二寸半。咽門重十兩（或作「十二兩」。），廣二寸半，至胃長一尺六寸。喉嚨重十二兩，廣二寸，長一尺二寸，九節。肛門重十二兩，大八寸，徑二寸大半，長二尺八寸，受穀九升三合八分合之一。"⟩]
    premises := ["假设一斤十六两，肾两枚所载重量合计一次，散膏不另加。胆、胃肠、膀胱及口咽诸重不入五脏，咽门十两或十二两另存。"]
    result := "肝重四斤四两或二斤四两，折六十八或三十六两。五脏合一百八十三或一百五十一两。肝三加四叶与肺六叶两耳分别得七、八，未与四十一难强定同一叶数。"
    status := .proved
    proofs := [``liver_weight]
    data := Json.array ([4,2].map fun j => .obj [("肝斤",.num j),("肝心脾肺肾两",.array ((weights j).map Json.num)),("总两",.num (weights j).sum)]) },
  { id := "NJ42.reserve"
    question := "四十三难所列留量和排出量何日相抵？"
    evidence := [⟨"NJ42", 254, "四十三難曰：人不食飲，七日而死者，何也？"⟩,
      ⟨"NJ42", 255, "然，人胃中當有留穀二斗，水一斗五升。故平人日再至圊，一行二升半，一（或無「一」字。）日中五升，七日五七三斗五升，而水穀盡矣。故平人不食飲七日而死者，水穀津液俱盡，即死矣。"⟩]
    premises := ["按平人无新增摄入、每日两次、每次二升半且速率不变计。日中字前有无一字不改日量。"]
    result := "初存三百五十合，日五十合，第六日余五十合，第七日抵尽。算式只检验水谷数量，不能证明七日死亡。"
    status := .proved
    proofs := [``last, ``reserve]
    data := Json.obj [("初存合",.num 350),("每日合",.num (drained 1)),("七日合",.num (drained 7))] },
  { id := "NJ42.dimensions"
    question := "四十二难后段咽门重量异文是否会改变长度或容量？"
    evidence := [⟨"NJ42", 248, "然，胃大一尺五寸，徑五寸，長二尺六寸，橫屈受水穀三斗五升，其中常留穀二斗，水一斗五升。小腸大二寸半，徑八分分之少半（中國迄今發現最早的數學文本《筭數書》，成書於西漢初，距今2193年，云：「少半乘少半，九分之一也；半步乘半步，四分之一也；半步乘少半步，六分之一也；少半乘大半，九分之二也。」。知「少半」為1/3，「大（太）半」為1/2。），長三丈二尺，受穀二斗四升，水六升三合合之太（或作「大」。）半。迴腸大四寸，徑一寸寸之少半（或作「徑一寸半」。），長二丈一尺，受穀一斗，水七升半。廣腸大八寸，徑二寸寸之大半（或作「二寸半」。），長二尺八寸，受穀九升三合八分合之一。故腸胃凡長五丈八尺四寸，合受水穀九斗二升一合合之大半（或作「八斗七升六合八分合之一」。），此腸胃長短，受水穀之數也。"⟩,
      ⟨"NJ42", 250, "膽在肝之短葉間，重三兩三銖，盛精汁三合。胃重二斤二兩，紆曲屈伸，長二尺六寸，大一尺五寸，徑五寸，盛穀二斗，水一斗五升。小腸重二斤十四兩，長三丈二尺，廣二寸半，徑八分分之少半，左迴疊積十六曲，盛穀二斗四升，水六升三合三合之大半。大腸重二斤十二兩，長二丈一尺，廣四寸，徑一寸寸之少半（或作「徑一寸」。），當齊右迴十六曲，盛穀一斗，水七升半。膀胱重九兩二銖，縱廣九寸，盛溺九升九合。"⟩,
      ⟨"NJ42", 251, "口廣二寸半，唇至齒長九分，齒以後至會厭深三寸半，大容五合。舌重十兩，長七寸，廣二寸半。咽門重十兩（或作「十二兩」。），廣二寸半，至胃長一尺六寸。喉嚨重十二兩，廣二寸，長一尺二寸，九節。肛門重十二兩，大八寸，徑二寸大半，長二尺八寸，受穀九升三合八分合之一。"⟩]
    premises := ["另假设一两二十四铢。后段分列长或深、重、所容，容量以一合二十四格计。无此项或读法未取以空值表示。","小肠水量后段三合三合之大半与前段不同，未径改后段。长度重复只比较数值，不强定名称同义。"]
    result := "咽门十两改为十二两，仅使所选项目合重增加四十八铢，长度和容量各列不变。后段胃、小肠、大肠、肛门所列长度与前段四项依次相等。未合并纵广、口径或不同部位的所容。"
    status := .proved
    proofs := [``independent_units, ``throat_variants]
    data := organData }]

end MedicalHarness.Studies.NJ42
