import MedicalHarness.Research
import MedicalHarness.Studies.SH05B
import MedicalHarness.Studies.SH06A
import MedicalHarness.Studies.SH06B
import MedicalHarness.Studies.SH06C
import MedicalHarness.Studies.SH06D
import MedicalHarness.Studies.SH07A
import MedicalHarness.Studies.SH07B
import MedicalHarness.Studies.SH07C
import MedicalHarness.Studies.SH08C
import MedicalHarness.Studies.SH08D
import MedicalHarness.Studies.SH08E
import MedicalHarness.Studies.SH10
import MedicalHarness.Studies.SH11B
import MedicalHarness.Studies.SH12A
import MedicalHarness.Studies.SH12B
import MedicalHarness.Studies.SH13
import MedicalHarness.Studies.SH14
import MedicalHarness.Studies.SH22

namespace MedicalHarness.Studies.SHMoreCatalogue
open MedicalHarness.Research MedicalHarness.Export Json
open MedicalHarness.Studies

open SHFormula

/-- 汇集各批按“右若干味”连续列出的方段，保留重复出处。 -/
def allLists := [SH05B.formulas,
  SH06A.formulas,
  SH06B.formulas,
  SH06C.formulas,
  SH06D.formulas,
  SH07A.formulas,
  SH07B.formulas,
  SH07C.formulas,
  SH08C.formulas,
  SH08D.formulas,
  SH08E.formulas,
  SH10.formulas,
  SH11B.formulas,
  SH12A.formulas,
  SH12B.formulas,
  SH13.formulas,
  SH14.formulas,
  SH22.formulas].flatten

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1400000 in
theorem catalogue : allLists.length = 122 ∧ (allLists.map (·.drugs.length)).sum = 602 ∧
    allLists.all counts := by decide

structure Shared where
  formula : Formula
  line : Nat
  locator : Nat
  first : Nat
  last : Nat
  raw : String
  display : String

def spans : List Shared := [
  ⟨SH05B.formulas[5],232,232,2,5,"各一兩","各一两"⟩,
  ⟨SH05B.formulas[8],249,249,1,4,"各十八銖","各十八铢"⟩,
  ⟨SH05B.formulas[9],254,254,4,5,"各三兩","各三两"⟩,
  ⟨SH05B.formulas[11],262,262,1,2,"各四兩","各四两"⟩,
  ⟨SH06A.formulas[5],312,312,1,6,"各三兩","各三两"⟩,
  ⟨SH06B.formulas[6],391,391,3,4,"各二兩","各二两"⟩,
  ⟨SH06B.formulas[7],396,396,1,2,"各三兩","各三两"⟩,
  ⟨SH06C.formulas[2],451,451,1,3,"各三兩","各三两"⟩,
  ⟨SH06C.formulas[3],483,483,5,6,"各三兩","各三两"⟩,
  ⟨SH06D.formulas[3],520,520,2,8,"各一兩半","各一两半"⟩,
  ⟨SH06D.formulas[7],566,566,1,2,"各三十個","各三十个"⟩,
  ⟨SH07A.formulas[7],648,648,2,5,"各三兩","各三两"⟩,
  ⟨SH07B.formulas[0],657,658,1,3,"等分","等分"⟩,
  ⟨SH08D.formulas[0],861,861,1,5,"各一兩","各一两"⟩,
  ⟨SH11B.formulas[9],1107,1108,1,3,"等分","等分"⟩,
  ⟨SH11B.formulas[12],1122,1122,1,3,"各三兩","各三两"⟩,
  ⟨SH11B.formulas[14],1132,1133,1,4,"各十分","各十分"⟩,
  ⟨SH12B.formulas[3],1231,1231,1,4,"各三兩","各三两"⟩,
  ⟨SH13.formulas[1],1298,1298,1,4,"各三兩","各三两"⟩,
  ⟨SH14.formulas[2],1330,1330,1,7,"各等分","各等分"⟩,
  ⟨SH22.formulas[1],1439,1439,2,5,"各一兩","各一两"⟩,
  ⟨SH22.formulas[3],1463,1463,1,3,"各一兩半","各一两半"⟩,
  ⟨SH22.formulas[4],1466,1466,2,3,"各一兩","各一两"⟩]

def selected (s : Shared) := ((s.formula.drugs.take s.last).drop (s.first - 1))
def checkSpan (s : Shared) :=
  decide (s.formula.headingLine + 1 = s.line ∧ (s.locator = s.line ∨ s.locator = s.line + 1) ∧
          0 < s.first ∧ s.first < s.last ∧ s.last ≤ s.formula.drugs.length)

theorem bounded : spans.all checkSpan ∧ spans.length = 23 ∧
    (spans.map fun s => (selected s).length).sum = 82 := by decide

theorem sizeOfSelection (s : Shared) (h : s ∈ spans) :
    (selected s).length = s.last + 1 - s.first ∧ 2 ≤ (selected s).length := by
  have ok := List.all_eq_true.mp bounded.1 s h
  simp [checkSpan] at ok
  simp [selected]; omega

theorem wrongEndpoint : ¬checkSpan {spans[0] with first := 0} ∧
    ¬checkSpan {spans[0] with last := 8} ∧
    (selected spans[0]).map (·.raw) = ["芍藥","生薑","甘草","麻黃"] := by decide

def sections := rows <| spans.map fun s =>
  obj [("heading_line",num s.formula.headingLine),("listLine",num s.line),
    ("line",num s.locator),("raw",str s.raw),("display",str s.display),
    ("first",num s.first),("last",num s.last),
    ("members",strings ((selected s).map (·.raw))),
    ("members_display",strings ((selected s).map (·.display)))]

/-- 第141条“前第六方”的一个可检验的计数口径。 -/
def beforeNote := SH07A.formulas.filter fun f => f.headingLine < 617

theorem noSixth : beforeNote.map (·.headingLine) = [589,598,609] ∧
    beforeNote[5]? = none ∧ (beforeNote[2]?.map (·.title)) = some "小陷胸湯方" := by
  constructor
  · decide
  constructor
  · rfl
  · rfl

def namesAt (xs : List Formula) (i : Nat) :=
  (xs[i]?.map fun f => f.drugs.map (·.raw)).getD []

theorem compare141 :
    (namesAt SH07A.formulas 2).length = 3 ∧ (namesAt SH07A.formulas 4).length = 3 ∧
    (namesAt SH07A.formulas 2).all
      (fun n => !(namesAt SH07A.formulas 4).contains n) := by decide

theorem compare158 :
    "人參" ∈ namesAt SH07A.formulas 7 ∧ "人參" ∉ namesAt SH07B.formulas 4 ∧
    (namesAt SH07A.formulas 7).length = 7 ∧ (namesAt SH07B.formulas 4).length = 6 := by decide

def alternatives (source : List String) (before after : String) :=
  source.map fun w => if w = before then after else w

theorem switchName (xs : List String) (fromName toName : String) :
    (alternatives xs fromName toName).length = xs.length := by simp [alternatives]

def listed357 := namesAt SH12B.formulas 2
def changed357 := alternatives listed357 "萎蕤" "菖蒲"

theorem nameDiff :
    listed357.length = 14 ∧ changed357.length = 14 ∧ "萎蕤" ∈ listed357 ∧
    "萎蕤" ∉ changed357 ∧ "菖蒲" ∈ changed357 ∧ "菖蒲" ∉ listed357 := by decide

def bigChai (other : Bool) :=
  namesAt SH06D.formulas 0 ++ if other then ["大黃"] else []

theorem rhubarb :
    (bigChai false).length = 7 ∧ (bigChai true).length = 8 ∧
    "大黃" ∉ bigChai false ∧ "大黃" ∈ bigChai true := by decide

/-- 古制的量值和单位分别比较，不设换算表。 -/
def sameCount (a b : Nat) (u v : String) := decide (a = b ∧ u = v)

theorem variants : ¬sameCount 3 3 "兩" "挺" ∧ ¬sameCount 25 12 "枚" "枚" ∧
    ¬sameCount 6 4 "升" "升" ∧ sameCount 4 4 "升" "升" ∧
    ¬sameCount 24 24 "枚" "個" ∧ ¬sameCount 20 5 "銖" "枚" ∧
    ¬sameCount 18 18 "株" "銖" := by decide

def findings : List Finding := [
  ⟨"SH22.shared", "列药中的各、等分从哪一味起，到哪一味止？",
   [⟨"SH05B", 232, "桂枝（一兩十六銖，去皮）　芍藥　生薑（切）　甘草（炙）　麻黃（去節，各一兩）　大棗（四枚，擘）　杏仁（二十四枚，湯浸，去皮尖及兩仁者）"⟩,
    ⟨"SH05B", 249, "桂枝（去皮）　芍藥　麻黃　甘草（炙，各十八銖）　大棗（四枚，擘）　生薑（一兩二銖，切）　石膏（二十四銖，碎，綿裹）"⟩,
    ⟨"SH05B", 254, "芍藥（三兩）　甘草（二兩，炙）　生薑（三兩，切）　白朮　茯苓（各三兩）　大棗（十二枚，擘）"⟩,
    ⟨"SH05B", 262, "芍藥　甘草（炙，各四兩）"⟩,
    ⟨"SH06A", 312, "麻黃（去節）　芍藥　細辛　乾薑　甘草（炙）　桂枝（去皮，各三兩）　五味子（半升）　半夏（半升，洗）"⟩,
    ⟨"SH06B", 391, "茯苓（四兩）　桂枝（三兩，去皮）　白朮　甘草（炙，各二兩）"⟩,
    ⟨"SH06B", 396, "芍藥　甘草（各三兩，炙）　附子（一枚，炮，去皮，破八片）"⟩,
    ⟨"SH06C", 451, "茯苓　芍藥　生薑（切，各三兩）　白朮（二兩）　附子（一枚，炮，去皮，破八片）"⟩,
    ⟨"SH06C", 483, "柴胡（半斤）　黃芩（三兩）　人參（三兩）　半夏（半升，洗）　甘草（炙）　生薑（切，各三兩）　大棗（十二枚，擘）"⟩,
    ⟨"SH06D", 520, "柴胡（四兩）　龍骨　黃芩　生薑（切）　鉛丹　人參　桂枝（去皮）　茯苓（各一兩半）　半夏（二合半，洗）　大黃（二兩）　牡蠣（一兩半，熬）　大棗（六枚，擘）"⟩,
    ⟨"SH06D", 566, "水蛭（熬）　虻蟲（各三十個，去翅足，熬）　桃仁（二十個，去皮尖）　大黃（三兩，酒洗）"⟩,
    ⟨"SH07A", 648, "半夏（半升，洗）　黃芩　乾薑　人參　甘草（炙，各三兩）　黃連（一兩）　大棗（十二枚，擘）"⟩,
    ⟨"SH07B", 657, "芫花（熬）　甘遂　大戟"⟩,
    ⟨"SH07B", 658, "右三味，等分，各別搗為散，以水一升半，先煮大棗肥者十枚，取八合，去滓，內藥末。強人服一錢匕，羸人服半錢。溫服之，平旦服。若下後病不除者，明日更服加半錢，得快下利後，糜粥自養。"⟩,
    ⟨"SH07B", 710, "瓜蒂（一分，熬黃）　赤小豆（一分）"⟩,
    ⟨"SH07B", 711, "右二味，各別搗篩，為散已，合治之，取一錢匕。以香豉一合，用熱湯七合，煮作稀糜，去滓。取汁合散，溫，頓服之。不吐者，少少加；得快吐，乃止。諸亡血、虛家，不可與瓜蒂散。"⟩,
    ⟨"SH08D", 861, "豬苓（去皮）　茯苓　澤瀉　阿膠　滑石（碎，各一兩）"⟩,
    ⟨"SH11B", 1107, "半夏（洗）　桂枝（去皮）　甘草（炙）"⟩,
    ⟨"SH11B", 1108, "右三味，等分，各別搗篩已，合治之。白飲和，服方寸匕，日三服。若不能散服者，以水一升，煎七沸，內散兩方寸匕，更煮三沸，下火，令小冷，少少咽之。半夏有毒，不當散服。"⟩,
    ⟨"SH11B", 1122, "茯苓　芍藥　生薑（切，各三兩）　白朮（二兩）　附子（一枚，炮，去皮，破八片）"⟩,
    ⟨"SH11B", 1132, "甘草（炙）　枳實（破，水漬，炙乾）　柴胡　芍藥"⟩,
    ⟨"SH11B", 1133, "右四味，各十分，搗篩，白飲和，服方寸匕，日三服。欬者，加五味子、乾薑各五分，並主下利；悸者，加桂枝五分；小便不利者，加茯苓五分；腹中痛者，加附子一枚，炮令坼；泄利下重者，先以水五升，煮薤白三升，煮取三升，去滓，以散三方寸匕，內湯中，煮取一升半，分溫再服。"⟩,
    ⟨"SH12B", 1231, "乾薑　黃芩　黃連　人參（各三兩）"⟩,
    ⟨"SH13", 1298, "人參　乾薑　甘草（炙）　白朮（各三兩）"⟩,
    ⟨"SH14", 1330, "牡蠣（熬）　澤瀉　蜀漆（暖水洗去腥）　葶藶子（熬）　商陸根（熬）　海藻（洗去鹹）　栝蔞根（各等分）"⟩,
    ⟨"SH22", 1439, "桂枝（一兩十六銖，去皮）　芍藥　生薑（切）　甘草（炙）　麻黃（各一兩，去節）　大棗（四枚，擘）　杏仁（二十四個，湯浸，去皮尖及兩仁者）"⟩,
    ⟨"SH22", 1463, "桂枝（去皮）　黃芩　人參（各一兩半）　甘草（一兩，炙）　半夏（二合半）　芍藥（一兩半）　大棗（六枚，擘）　生薑（一兩半，切）　柴胡（四兩）"⟩,
    ⟨"SH22", 1466, "大黃（二兩）　黃連　黃芩（各一兩）　附子（一枚，炮，去皮，破，別煮取汁）"⟩],
   ["按标有“右若干味”的连续方段计，重列照录。序位从一开始，末位计入。每处以所在列内尚待分配数量的一组药为范围，方后等分按全列读。",
    "只继承数量文字，不扩展炙、切等修治语。各别捣筛是制法，不作各量。核验范围在本方内，起讫释读仍须逐处回查。"],
   "122 个方段共 602 项列药。23 处共享数量按所列范围涉及 82 个位置。桂枝麻黄各半汤的一两只覆盖第二至五味。把起点改为零或终点改到第八味均不能通过。",
   .proved, [``catalogue, ``bounded, ``sizeOfSelection, ``wrongEndpoint],
   sections⟩,
  ⟨"SH07A.sixth", "“用前第六方”能否按卷四此前独立列方直接定位？",
   [⟨"SH07A", 589, "大陷胸丸方"⟩,
    ⟨"SH07A", 598, "大陷胸湯方"⟩,
    ⟨"SH07A", 609, "小陷胸湯方"⟩,
    ⟨"SH07A", 610, "黃連（一兩）　半夏（半升，洗）　栝蔞實（大者一枚）"⟩,
    ⟨"SH07A", 617, "〔141〕病在陽，應以汗解之，反以冷水潠之，若灌之，其熱被劫，不得去，彌更益煩，肉上粟起，意欲飲水，反不渴者，服文蛤散；若不差者，與五苓散。寒實結胸，無熱證者，與三物小陷胸湯。（用前第六方）"⟩,
    ⟨"SH07A", 618, "白散亦可服。（一云予三物小白散。）（考《金匱玉函經》、《千金翼方》均無「陷胸湯」及「亦可服」六字。）"⟩,
    ⟨"SH07A", 619, "文蛤散方"⟩,
    ⟨"SH07A", 622, "三物白散方"⟩,
    ⟨"SH07A", 623, "桔梗（三分）　巴豆（一分，去皮心，熬黑，研如脂）　貝母（三分）"⟩],
   ["试用卷四本篇之前具独立题且连续列味的方段，自一计数。不假定这就是校者所采用的编号。",
    "第141条三物小陷胸汤、白散亦可服、一云三物小白散及校语分层。三物白散另有方题，不凭三物二字认同。"],
   "按此口径此前仅三方，小陷胸汤为第三，第六无所指。小陷胸汤与三物白散均列三味，药名无一重合。按《千金翼方》同类篇的列方次序对读，第六方回指三物小白散。",
   .refuted, [``noSixth, ``compare141],
   obj [("display",str "第141条回指"),("previous",strings (beforeNote.map (·.title))),("third",strings (namesAt SH07A.formulas 2)),("white",strings (namesAt SH07A.formulas 4))]⟩,
  ⟨"SH07B.sameBody", "“同体别名”能否据为半夏泻心汤和甘草泻心汤同列同量？",
   [⟨"SH07A", 647, "半夏瀉心湯方"⟩,
    ⟨"SH07A", 648, "半夏（半升，洗）　黃芩　乾薑　人參　甘草（炙，各三兩）　黃連（一兩）　大棗（十二枚，擘）"⟩,
    ⟨"SH07B", 678, "附子瀉心湯，本云：加附子。半夏瀉心湯、甘草瀉心湯，同體別名耳。生薑瀉心湯，本云：理中人參黃茶湯，去桂枝朮，加黃連，並瀉肝法。"⟩,
    ⟨"SH07B", 681, "甘草瀉心湯方"⟩,
    ⟨"SH07B", 682, "甘草（四兩，炙）　黃芩（三兩）　半夏（半升，洗）　大棗（十二枚，擘）　黃連（一兩）　乾薑（三兩）"⟩],
   ["方后“同體別名”视为该处说法，单独检验额外解释即两张药名录相同。未据此修订条文。"],
   "半夏泻心汤七味有人参，甘草泻心汤六味无该项。药名录已不等，不能据同体别名推出同列同量。",
   .refuted, [``compare158],
   obj [("display",str "同体别名"),("banxia",strings (namesAt SH07A.formulas 7)),("gancao",strings (namesAt SH07B.formulas 4))]⟩,
  ⟨"SH06D.extraDrug", "大柴胡汤一方加大黄，可否并入“右七味”的同一次计数？",
   [⟨"SH06D", 502, "大柴胡湯方"⟩,
    ⟨"SH06D", 503, "柴胡（半斤）　黃芩（三兩）　芍藥（三兩）　半夏（半升，洗）　生薑（五兩，切）　枳實（四枚，炙）　大棗（十二枚，擘）"⟩,
    ⟨"SH06D", 504, "右七味，以水一斗二升，煮取六升，去滓，再煎，溫服一升，日三服。一方加大黃二兩，若不加，恐不為大柴胡湯。"⟩],
   ["只在另方加入大黄。原注“恐”留作编者疑问，不作为确定的身份判断。"],
   "主列七味无大黄，另方加后为八。若混计即与原报七味不合，不能据此改主列。",
   .refuted, [``rhubarb],
   obj [("display",str "大柴胡汤一方"),("listed",strings (bigChai false)),("variant",strings (bigChai true))]⟩,
  ⟨"SH12B.swapName", "第357条一作菖蒲，会改变十四味计数吗？",
   [⟨"SH12B", 1223, "麻黃升麻湯方"⟩,
    ⟨"SH12B", 1224, "麻黃（二兩半，去節）　升麻（一兩一分）　當歸（一兩一分）　知母（十八株）　黃芩（十八株）　萎蕤（十八銖，一作菖蒲）　芍藥（六銖）　天門冬（六銖，去心）　桂枝（六銖，去皮）　茯苓（六銖）　甘草（六銖，炙）　石膏（六銖，碎，綿裹）　白朮（六銖）　乾薑（六銖）"⟩,
    ⟨"SH12B", 1225, "右十四味，以水一斗，先煮麻黃一兩沸，去上沫，內諸藥，煮取三升，去滓，分溫三服。相去如炊三斗米頃，令盡，汗出愈。"⟩],
   ["只在该位置以菖蒲替换萎蕤，不在名录末尾再添一味。不认二药同义。"],
   "替换任一位置的名称不改变列长。实际两读均为十四味，但萎蕤与菖蒲的在列判断互换。",
   .proved, [``switchName, ``nameDiff],
   obj [("display",str "麻黄升麻汤异读"),("listed",strings listed357),("other",strings changed357)]⟩,
  ⟨"SH12B.units", "异文中相同数字、相同单位能否各自保证原载数量记法一致？",
   [⟨"SH05B", 232, "桂枝（一兩十六銖，去皮）　芍藥　生薑（切）　甘草（炙）　麻黃（去節，各一兩）　大棗（四枚，擘）　杏仁（二十四枚，湯浸，去皮尖及兩仁者）"⟩,
    ⟨"SH06D", 508, "柴胡（二兩十六銖）　黃芩（一兩）　人參（一兩）　甘草（一兩，炙）　生薑（一兩，切）　半夏（二十銖，本云五枚，洗）　大棗（四枚，擘）　芒硝（二兩）"⟩,
    ⟨"SH11B", 1066, "黃連（四兩）　黃芩（二兩）　芍藥（二兩）　雞子黃（二枚）　阿膠（三兩）（一云三挺）"⟩,
    ⟨"SH12B", 1206, "當歸（三兩）　桂枝（三兩，去皮）　芍藥（三兩）　細辛（三兩）　甘草（二兩，炙）　通草（二兩）　大棗（二十五枚，擘，一法十二枚）"⟩,
    ⟨"SH12B", 1212, "右九味，以水六升、清酒六升和，煮取五升，去滓，溫分五服。一方，水、酒各四升。"⟩,
    ⟨"SH12B", 1224, "麻黃（二兩半，去節）　升麻（一兩一分）　當歸（一兩一分）　知母（十八株）　黃芩（十八株）　萎蕤（十八銖，一作菖蒲）　芍藥（六銖）　天門冬（六銖，去心）　桂枝（六銖，去皮）　茯苓（六銖）　甘草（六銖，炙）　石膏（六銖，碎，綿裹）　白朮（六銖）　乾薑（六銖）"⟩,
    ⟨"SH22", 1439, "桂枝（一兩十六銖，去皮）　芍藥　生薑（切）　甘草（炙）　麻黃（各一兩，去節）　大棗（四枚，擘）　杏仁（二十四個，湯浸，去皮尖及兩仁者）"⟩,
    ⟨"SH22", 1484, "右九味，以水六升，清酒六升，和煮，取五升，去滓，溫分五服。一方水酒各四升。"⟩],
   ["比较数字与原单位字形，不进行古制换算。“株”照录，不校作“銖”。枚与个在量义上是否相通另议。",
    "水酒各六升与另方各四升分开。只比较两处各四升读法，不据此合并整方。"],
   "三两与三挺、二十四枚与二十四个均数字同而单位不同。大枣二十五枚与十二枚、水酒六升与四升均单位同而数不同。半夏二十铢与五枚两项俱异。",
   .refuted, [``variants],
   obj [("display",str "古制数与单位"),("both",array [flag (sameCount 3 3 "兩" "挺"),flag (sameCount 25 12 "枚" "枚"),flag (sameCount 6 4 "升" "升"),flag (sameCount 4 4 "升" "升"),flag (sameCount 24 24 "枚" "個"),flag (sameCount 20 5 "銖" "枚"),flag (sameCount 18 18 "株" "銖")])]⟩]

end MedicalHarness.Studies.SHMoreCatalogue
