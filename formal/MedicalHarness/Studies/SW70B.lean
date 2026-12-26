import MedicalHarness.Research
import MedicalHarness.Studies.SWCore

namespace MedicalHarness.Studies.SW70B
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.SWCore

def rules : List Rule := [
  ⟨1586, [⟨.direction, "东南"⟩, ⟨.side, "右"⟩], ⟨.degree, "热"⟩⟩,
  ⟨1586, [⟨.direction, "东南"⟩, ⟨.side, "左"⟩], ⟨.degree, "温"⟩⟩,
  ⟨1586, [⟨.direction, "西北"⟩, ⟨.side, "左"⟩], ⟨.degree, "寒"⟩⟩,
  ⟨1586, [⟨.direction, "西北"⟩, ⟨.side, "右"⟩], ⟨.degree, "凉"⟩⟩,
  ⟨1586, [⟨.context, "地高"⟩], ⟨.degree, "气寒"⟩⟩,
  ⟨1586, [⟨.context, "地低"⟩], ⟨.degree, "气热"⟩⟩,
  ⟨1594, [⟨.context, "地高"⟩], ⟨.relation, "其气寿"⟩⟩,
  ⟨1594, [⟨.context, "地低"⟩], ⟨.relation, "其气夭"⟩⟩,
  ⟨1598, [⟨.subject, "少阳"⟩, ⟨.context, "司天"⟩], ⟨.relation, "火气下临"⟩⟩,
  ⟨1598, [⟨.subject, "少阳"⟩, ⟨.context, "司天"⟩], ⟨.relation, "肺气上从"⟩⟩,
  ⟨1598, [⟨.subject, "阳明"⟩, ⟨.context, "司天"⟩], ⟨.relation, "燥气下临"⟩⟩,
  ⟨1598, [⟨.subject, "阳明"⟩, ⟨.context, "司天"⟩], ⟨.relation, "肝气上从"⟩⟩,
  ⟨1599, [⟨.subject, "太阳"⟩, ⟨.context, "司天"⟩], ⟨.relation, "寒气下临"⟩⟩,
  ⟨1599, [⟨.subject, "太阳"⟩, ⟨.context, "司天"⟩], ⟨.relation, "心气上从"⟩⟩,
  ⟨1599, [⟨.subject, "厥阴"⟩, ⟨.context, "司天"⟩], ⟨.relation, "风气下临"⟩⟩,
  ⟨1599, [⟨.subject, "厥阴"⟩, ⟨.context, "司天"⟩], ⟨.relation, "脾气上从"⟩⟩,
  ⟨1600, [⟨.subject, "少阴"⟩, ⟨.context, "司天"⟩], ⟨.relation, "热气下临"⟩⟩,
  ⟨1600, [⟨.subject, "少阴"⟩, ⟨.context, "司天"⟩], ⟨.relation, "肺气上从"⟩⟩,
  ⟨1600, [⟨.subject, "太阴"⟩, ⟨.context, "司天"⟩], ⟨.relation, "湿气下临"⟩⟩,
  ⟨1600, [⟨.subject, "太阴"⟩, ⟨.context, "司天"⟩], ⟨.relation, "肾气上从"⟩⟩,
  ⟨1619, [⟨.context, "不尽"⟩], ⟨.advice, "行复如法"⟩⟩]

theorem left :
    (∀ m, Valid rules [⟨.direction, "西北"⟩, ⟨.side, "左"⟩] m → m ⟨.degree, "寒"⟩) ∧
    OpenAt rules [⟨.direction, "西北"⟩, ⟨.side, "右"⟩] ⟨.degree, "寒"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem high :
    (∀ m, Valid rules [⟨.context, "地高"⟩] m → m ⟨.relation, "其气寿"⟩) ∧
    OpenAt rules [⟨.context, "地高"⟩] ⟨.expected, "个体长寿"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem above :
    (∀ m, Valid rules [⟨.subject, "少阴"⟩, ⟨.context, "司天"⟩] m → m ⟨.relation, "热气下临"⟩) ∧
    OpenAt rules [⟨.subject, "少阳"⟩, ⟨.context, "司天"⟩] ⟨.relation, "热气下临"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem again :
    (∀ m, Valid rules [⟨.context, "不尽"⟩] m → m ⟨.advice, "行复如法"⟩) ∧
    OpenAt rules [] ⟨.advice, "行复如法"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

def examples := records rules [
  [⟨.direction, "西北"⟩, ⟨.side, "左"⟩],
  [⟨.direction, "西北"⟩, ⟨.side, "右"⟩],
  [⟨.context, "地高"⟩],
  [⟨.subject, "少阴"⟩, ⟨.context, "司天"⟩],
  [⟨.subject, "少阳"⟩, ⟨.context, "司天"⟩],
  [⟨.context, "不尽"⟩],
  []]


inductive Strength where
  | great | ordinary | slight | none
  deriving DecidableEq
def removed : Strength → Nat
  | .great => 6 | .ordinary => 7 | .slight => 8 | .none => 9
def leftOver (s : Strength) := 10 - removed s
theorem bound (s : Strength) : 0 < leftOver s ∧ removed s + leftOver s = 10 := by
  cases s <;> decide
theorem scale :
    ([Strength.great,.ordinary,.slight,.none].map leftOver) = [4,3,2,1] := by decide

/-- 外部品级任意指定，并不参与本段十份尺度。 -/
theorem gradeIndependent :
    ∃ a b : Strength → Nat, a .great ≠ b .great ∧
      (∀ s, removed s + leftOver s = 10) :=
  ⟨fun _ => 1,fun _ => 3,by decide,fun s => (bound s).2⟩
def scaleData := Json.obj (([("大毒",Strength.great),("常毒",.ordinary),("小毒",.slight),("无毒",.none)]).map
  fun p => (p.1,Json.obj [("去",Json.num (removed p.2)), ("余",Json.num (leftOver p.2))]))

def findings : List Finding := [
  { id := "SW70B.position"
    question := "方向、地势与司天各自能推出什么？"
    evidence := [⟨"SW70B", 1585, "帝曰：「天不足西北，左寒而右涼，地不滿東南，右熱而左溫，其故何也。？」"⟩,
      ⟨"SW70B", 1586, "歧伯曰：「陰陽之氣，高下之理，太少之異也。東南方，陽也，陽者，其精降於下，故右熱而左溫。西北方，陰也，陰者其精奉於上，故左寒而右涼。是以地有高下，氣有溫涼，高者氣寒，下者氣熱。故適寒涼者，脹之。溫熱者，瘡下之則脹已，汗之則瘡已，此湊理開閉之常，太少之異耳。」"⟩,
      ⟨"SW70B", 1592, "歧伯曰：「高下之理，地勢使然也。崇高則陰氣治之，污下則陽氣治之，陽勝者先天，陰勝者後天。此地理之常，生化之道也。」"⟩,
      ⟨"SW70B", 1594, "歧伯曰：「高者其氣壽，下者其氣夭，地之小大異也，小者小異，大者大異。故治病者，必明天道地理，陰陽更勝，氣之先後，人之壽夭，生化之期，乃可以知人之形氣矣。」"⟩,
      ⟨"SW70B", 1598, "歧伯曰：「少陽司天，火氣下臨，肺氣上從，白起金用，草木眚，火見燔焫，革金且耗，大暑以行，欬嚏鼽衂鼻窒，曰瘍寒熱胕腫。風行于地，塵沙飛揚，心痛胃脘痛，厥逆鬲不通，其主暴速。陽明司天，燥氣下臨，肝氣上從，蒼起木用而立，土迺眚，淒滄數至，木伐草萎，脇痛目赤，掉振鼓慄，筋痿不能久立。暴熱至，土迺暑，陽氣鬱發，小便變，寒熱如瘧，甚則心痛，火行于槁，流水不冰，蟄蟲迺見。"⟩,
      ⟨"SW70B", 1599, "太陽司天，寒氣下臨，心氣上從，而火且明，丹起，金迺眚，寒清時舉，勝則水冰，火氣高明，心熱煩，嗌乾，善渴，鼽嚏，喜悲，數欠，熱氣妄行，寒迺復，霜不時降，善忘，甚則心痛。土迺潤，水豐衍，寒客至，沉陰化，濕氣變物，水飲內蓄，中滿不食，皮䐜肉苛，筋脈不利，甚則胕腫，身後癰。厥陰司天，風氣下臨，脾氣上從，而土且隆，黃起，水迺眚，土用革，體重，肌肉萎，食減，口爽，風行太虛，雲物搖動，目轉，耳鳴。火縱其暴，地迺暑，大熱消爍，赤沃下，蟄蟲數見，流水不冰。其發機速。"⟩,
      ⟨"SW70B", 1600, "少陰司天，熱氣下臨，肺氣上從，白起金用，草木眚，喘、嘔、寒熱、嚏、鼽、衂、鼻窒，大暑流行。甚則瘡瘍燔灼，金爍石流。地迺燥清，淒滄數至，脇痛，善太息，肅殺行，草木變。太陰司天，濕氣下臨，腎氣上從，黑起水變，埃冒雲雨，胸中不利，陰痿，氣大衰而不起不用。當其時，反腰脽痛動轉不便也。厥逆，地迺藏陰，大寒且至，蟄蟲早附，心下否痛，地裂冰堅，少腹痛，時害於食。乘金則止水，增味迺鹹，行水減也。"⟩]
    premises := ["其气寿夭不直接解释为个人寿命。六气各取下临、上从两项。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "西北左寒右凉，地高不能由此预测个人长寿。少阳与少阴虽同列肺气上从，下临仍分火、热。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``left, ``high, ``above]
    data := examples },
  { id := "SW70B.tenths"
    question := "按十份计，四种毒性所列余分各是多少，能否据此定本草品级？"
    evidence := [⟨"SW70B", 1618, "帝曰：「有毒無毒，服有約乎？」"⟩,
      ⟨"SW70B", 1619, "歧伯曰：「病有久新，方有大小，有毒無毒，固宜常制矣。大毒治病十去其六。常毒治病十去其七。小毒治病十去其八。無毒治病，十去其九。穀肉果菜，食養盡之，無使過之，傷其正也。不盡，行復如法。"⟩,
      ⟨"SW70B", 1620, "「必先歲氣，無伐天和。無盛盛，無虛虛，而遺人天殃。無致邪，無失正，絕人長命。」"⟩,
      ⟨"SW70B", 1621, "帝曰：「其久病者，有氣從不康，病去而瘠，奈何？」"⟩,
      ⟨"SW70B", 1622, "歧伯曰：「昭乎哉！聖人之問也。化不可代，時不可違。夫經絡以通，血氣以從，復其不足，與眾齊同，養之和之，靜以待時，謹守其氣，無使傾移，其形迺彰，生氣以長，命曰：「聖王。」故《大要》曰：「無代化，無違時，必養必和，待其來復。」此之謂也。」"⟩]
    premises := ["十去其几仅作本段去病尺度，后承食养、无使过之、不尽与行复。品级作外部变量，不作剂量或临床比例。"]
    result := "大、常、小、无毒依次余4、3、2、1份。无毒也未写去尽。改变外部品级不影响十份核算。"
    status := .proved
    proofs := [``bound, ``scale, ``gradeIndependent, ``again]
    data := scaleData }]

end MedicalHarness.Studies.SW70B

