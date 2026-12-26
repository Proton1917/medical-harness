import MedicalHarness.Research
import MedicalHarness.Studies.SWCore

namespace MedicalHarness.Studies.SW74D
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.SWCore

def rules : List Rule := [
  ⟨1959, [⟨.sign, "风掉胘"⟩], ⟨.relation, "属肝"⟩⟩,
  ⟨1959, [⟨.sign, "寒收引"⟩], ⟨.relation, "属肾"⟩⟩,
  ⟨1959, [⟨.sign, "气膹郁"⟩], ⟨.relation, "属肺"⟩⟩,
  ⟨1959, [⟨.sign, "湿肿满"⟩], ⟨.relation, "属脾"⟩⟩,
  ⟨1959, [⟨.sign, "热瞀瘛"⟩], ⟨.relation, "属火"⟩⟩,
  ⟨1959, [⟨.sign, "痛痒疮"⟩], ⟨.relation, "属心"⟩⟩,
  ⟨1959, [⟨.sign, "厥固泄"⟩], ⟨.relation, "属下"⟩⟩,
  ⟨1959, [⟨.sign, "痿喘呕"⟩], ⟨.relation, "属上"⟩⟩,
  ⟨1960, [⟨.sign, "禁鼓栗"⟩, ⟨.sign, "如丧神守"⟩], ⟨.relation, "属火"⟩⟩,
  ⟨1960, [⟨.sign, "痉"⟩, ⟨.sign, "项强"⟩], ⟨.relation, "属湿"⟩⟩,
  ⟨1960, [⟨.sign, "逆冲上"⟩], ⟨.relation, "属火"⟩⟩,
  ⟨1960, [⟨.sign, "胀腹大"⟩], ⟨.relation, "属热"⟩⟩,
  ⟨1960, [⟨.sign, "躁狂越"⟩], ⟨.relation, "属火"⟩⟩,
  ⟨1960, [⟨.sign, "暴强直"⟩], ⟨.relation, "属风"⟩⟩,
  ⟨1960, [⟨.sign, "病有声"⟩, ⟨.sign, "鼓之如鼓"⟩], ⟨.relation, "属热"⟩⟩,
  ⟨1960, [⟨.sign, "胕肿疼酸"⟩, ⟨.sign, "惊骇"⟩], ⟨.relation, "属火"⟩⟩,
  ⟨1961, [⟨.sign, "转反戾"⟩, ⟨.sign, "水液浑浊"⟩], ⟨.relation, "属热"⟩⟩,
  ⟨1961, [⟨.sign, "水液澄澈清冷"⟩], ⟨.relation, "属寒"⟩⟩,
  ⟨1961, [⟨.sign, "呕吐酸"⟩, ⟨.sign, "暴注下迫"⟩], ⟨.relation, "属热"⟩⟩,
  ⟨1967, [⟨.degree, "微"⟩], ⟨.advice, "逆之"⟩⟩,
  ⟨1967, [⟨.degree, "甚"⟩], ⟨.advice, "从之"⟩⟩,
  ⟨1969, [⟨.action, "逆"⟩], ⟨.title, "正治"⟩⟩,
  ⟨1969, [⟨.action, "从"⟩], ⟨.title, "反治"⟩⟩,
  ⟨1984, [⟨.function, "主病"⟩], ⟨.role, "君"⟩⟩,
  ⟨1984, [⟨.function, "佐君"⟩], ⟨.role, "臣"⟩⟩,
  ⟨1984, [⟨.function, "应臣"⟩], ⟨.role, "使"⟩⟩]

theorem spasm :
    (∀ m, Valid rules [⟨.sign, "痉"⟩, ⟨.sign, "项强"⟩] m → m ⟨.relation, "属湿"⟩) ∧
    OpenAt rules [⟨.sign, "痉"⟩] ⟨.relation, "属湿"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem neck :
    (∀ m, Valid rules [⟨.sign, "痉"⟩, ⟨.sign, "项强"⟩] m → m ⟨.relation, "属湿"⟩) ∧
    OpenAt rules [⟨.sign, "项强"⟩] ⟨.relation, "属湿"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem reverse :
    (∀ m, Valid rules [⟨.sign, "暴强直"⟩] m → m ⟨.relation, "属风"⟩) ∧
    OpenAt rules [⟨.relation, "属风"⟩] ⟨.sign, "暴强直"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem treatment :
    (∀ m, Valid rules [⟨.action, "逆"⟩] m → m ⟨.title, "正治"⟩) ∧
    OpenAt rules [⟨.action, "从"⟩] ⟨.title, "正治"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem degree :
    (∀ m, Valid rules [⟨.degree, "微"⟩] m → m ⟨.advice, "逆之"⟩) ∧
    OpenAt rules [⟨.degree, "甚"⟩] ⟨.advice, "逆之"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem lord :
    (∀ m, Valid rules [⟨.function, "主病"⟩] m → m ⟨.role, "君"⟩) ∧
    OpenAt rules [⟨.kind, "上品"⟩] ⟨.role, "君"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem minister :
    (∀ m, Valid rules [⟨.function, "佐君"⟩] m → m ⟨.role, "臣"⟩) ∧
    OpenAt rules [⟨.kind, "中品"⟩] ⟨.role, "臣"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem envoy :
    (∀ m, Valid rules [⟨.function, "应臣"⟩] m → m ⟨.role, "使"⟩) ∧
    OpenAt rules [⟨.kind, "下品"⟩] ⟨.role, "使"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

def examples := records rules [
  [⟨.sign, "痉"⟩, ⟨.sign, "项强"⟩],
  [⟨.sign, "痉"⟩],
  [⟨.sign, "项强"⟩],
  [⟨.sign, "暴强直"⟩],
  [⟨.relation, "属风"⟩],
  [⟨.action, "逆"⟩],
  [⟨.action, "从"⟩],
  [⟨.degree, "微"⟩],
  [⟨.degree, "甚"⟩],
  [⟨.function, "主病"⟩],
  [⟨.kind, "上品"⟩],
  [⟨.function, "佐君"⟩],
  [⟨.kind, "中品"⟩],
  [⟨.function, "应臣"⟩],
  [⟨.kind, "下品"⟩]]


structure Terms (α : Type) where
  spasm : α → Prop
  stiff : α → Prop
  damp : α → Prop

def Forward {α} (t : Terms α) := ∀ a, t.spasm a → t.stiff a → t.damp a
def Converse {α} (t : Terms α) := ∀ a, t.damp a → t.spasm a ∧ t.stiff a

def broad : Terms Bool := ⟨(· = true),(· = true), fun _ => True⟩
def exactScope : Terms Bool := {broad with damp := (· = true)}
theorem readings : Forward broad ∧ ¬Converse broad ∧
    Forward exactScope ∧ Converse exactScope ∧ exactScope.spasm true ∧ exactScope.stiff true :=
  ⟨fun _ _ _ => trivial, fun h => Bool.false_ne_true (h false trivial).1,
    fun _ h _ => h,fun _ h => ⟨h,h⟩,rfl,rfl⟩
theorem iffReading {α} {t : Terms α} (f : Forward t) (r : Converse t) (a : α) :
    t.damp a ↔ t.spasm a ∧ t.stiff a :=
  ⟨r a, fun h => f a h.1 h.2⟩

def findings : List Finding := [
  { id := "SW74D.classify"
    question := "病机十九句中痉与项强合读时，单项能否推出属湿？"
    evidence := [⟨"SW74D", 1959, "歧伯曰：「諸風掉胘，皆屬於肝。諸寒收引，皆屬於腎。諸氣膹鬱，皆屬於肺。諸濕腫滿，皆屬於脾。諸熱瞀瘛，皆屬於火。諸痛癢瘡，皆屬於心。諸厥固泄，皆屬於下。諸痿喘嘔，皆屬於上。"⟩,
      ⟨"SW74D", 1960, "諸禁鼓慄，如喪神守，皆屬於火。諸痙項強，皆屬於濕。諸逆衝上，皆屬於火。諸脹腹大，皆屬於熱。諸躁狂越，皆屬於火。諸暴強直，皆屬於風。諸病有聲，鼓之如鼓，皆屬於熱。諸病胕腫疼酸，驚駭，皆屬於火。"⟩,
      ⟨"SW74D", 1961, "諸轉反戾，水液渾濁，皆屬於熱。諸病水液澄澈清冷，皆屬於寒。諸嘔吐酸，暴注下迫，皆屬於熱。故〈大要〉曰：「謹守病機，各司其屬，有者求之，無者求之，盛者責之，虛者責之，必先五勝，疎其血氣，令其調達而致和平。」此之謂也。」"⟩]
    premises := ["皆按满足所列症候组合的任意对象单向归属。痉项强试取合读，其余复词不任意拆为单症。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "两项合取可推属湿，各删一项后本表都不再决定属湿。属风也不能仅据单向表反推暴强直。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``spasm, ``neck, ``reverse]
    data := examples },
  { id := "SW74D.order"
    question := "微甚、逆从与实际治疗是否同层？"
    evidence := [⟨"SW74D", 1967, "歧伯曰：「君一臣二，制之小也。君一臣三佐五，制之中也。君一臣三佐九，制之大也。寒者熱之，熱者寒之，微者逆之，甚者從之。堅者削之，客者除之，勞者溫之，結者散之，留者攻之，燥者濡之，急者緩之，散者收之，損者溫之，逸者行之，驚者平之，上之下之，摩之浴之，薄之劫之，開之發之，適事為故。」"⟩,
      ⟨"SW74D", 1969, "歧伯曰：「逆者正治，從者反治，從少從多，觀其事也。」"⟩,
      ⟨"SW74D", 1970, "帝曰：「反治何謂？」"⟩,
      ⟨"SW74D", 1971, "歧伯曰：「熱因寒用，寒因熱用，塞因塞用，通因通用，必伏其所主而先其所因，其始則同，其終則異，可使破積，可使潰堅，可使氣和，可使必已。」"⟩]
    premises := ["微甚给出逆从之宜，逆从动作对应正反治名。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "微宜逆、甚宜从。换动作则所列名称亦换，宜行不表明已经实施。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``treatment, ``degree]
    data := examples },
  { id := "SW74D.roles"
    question := "主病、佐君、应臣能否由上中下三品代替？"
    evidence := [⟨"SW74D", 1983, "帝曰：「善。方制君臣何謂也？」"⟩,
      ⟨"SW74D", 1984, "歧伯曰：「主病之謂君，佐君之謂臣，應臣之謂使，非上下三品之謂也。」"⟩,
      ⟨"SW74D", 1985, "帝曰：「三品何謂？」"⟩,
      ⟨"SW74D", 1986, "歧伯曰：「所以明善惡之殊貫也。」"⟩]
    premises := ["君臣使按方内职责。三品先按善恶之殊贯，未引入品级映射。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "三种职责分别触发君、臣、使。若分别只给上、中、下品，三项职责名在本表均可真可假。"
    status := .insufficient
    proofs := [``SWCore.coherent, ``SWCore.entails, ``lord, ``minister, ``envoy]
    data := examples },
  { id := "SW74D.directions"
    question := "合读不变时，单向皆属能否推出逆命题？"
    evidence := [⟨"SW74D", 1960, "諸痙項強，皆屬於濕。"⟩]
    premises := ["只变属湿外延。两个状态都有一个痉兼项强正例。"]
    result := "属湿取两点时逆命题失败，取同一症候点时成立。双向需额外加入逆向。"
    status := .insufficient
    proofs := [``readings, ``iffReading]
    data := Json.obj [("症候点",Json.num 1),("宽读属湿点数",Json.num 2),("等域读属湿点数",Json.num 1)] }]

end MedicalHarness.Studies.SW74D

