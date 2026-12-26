import MedicalHarness.Research
import MedicalHarness.Studies.SWCore

namespace MedicalHarness.Studies.SW25
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.SWCore

def rules : List Rule := [
  ⟨535, [⟨.context, "五脏已定"⟩, ⟨.context, "九候已备"⟩], ⟨.advice, "后乃存针"⟩⟩,
  ⟨538, [⟨.action, "刺虚"⟩], ⟨.advice, "须其实"⟩⟩,
  ⟨538, [⟨.action, "刺实"⟩], ⟨.advice, "须其虚"⟩⟩,
  ⟨546, [⟨.time, "月生"⟩], ⟨.ban, "泻"⟩⟩,
  ⟨546, [⟨.time, "月满"⟩], ⟨.ban, "补"⟩⟩,
  ⟨546, [⟨.time, "月郭空"⟩], ⟨.ban, "治"⟩⟩,
  ⟨547, [⟨.time, "月满"⟩, ⟨.event, "补"⟩], ⟨.kind, "重实"⟩⟩,
  ⟨547, [⟨.time, "月郭空"⟩, ⟨.event, "治"⟩], ⟨.kind, "乱经"⟩⟩,
  ⟨564, [⟨.context, "邪入脉"⟩, ⟨.site, "寸口"⟩, ⟨.sign, "中手大"⟩], ⟨.kind, "邪至"⟩⟩,
  ⟨564, [⟨.context, "邪入脉"⟩, ⟨.site, "寸口"⟩, ⟨.sign, "中手小"⟩], ⟨.kind, "平"⟩⟩,
  ⟨578, [⟨.sign, "邪气盛"⟩], ⟨.degree, "实"⟩⟩,
  ⟨578, [⟨.sign, "精气夺"⟩], ⟨.degree, "虚"⟩⟩,
  ⟨582, [⟨.context, "大热病"⟩, ⟨.sign, "气热"⟩, ⟨.sign, "脉满"⟩], ⟨.kind, "重实"⟩⟩,
  ⟨586, [⟨.sign, "络气不足"⟩, ⟨.sign, "经气有余"⟩], ⟨.sign, "脉口热尺寒"⟩⟩,
  ⟨586, [⟨.sign, "络气不足"⟩, ⟨.sign, "经气有余"⟩, ⟨.time, "秋冬"⟩], ⟨.kind, "逆"⟩⟩,
  ⟨586, [⟨.sign, "络气不足"⟩, ⟨.sign, "经气有余"⟩, ⟨.time, "春夏"⟩], ⟨.kind, "从"⟩⟩,
  ⟨588, [⟨.sign, "经虚"⟩, ⟨.sign, "络满"⟩], ⟨.sign, "尺热脉口寒涩"⟩⟩,
  ⟨592, [⟨.sign, "脉气上虚"⟩, ⟨.sign, "尺虚"⟩], ⟨.kind, "重虚"⟩⟩]

theorem full :
    (∀ m, Valid rules [⟨.sign, "邪气盛"⟩] m → m ⟨.degree, "实"⟩) ∧
    OpenAt rules [] ⟨.degree, "实"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem empty :
    (∀ m, Valid rules [⟨.sign, "精气夺"⟩] m → m ⟨.degree, "虚"⟩) ∧
    OpenAt rules [] ⟨.degree, "虚"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem heavy :
    (∀ m, Valid rules [⟨.sign, "脉气上虚"⟩, ⟨.sign, "尺虚"⟩] m → m ⟨.kind, "重虚"⟩) ∧
    OpenAt rules [⟨.sign, "脉气上虚"⟩] ⟨.kind, "重虚"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem spot :
    (∀ m, Valid rules [⟨.context, "邪入脉"⟩, ⟨.site, "寸口"⟩, ⟨.sign, "中手大"⟩] m → m ⟨.kind, "邪至"⟩) ∧
    OpenAt rules [⟨.context, "邪入脉"⟩, ⟨.sign, "中手大"⟩] ⟨.kind, "邪至"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem season :
    (∀ m, Valid rules [⟨.sign, "络气不足"⟩, ⟨.sign, "经气有余"⟩, ⟨.time, "秋冬"⟩] m → m ⟨.kind, "逆"⟩) ∧
    OpenAt rules [⟨.sign, "络气不足"⟩, ⟨.sign, "经气有余"⟩] ⟨.kind, "逆"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem moon :
    (∀ m, Valid rules [⟨.time, "月满"⟩, ⟨.event, "补"⟩] m → m ⟨.kind, "重实"⟩) ∧
    OpenAt rules [⟨.time, "月满"⟩] ⟨.kind, "重实"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem prepare :
    (∀ m, Valid rules [⟨.context, "五脏已定"⟩, ⟨.context, "九候已备"⟩] m → m ⟨.advice, "后乃存针"⟩) ∧
    OpenAt rules [⟨.context, "九候已备"⟩] ⟨.advice, "后乃存针"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

def examples := records rules [
  [⟨.sign, "邪气盛"⟩],
  [],
  [⟨.sign, "精气夺"⟩],
  [⟨.sign, "脉气上虚"⟩, ⟨.sign, "尺虚"⟩],
  [⟨.sign, "脉气上虚"⟩],
  [⟨.context, "邪入脉"⟩, ⟨.site, "寸口"⟩, ⟨.sign, "中手大"⟩],
  [⟨.context, "邪入脉"⟩, ⟨.sign, "中手大"⟩],
  [⟨.sign, "络气不足"⟩, ⟨.sign, "经气有余"⟩, ⟨.time, "秋冬"⟩],
  [⟨.sign, "络气不足"⟩, ⟨.sign, "经气有余"⟩],
  [⟨.time, "月满"⟩, ⟨.event, "补"⟩],
  [⟨.time, "月满"⟩],
  [⟨.context, "五脏已定"⟩, ⟨.context, "九候已备"⟩],
  [⟨.context, "九候已备"⟩]]

def findings : List Finding := [
  { id := "SW25.state"
    question := "实、虚和未明能否以有无某一项统一判定？"
    evidence := [⟨"SW25", 577, "黃帝問曰：「何謂虛實？」"⟩,
      ⟨"SW25", 578, "歧伯對曰：「邪氣盛則實，精氣奪則虛。」"⟩,
      ⟨"SW25", 582, "歧伯曰：「所謂重實者，言大熱病，氣熱脈滿，是謂重實。」"⟩,
      ⟨"SW25", 586, "歧伯曰：「絡氣不足，經氣有餘者，脈口熱而尺寒也。秋冬為逆，春夏為從，治主病者。」"⟩,
      ⟨"SW25", 588, "歧伯曰：「經虛絡滿者，尺熱，脈口寒濇也。此春夏死，秋冬生也。」"⟩,
      ⟨"SW25", 592, "歧伯曰：「脈氣上虛，尺虛是謂重虛。」"⟩]
    premises := ["邪盛与精夺为两个独立触发条件，重虚须两处俱虚。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "已见邪盛可得实，已见精夺可得虚。空记录不能决定实或虚，漏尺虚不能得重虚，省时令不能判秋冬逆。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``full, ``empty, ``heavy, ``season]
    data := examples },
  { id := "SW25.where"
    question := "月满、寸口和备候各限定了什么？"
    evidence := [⟨"SW25", 535, "歧伯曰：「凡刺之真，必先治神。五藏已定，九候已備，後乃存鍼。眾脈不見，眾凶弗聞，外內相得，無以形先。可玩往來，乃施於人。"⟩,
      ⟨"SW25", 538, "歧伯曰：「刺虛者，須其實。刺實者，須其虛。經氣已至，慎守勿失。深淺在志，遠近若一，如臨深淵，手如握虎，神無營於眾物。」"⟩,
      ⟨"SW25", 546, "是故天溫日明，則人血淖液而衛氣浮，故血易寫，氣易行。天寒日陰，則人血凝泣而衛氣沉。月始生，則血氣始精，衛氣始行。月郭滿，則血氣實，肌肉堅。月郭空，則肌肉減，經絡虛，衛氣去，形獨居。是以因天時而調血氣也。是以天寒無刺，天溫無疑。月生無寫，月滿無補，月郭空無治，是謂得時而調之。因天之序，盛虛之時，移光定位，正立而待之。"⟩,
      ⟨"SW25", 547, "故日月生而寫，是謂藏虛。月滿而補，血氣揚溢，絡有留血，命曰重實。月郭空而治，是謂亂經。陰陽相錯，真邪不別，沉以留止，外虛內亂，淫邪乃起。」"⟩,
      ⟨"SW25", 564, "其至寸口，中手也，時大時小，大則邪至，小則平"⟩]
    premises := ["月满无补作禁令，月满而补另有行为前提。寸口语句限定在邪入脉段。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "月满本身不推出重实。省去寸口或五脏已定，原有相应结论也不再由表推出。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``moon, ``spot, ``prepare]
    data := examples }]

end MedicalHarness.Studies.SW25

