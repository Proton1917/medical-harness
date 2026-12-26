import MedicalHarness.Research
import MedicalHarness.Studies.SWCore

namespace MedicalHarness.Studies.SW63
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.SWCore

def rules : List Rule := [
  ⟨1280, [⟨.context, "邪客经"⟩, ⟨.side, "左盛"⟩], ⟨.sign, "右病"⟩⟩,
  ⟨1280, [⟨.context, "邪客经"⟩, ⟨.side, "右盛"⟩], ⟨.sign, "左病"⟩⟩,
  ⟨1280, [⟨.context, "邪客经"⟩, ⟨.sign, "左痛未已"⟩, ⟨.sign, "右脉先病"⟩], ⟨.advice, "巨刺"⟩⟩,
  ⟨1282, [⟨.context, "足少阴络"⟩, ⟨.context, "不已"⟩, ⟨.side, "左"⟩], ⟨.advice, "取右"⟩⟩,
  ⟨1282, [⟨.context, "足少阴络"⟩, ⟨.context, "不已"⟩, ⟨.side, "右"⟩], ⟨.advice, "取左"⟩⟩,
  ⟨1306, [⟨.time, "春"⟩], ⟨.site, "经脉"⟩⟩,
  ⟨1306, [⟨.time, "夏"⟩], ⟨.site, "孙络"⟩⟩,
  ⟨1306, [⟨.time, "长夏"⟩], ⟨.site, "肌肉"⟩⟩,
  ⟨1306, [⟨.time, "秋"⟩], ⟨.site, "皮肤"⟩⟩,
  ⟨1306, [⟨.time, "冬"⟩], ⟨.site, "骨髓"⟩⟩,
  ⟨1310, [⟨.time, "春"⟩, ⟨.action, "刺络脉"⟩], ⟨.effect, "少气"⟩⟩,
  ⟨1310, [⟨.time, "春"⟩, ⟨.action, "刺肌肉"⟩], ⟨.effect, "上气"⟩⟩,
  ⟨1310, [⟨.time, "春"⟩, ⟨.action, "刺筋骨"⟩], ⟨.effect, "腹胀"⟩⟩,
  ⟨1310, [⟨.time, "夏"⟩, ⟨.action, "刺经脉"⟩], ⟨.effect, "解㑊"⟩⟩,
  ⟨1310, [⟨.time, "夏"⟩, ⟨.action, "刺肌肉"⟩], ⟨.effect, "善恐"⟩⟩,
  ⟨1310, [⟨.time, "夏"⟩, ⟨.action, "刺筋骨"⟩], ⟨.effect, "善怒"⟩⟩,
  ⟨1311, [⟨.time, "秋"⟩, ⟨.action, "刺经脉"⟩], ⟨.effect, "善忘"⟩⟩,
  ⟨1311, [⟨.time, "秋"⟩, ⟨.action, "刺络脉"⟩], ⟨.effect, "卧不欲动"⟩⟩,
  ⟨1311, [⟨.time, "秋"⟩, ⟨.action, "刺筋骨"⟩], ⟨.effect, "寒栗"⟩⟩,
  ⟨1311, [⟨.time, "冬"⟩, ⟨.action, "刺经脉"⟩], ⟨.effect, "目不明"⟩⟩,
  ⟨1311, [⟨.time, "冬"⟩, ⟨.action, "刺络脉"⟩], ⟨.effect, "留为大痹"⟩⟩,
  ⟨1311, [⟨.time, "冬"⟩, ⟨.action, "刺肌肉"⟩], ⟨.effect, "善忘"⟩⟩]

theorem side :
    (∀ m, Valid rules [⟨.context, "足少阴络"⟩, ⟨.context, "不已"⟩, ⟨.side, "左"⟩] m → m ⟨.advice, "取右"⟩) ∧
    OpenAt rules [⟨.context, "足少阴络"⟩, ⟨.context, "不已"⟩, ⟨.side, "右"⟩] ⟨.advice, "取右"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem early :
    (∀ m, Valid rules [⟨.context, "足少阴络"⟩, ⟨.context, "不已"⟩, ⟨.side, "左"⟩] m → m ⟨.advice, "取右"⟩) ∧
    OpenAt rules [⟨.context, "足少阴络"⟩, ⟨.side, "左"⟩] ⟨.advice, "取右"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem level :
    (∀ m, Valid rules [⟨.context, "邪客经"⟩, ⟨.sign, "左痛未已"⟩, ⟨.sign, "右脉先病"⟩] m → m ⟨.advice, "巨刺"⟩) ∧
    OpenAt rules [⟨.context, "邪客络"⟩, ⟨.sign, "左痛未已"⟩, ⟨.sign, "右脉先病"⟩] ⟨.advice, "巨刺"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem season :
    (∀ m, Valid rules [⟨.time, "春"⟩, ⟨.action, "刺肌肉"⟩] m → m ⟨.effect, "上气"⟩) ∧
    OpenAt rules [⟨.time, "夏"⟩, ⟨.action, "刺肌肉"⟩] ⟨.effect, "上气"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem autumn :
    (∀ m, Valid rules [⟨.time, "秋"⟩, ⟨.action, "刺经脉"⟩] m → m ⟨.effect, "善忘"⟩) ∧
    OpenAt rules [⟨.time, "冬"⟩, ⟨.action, "刺经脉"⟩] ⟨.effect, "善忘"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem tissue :
    (∀ m, Valid rules [⟨.time, "冬"⟩, ⟨.action, "刺肌肉"⟩] m → m ⟨.effect, "善忘"⟩) ∧
    OpenAt rules [⟨.time, "冬"⟩, ⟨.action, "刺络脉"⟩] ⟨.effect, "善忘"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

def examples := records rules [
  [⟨.context, "足少阴络"⟩, ⟨.context, "不已"⟩, ⟨.side, "左"⟩],
  [⟨.context, "足少阴络"⟩, ⟨.context, "不已"⟩, ⟨.side, "右"⟩],
  [⟨.context, "足少阴络"⟩, ⟨.side, "左"⟩],
  [⟨.context, "邪客经"⟩, ⟨.sign, "左痛未已"⟩, ⟨.sign, "右脉先病"⟩],
  [⟨.context, "邪客络"⟩, ⟨.sign, "左痛未已"⟩, ⟨.sign, "右脉先病"⟩],
  [⟨.time, "春"⟩, ⟨.action, "刺肌肉"⟩],
  [⟨.time, "夏"⟩, ⟨.action, "刺肌肉"⟩],
  [⟨.time, "秋"⟩, ⟨.action, "刺经脉"⟩],
  [⟨.time, "冬"⟩, ⟨.action, "刺经脉"⟩],
  [⟨.time, "冬"⟩, ⟨.action, "刺肌肉"⟩],
  [⟨.time, "冬"⟩, ⟨.action, "刺络脉"⟩]]

def findings : List Finding := [
  { id := "SW63.side"
    question := "交叉取侧与巨刺是否仅看左右？"
    evidence := [⟨"SW63", 1279, "帝曰：「願聞繆刺，以左取右，以右取左，奈何？其與巨刺何以別之？」"⟩,
      ⟨"SW63", 1280, "歧伯曰：「邪客於經，左盛則右病，右盛則左病，亦有移易者。左痛未已而右脈先病，如此者必巨刺之，必中其經，非絡脈也。故絡病者，其痛與經脈繆處，故命曰繆刺。」"⟩,
      ⟨"SW63", 1282, "歧伯曰：「邪客於足少陰之絡，令人卒心痛、暴脹、胸脇支滿。無積者，刺然骨之前出血，如食頃而已。不已，左取右，右取左。病新發者，取五日已。"⟩]
    premises := ["足少阴络句把不已承接至取侧。巨刺按经病而非络病。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "换侧即换所取，漏不已或用络病替代经病，原项分别失据。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``side, ``early, ``level]
    data := examples },
  { id := "SW63.season"
    question := "同一层次换时令或同一时令换层次，后果能否保持？"
    evidence := [⟨"SW63", 1306, "是故春氣在經脈，夏氣在孫絡，長夏氣在肌肉，秋氣在皮膚，冬氣在骨髓中。"⟩,
      ⟨"SW63", 1308, "歧伯曰：「春者，天氣始開，地氣始泄，凍解冰釋，水行經通，故人氣在脈。夏者，經滿氣溢入，孫絡受血，皮膚充實。長夏者，經絡皆盛，內溢肌中。秋者，天氣始收，腠理閉塞，皮膚引急。冬者，蓋藏血氣在中，內著骨髓，通於五藏。是故邪氣者，常隨四時之氣血而入客也，至其變化不可為度，然必從其經氣，辟除其邪，除其邪，則亂氣不生。」"⟩,
      ⟨"SW63", 1310, "歧伯曰：「春刺絡脈，血氣外溢，令人少氣。春刺肌肉，血氣環逆，令人上氣。春刺筋骨，血氣內著，令人腹脹。夏刺經脈，血氣乃竭，令人解㑊。夏刺肌肉，血氣內卻，令人善恐。夏刺筋骨，血氣上逆，令人善怒。"⟩,
      ⟨"SW63", 1311, "秋刺經脈，血氣上逆，令人善忘。秋刺絡脈，氣不外行。令人臥不欲動。秋刺筋骨，血氣內散，令人寒慄。冬刺經脈，血氣皆脫，令人目不明。冬刺絡脈，內氣外泄，留為大痹。冬刺肌肉，陽氣竭絕，令人善忘。凡此四時刺者，大逆之病，不可不從也，反之則生亂，氣相淫病焉。故刺不知四時之經，病之所生，以從為逆，正氣內亂與精相薄，必審九候，正氣不亂，精氣不轉。」"⟩]
    premises := ["气所在和误刺后的叙述分别列项。长夏只依明列气位，不加误刺分支。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "春夏同刺肌肉分别记上气、善恐。秋经脉与冬肌肉虽同记善忘，分别单换其时或其层后不再成立。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``season, ``autumn, ``tissue]
    data := examples }]

end MedicalHarness.Studies.SW63

