import MedicalHarness.Research
import MedicalHarness.Studies.SWCore

namespace MedicalHarness.Studies.SW50
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.SWCore

def rules : List Rule := [
  ⟨1042, [⟨.action, "刺毫毛腠理"⟩], ⟨.ban, "伤皮"⟩⟩,
  ⟨1042, [⟨.action, "刺皮"⟩], ⟨.ban, "伤肉"⟩⟩,
  ⟨1042, [⟨.action, "刺肉"⟩], ⟨.ban, "伤脉"⟩⟩,
  ⟨1042, [⟨.action, "刺脉"⟩], ⟨.ban, "伤筋"⟩⟩,
  ⟨1042, [⟨.action, "刺筋"⟩], ⟨.ban, "伤骨"⟩⟩,
  ⟨1042, [⟨.action, "刺骨"⟩], ⟨.ban, "伤髓"⟩⟩,
  ⟨1042, [⟨.event, "皮伤"⟩], ⟨.effect, "内动肺"⟩⟩,
  ⟨1042, [⟨.event, "肉伤"⟩], ⟨.effect, "内动脾"⟩⟩,
  ⟨1042, [⟨.event, "脉伤"⟩], ⟨.effect, "内动心"⟩⟩,
  ⟨1042, [⟨.event, "筋伤"⟩], ⟨.effect, "内动肝"⟩⟩,
  ⟨1042, [⟨.event, "骨伤"⟩], ⟨.effect, "内动肾"⟩⟩,
  ⟨1049, [⟨.context, "刺齐论刺肉无伤脉"⟩], ⟨.relation, "至脉而去不及肉"⟩⟩,
  ⟨1049, [⟨.context, "刺齐论刺肉无伤筋"⟩], ⟨.relation, "过肉中筋"⟩⟩,
  ⟨1058, [⟨.context, "大醉"⟩], ⟨.ban, "刺"⟩⟩,
  ⟨1058, [⟨.context, "大怒"⟩], ⟨.ban, "刺"⟩⟩,
  ⟨1058, [⟨.context, "大劳"⟩], ⟨.ban, "刺"⟩⟩,
  ⟨1058, [⟨.context, "新饱"⟩], ⟨.ban, "刺"⟩⟩,
  ⟨1058, [⟨.context, "大饥"⟩], ⟨.ban, "刺"⟩⟩,
  ⟨1058, [⟨.context, "大渴"⟩], ⟨.ban, "刺"⟩⟩,
  ⟨1058, [⟨.context, "大惊"⟩], ⟨.ban, "刺"⟩⟩,
  ⟨1058, [⟨.context, "大醉"⟩, ⟨.event, "刺"⟩], ⟨.effect, "气乱"⟩⟩,
  ⟨1058, [⟨.context, "大怒"⟩, ⟨.event, "刺"⟩], ⟨.effect, "气逆"⟩⟩,
  ⟨1065, [⟨.degree, "气实"⟩, ⟨.sign, "形实"⟩], ⟨.kind, "常"⟩⟩,
  ⟨1065, [⟨.degree, "气虚"⟩, ⟨.sign, "形虚"⟩], ⟨.kind, "常"⟩⟩,
  ⟨1073, [⟨.context, "刺虚则实之"⟩], ⟨.relation, "针下热"⟩⟩,
  ⟨1073, [⟨.context, "满而泄之"⟩], ⟨.relation, "针下寒"⟩⟩,
  ⟨1086, [⟨.site, "筋"⟩, ⟨.sign, "筋挛节痛不可行"⟩], ⟨.title, "筋痹"⟩⟩,
  ⟨1086, [⟨.site, "肌肤"⟩, ⟨.sign, "肌肤尽痛"⟩], ⟨.title, "肌痹"⟩⟩]

theorem injury :
    (∀ m, Valid rules [⟨.event, "皮伤"⟩] m → m ⟨.effect, "内动肺"⟩) ∧
    OpenAt rules [⟨.action, "刺毫毛腠理"⟩] ⟨.effect, "内动肺"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem ban :
    (∀ m, Valid rules [⟨.context, "大醉"⟩] m → m ⟨.ban, "刺"⟩) ∧
    OpenAt rules [⟨.context, "大醉"⟩] ⟨.event, "刺"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem aftermath :
    (∀ m, Valid rules [⟨.context, "大怒"⟩, ⟨.event, "刺"⟩] m → m ⟨.effect, "气逆"⟩) ∧
    OpenAt rules [⟨.context, "大怒"⟩] ⟨.effect, "气逆"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem depth :
    (∀ m, Valid rules [⟨.context, "刺齐论刺肉无伤筋"⟩] m → m ⟨.relation, "过肉中筋"⟩) ∧
    OpenAt rules [⟨.context, "刺齐论刺肉无伤脉"⟩] ⟨.relation, "过肉中筋"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem norm :
    (∀ m, Valid rules [⟨.degree, "气实"⟩, ⟨.sign, "形实"⟩] m → m ⟨.kind, "常"⟩) ∧
    OpenAt rules [⟨.degree, "气实"⟩] ⟨.kind, "常"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem explain :
    (∀ m, Valid rules [⟨.context, "满而泄之"⟩] m → m ⟨.relation, "针下寒"⟩) ∧
    OpenAt rules [⟨.context, "刺虚则实之"⟩] ⟨.relation, "针下寒"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem site :
    (∀ m, Valid rules [⟨.site, "筋"⟩, ⟨.sign, "筋挛节痛不可行"⟩] m → m ⟨.title, "筋痹"⟩) ∧
    OpenAt rules [⟨.site, "肌肤"⟩, ⟨.sign, "筋挛节痛不可行"⟩] ⟨.title, "筋痹"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

def examples := records rules [
  [⟨.event, "皮伤"⟩],
  [⟨.action, "刺毫毛腠理"⟩],
  [⟨.context, "大醉"⟩],
  [⟨.context, "大怒"⟩, ⟨.event, "刺"⟩],
  [⟨.context, "大怒"⟩],
  [⟨.context, "刺齐论刺肉无伤筋"⟩],
  [⟨.context, "刺齐论刺肉无伤脉"⟩],
  [⟨.degree, "气实"⟩, ⟨.sign, "形实"⟩],
  [⟨.degree, "气实"⟩],
  [⟨.context, "满而泄之"⟩],
  [⟨.context, "刺虚则实之"⟩],
  [⟨.site, "筋"⟩, ⟨.sign, "筋挛节痛不可行"⟩],
  [⟨.site, "肌肤"⟩, ⟨.sign, "筋挛节痛不可行"⟩]]

def findings : List Finding := [
  { id := "SW50.ban"
    question := "有禁令是否就意味着已发生、且后果已见？"
    evidence := [⟨"SW50", 1042, "是故刺毫毛腠理，無傷皮，皮傷則內動肺，肺動則秋病溫瘧，泝泝然寒慄。刺皮無傷肉，肉傷則內動脾，脾動則七十二日，四季之月，病腹脹，煩，不嗜食。刺肉無傷脈，脈傷則內動心，心動則夏病心痛。刺脈無傷筋，筋傷則內動肝，肝動則春病熱而筋弛。刺筋無傷骨，骨傷則內動腎，腎動則冬病脹腰痛。刺骨無傷髓，髓傷則銷鑠，䯒酸，體解㑊然，不去矣。"⟩,
      ⟨"SW50", 1047, "歧伯對曰：「刺骨者無傷筋，刺筋者無傷肉，刺肉者無傷脈，刺脈者無傷皮，刺皮者無傷肉，刺肉者無傷筋，刺筋者無傷骨。」"⟩,
      ⟨"SW50", 1049, "歧伯曰：「刺骨無傷筋者，鍼至筋而去，不及骨也。刺筋無傷肉者，至肉而去，不及筋也。刺肉無傷脈者，至脈而去，不及肉也。刺脈無傷皮者，至皮而去，不及脈也。所謂刺皮無傷肉者，病在皮中，鍼入皮中無傷肉也。刺肉無傷筋者，過肉中筋也。刺筋無傷骨者，過筋中骨也。此之謂反也。」"⟩,
      ⟨"SW50", 1058, "無刺大醉，令人氣亂。無刺大怒，令人氣逆。無刺大勞人。無刺新飽人。無刺大饑人。無刺大渴人。無刺大驚人。"⟩]
    premises := ["令气乱与令气逆均按违反相应禁令后所述的后果读。刺齐论区分不及与过。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "大醉可得禁刺，是否已刺仍不确定。大怒若未载刺也不能断定气逆。刺毫毛腠理与皮伤须分开。"
    status := .insufficient
    proofs := [``SWCore.coherent, ``SWCore.entails, ``ban, ``aftermath, ``depth, ``injury]
    data := examples },
  { id := "SW50.relations"
    question := "常、针解和痹名能否省去各自的搭配？"
    evidence := [⟨"SW50", 1065, "歧伯對曰：「氣實形實，氣虛形虛，此其常也，反此者病。穀盛氣盛，穀虛氣虛，此其常也，反此者病。脈實血實，脈虛血虛，此其常也，反此者病。」"⟩,
      ⟨"SW50", 1073, "歧伯對曰：「刺虛則實之者，鍼下熱也，氣實乃熱也。滿而泄之者，鍼下寒也，氣虛乃寒也。菀陳則除之者，出惡血也。邪勝則虛之者，出鍼勿按。徐而疾，則實者徐出鍼，而疾按之。疾而徐，則虛者疾出鍼，而徐按之。言實與虛者，寒溫，氣多少也。若無若有者，疾不可知也。察後與先者，知病先後也。為虛與實者，工勿失其法。若得若失者，離其法也。"⟩,
      ⟨"SW50", 1086, "病在筋，筋攣節痛不可以行，名曰筋痹。刺筋上為故，刺分肉間，不可中骨也。病起筋炅，病已止。病在肌膚，肌膚盡痛，名曰肌痹。傷於寒濕，刺大分小分，多發鍼而深之，以熱為故。無傷筋骨，傷筋骨，癰發，若變諸分盡熱，病已止。病在骨，骨重不可舉，骨髓酸痛，寒氣至，名曰骨痹。深者，刺無傷脈肉為故，其道大分小分，骨熱病已止。病在諸陽脈，且寒且熱，諸分且寒且熱，名曰狂。刺之虛脈，視分盡熱，病已止。病初發，歲一發不治，月一發不治，月四五發，名曰癲病，刺諸分諸脈，其無寒者，以鍼調之，病止。病風，且寒且熱，炅汗出，一日數過，先刺諸分理絡脈，汗出且寒且熱，三日一刺，百日而已。病大風，骨節重，鬚眉墮，名曰大風。刺肌肉為故，汗出百日。刺骨髓，汗出百日。凡二百日，鬚眉生而止鍼。"⟩]
    premises := ["气形配对、释句、病位分别登记。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "仅气实不定形气相应。刺虚则实之与满而泄之的解释各异，换病位也不能保留筋痹的判据。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``norm, ``explain, ``site]
    data := examples }]

end MedicalHarness.Studies.SW50

