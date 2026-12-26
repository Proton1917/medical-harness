import MedicalHarness.Studies.SWMoreCore

namespace MedicalHarness.Studies.SWMore79
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.SWCore
open MedicalHarness.Studies.SWMoreCore

def leadRules : List Rule := [
  ⟨2050, [⟨.subject, "三阳"⟩], ⟨.role, "经"⟩⟩,
  ⟨2050, [⟨.subject, "三阳"⟩], ⟨.relation, "表"⟩⟩,
  ⟨2050, [⟨.subject, "二阳"⟩], ⟨.role, "维"⟩⟩,
  ⟨2050, [⟨.subject, "一阳"⟩], ⟨.role, "游部"⟩⟩,
  ⟨2050, [⟨.subject, "二阴"⟩], ⟨.relation, "里"⟩⟩,
  ⟨2053, [⟨.subject, "二阴"⟩, ⟨.context, "至肺"⟩], ⟨.relation, "归膀胱"⟩⟩,
  ⟨2053, [⟨.subject, "二阴"⟩, ⟨.context, "至肺"⟩], ⟨.relation, "外连脾胃"⟩⟩,
  ⟨2053, [⟨.subject, "一阴"⟩, ⟨.context, "独至经绝"⟩], ⟨.effect, "气浮不鼓"⟩⟩,
  ⟨2053, [⟨.subject, "一阴"⟩, ⟨.context, "独至经绝"⟩], ⟨.effect, "钩滑"⟩⟩,
  ⟨2053, [⟨.stage, "先至"⟩], ⟨.role, "主"⟩⟩,
  ⟨2053, [⟨.stage, "后至"⟩], ⟨.role, "客"⟩⟩,
  ⟨2055, [⟨.subject, "三阳"⟩], ⟨.analogy, "父"⟩⟩,
  ⟨2055, [⟨.subject, "二阳"⟩], ⟨.role, "卫"⟩⟩,
  ⟨2055, [⟨.subject, "一阳"⟩], ⟨.role, "纪"⟩⟩,
  ⟨2055, [⟨.subject, "三阴"⟩], ⟨.analogy, "母"⟩⟩,
  ⟨2055, [⟨.subject, "二阴"⟩], ⟨.analogy, "雌"⟩⟩,
  ⟨2055, [⟨.subject, "一阴"⟩], ⟨.role, "独使"⟩⟩,
  ⟨2062, [⟨.time, "春三月"⟩, ⟨.context, "病"⟩, ⟨.context, "阴阳皆绝"⟩], ⟨.expected, "期草干"⟩⟩,
  ⟨2062, [⟨.time, "夏三月"⟩, ⟨.context, "病"⟩, ⟨.context, "至阴"⟩], ⟨.expected, "不逾十日"⟩⟩,
  ⟨2062, [⟨.time, "秋三月"⟩, ⟨.context, "病"⟩, ⟨.context, "三阳俱起"⟩], ⟨.expected, "不治自已"⟩⟩,
  ⟨2066, [⟨.subject, "阳"⟩], ⟨.relation, "从左"⟩⟩,
  ⟨2066, [⟨.subject, "阴"⟩], ⟨.relation, "从右"⟩⟩,
  ⟨2066, [⟨.group, "老"⟩], ⟨.relation, "从上"⟩⟩,
  ⟨2066, [⟨.group, "少"⟩], ⟨.relation, "从下"⟩⟩,
  ⟨2071, [⟨.context, "受师不卒"⟩, ⟨.context, "使术不明"⟩, ⟨.context, "不察逆从"⟩], ⟨.title, "妄行"⟩⟩,
  ⟨2071, [⟨.context, "阴阳并交"⟩], ⟨.before, "阳气至"⟩⟩,
  ⟨2071, [⟨.context, "阴阳并交"⟩], ⟨.after, "阴气至"⟩⟩,
  ⟨2072, [⟨.context, "知左不知右"⟩], ⟨.effect, "治不久"⟩⟩,
  ⟨2072, [⟨.context, "知右不知左"⟩], ⟨.effect, "治不久"⟩⟩,
  ⟨2072, [⟨.context, "知上不知下"⟩], ⟨.effect, "治不久"⟩⟩,
  ⟨2072, [⟨.context, "知先不知后"⟩], ⟨.effect, "治不久"⟩⟩]

theorem leadRows : Supports leadRules := everyRow _

theorem leadTest1 : Test leadRules
    [⟨.stage, "先至"⟩]
    [⟨.stage, "后至"⟩] ⟨.role, "主"⟩ :=
  test (by decide) (by decide)

theorem leadTest2 : Test leadRules
    [⟨.subject, "二阳"⟩]
    [⟨.subject, "一阳"⟩] ⟨.role, "维"⟩ :=
  test (by decide) (by decide)

theorem leadTest3 : Test leadRules
    [⟨.subject, "二阳"⟩]
    [⟨.subject, "一阳"⟩] ⟨.role, "卫"⟩ :=
  test (by decide) (by decide)

theorem leadTest4 : Test leadRules
    [⟨.context, "阴阳并交"⟩]
    [⟨.stage, "先至"⟩] ⟨.before, "阳气至"⟩ :=
  test (by decide) (by decide)

def griefRules : List Rule := [
  ⟨2083, [⟨.subject, "心"⟩], ⟨.relation, "五脏专精"⟩⟩,
  ⟨2083, [⟨.subject, "心"⟩], ⟨.relation, "窍目"⟩⟩,
  ⟨2083, [⟨.context, "悲哀"⟩], ⟨.effect, "泣下"⟩⟩,
  ⟨2083, [⟨.subject, "积水"⟩], ⟨.kind, "至阴"⟩⟩,
  ⟨2083, [⟨.subject, "至阴"⟩], ⟨.relation, "肾之精"⟩⟩,
  ⟨2083, [⟨.subject, "天水之精"⟩], ⟨.title, "志"⟩⟩,
  ⟨2083, [⟨.subject, "火之精"⟩], ⟨.title, "神"⟩⟩,
  ⟨2083, [⟨.context, "水火相感"⟩, ⟨.context, "神志俱悲"⟩], ⟨.effect, "目水生"⟩⟩,
  ⟨2083, [⟨.context, "谚语"⟩, ⟨.context, "心悲"⟩], ⟨.title, "志悲"⟩⟩]

theorem griefRows : Supports griefRules := everyRow _

theorem griefTest1 : Test griefRules
    [⟨.context, "水火相感"⟩, ⟨.context, "神志俱悲"⟩]
    [⟨.context, "水火相感"⟩] ⟨.effect, "目水生"⟩ :=
  test (by decide) (by decide)

theorem griefTest2 : Test griefRules
    [⟨.subject, "天水之精"⟩]
    [⟨.subject, "火之精"⟩] ⟨.title, "志"⟩ :=
  test (by decide) (by decide)

def findings : List Finding := [
  { id := "SW79.lead"
    question := "先至与后至、脉类比拟和阴阳并交的先后能否互代？"
    premises := ["主客限六脉先后，父母等只作比拟。知此不知彼的列举分项读。问短期前的沉默不当作否认。",
      "各条按列出的对象与条件单向读取。未载的判断不作否定，不跨表递推。"]
    evidence := [⟨"SW79", 2049, "雷公致齋七日，旦復侍坐。"⟩,
      ⟨"SW79", 2050, "帝曰：「三陽為經，二陽為維，一陽為游部。此知五藏終始。三陽為表，二陰為裏。一陰至絕作朔晦，卻具合以正其理。」"⟩,
      ⟨"SW79", 2051, "雷公曰：「受業未能明。」"⟩,
      ⟨"SW79", 2053, "三陰者，六經之所主也，交於太陰，伏鼓不浮，上空志心。二陰至肺，其氣歸膀胱，外連脾胃。一陰獨至經絕，氣浮不鼓，鉤而滑。此六脈者，乍陰乍陽，交屬相并，繆通五藏，合於陰陽。先至為主，後至為客。」"⟩,
      ⟨"SW79", 2054, "雷公曰：「臣悉盡意受傳《經脈》，頌得《從容》之道，以合《從容》，不知陰陽，不知雌雄。」"⟩,
      ⟨"SW79", 2055, "帝曰：「三陽為父。二陽為衛。一陽為紀。三陰為母。二陰為雌。一陰為獨使。"⟩,
      ⟨"SW79", 2058, "雷公曰：「請問短期？」黃帝不應。"⟩,
      ⟨"SW79", 2059, "雷公復問，黃帝曰：「在經論中。」"⟩,
      ⟨"SW79", 2060, "雷公曰：「請聞短期？」"⟩,
      ⟨"SW79", 2062, "春三月之病，曰陽殺，陰陽皆絕，期在草乾。夏三月之病，至陰，不過十日，陰陽交，期在溓水。秋三月之病，三陽俱起，不治自已，陰陽交合者，立不能坐，坐不能起。三陽獨至，期在石水。二陰獨至，期在盛水。」"⟩,
      ⟨"SW79", 2066, "雷公請問：「氣之多少？何者為逆？何者為從？」黃帝答曰：「陽從左，陰從右。老從上，少從下。是以春夏歸陽為生，歸秋冬為死。反之，則歸秋冬為生。是以氣多少逆，皆為厥。」"⟩,
      ⟨"SW79", 2067, "問曰：「有餘者厥耶？」"⟩,
      ⟨"SW79", 2071, "診有十度，度人脈、度藏、度肉、度筋、度俞度。陰陽氣盡，人病自具。脈動無常，散陰頗陽，脈脫不具，診無常行，診必上下，度民君卿。受師不卒，使術不明，不察逆從，是為妄行。持雌失雄，棄陰附陽，不知并合，診故不明。傳之後世，反論自章。至陰虛，天氣絕。至陽盛，地氣不足。陰陽並交，至人之所行。陰陽並交者，陽氣先至，陰氣後至。"⟩,
      ⟨"SW79", 2072, "是以聖人持診之道，先後陰陽而持之《奇恆》之勢，乃《六十首》，診合微之事，追陰陽之變，章五中之情，其中之論，取虛實之要，定五度之事，知此乃足以診。是以切陰不得陽，診消亡得。陽不得陰守，學不湛。知左不知右，知右不知左，知上不知下，知先不知後，故治不久。知醜知善，知病知不病，知高知下，知坐知起，知行知止，用之有紀，診道乃具，萬世不殆。起所有餘，知所不足。度事上下，脈事因格。"⟩]
    status := .proved
    result := "二阳可称维又称卫，表述各存。仅凭先至得主，后至得客。阴阳并交明列阳先阴后。"
    proofs := [``SWCore.coherent, ``leadRows, ``leadTest1, ``leadTest2, ``leadTest3, ``leadTest4]
    data := describe leadRules [
      [⟨.stage, "先至"⟩],
      [⟨.stage, "后至"⟩],
      [⟨.subject, "二阳"⟩],
      [⟨.subject, "一阳"⟩],
      [⟨.context, "阴阳并交"⟩]] [
      (2049,"雷公斋七日为叙事时长。"),
      (2051,"雷公自述未明。"),
      (2054,"雷公自述阴阳雌雄不知。"),
      (2058,"雷公问短期，黄帝不应。"),
      (2059,"复问指向经论。"),
      (2060,"再问短期。"),
      (2067,"问有余为厥。"),
      (2071,"诊有十度与列举条目的分合另考。")] },
  { id := "SW79.grief"
    question := "心与目、水与火、神志俱悲在泣下解释中分别起什么作用？"
    premises := ["心悲名曰志悲为所引谚语，仅此语境保存，不跨篇互换心与志。",
      "各条按列出的对象与条件单向读取。未载的判断不作否定，不跨表递推。"]
    evidence := [⟨"SW79", 2077, "黃帝在明堂，雷公請曰：「臣授業傳之行教，以經論《從容》，形法陰陽，刺灸湯藥，所滋行治，有賢不肖，未必能十全。若先言悲哀喜怒，燥濕寒暑，陰陽婦女，請問其所以然者？卑賤富貴，人之形體，所從群下，通使臨事，以適道術，謹聞命矣。請問有毚愚仆漏之問，不在經者，欲聞其狀。」"⟩,
      ⟨"SW79", 2078, "帝曰：「大矣。」"⟩,
      ⟨"SW79", 2080, "帝曰：「在經有也。」"⟩,
      ⟨"SW79", 2081, "復問：「不知水所從生，涕所從出也。」"⟩,
      ⟨"SW79", 2082, "帝曰：「若問此者，無益於治也。工之所知，道之所生也。"⟩,
      ⟨"SW79", 2083, "「夫心者，五藏之專精也。目者，其竅也。華色者，其榮也。是以人有德也，則氣和於目。有亡憂，知於色。是以悲哀則泣下，泣下水所由生，水宗者，積水也。積水者，至陰也。至陰者，腎之精也。宗精之水，所以不出者，是精持之也。輔之裹之，故水不行也。天水之精為志，火之精為神，水火相感，神志俱悲，是以目之水生也。故諺言曰：「心悲名曰志悲。」志與心精共湊於目也。"⟩]
    status := .proved
    result := "水之精与火之精分志和神。水火相感兼神志俱悲可用于解释目水生，缺后者不凭同一句成立。"
    proofs := [``SWCore.coherent, ``griefRows, ``griefTest1, ``griefTest2]
    data := describe griefRules [
      [⟨.context, "水火相感"⟩, ⟨.context, "神志俱悲"⟩],
      [⟨.context, "水火相感"⟩],
      [⟨.subject, "天水之精"⟩],
      [⟨.subject, "火之精"⟩]] [
      (2077,"雷公问经外之事。"),
      (2078,"帝答大矣。"),
      (2080,"帝答在经有也。"),
      (2081,"复问水涕所从。"),
      (2082,"问治价值的评语。")] }]

end MedicalHarness.Studies.SWMore79

