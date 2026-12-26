import MedicalHarness.Studies.SWMoreCore

namespace MedicalHarness.Studies.SWMore03
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.SWCore
open MedicalHarness.Studies.SWMoreCore

def yinYangRules : List Rule := [
  ⟨60, [⟨.context, "数犯通天之序"⟩], ⟨.effect, "邪气伤人"⟩⟩,
  ⟨61, [⟨.context, "苍天清净"⟩], ⟨.effect, "志意治"⟩⟩,
  ⟨61, [⟨.event, "顺之"⟩], ⟨.effect, "阳气固"⟩⟩,
  ⟨61, [⟨.context, "失之"⟩], ⟨.effect, "内闭九窍"⟩⟩,
  ⟨61, [⟨.context, "失之"⟩], ⟨.effect, "外壅肌肉"⟩⟩,
  ⟨61, [⟨.context, "失之"⟩], ⟨.effect, "卫气散解"⟩⟩,
  ⟨62, [⟨.subject, "阳气"⟩], ⟨.analogy, "天与日"⟩⟩,
  ⟨62, [⟨.subject, "阳气"⟩], ⟨.function, "卫外"⟩⟩,
  ⟨62, [⟨.context, "因暑"⟩, ⟨.sign, "汗烦"⟩], ⟨.effect, "喘喝"⟩⟩,
  ⟨62, [⟨.context, "因暑"⟩, ⟨.context, "静"⟩], ⟨.effect, "多言"⟩⟩,
  ⟨62, [⟨.context, "因湿"⟩], ⟨.effect, "首如裹"⟩⟩,
  ⟨62, [⟨.context, "湿热不攘"⟩], ⟨.effect, "大筋緛短"⟩⟩,
  ⟨62, [⟨.context, "湿热不攘"⟩], ⟨.effect, "小筋弛长"⟩⟩,
  ⟨62, [⟨.sign, "緛短"⟩], ⟨.effect, "拘"⟩⟩,
  ⟨62, [⟨.sign, "弛长"⟩], ⟨.effect, "痿"⟩⟩,
  ⟨62, [⟨.context, "因气"⟩], ⟨.effect, "肿"⟩⟩,
  ⟨63, [⟨.context, "烦劳"⟩, ⟨.context, "精绝"⟩, ⟨.context, "辟积于夏"⟩], ⟨.effect, "煎厥"⟩⟩,
  ⟨64, [⟨.event, "大怒"⟩], ⟨.effect, "形气绝"⟩⟩,
  ⟨64, [⟨.event, "大怒"⟩], ⟨.effect, "血菀于上"⟩⟩,
  ⟨64, [⟨.event, "大怒"⟩], ⟨.effect, "薄厥"⟩⟩,
  ⟨64, [⟨.event, "汗出"⟩, ⟨.sign, "偏沮"⟩], ⟨.effect, "偏枯"⟩⟩,
  ⟨64, [⟨.event, "汗出"⟩, ⟨.event, "见湿"⟩], ⟨.effect, "痤疿"⟩⟩,
  ⟨64, [⟨.context, "劳汗当风"⟩, ⟨.context, "寒薄"⟩], ⟨.effect, "皶"⟩⟩,
  ⟨64, [⟨.context, "劳汗当风"⟩, ⟨.context, "郁"⟩], ⟨.effect, "痤"⟩⟩,
  ⟨65, [⟨.subject, "阳气"⟩, ⟨.context, "精"⟩], ⟨.function, "养神"⟩⟩,
  ⟨65, [⟨.subject, "阳气"⟩, ⟨.context, "柔"⟩], ⟨.function, "养筋"⟩⟩,
  ⟨65, [⟨.context, "开阖不得"⟩, ⟨.context, "寒气从之"⟩], ⟨.effect, "大偻"⟩⟩,
  ⟨65, [⟨.context, "营气不从"⟩, ⟨.context, "逆于肉理"⟩], ⟨.effect, "痈肿"⟩⟩,
  ⟨65, [⟨.context, "魄汗未尽"⟩, ⟨.context, "形弱气烁"⟩, ⟨.context, "穴俞闭"⟩], ⟨.effect, "风疟"⟩⟩,
  ⟨66, [⟨.context, "清静"⟩], ⟨.effect, "肉腠闭拒"⟩⟩,
  ⟨66, [⟨.context, "清静"⟩, ⟨.context, "大风苛毒"⟩], ⟨.absence, "受害"⟩⟩,
  ⟨67, [⟨.context, "病久"⟩], ⟨.effect, "传化"⟩⟩,
  ⟨67, [⟨.context, "隔"⟩], ⟨.advice, "泻"⟩⟩,
  ⟨69, [⟨.context, "阴不胜阳"⟩], ⟨.effect, "脉流薄疾"⟩⟩,
  ⟨69, [⟨.context, "阳不胜阴"⟩], ⟨.effect, "五脏气争"⟩⟩,
  ⟨69, [⟨.context, "阳不胜阴"⟩], ⟨.effect, "九窍不通"⟩⟩,
  ⟨70, [⟨.context, "风客淫气"⟩], ⟨.effect, "精亡"⟩⟩,
  ⟨70, [⟨.context, "风客淫气"⟩], ⟨.effect, "邪伤肝"⟩⟩,
  ⟨70, [⟨.context, "风客淫气"⟩, ⟨.event, "饱食"⟩], ⟨.effect, "筋脉横解"⟩⟩,
  ⟨70, [⟨.context, "风客淫气"⟩, ⟨.event, "大饮"⟩], ⟨.effect, "气逆"⟩⟩,
  ⟨70, [⟨.context, "风客淫气"⟩, ⟨.event, "强力"⟩], ⟨.effect, "肾气伤"⟩⟩,
  ⟨71, [⟨.context, "阳强"⟩, ⟨.absence, "密"⟩], ⟨.effect, "阴气绝"⟩⟩,
  ⟨71, [⟨.context, "阴平"⟩, ⟨.context, "阳秘"⟩], ⟨.effect, "精神治"⟩⟩,
  ⟨71, [⟨.context, "阴阳离决"⟩], ⟨.effect, "精气绝"⟩⟩,
  ⟨72, [⟨.event, "春伤风"⟩, ⟨.context, "邪气留连"⟩], ⟨.effect, "洞泄"⟩⟩,
  ⟨72, [⟨.event, "夏伤暑"⟩], ⟨.expected, "秋痎疟"⟩⟩,
  ⟨72, [⟨.event, "秋伤湿"⟩], ⟨.effect, "上逆而咳"⟩⟩,
  ⟨72, [⟨.event, "秋伤湿"⟩], ⟨.effect, "痿厥"⟩⟩,
  ⟨73, [⟨.subject, "酸"⟩, ⟨.degree, "过"⟩], ⟨.effect, "肝气以津"⟩⟩,
  ⟨73, [⟨.subject, "酸"⟩, ⟨.degree, "过"⟩], ⟨.effect, "脾气乃绝"⟩⟩,
  ⟨73, [⟨.subject, "咸"⟩, ⟨.degree, "过"⟩], ⟨.effect, "大骨气劳"⟩⟩,
  ⟨73, [⟨.subject, "咸"⟩, ⟨.degree, "过"⟩], ⟨.effect, "短肌"⟩⟩,
  ⟨73, [⟨.subject, "咸"⟩, ⟨.degree, "过"⟩], ⟨.effect, "心气抑"⟩⟩,
  ⟨73, [⟨.subject, "甘"⟩, ⟨.degree, "过"⟩], ⟨.effect, "心气喘满"⟩⟩,
  ⟨73, [⟨.subject, "甘"⟩, ⟨.degree, "过"⟩], ⟨.effect, "色黑"⟩⟩,
  ⟨73, [⟨.subject, "甘"⟩, ⟨.degree, "过"⟩], ⟨.effect, "肾气不衡"⟩⟩,
  ⟨73, [⟨.subject, "苦"⟩, ⟨.degree, "过"⟩], ⟨.effect, "脾气不濡"⟩⟩,
  ⟨73, [⟨.subject, "苦"⟩, ⟨.degree, "过"⟩], ⟨.effect, "胃气乃厚"⟩⟩,
  ⟨73, [⟨.subject, "辛"⟩, ⟨.degree, "过"⟩], ⟨.effect, "筋脉沮弛"⟩⟩,
  ⟨73, [⟨.subject, "辛"⟩, ⟨.degree, "过"⟩], ⟨.effect, "精神乃央"⟩⟩]

theorem yinYangRows : Supports yinYangRules := everyRow _

theorem yinYangTest1 : Test yinYangRules
    [⟨.event, "汗出"⟩, ⟨.event, "见湿"⟩]
    [⟨.event, "汗出"⟩, ⟨.sign, "偏沮"⟩] ⟨.effect, "痤疿"⟩ :=
  test (by decide) (by decide)

theorem yinYangTest2 : Test yinYangRules
    [⟨.subject, "酸"⟩, ⟨.degree, "过"⟩]
    [⟨.subject, "酸"⟩] ⟨.effect, "脾气乃绝"⟩ :=
  test (by decide) (by decide)

theorem yinYangTest3 : Test yinYangRules
    [⟨.event, "春伤风"⟩, ⟨.context, "邪气留连"⟩]
    [⟨.event, "春伤风"⟩] ⟨.effect, "洞泄"⟩ :=
  test (by decide) (by decide)

def quartersRules : List Rule := [
  ⟨78, [⟨.time, "春"⟩], ⟨.relation, "胜长夏"⟩⟩,
  ⟨78, [⟨.time, "长夏"⟩], ⟨.relation, "胜冬"⟩⟩,
  ⟨78, [⟨.time, "冬"⟩], ⟨.relation, "胜夏"⟩⟩,
  ⟨78, [⟨.time, "夏"⟩], ⟨.relation, "胜秋"⟩⟩,
  ⟨78, [⟨.time, "秋"⟩], ⟨.relation, "胜春"⟩⟩,
  ⟨80, [⟨.time, "春"⟩], ⟨.site, "头"⟩⟩,
  ⟨80, [⟨.time, "春"⟩], ⟨.expected, "善鼽衄"⟩⟩,
  ⟨80, [⟨.time, "夏"⟩], ⟨.site, "脏"⟩⟩,
  ⟨80, [⟨.time, "仲夏"⟩], ⟨.expected, "善病胸胁"⟩⟩,
  ⟨80, [⟨.time, "长夏"⟩], ⟨.expected, "善病洞泄寒中"⟩⟩,
  ⟨80, [⟨.time, "秋"⟩], ⟨.site, "肩背"⟩⟩,
  ⟨80, [⟨.time, "秋"⟩], ⟨.expected, "善风疟"⟩⟩,
  ⟨80, [⟨.time, "冬"⟩], ⟨.site, "四肢"⟩⟩,
  ⟨80, [⟨.time, "冬"⟩], ⟨.expected, "善痹厥"⟩⟩,
  ⟨81, [⟨.absence, "冬按蹻"⟩], ⟨.absence, "春鼽衄"⟩⟩,
  ⟨81, [⟨.absence, "冬按蹻"⟩], ⟨.absence, "春病颈项"⟩⟩,
  ⟨81, [⟨.absence, "冬按蹻"⟩], ⟨.absence, "仲夏病胸胁"⟩⟩,
  ⟨81, [⟨.absence, "冬按蹻"⟩], ⟨.absence, "长夏病洞泄寒中"⟩⟩,
  ⟨81, [⟨.absence, "冬按蹻"⟩], ⟨.absence, "秋病风疟"⟩⟩,
  ⟨81, [⟨.absence, "冬按蹻"⟩], ⟨.absence, "冬病痹厥"⟩⟩,
  ⟨84, [⟨.site, "背"⟩], ⟨.kind, "阳"⟩⟩,
  ⟨84, [⟨.site, "腹"⟩], ⟨.kind, "阴"⟩⟩,
  ⟨84, [⟨.kind, "脏"⟩], ⟨.kind, "阴"⟩⟩,
  ⟨84, [⟨.kind, "府"⟩], ⟨.kind, "阳"⟩⟩,
  ⟨85, [⟨.time, "冬病"⟩], ⟨.site, "阴"⟩⟩,
  ⟨85, [⟨.time, "夏病"⟩], ⟨.site, "阳"⟩⟩,
  ⟨85, [⟨.time, "春病"⟩], ⟨.site, "阴"⟩⟩,
  ⟨85, [⟨.time, "秋病"⟩], ⟨.site, "阳"⟩⟩,
  ⟨86, [⟨.site, "背"⟩, ⟨.subject, "心"⟩], ⟨.kind, "阳中之阳"⟩⟩,
  ⟨86, [⟨.site, "背"⟩, ⟨.subject, "肺"⟩], ⟨.kind, "阳中之阴"⟩⟩,
  ⟨86, [⟨.site, "腹"⟩, ⟨.subject, "肾"⟩], ⟨.kind, "阴中之阴"⟩⟩,
  ⟨86, [⟨.site, "腹"⟩, ⟨.subject, "肝"⟩], ⟨.kind, "阴中之阳"⟩⟩,
  ⟨86, [⟨.site, "腹"⟩, ⟨.subject, "脾"⟩], ⟨.kind, "阴中之至阴"⟩⟩]

theorem quartersRows : Supports quartersRules := everyRow _

theorem quartersTest1 : Test quartersRules
    [⟨.absence, "冬按蹻"⟩]
    [⟨.time, "春"⟩] ⟨.absence, "春鼽衄"⟩ :=
  test (by decide) (by decide)

theorem quartersTest2 : Test quartersRules
    [⟨.site, "背"⟩, ⟨.subject, "肺"⟩]
    [⟨.site, "背"⟩] ⟨.kind, "阳中之阴"⟩ :=
  test (by decide) (by decide)

def findings : List Finding := [
  { id := "SW03.yinYang"
    question := "同见汗、怒或五味时，能否越过限定得到所述病候？"
    premises := ["“因而”姑承风客淫气。汗出见湿、劳汗当风严格分开。过味以过为必要的表内触发项。",
      "各条按列出的对象与条件单向读取。未载的判断不作否定，不跨表递推。"]
    evidence := [⟨"SW03", 60, "黃帝曰：「夫自古通天者，生之本，本於陰陽天地之間，六合之內，其氣九州、九竅、五藏、十二節皆通乎天氣。其生五，其氣三，數犯此者則邪氣傷人，此壽命之本也。"⟩,
      ⟨"SW03", 61, "「蒼天之氣，清淨則志意治，順之則陽氣固。雖有賊邪，弗能害也，此因時之序。故聖人傳精神，服天氣，而通神明，失之，則內閉九竅，外壅肌肉，衛氣散解，此謂自傷氣之削也。"⟩,
      ⟨"SW03", 62, "「陽氣者，若天與日，失其所則折壽而不彰，故天運當以日光明。是故陽因而上，衛外者也。因於寒，欲如運樞，起居如驚，神氣乃浮。因於暑，汗煩則喘喝，靜則多言，體若燔炭，汗出而散。因於濕，首如裹，濕熱不攘，大筋緛短，小筋弛長，緛短為拘，弛長為痿。因於氣，為腫。四維相代，陽氣乃竭。"⟩,
      ⟨"SW03", 63, "「陽氣者，煩勞則張，精絕，辟積於夏，使人煎厥。目盲不可以視，耳閉不可以聽，潰潰乎若壞都，汩汩乎不可止。"⟩,
      ⟨"SW03", 64, "「陽氣者，大怒則形氣絕，而血菀於上，使人薄厥。有傷於筋縱，其若不容。汗出偏沮，使人偏枯。汗出見濕，乃生痤疿。高梁之變，足生大丁。受如持虛，勞汗當風，寒薄為皶，欝乃痤。"⟩,
      ⟨"SW03", 65, "「陽氣者，精則養神，柔則養筋。開闔不得，寒氣從之，乃生大僂。陷脈為瘻，留連肉腠。俞氣化薄，傳為善畏及為驚駭。營氣不從，逆於肉理，乃生癰腫。魄汗未盡，形弱而氣爍，穴俞以閉，發為風瘧。"⟩,
      ⟨"SW03", 66, "「故風者，百病之始也。清靜則肉腠閉拒，雖有大風苛毒，弗之能害，此因時之序也。"⟩,
      ⟨"SW03", 67, "「故病久則傳化，上下不并，良醫弗為。故陽畜積病死，而陽氣當隔，隔者當寫，不亟正治，粗乃敗之。"⟩,
      ⟨"SW03", 69, "歧伯曰：「陰者，藏精而起亟也。陽者，衛外而為固也。陰不勝其陽，則脈流薄疾，并乃狂。陽不勝其陰，則五藏氣爭，九竅不通。是以聖人陳陰陽，筋脈和同，骨髓堅固，氣血皆從。如是則內外調和，邪不能害，耳目聦明，氣立如故。"⟩,
      ⟨"SW03", 70, "「風客淫氣，精乃亡，邪傷肝也。因而飽食，筋脈橫解，腸澼為痔。因而大飲，則氣逆。因而強力，腎氣乃傷，高骨乃壞。"⟩,
      ⟨"SW03", 71, "「凡陰陽之要，陽密乃固。兩者不和，若春無秋，若冬無夏。因而和之，是謂聖度。故陽強不能密，陰氣乃絕。陰平陽祕，精神乃治。陰陽離決，精氣乃絕。"⟩,
      ⟨"SW03", 72, "「因於露風，乃生寒熱。是以春傷於風，邪氣留連，乃為洞泄。夏傷於暑，秋為痎瘧。秋傷於濕，上逆而欬，發為痿厥。冬傷於寒，春必溫病。四時之氣，更傷五藏。"⟩,
      ⟨"SW03", 73, "「陰之所生，本在五味，陰之五宮，傷在五味，是故味過於酸，肝氣以津，脾氣乃絕。味過於鹹，大骨氣勞，短肌，心氣抑。味過於甘，心氣喘滿，色黑，腎氣不衡。味過於苦，脾氣不濡，胃氣乃厚。味過於辛，筋脈沮弛，精神乃央。是故謹和五味，骨正筋柔，氣血以流，湊理以密，如是則骨氣以精，謹道如法，長有天命。」"⟩]
    status := .proved
    result := "汗出见湿才触发相应痤疿条，改为偏沮仅触发偏枯。酸味本身不足以触发过酸所述的脾气乃绝。"
    proofs := [``SWCore.coherent, ``yinYangRows, ``yinYangTest1, ``yinYangTest2, ``yinYangTest3]
    data := describe yinYangRules [
      [⟨.event, "汗出"⟩, ⟨.event, "见湿"⟩],
      [⟨.event, "汗出"⟩, ⟨.sign, "偏沮"⟩],
      [⟨.subject, "酸"⟩, ⟨.degree, "过"⟩],
      [⟨.subject, "酸"⟩],
      [⟨.event, "春伤风"⟩, ⟨.context, "邪气留连"⟩],
      [⟨.event, "春伤风"⟩]] [
      ] },
  { id := "SW03.quarters"
    question := "季节易病和冬不按蹻的后续否定能否并列？"
    premises := ["善病记倾向，冬不按蹻试统领后列诸不病。藏府阴阳和背腹内的阴阳分属两层。",
      "各条按列出的对象与条件单向读取。未载的判断不作否定，不跨表递推。"]
    evidence := [⟨"SW03", 77, "黃帝問曰：「天有八風，經有五風，何謂？」"⟩,
      ⟨"SW03", 78, "歧伯對曰：「八風發邪，以為經風，觸五藏，邪氣發病。所謂得四時之勝者，春勝長夏，長夏勝冬，冬勝夏，夏勝秋，秋勝春，所謂四時之勝也。"⟩,
      ⟨"SW03", 80, "「故春氣者，病在頭。夏氣者，病在藏。秋氣者，病在肩背。冬氣者，病在四支。故春善病鼽衂，仲夏善病胸脇，長夏善病洞泄寒中，秋善病風瘧，冬善病痹厥。"⟩,
      ⟨"SW03", 81, "「故冬不按蹻，春不鼽衂，春不病頸項，仲夏不病胸脇，長夏不病洞泄寒中，秋不病風瘧，冬不病痹厥。飧泄而汗出也。"⟩,
      ⟨"SW03", 84, "「夫言人之陰陽，則外為陽，內為陰。言人身之陰陽，則背為陽，腹為陰。言人身之藏府中陰陽，則藏者為陰，府者為陽。肝、心、脾、肺、腎五藏皆為陰，膽、胃、大腸、小腸、膀胱、三焦六府皆為陽。"⟩,
      ⟨"SW03", 85, "「所以欲知陰中之陰，陽中之陽者，何也？為冬病在陰，夏病在陽，春病在陰，秋病在陽，皆視其所在為施鍼石也。"⟩,
      ⟨"SW03", 86, "「故背為陽，陽中之陽，心也。背為陽，陽中之陰，肺也。腹為陰，陰中之陰，腎也。腹為陰，陰中之陽，肝也。腹為陰，陰中之至陰，脾也。此皆陰陽表裏，內外雌雄，相輸應也。故以應天之陰陽也。」"⟩,
      ⟨"SW03", 87, "帝曰：「五藏應四時，各有收受乎？」"⟩]
    status := .proved
    result := "春善鼽衄不直接抵消冬不按蹻后的不鼽衄。背属阳而肺可在阳中之阴，不能把部位属性直接传给脏。"
    proofs := [``SWCore.coherent, ``quartersRows, ``quartersTest1, ``quartersTest2]
    data := describe quartersRules [
      [⟨.absence, "冬按蹻"⟩],
      [⟨.time, "春"⟩],
      [⟨.site, "背"⟩, ⟨.subject, "肺"⟩],
      [⟨.site, "背"⟩]] [
      (77,"黄帝问天八风与经五风。"),
      (81,"依校读保留末六字为疑衍，不接作冬不按蹻的肯定后果。"),
      (87,"五脏收受之问，后接五方答语。")] }]

end MedicalHarness.Studies.SWMore03

