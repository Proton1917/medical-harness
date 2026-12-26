import MedicalHarness.Studies.SWMoreCore

namespace MedicalHarness.Studies.SWMore50
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.SWCore
open MedicalHarness.Studies.SWMoreCore

def levelsRules : List Rule := [
  ⟨1041, [⟨.degree, "过"⟩], ⟨.effect, "内伤"⟩⟩,
  ⟨1041, [⟨.degree, "不及"⟩], ⟨.effect, "外壅"⟩⟩,
  ⟨1054, [⟨.subject, "肝"⟩], ⟨.relation, "生左"⟩⟩,
  ⟨1054, [⟨.subject, "肺"⟩], ⟨.relation, "藏右"⟩⟩,
  ⟨1054, [⟨.subject, "心"⟩], ⟨.relation, "部表"⟩⟩,
  ⟨1054, [⟨.subject, "肾"⟩], ⟨.relation, "治里"⟩⟩,
  ⟨1055, [⟨.event, "刺中心"⟩], ⟨.expected, "一日死"⟩⟩,
  ⟨1055, [⟨.event, "刺中心"⟩], ⟨.sign, "噫"⟩⟩,
  ⟨1055, [⟨.event, "刺中肝"⟩], ⟨.expected, "五日死"⟩⟩,
  ⟨1055, [⟨.event, "刺中肝"⟩], ⟨.sign, "语"⟩⟩,
  ⟨1055, [⟨.event, "刺中肾"⟩], ⟨.expected, "六日死"⟩⟩,
  ⟨1055, [⟨.event, "刺中肾"⟩], ⟨.sign, "嚏"⟩⟩,
  ⟨1055, [⟨.event, "刺中肺"⟩], ⟨.expected, "三日死"⟩⟩,
  ⟨1055, [⟨.event, "刺中肺"⟩], ⟨.sign, "咳"⟩⟩,
  ⟨1055, [⟨.event, "刺中脾"⟩], ⟨.expected, "十日死"⟩⟩,
  ⟨1055, [⟨.event, "刺中脾"⟩], ⟨.sign, "吞"⟩⟩,
  ⟨1055, [⟨.event, "刺中胆"⟩], ⟨.expected, "一日半死"⟩⟩,
  ⟨1055, [⟨.event, "刺中胆"⟩], ⟨.sign, "呕"⟩⟩,
  ⟨1056, [⟨.site, "跗上"⟩, ⟨.context, "刺中大脉"⟩, ⟨.context, "血出不止"⟩], ⟨.expected, "死"⟩⟩,
  ⟨1056, [⟨.site, "足下布络"⟩, ⟨.context, "刺中脉"⟩, ⟨.absence, "血出"⟩], ⟨.effect, "肿"⟩⟩,
  ⟨1057, [⟨.site, "郄"⟩, ⟨.context, "刺中大脉"⟩], ⟨.effect, "仆脱色"⟩⟩,
  ⟨1057, [⟨.site, "脊间"⟩, ⟨.context, "刺中髓"⟩], ⟨.effect, "伛"⟩⟩,
  ⟨1059, [⟨.site, "阴股"⟩, ⟨.context, "刺中大脉"⟩, ⟨.context, "血出不止"⟩], ⟨.expected, "死"⟩⟩,
  ⟨1059, [⟨.site, "膝膑"⟩, ⟨.context, "刺出液"⟩], ⟨.effect, "跛"⟩⟩,
  ⟨1060, [⟨.site, "关节中"⟩, ⟨.context, "刺出液"⟩], ⟨.effect, "不得屈伸"⟩⟩]

theorem levelsRows : Supports levelsRules := everyRow _

theorem levelsTest1 : Test levelsRules
    [⟨.degree, "过"⟩]
    [⟨.degree, "不及"⟩] ⟨.effect, "内伤"⟩ :=
  test (by decide) (by decide)

theorem levelsTest2 : Test levelsRules
    [⟨.site, "跗上"⟩, ⟨.context, "刺中大脉"⟩, ⟨.context, "血出不止"⟩]
    [⟨.site, "跗上"⟩, ⟨.context, "刺中大脉"⟩] ⟨.expected, "死"⟩ :=
  test (by decide) (by decide)

theorem levelsTest3 : Test levelsRules
    [⟨.site, "膝膑"⟩, ⟨.context, "刺出液"⟩]
    [⟨.site, "关节中"⟩, ⟨.context, "刺出液"⟩] ⟨.effect, "跛"⟩ :=
  test (by decide) (by decide)

def methodsRules : List Rule := [
  ⟨1067, [⟨.context, "气虚"⟩, ⟨.context, "身热"⟩], ⟨.kind, "反"⟩⟩,
  ⟨1067, [⟨.context, "气虚"⟩, ⟨.context, "身热"⟩], ⟨.cause, "伤暑"⟩⟩,
  ⟨1067, [⟨.context, "谷入多"⟩, ⟨.context, "气少"⟩], ⟨.kind, "反"⟩⟩,
  ⟨1067, [⟨.context, "谷不入"⟩, ⟨.context, "气多"⟩], ⟨.kind, "反"⟩⟩,
  ⟨1067, [⟨.context, "谷入少"⟩, ⟨.context, "气多"⟩], ⟨.site, "胃肺"⟩⟩,
  ⟨1067, [⟨.context, "脉盛"⟩, ⟨.context, "血少"⟩], ⟨.kind, "反"⟩⟩,
  ⟨1067, [⟨.context, "脉少"⟩, ⟨.context, "血多"⟩], ⟨.kind, "反"⟩⟩,
  ⟨1068, [⟨.context, "气实"⟩], ⟨.effect, "热"⟩⟩,
  ⟨1068, [⟨.context, "气虚"⟩], ⟨.effect, "寒"⟩⟩,
  ⟨1074, [⟨.subject, "补泻之时"⟩], ⟨.relation, "与气开阖合"⟩⟩,
  ⟨1075, [⟨.subject, "深浅在志"⟩], ⟨.relation, "知病内外"⟩⟩,
  ⟨1075, [⟨.subject, "近远如一"⟩], ⟨.relation, "深浅候等"⟩⟩,
  ⟨1076, [⟨.subject, "三里"⟩], ⟨.site, "膝下三寸"⟩⟩,
  ⟨1078, [⟨.number, "1"⟩], ⟨.analogy, "天"⟩⟩,
  ⟨1078, [⟨.number, "2"⟩], ⟨.analogy, "地"⟩⟩,
  ⟨1078, [⟨.number, "3"⟩], ⟨.analogy, "人"⟩⟩,
  ⟨1078, [⟨.number, "4"⟩], ⟨.analogy, "时"⟩⟩,
  ⟨1078, [⟨.number, "5"⟩], ⟨.analogy, "音"⟩⟩,
  ⟨1078, [⟨.number, "6"⟩], ⟨.analogy, "律"⟩⟩,
  ⟨1078, [⟨.number, "7"⟩], ⟨.analogy, "星"⟩⟩,
  ⟨1078, [⟨.number, "8"⟩], ⟨.analogy, "风"⟩⟩,
  ⟨1078, [⟨.number, "9"⟩], ⟨.analogy, "野"⟩⟩,
  ⟨1079, [⟨.number, "1"⟩], ⟨.relation, "皮"⟩⟩,
  ⟨1079, [⟨.number, "2"⟩], ⟨.relation, "肉"⟩⟩,
  ⟨1079, [⟨.number, "3"⟩], ⟨.relation, "脉"⟩⟩,
  ⟨1079, [⟨.number, "4"⟩], ⟨.relation, "筋"⟩⟩,
  ⟨1079, [⟨.number, "5"⟩], ⟨.relation, "骨"⟩⟩,
  ⟨1079, [⟨.number, "6"⟩], ⟨.relation, "调阴阳"⟩⟩,
  ⟨1079, [⟨.number, "7"⟩], ⟨.relation, "益精"⟩⟩,
  ⟨1079, [⟨.number, "8"⟩], ⟨.relation, "除风"⟩⟩,
  ⟨1079, [⟨.number, "9"⟩], ⟨.relation, "通九窍"⟩⟩,
  ⟨1083, [⟨.subject, "头痛本段"⟩], ⟨.relation, "皮为道"⟩⟩,
  ⟨1084, [⟨.subject, "腐肿"⟩], ⟨.relation, "视痈大小深浅"⟩⟩,
  ⟨1085, [⟨.subject, "少腹有积"⟩], ⟨.relation, "热下为止"⟩⟩]

theorem methodsRows : Supports methodsRules := everyRow _

theorem methodsTest1 : Test methodsRules
    [⟨.context, "谷不入"⟩, ⟨.context, "气多"⟩]
    [⟨.context, "谷入少"⟩, ⟨.context, "气多"⟩] ⟨.kind, "反"⟩ :=
  test (by decide) (by decide)

theorem methodsTest2 : Test methodsRules
    [⟨.number, "6"⟩]
    [⟨.number, "7"⟩] ⟨.relation, "调阴阳"⟩ :=
  test (by decide) (by decide)

theorem methodsTest3 : Test methodsRules
    [⟨.number, "6"⟩]
    [⟨.number, "5"⟩] ⟨.analogy, "律"⟩ :=
  test (by decide) (by decide)

def findings : List Finding := [
  { id := "SW50.levels"
    question := "浅深失宜和刺中后果能否只据动作判断？"
    premises := ["本题只核经文对后果的条件，不据预期作现实断言。刺禁篇的日期不并入诊要经终篇。",
      "各条按列出的对象与条件单向读取。未载的判断不作否定，不跨表递推。"]
    evidence := [⟨"SW50", 1040, "黃帝問曰：「願聞刺要。」"⟩,
      ⟨"SW50", 1041, "歧伯對曰：「病有浮沉，刺有淺深，各至其理，無過其道。過之則內傷，不及則生外壅，壅則邪從之。淺深不得，反為大賊，內動五藏，後生大病。故曰：『病有在毫毛腠理者，有在皮膚者，有在肌肉者，有在脈者，有在筋者，有在骨者，有在髓者。』"⟩,
      ⟨"SW50", 1046, "黃帝問曰：「願聞刺淺深之分？」"⟩,
      ⟨"SW50", 1048, "帝曰：「余未知其所謂？願聞其解。」"⟩,
      ⟨"SW50", 1053, "黃帝問曰：「願聞禁數？」"⟩,
      ⟨"SW50", 1054, "歧伯對曰：「藏有要害，不可不察，肝生於左，肺藏於右，心部於表，腎治於裏，脾為之使，胃為之市，鬲肓之上，中有父母。七節之傍，中有小心。從之有福，逆之有咎。"⟩,
      ⟨"SW50", 1055, "刺中心一日死，其動為噫。刺中肝五日死，其動為語。刺中腎六日死，其動為嚏。刺中肺三日死，其動為欬。刺中脾十日死，其動為吞。刺中膽一日半死，其動為嘔。"⟩,
      ⟨"SW50", 1056, "刺跗上，中大脈，血出不止，死。刺面，中溜脈，不幸為盲。刺頭，中腦戶，入腦立死。刺舌下，中脈，太過，血出不止為瘖。刺足下布絡，中脈，血不出為腫。"⟩,
      ⟨"SW50", 1057, "刺郄，中大脈，令人仆脫色。刺氣街，中脈，血不出為腫，鼠僕。刺脊間，中髓，為傴。刺乳上，中乳房，為腫，根蝕。刺缺盆中內陷，氣泄，令人喘，欬逆。刺手魚腹內陷，為腫。"⟩,
      ⟨"SW50", 1059, "刺陰股，中大脈，血出不止死。刺客主人內陷，中脈，為內漏，為聾。刺膝臏，出液為跛。刺臂太陰脈，出血多，立死。刺足少陰脈，重虛出血，為舌難以言。刺膺中陷，中肺，為喘逆，仰息。刺肘中內陷，氣歸之，為不屈伸。"⟩,
      ⟨"SW50", 1060, "刺陰股下三寸內陷，令人遺溺。刺掖下脇間內陷，令人欬。刺少腹，中膀胱，溺出，令人少腹滿。刺腨腸內陷，為腫。刺匡上陷骨，中脈，為漏，為盲。刺關節中，液出，不得屈伸。"⟩]
    status := .proved
    result := "过与不及分别内伤与外壅。不同部位中脉、出血或不出血各有条件。缺少血不止时不推出本条死候。"
    proofs := [``SWCore.coherent, ``levelsRows, ``levelsTest1, ``levelsTest2, ``levelsTest3]
    data := describe levelsRules [
      [⟨.degree, "过"⟩],
      [⟨.degree, "不及"⟩],
      [⟨.site, "跗上"⟩, ⟨.context, "刺中大脉"⟩, ⟨.context, "血出不止"⟩],
      [⟨.site, "跗上"⟩, ⟨.context, "刺中大脉"⟩],
      [⟨.site, "膝膑"⟩, ⟨.context, "刺出液"⟩],
      [⟨.site, "关节中"⟩, ⟨.context, "刺出液"⟩]] [
      (1040,"刺要问。"),
      (1046,"问深浅分。"),
      (1048,"请解释。"),
      (1053,"禁数问。")] },
  { id := "SW50.methods"
    question := "常反、针解和九针象数如何依语境判断？"
    premises := ["谷不入与谷入少不相代，针号取象和所主分列。长刺节论只记条件或止点，不按部位补出操作。",
      "各条按列出的对象与条件单向读取。未载的判断不作否定，不跨表递推。"]
    evidence := [⟨"SW50", 1064, "黃帝問曰：「願聞虛實之要？」"⟩,
      ⟨"SW50", 1066, "帝曰：「如何而反？」"⟩,
      ⟨"SW50", 1067, "歧伯曰：「氣虛身熱，此謂反也。穀入多而氣少，此謂反也。穀不入而氣多，此謂反也。脈盛血少，此謂反也。脈少血多，此謂反也。氣盛身寒，得之傷寒。氣虛身熱，得之傷暑。穀入多而氣少者，得之有所脫血，濕居下也。穀入少而氣多者，邪在胃及與肺也。脈小血多者，飲中熱也。脈大血少者，脈有風氣，水漿不入，此之謂也。"⟩,
      ⟨"SW50", 1068, "夫實者，氣入也。虛者，氣出也。氣實者，熱也。氣虛者，寒也。入實者，左手開鍼空也。入虛者，左手閉鍼空也。」"⟩,
      ⟨"SW50", 1072, "黃帝問曰：「願聞九鍼之解，虛實之道？」"⟩,
      ⟨"SW50", 1074, "虛實之要，九鍼最妙者，為其各有所宜也。補寫之時者，與氣開闔相合也。九鍼之名，各不同形者，鍼窮其所當補寫也。"⟩,
      ⟨"SW50", 1075, "刺實須其虛者，留鍼，陰氣隆至乃去鍼也。刺虛須其實者，陽氣隆至，鍼下熱乃去鍼也。經氣已至，慎守勿失者，勿變更也。深淺在志者，知病之內外也。近遠如一者，深淺其候等也。如臨深淵者，不敢墯也。手如握虎者，欲其壯也。神無營於眾物者，靜志觀病人，無左右視也。義無邪下者，欲端以正也。必正其神者，欲瞻病人目，制其神，令氣易行也。"⟩,
      ⟨"SW50", 1076, "所謂三里者，下膝三寸也。所謂跗之者，舉膝分易見也。巨虛者，蹻足䯒獨陷者。下廉者，陷下者也。」"⟩,
      ⟨"SW50", 1077, "帝曰：「余聞九鍼，上應天地，四時陰陽，願聞其方？令可傳於後世以為常也。」"⟩,
      ⟨"SW50", 1078, "歧伯曰：「夫一天，二地，三人，四時，五音，六律，七星，八風，九野，身形亦應之，鍼各有所宜，故曰九鍼。人皮應天，人肉應地，人脈應人，人筋應時，人聲應音，人陰陽合氣應律，人齒面目應星，人出入氣應風。人九竅三百六十五絡應野。"⟩,
      ⟨"SW50", 1079, "故一鍼皮，二鍼肉，三鍼脈，四鍼筋，五鍼骨，六鍼調陰陽，七鍼益精，八鍼除風，九鍼通九竅，除三百六十五節氣，此之謂各有所主也。人心意應八風，人氣應天，人髮齒耳目五聲，應五音六律。人陰陽脈血氣應地。人肝目應之九。九竅三百六十五。人一以觀動靜天二以候五色七星應之以候髮毋澤五音一以候宮商角徵羽六律有餘不足應之二地一以候高下有餘九野一節俞應之以候閉節三人變一分人候齒泄多血少十分角之變五分以候緩急六分不足三分寒關節第九分四時人寒溫燥濕四時一應之以候相反一四方各作解。」"⟩,
      ⟨"SW50", 1083, "刺家不診，聽病者言在頭，頭疾痛為藏鍼之。刺至骨，病已，上無傷骨肉及皮。皮者，道也。陰刺，入一傍四處，治寒熱。深專者，刺大藏。迫藏，刺背，背俞也。刺之迫藏，藏會，腹中寒熱去而止。與刺之要，發鍼而淺出血。"⟩,
      ⟨"SW50", 1084, "治腐腫者，刺腐上，視癰小大深淺刺。刺大者，多血。小者，深之。必端內鍼為故止。"⟩,
      ⟨"SW50", 1085, "病在少腹有積，刺皮𩩻以下，至少腹而止，刺俠脊兩傍四椎間，刺兩髂髎季脇肋間，導腹中氣，熱下，已。病在少腹，腹痛不得大小便，病名曰疝，得之寒。刺少腹兩股間，刺腰髁骨間，刺而多之，盡炅，病已。"⟩]
    status := .proved
    result := "谷不入气多和谷入少气多得不同语句。取象与所主都随针号变化，不因同号推成同物。"
    proofs := [``SWCore.coherent, ``methodsRows, ``methodsTest1, ``methodsTest2, ``methodsTest3]
    data := describe methodsRules [
      [⟨.context, "谷不入"⟩, ⟨.context, "气多"⟩],
      [⟨.context, "谷入少"⟩, ⟨.context, "气多"⟩],
      [⟨.number, "6"⟩],
      [⟨.number, "7"⟩],
      [⟨.number, "5"⟩]] [
      (1064,"问虚实。"),
      (1066,"问反常。"),
      (1072,"九针虚实问。"),
      (1077,"问取象。")] }]

end MedicalHarness.Studies.SWMore50

