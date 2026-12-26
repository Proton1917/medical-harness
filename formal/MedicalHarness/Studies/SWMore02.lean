import MedicalHarness.Studies.SWMoreCore

namespace MedicalHarness.Studies.SWMore02
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.SWCore
open MedicalHarness.Studies.SWMoreCore

def routinesRules : List Rule := [
  ⟨48, [⟨.time, "春三月"⟩], ⟨.title, "发陈"⟩⟩,
  ⟨48, [⟨.time, "春三月"⟩], ⟨.advice, "夜卧"⟩⟩,
  ⟨48, [⟨.time, "春三月"⟩], ⟨.advice, "早起"⟩⟩,
  ⟨48, [⟨.time, "春三月"⟩], ⟨.advice, "广步于庭"⟩⟩,
  ⟨48, [⟨.time, "春三月"⟩], ⟨.advice, "被发缓形"⟩⟩,
  ⟨48, [⟨.time, "春三月"⟩], ⟨.advice, "生予赏"⟩⟩,
  ⟨48, [⟨.time, "春三月"⟩], ⟨.ban, "杀夺罚"⟩⟩,
  ⟨49, [⟨.time, "夏三月"⟩], ⟨.title, "蕃秀"⟩⟩,
  ⟨49, [⟨.time, "夏三月"⟩], ⟨.advice, "夜卧"⟩⟩,
  ⟨49, [⟨.time, "夏三月"⟩], ⟨.advice, "早起"⟩⟩,
  ⟨49, [⟨.time, "夏三月"⟩], ⟨.advice, "无厌于日"⟩⟩,
  ⟨49, [⟨.time, "夏三月"⟩], ⟨.advice, "志无怒"⟩⟩,
  ⟨49, [⟨.time, "夏三月"⟩], ⟨.advice, "使气得泄"⟩⟩,
  ⟨50, [⟨.time, "秋三月"⟩], ⟨.title, "容平"⟩⟩,
  ⟨50, [⟨.time, "秋三月"⟩], ⟨.advice, "早卧"⟩⟩,
  ⟨50, [⟨.time, "秋三月"⟩], ⟨.advice, "早起"⟩⟩,
  ⟨50, [⟨.time, "秋三月"⟩], ⟨.advice, "志安宁"⟩⟩,
  ⟨50, [⟨.time, "秋三月"⟩], ⟨.advice, "收敛神气"⟩⟩,
  ⟨50, [⟨.time, "秋三月"⟩], ⟨.ban, "外其志"⟩⟩,
  ⟨51, [⟨.time, "冬三月"⟩], ⟨.title, "闭藏"⟩⟩,
  ⟨51, [⟨.time, "冬三月"⟩], ⟨.advice, "早卧"⟩⟩,
  ⟨51, [⟨.time, "冬三月"⟩], ⟨.advice, "晚起"⟩⟩,
  ⟨51, [⟨.time, "冬三月"⟩], ⟨.advice, "待日光"⟩⟩,
  ⟨51, [⟨.time, "冬三月"⟩], ⟨.advice, "去寒就温"⟩⟩,
  ⟨51, [⟨.time, "冬三月"⟩], ⟨.ban, "扰阳"⟩⟩,
  ⟨51, [⟨.time, "冬三月"⟩], ⟨.ban, "泄皮肤"⟩⟩,
  ⟨52, [⟨.context, "云雾不精"⟩], ⟨.absence, "白露下"⟩⟩,
  ⟨52, [⟨.context, "恶气不发"⟩, ⟨.context, "风雨不节"⟩, ⟨.absence, "白露下"⟩], ⟨.effect, "菀稾不荣"⟩⟩,
  ⟨52, [⟨.group, "圣人"⟩, ⟨.event, "从之"⟩], ⟨.absence, "奇病"⟩⟩,
  ⟨52, [⟨.group, "圣人"⟩, ⟨.event, "从之"⟩], ⟨.absence, "生气竭"⟩⟩,
  ⟨54, [⟨.time, "春夏"⟩, ⟨.group, "圣人"⟩], ⟨.action, "养阳"⟩⟩,
  ⟨54, [⟨.time, "秋冬"⟩, ⟨.group, "圣人"⟩], ⟨.action, "养阴"⟩⟩,
  ⟨54, [⟨.event, "逆其根"⟩], ⟨.effect, "伐本"⟩⟩,
  ⟨54, [⟨.event, "逆其根"⟩], ⟨.effect, "坏真"⟩⟩,
  ⟨55, [⟨.event, "从阴阳"⟩], ⟨.effect, "生"⟩⟩,
  ⟨55, [⟨.event, "从阴阳"⟩], ⟨.effect, "治"⟩⟩,
  ⟨55, [⟨.event, "逆阴阳"⟩], ⟨.effect, "死"⟩⟩,
  ⟨55, [⟨.event, "逆阴阳"⟩], ⟨.effect, "乱"⟩⟩,
  ⟨55, [⟨.event, "反顺"⟩], ⟨.title, "内格"⟩⟩,
  ⟨56, [⟨.before, "病已成"⟩, ⟨.after, "药之"⟩], ⟨.analogy, "渴而穿井"⟩⟩,
  ⟨56, [⟨.before, "乱已成"⟩, ⟨.after, "治之"⟩], ⟨.analogy, "斗而铸锥"⟩⟩]

theorem routinesRows : Supports routinesRules := everyRow _

theorem routinesTest1 : Test routinesRules
    [⟨.time, "冬三月"⟩]
    [⟨.time, "秋三月"⟩] ⟨.advice, "待日光"⟩ :=
  test (by decide) (by decide)

theorem routinesTest2 : Test routinesRules
    [⟨.time, "秋三月"⟩]
    [⟨.time, "夏三月"⟩] ⟨.advice, "收敛神气"⟩ :=
  test (by decide) (by decide)

theorem routinesTest3 : Test routinesRules
    [⟨.time, "春三月"⟩]
    [⟨.time, "冬三月"⟩] ⟨.advice, "早起"⟩ :=
  test (by decide) (by decide)

def findings : List Finding := [
  { id := "SW02.routines"
    question := "四季起居及顺逆的表述中，哪些同，哪些仍须分季？"
    premises := ["起居记为所宜。气候段的云雾、白露与草木另记，不能移给人的病候。",
      "各条按列出的对象与条件单向读取。未载的判断不作否定，不跨表递推。"]
    evidence := [⟨"SW02", 48, "春三月，此謂發陳。天地俱生，萬物以榮，夜臥早起，廣步於庭，被髮緩形，以使志生，生而勿殺，予而勿奪，賞而勿罰，此春氣之應，養生之道也。逆之則傷肝，夏為寒變，奉長者少。"⟩,
      ⟨"SW02", 49, "夏三月，此謂蕃秀。天地氣交，萬物華實，夜臥早起，無厭於日，使志無怒，使華英成秀，使氣得泄，若所愛在外，此夏氣之應，養長之道也。逆之則傷心，秋為痎瘧，奉收者少，冬至重病。"⟩,
      ⟨"SW02", 50, "秋三月，此謂容平。天氣以急，地氣以明，早臥早起，與雞俱興，使志安寧，以緩秋刑，收斂神氣，使秋氣平，無外其志，使肺氣清，此秋氣之應，養收之道也。逆之則傷肺，冬為飧泄，奉藏者少。"⟩,
      ⟨"SW02", 51, "冬三月，此謂閉藏。水冰地坼，無擾乎陽，早臥晚起，必待日光，使志若伏若匿，若有私意，若已有得，去寒就溫，無泄皮膚，使氣亟奪，此冬氣之應，養藏之道也。逆之則傷腎，春為痿厥，奉生者少。"⟩,
      ⟨"SW02", 52, "天氣，清淨光明者也，藏德不止，故不下也。天明，則日月不明，邪害空竅，陽氣者閉塞，地氣者冒明，雲霧不精，則上應白露不下，交通不表，萬物命故不施，不施則名木多死。惡氣不發，風雨不節，白露不下，則菀稾不榮。賊風數至，暴雨數起，天地四時不相保，與道相失則未央絕滅。唯聖人從之，故身無奇病，萬物不失，生氣不竭。"⟩,
      ⟨"SW02", 54, "夫四時陰陽者，萬物之根本也。所以聖人春夏養陽，秋冬養陰，以從其根，故與萬物沉浮於生長之門。逆其根，則伐其本，壞其真矣。"⟩,
      ⟨"SW02", 55, "故陰陽四時者，萬物之終始也，死生之本也。逆之則災害生，從之則苛疾不起，是謂得道。道者，聖人行之，愚者佩之，從陰陽則生，逆之則死，從之則治，逆之則亂，反順為逆是謂內格。"⟩,
      ⟨"SW02", 56, "是故聖人不治已病，治未病。不治已亂，治未亂，此之謂也。夫病已成而後藥之，亂已成而後治之，譬猶渴而穿井，鬥而鑄錐，不亦晚乎！"⟩]
    status := .proved
    result := "春夏同宜夜卧早起，秋冬同早卧而起时不同。秋早起不能替代冬待日光，秋收敛也不直接换成夏泄气。"
    proofs := [``SWCore.coherent, ``routinesRows, ``routinesTest1, ``routinesTest2, ``routinesTest3]
    data := describe routinesRules [
      [⟨.time, "冬三月"⟩],
      [⟨.time, "秋三月"⟩],
      [⟨.time, "夏三月"⟩],
      [⟨.time, "春三月"⟩]] [
      (51,"使气亟夺的断读不独立用作命令。")] }]

end MedicalHarness.Studies.SWMore02

