import MedicalHarness.Research
import MedicalHarness.Studies.SWCore

namespace MedicalHarness.Studies.SW75
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.SWCore

def rules : List Rule := [
  ⟨1996, [⟨.subject, "雷公"⟩, ⟨.context, "自述"⟩], ⟨.relation, "诵而颇能解"⟩⟩,
  ⟨1996, [⟨.subject, "雷公"⟩, ⟨.context, "自述"⟩], ⟨.absence, "能别"⟩⟩,
  ⟨2003, [⟨.context, "三阳并至"⟩, ⟨.site, "上"⟩], ⟨.kind, "巅疾"⟩⟩,
  ⟨2003, [⟨.context, "三阳并至"⟩, ⟨.site, "下"⟩], ⟨.kind, "漏病"⟩⟩,
  ⟨2015, [⟨.sign, "脾虚浮"⟩], ⟨.analogy, "似肺"⟩⟩,
  ⟨2015, [⟨.sign, "肾小浮"⟩], ⟨.analogy, "似脾"⟩⟩,
  ⟨2015, [⟨.sign, "肝急沉散"⟩], ⟨.analogy, "似肾"⟩⟩,
  ⟨2017, [⟨.group, "年长"⟩], ⟨.advice, "求之于府"⟩⟩,
  ⟨2017, [⟨.group, "年少"⟩], ⟨.advice, "求之于经"⟩⟩,
  ⟨2017, [⟨.group, "年壮"⟩], ⟨.advice, "求之于脏"⟩⟩,
  ⟨2017, [⟨.context, "雷公头痛问例"⟩, ⟨.sign, "浮而弦"⟩], ⟨.relation, "肾不足"⟩⟩,
  ⟨2017, [⟨.context, "雷公头痛问例"⟩, ⟨.sign, "沉而石"⟩], ⟨.relation, "肾气内著"⟩⟩,
  ⟨2025, [⟨.before, "贵"⟩, ⟨.after, "贱"⟩], ⟨.title, "脱营"⟩⟩,
  ⟨2025, [⟨.before, "富"⟩, ⟨.after, "贫"⟩], ⟨.title, "失精"⟩⟩,
  ⟨2026, [⟨.context, "欲诊"⟩], ⟨.advice, "问饮食居处"⟩⟩]

theorem three :
    (∀ m, Valid rules [⟨.context, "三阳并至"⟩, ⟨.site, "上"⟩] m → m ⟨.kind, "巅疾"⟩) ∧
    OpenAt rules [⟨.context, "三阳并至"⟩, ⟨.site, "下"⟩] ⟨.kind, "巅疾"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem age :
    (∀ m, Valid rules [⟨.group, "年少"⟩] m → m ⟨.advice, "求之于经"⟩) ∧
    OpenAt rules [⟨.group, "年壮"⟩] ⟨.advice, "求之于经"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem caseStudy :
    (∀ m, Valid rules [⟨.context, "雷公头痛问例"⟩, ⟨.sign, "浮而弦"⟩] m → m ⟨.relation, "肾不足"⟩) ∧
    OpenAt rules [⟨.sign, "肝急沉散"⟩] ⟨.relation, "肾不足"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem prior :
    (∀ m, Valid rules [⟨.before, "贵"⟩, ⟨.after, "贱"⟩] m → m ⟨.title, "脱营"⟩) ∧
    OpenAt rules [⟨.before, "富"⟩, ⟨.after, "贫"⟩] ⟨.title, "脱营"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem ask :
    (∀ m, Valid rules [⟨.context, "欲诊"⟩] m → m ⟨.advice, "问饮食居处"⟩) ∧
    OpenAt rules [⟨.context, "欲诊"⟩] ⟨.event, "已问饮食居处"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

def examples := records rules [
  [⟨.context, "三阳并至"⟩, ⟨.site, "上"⟩],
  [⟨.context, "三阳并至"⟩, ⟨.site, "下"⟩],
  [⟨.group, "年少"⟩],
  [⟨.group, "年壮"⟩],
  [⟨.context, "雷公头痛问例"⟩, ⟨.sign, "浮而弦"⟩],
  [⟨.sign, "肝急沉散"⟩],
  [⟨.before, "贵"⟩, ⟨.after, "贱"⟩],
  [⟨.before, "富"⟩, ⟨.after, "贫"⟩],
  [⟨.context, "欲诊"⟩]]


structure ErrorItem where
  line : Nat
  order : Nat
  excerpt : String
def faults : List ErrorItem := [
  ⟨2025,1,"不知病情"⟩,⟨2026,2,"不知补泻、不知病情"⟩,⟨2027,3,"为工而不知道"⟩,
  ⟨2027,4,"医不能严、不能动神"⟩,⟨2028,5,"不问所发、唯言死日"⟩]
def losses : List ErrorItem := [
  ⟨2036,1,"诊不知阴阳逆从之理"⟩,⟨2037,2,"受师不卒、妄作杂术"⟩,
  ⟨2038,3,"不别勇怯、不知比类"⟩,⟨2039,4,"不问其始、卒持寸口"⟩]
theorem entries :
    faults.map ErrorItem.order = [1,2,3,4,5] ∧ losses.map ErrorItem.order = [1,2,3,4] ∧
    (faults.map ErrorItem.line).eraseDups.length = 4 ∧
    ((faults ++ losses).filter (fun e => e.line == 2027)).map ErrorItem.order = [3,4] := by decide
def listByGroup (xs : List ErrorItem) := Json.array (xs.map fun e => Json.obj [
  ("行",Json.num e.line), ("次",Json.num e.order), ("摘要",Json.str e.excerpt)])

def findings : List Finding := [
  { id := "SW75.teaching"
    question := "雷公所问、黄帝所答与比类的范围如何分开？"
    evidence := [⟨"SW75", 1995, "黃帝坐明堂召雷公而問之曰：「子知醫之道乎！」"⟩,
      ⟨"SW75", 1996, "雷公對曰：「誦而頗能解，解而未能別，別而未能明，明而未能彰。足以治羣僚，不足至侯王。願得受樹天之度，四時陰陽合之，別星辰與日月光，以彰經術，後世益明。上通神農，著至教疑於二皇。」"⟩,
      ⟨"SW75", 2002, "雷公曰：「三陽莫當，請聞其解。」"⟩,
      ⟨"SW75", 2003, "帝曰：「三陽獨至者，是三陽并至，并至如風雨，上為巔疾，下為漏病。外無期，內無正，不中經紀，診無上下，以書別。」"⟩,
      ⟨"SW75", 2014, "雷公曰：「肝虛腎虛脾虛，皆令人體重煩寃，當投毒藥，刺炙砭石，湯液或已或不已，願聞其解。」"⟩,
      ⟨"SW75", 2015, "帝曰：「公何年之長而問之少，余真問以自謬也。吾問子窈冥，子言上下篇以對，何也？夫脾虛浮似肺，腎小浮似脾，肝急沉散似腎，此皆工之所時亂也，然從容得之。若夫三藏土木水參居，此童子之所知，問之何也？」"⟩,
      ⟨"SW75", 2016, "雷公曰：「於此有人頭痛，筋攣，骨重，怯然少氣，噦，噫，腹滿，時驚，不嗜臥，此何藏之發也？脈浮而弦，切之石堅，不知其解，復問所以三藏者，以知其比類也。」"⟩,
      ⟨"SW75", 2017, "帝曰：「夫從容之謂也。夫年長則求之於府，年少則求之於經，年壯則求之於藏。今子所言，皆失八風菀熟，五藏消爍，傳邪相受。夫浮而弦者，是腎不足也。沉而石者，是腎氣內著也。怯然少氣者，是水道不行，形氣消索也。欬嗽煩寃者，是腎氣之逆也。一人之氣，病在一藏也，若言三藏俱行，不在法也。」"⟩,
      ⟨"SW75", 2025, "帝曰：「凡未診病者，必問嘗貴後賤，雖不中邪，病從內生，名曰脫營。嘗富後貧，名曰失精。五氣留連，病有所并。醫工診之，不在藏府，不變軀形，診之而疑，不知病名。身體日減，氣虛無精。病深無氣，洒洒然時驚。病深者，以其外耗於衛，內奪於榮。良工所失，不知病情，此亦治之一過也。"⟩,
      ⟨"SW75", 2026, "凡欲診病者，必問飲食居處。暴樂暴苦，始樂後苦。皆傷精氣，精氣竭絕，形體毀沮。暴怒傷陰，暴喜傷陽。厥氣上行，滿脈去形。愚醫治之，不知補寫，不知病情，精華日脫，邪氣乃并，此治之二過也。"⟩]
    premises := ["雷公自述限本人，三脏之问不作三脏俱病的答语。似某脏只列比拟。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "并至上下所得有别。年少求经不延及年壮，似肾不能代替问例中的浮而弦。贵贱与贫富换序列不保留病名，必问不推出已问。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``three, ``age, ``caseStudy, ``prior, ``ask]
    data := examples },
  { id := "SW75.errors"
    question := "按明文枚举而非标题或行数，五过与四失各有几项？"
    evidence := [⟨"SW75", 2025, "帝曰：「凡未診病者，必問嘗貴後賤，雖不中邪，病從內生，名曰脫營。嘗富後貧，名曰失精。五氣留連，病有所并。醫工診之，不在藏府，不變軀形，診之而疑，不知病名。身體日減，氣虛無精。病深無氣，洒洒然時驚。病深者，以其外耗於衛，內奪於榮。良工所失，不知病情，此亦治之一過也。"⟩,
      ⟨"SW75", 2026, "凡欲診病者，必問飲食居處。暴樂暴苦，始樂後苦。皆傷精氣，精氣竭絕，形體毀沮。暴怒傷陰，暴喜傷陽。厥氣上行，滿脈去形。愚醫治之，不知補寫，不知病情，精華日脫，邪氣乃并，此治之二過也。"⟩,
      ⟨"SW75", 2027, "善為脈者，必以比類，《奇恆》《從容》知之，為工而不知道，此診之不足貴，此治之三過也。診有三常，必問貴賤，封君敗傷，及欲侯王。故貴脫勢，雖不中邪，精神內傷，身必敗亡。始富後貧，雖不傷邪，皮焦筋屈，痿躄為攣。醫不能嚴，不能動神，外為柔弱，亂至失常，病不能移，則醫事不行，此治之四過也。"⟩,
      ⟨"SW75", 2028, "凡診者必知終始，有知餘緒，切脈問名，當合男女。離絕菀結，憂恐喜怒，五藏空虛，血氣離守，工不能知，何術之語。嘗富大傷，斬筋絕脈，身體復行，令澤不息。故傷敗結，留薄歸陽，膿積寒炅。粗工治之，亟刺陰陽，身體解散，四支轉筋，死日有期。醫不能明，不問所發，唯言死日，亦為粗工，此治之五過也。"⟩,
      ⟨"SW75", 2029, "凡此五者，皆受術不通，人事不明也。故曰：「聖人之治病也，必知天地陰陽，四時經紀，五藏六府，雌雄表裏，刺灸砭石，毒藥所主，從容人事，以明經道，貴賤貧富，各異品理，問年少長，勇怯之理，審於分部，知病本始，八正九候，診必副矣。」"⟩,
      ⟨"SW75", 2036, "帝曰：「子年少智未及邪！將言以雜合耶！夫經脈十二，絡脈三百六十五，此皆人之所明知，工之所循用也。所以不十全者，精神不專，志意不理，外內相失，故時疑殆。診不知陰陽逆從之理，此治之一失矣。"⟩,
      ⟨"SW75", 2037, "受師不卒，妄作雜術，謬言為道，更名自功。妄用砭石，後遺身咎，此治之二失也。"⟩,
      ⟨"SW75", 2038, "老子曰：「無遺身殃，是謂襲常。」蓋嫌其妄也。不適貧富貴賤之居，坐之薄厚，形之寒溫，不適飲食之宜，不別人之勇怯，不知比類，足以自亂，不足以自明，此治之三失也。"⟩,
      ⟨"SW75", 2039, "診病不問其始，憂患，飲食之失節，起居之過度，或傷於毒，不先言此，卒持寸口，何病能中，妄言作名，為粗所窮，此治之四失也。"⟩]
    premises := ["只按治之几过或几失分项。引老子不另列一失。"]
    result := "五过以四行载五项，第三第四过同在一行。四失逐行各一项。相同序号须保留所属组。"
    status := .proved
    proofs := [``entries]
    data := Json.obj [("过",listByGroup faults), ("失",listByGroup losses)] }]

end MedicalHarness.Studies.SW75

