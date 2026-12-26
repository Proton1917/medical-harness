import MedicalHarness.Research
import MedicalHarness.Studies.SWCore

namespace MedicalHarness.Studies.SW79
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.SWCore

def rules : List Rule := [
  ⟨2047, [⟨.subject, "雷公"⟩, ⟨.context, "孟春问答"⟩], ⟨.relation, "以肝最贵"⟩⟩,
  ⟨2048, [⟨.subject, "黄帝"⟩, ⟨.context, "孟春问答"⟩], ⟨.relation, "评所言最下"⟩⟩,
  ⟨2052, [⟨.subject, "三阳"⟩], ⟨.relation, "太阳为经"⟩⟩,
  ⟨2052, [⟨.subject, "二阳"⟩], ⟨.relation, "阳明"⟩⟩,
  ⟨2052, [⟨.subject, "一阳"⟩], ⟨.relation, "少阳"⟩⟩,
  ⟨2056, [⟨.subject, "二阴二阳"⟩], ⟨.site, "肺"⟩⟩,
  ⟨2057, [⟨.subject, "二阴二阳"⟩, ⟨.context, "皆交至"⟩], ⟨.site, "肾"⟩⟩,
  ⟨2061, [⟨.time, "冬三月"⟩, ⟨.context, "病合于阳"⟩, ⟨.time, "至春正月"⟩, ⟨.sign, "脉有死征"⟩], ⟨.expected, "皆归出春"⟩⟩,
  ⟨2068, [⟨.context, "一上不下"⟩, ⟨.sign, "寒厥到膝"⟩, ⟨.group, "少"⟩, ⟨.time, "秋冬"⟩], ⟨.expected, "死"⟩⟩,
  ⟨2068, [⟨.context, "一上不下"⟩, ⟨.sign, "寒厥到膝"⟩, ⟨.group, "老"⟩, ⟨.time, "秋冬"⟩], ⟨.expected, "生"⟩⟩,
  ⟨2069, [⟨.subject, "肺气虚"⟩, ⟨.time, "得其时"⟩], ⟨.expected, "梦兵战"⟩⟩,
  ⟨2069, [⟨.subject, "肾气虚"⟩, ⟨.time, "得其时"⟩], ⟨.expected, "梦伏水中"⟩⟩,
  ⟨2069, [⟨.subject, "肝气虚"⟩, ⟨.time, "得其时"⟩], ⟨.expected, "梦伏树下"⟩⟩,
  ⟨2069, [⟨.subject, "心气虚"⟩, ⟨.time, "得其时"⟩], ⟨.expected, "梦燔灼"⟩⟩,
  ⟨2070, [⟨.subject, "脾气虚"⟩, ⟨.time, "得其时"⟩], ⟨.expected, "梦筑垣盖屋"⟩⟩,
  ⟨2073, [⟨.degree, "形气有余"⟩, ⟨.degree, "脉气不足"⟩], ⟨.expected, "死"⟩⟩,
  ⟨2073, [⟨.degree, "脉气有余"⟩, ⟨.degree, "形气不足"⟩], ⟨.expected, "生"⟩⟩,
  ⟨2084, [⟨.context, "志早悲"⟩], ⟨.sign, "涕泣俱出"⟩⟩,
  ⟨2086, [⟨.context, "风中目"⟩], ⟨.sign, "泣下"⟩⟩,
  ⟨2086, [⟨.absence, "泣出"⟩], ⟨.relation, "哭不悲"⟩⟩]

theorem speaker :
    (∀ m, Valid rules [⟨.subject, "雷公"⟩, ⟨.context, "孟春问答"⟩] m → m ⟨.relation, "以肝最贵"⟩) ∧
    OpenAt rules [⟨.subject, "黄帝"⟩, ⟨.context, "孟春问答"⟩] ⟨.relation, "以肝最贵"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem meeting :
    (∀ m, Valid rules [⟨.subject, "二阴二阳"⟩, ⟨.context, "皆交至"⟩] m → m ⟨.site, "肾"⟩) ∧
    OpenAt rules [⟨.subject, "二阴二阳"⟩] ⟨.site, "肾"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem winter :
    (∀ m, Valid rules [⟨.time, "冬三月"⟩, ⟨.context, "病合于阳"⟩, ⟨.time, "至春正月"⟩, ⟨.sign, "脉有死征"⟩] m → m ⟨.expected, "皆归出春"⟩) ∧
    OpenAt rules [⟨.time, "冬三月"⟩, ⟨.context, "病合于阳"⟩, ⟨.time, "至春正月"⟩] ⟨.expected, "皆归出春"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem older :
    (∀ m, Valid rules [⟨.context, "一上不下"⟩, ⟨.sign, "寒厥到膝"⟩, ⟨.group, "老"⟩, ⟨.time, "秋冬"⟩] m → m ⟨.expected, "生"⟩) ∧
    OpenAt rules [⟨.context, "一上不下"⟩, ⟨.sign, "寒厥到膝"⟩, ⟨.group, "少"⟩, ⟨.time, "秋冬"⟩] ⟨.expected, "生"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem dream :
    (∀ m, Valid rules [⟨.subject, "肾气虚"⟩, ⟨.time, "得其时"⟩] m → m ⟨.expected, "梦伏水中"⟩) ∧
    OpenAt rules [⟨.subject, "肾气虚"⟩] ⟨.expected, "梦伏水中"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem pulse :
    (∀ m, Valid rules [⟨.degree, "形气有余"⟩, ⟨.degree, "脉气不足"⟩] m → m ⟨.expected, "死"⟩) ∧
    OpenAt rules [⟨.degree, "脉气有余"⟩, ⟨.degree, "形气不足"⟩] ⟨.expected, "死"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem tears :
    (∀ m, Valid rules [⟨.context, "志早悲"⟩] m → m ⟨.sign, "涕泣俱出"⟩) ∧
    OpenAt rules [⟨.context, "风中目"⟩] ⟨.sign, "涕泣俱出"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem cry :
    (∀ m, Valid rules [⟨.absence, "泣出"⟩] m → m ⟨.relation, "哭不悲"⟩) ∧
    OpenAt rules [⟨.sign, "泣出少"⟩] ⟨.relation, "哭不悲"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

def examples := records rules [
  [⟨.subject, "雷公"⟩, ⟨.context, "孟春问答"⟩],
  [⟨.subject, "黄帝"⟩, ⟨.context, "孟春问答"⟩],
  [⟨.subject, "二阴二阳"⟩, ⟨.context, "皆交至"⟩],
  [⟨.subject, "二阴二阳"⟩],
  [⟨.time, "冬三月"⟩, ⟨.context, "病合于阳"⟩, ⟨.time, "至春正月"⟩, ⟨.sign, "脉有死征"⟩],
  [⟨.time, "冬三月"⟩, ⟨.context, "病合于阳"⟩, ⟨.time, "至春正月"⟩],
  [⟨.context, "一上不下"⟩, ⟨.sign, "寒厥到膝"⟩, ⟨.group, "老"⟩, ⟨.time, "秋冬"⟩],
  [⟨.context, "一上不下"⟩, ⟨.sign, "寒厥到膝"⟩, ⟨.group, "少"⟩, ⟨.time, "秋冬"⟩],
  [⟨.subject, "肾气虚"⟩, ⟨.time, "得其时"⟩],
  [⟨.subject, "肾气虚"⟩],
  [⟨.degree, "形气有余"⟩, ⟨.degree, "脉气不足"⟩],
  [⟨.degree, "脉气有余"⟩, ⟨.degree, "形气不足"⟩],
  [⟨.context, "志早悲"⟩],
  [⟨.context, "风中目"⟩],
  [⟨.absence, "泣出"⟩],
  [⟨.sign, "泣出少"⟩]]

def findings : List Finding := [
  { id := "SW79.name"
    question := "同称二阴二阳时加皆交至有何影响？"
    evidence := [⟨"SW79", 2046, "孟春始至，黃帝燕坐，臨觀八極，正八風之氣，而問雷公曰：「陰陽之類，經脈之道，五中所主，何藏最貴。」"⟩,
      ⟨"SW79", 2047, "雷公對曰：「春，甲乙，青，中主肝，治七十二日，是脈之主時，臣以其藏最貴。」"⟩,
      ⟨"SW79", 2048, "帝曰：「卻念《上下經》《陰陽》《從容》，子所言貴，最其下也。」"⟩,
      ⟨"SW79", 2052, "帝曰：「所謂三陽者，太陽為經。三陽脈至手太陰，弦浮而不沉，决以度察，以心合之陰陽之論。所謂二陽者，陽明也。至手太陰，弦而沉急不鼓，炅至以病皆死。一陽者，少陽也。至手太陰，上連人迎，弦急懸不絕，此少陽之病也。專陰則死。"⟩,
      ⟨"SW79", 2056, "二陽一陰，陽明主病，不勝一陰，耎而動，九竅皆沉。三陽一陰，太陽脈勝，一陰不能止，內亂五藏，外為驚駭。二陰二陽，病在肺，少陰脈沉，勝肺傷脾，外傷四支。"⟩,
      ⟨"SW79", 2057, "二陰二陽，皆交至，病在腎，罵詈妄行，巔疾為狂。二陰一陽，病出於腎，陰氣客遊於心，脘下空竅堤閉塞不通，四支別離。一陰一陽代絕，此陰氣至心，上下無常，出入不知，喉咽乾燥，病在土脾。二陽三陰至陰皆在，陰不過陽，陽氣不能止陰，陰陽並絕，浮為血瘕，沉為膿胕。陰陽皆壯，下至陰陽。上合昭昭，下合冥冥。診决死生之期，遂合歲首。」"⟩,
      ⟨"SW79", 2061, "黃帝曰：「冬三月之病，病合於陽者，至春正月，脈有死徵，皆歸出春。冬三月之病，在理已盡，草與柳葉皆殺。春陰陽皆絕，期在孟春。"⟩]
    premises := ["孟春问答保留两人立场。二阴二阳分别按无附语、加皆交至登记，暂不另设病位互斥。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "雷公所贵不能代作黄帝答语。仅有二阴二阳可由前句得肺，后句的肾另需皆交至。冬病判断还须核到春季脉征。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``speaker, ``meeting, ``winter]
    data := examples },
  { id := "SW79.subject"
    question := "换人群、时点或交换形气脉气后，原有判断是否保留？"
    evidence := [⟨"SW79", 2068, "答曰：「一上不下，寒厥到膝，少者秋冬死，老者秋冬生。氣上不下，頭痛巔疾。求陽不得，求陰不審，五部隔無徵，若居曠野，若伏空室，緜緜乎，屬不滿日。"⟩,
      ⟨"SW79", 2069, "是以少氣之厥，令人妄夢，其極至迷。三陽絕三陰微，是為少氣。是以肺氣虛，則使人夢見白物，見人斬，血藉藉，得其時則夢見兵戰。腎氣虛，則使人夢見舟船溺人，得其時則夢伏水中，若有畏恐。肝氣虛，則夢見菌香生草，得其時則夢伏樹下，不敢起。心氣虛則夢救火陽物，得其時則夢燔灼。"⟩,
      ⟨"SW79", 2070, "脾氣虛，則夢飲食不足。得其時則夢築垣蓋屋。此皆五藏氣虛，陽氣有餘，陰氣不足。合之五診，調之陰陽，以在經脈。"⟩,
      ⟨"SW79", 2073, "是以形弱氣虛，死。形氣有餘，脈氣不足，死。脈氣有餘，形氣不足，生。是以診有大方，坐起有常。出入有行，以轉神明。必清必淨，上觀下觀，司八正邪，別五中部，按脈動靜。循尺滑濇寒溫之意，視其大小，合之病能，逆從以得，復知病名，診可十全，不失人情，故診之或視息視意，故不失條理，道甚明察，故能長久，不知此道，失經絕理，亡言妄期，此謂失道。」"⟩]
    premises := ["少老依原词，得其时不补定具体日期。两种有余不足各归其对象。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "老少所记生死异，肾气虚梦伏水中有得其时限定。形气与脉气的有余不足互换后所述结论相反。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``older, ``dream, ``pulse]
    data := examples },
  { id := "SW79.tears"
    question := "少泣、泣不出和风中目是否属同一情形？"
    evidence := [⟨"SW79", 2079, "公請問：「哭泣而淚不出者，若出而少涕，其故何也。」"⟩,
      ⟨"SW79", 2084, "「是以俱悲則神氣傳於心精，上不傳於志，而志獨悲，故泣出也。泣涕者，腦也。腦者，陰也。髓者，骨之充也。故腦滲為涕。志者，骨之主也，是以水流而涕從之者，其行類也。夫涕之與泣者，譬如人之兄弟，急則俱死，生則俱生。其志以早悲，是以涕泣俱出而橫行也。夫人涕泣俱出而相從者，所屬之類也。」"⟩,
      ⟨"SW79", 2085, "雷公曰：「大矣。請問人哭泣而淚不出者，若出而少，涕不從之，何也？」"⟩,
      ⟨"SW79", 2086, "帝曰：「夫泣不出者，哭不悲也。不泣者，神不慈也。神不慈則志不悲，陰陽相持，泣安能獨來。夫志悲者，惋惋則冲陰，冲陰則志去目，志去則神不守精，精神去目，涕泣出也。且子獨不誦不念，夫經言乎厥則目無所見，夫人厥則陽氣并於上，陰氣并於下。陽并於上，則火獨光也。陰并於下，則足寒，足寒則脹也。夫一水不勝五火，故目眥盲。是以衝風，泣下而不止。夫風之中目也，陽氣內守於精，是火氣燔目，故見風則泣下也。有以比之，夫火疾風生，乃能雨，此之類也。」"⟩]
    premises := ["限第八十一篇的问答，志早悲与风中目分开，泣与涕分开。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "泣少不能当作泣不出。风中目记泣下，不能从这句再推出涕泣俱出。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``tears, ``cry]
    data := examples }]

end MedicalHarness.Studies.SW79

