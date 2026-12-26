import MedicalHarness.Studies.SWMoreCore

namespace MedicalHarness.Studies.SWMore74D
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.SWCore
open MedicalHarness.Studies.SWMoreCore

def insideRules : List Rule := [
  ⟨1963, [⟨.context, "辛甘"⟩, ⟨.context, "发散"⟩], ⟨.kind, "阳"⟩⟩,
  ⟨1963, [⟨.context, "酸苦"⟩, ⟨.context, "涌泄"⟩], ⟨.kind, "阴"⟩⟩,
  ⟨1963, [⟨.context, "咸"⟩, ⟨.context, "涌泄"⟩], ⟨.kind, "阴"⟩⟩,
  ⟨1963, [⟨.context, "淡"⟩, ⟨.context, "渗泄"⟩], ⟨.kind, "阳"⟩⟩,
  ⟨1965, [⟨.context, "有毒无毒之制"⟩], ⟨.advice, "以所治为主"⟩⟩,
  ⟨1965, [⟨.context, "有毒无毒之制"⟩], ⟨.advice, "适大小"⟩⟩,
  ⟨1967, [⟨.context, "君一"⟩, ⟨.context, "臣二"⟩], ⟨.title, "小制"⟩⟩,
  ⟨1967, [⟨.context, "君一"⟩, ⟨.context, "臣三"⟩, ⟨.context, "佐五"⟩], ⟨.title, "中制"⟩⟩,
  ⟨1967, [⟨.context, "君一"⟩, ⟨.context, "臣三"⟩, ⟨.context, "佐九"⟩], ⟨.title, "大制"⟩⟩,
  ⟨1973, [⟨.context, "调气"⟩], ⟨.relation, "有逆有从"⟩⟩,
  ⟨1973, [⟨.context, "调气"⟩], ⟨.relation, "有逆后从"⟩⟩,
  ⟨1973, [⟨.context, "调气"⟩], ⟨.relation, "有从后逆"⟩⟩,
  ⟨1975, [⟨.context, "由内之外"⟩], ⟨.advice, "调内"⟩⟩,
  ⟨1975, [⟨.context, "由外之内"⟩], ⟨.advice, "治外"⟩⟩,
  ⟨1975, [⟨.context, "由内之外"⟩, ⟨.context, "盛于外"⟩], ⟨.advice, "先内后外"⟩⟩,
  ⟨1975, [⟨.context, "由外之内"⟩, ⟨.context, "盛于内"⟩], ⟨.advice, "先外后内"⟩⟩,
  ⟨1975, [⟨.context, "中外不相及"⟩], ⟨.advice, "治主病"⟩⟩,
  ⟨1977, [⟨.context, "阴多"⟩, ⟨.context, "阳少"⟩], ⟨.effect, "发日远"⟩⟩,
  ⟨1977, [⟨.context, "阳多"⟩, ⟨.context, "阴少"⟩], ⟨.effect, "发日近"⟩⟩,
  ⟨1979, [⟨.context, "寒之而热"⟩], ⟨.advice, "取阴"⟩⟩,
  ⟨1979, [⟨.context, "热之而寒"⟩], ⟨.advice, "取阳"⟩⟩,
  ⟨1980, [⟨.context, "治其王气"⟩], ⟨.effect, "反"⟩⟩,
  ⟨1982, [⟨.subject, "酸"⟩], ⟨.relation, "先入肝"⟩⟩,
  ⟨1982, [⟨.subject, "苦"⟩], ⟨.relation, "先入心"⟩⟩,
  ⟨1982, [⟨.subject, "甘"⟩], ⟨.relation, "先入脾"⟩⟩,
  ⟨1982, [⟨.subject, "辛"⟩], ⟨.relation, "先入肺"⟩⟩,
  ⟨1982, [⟨.subject, "咸"⟩], ⟨.relation, "先入肾"⟩⟩,
  ⟨1988, [⟨.context, "内者"⟩], ⟨.advice, "内治"⟩⟩,
  ⟨1988, [⟨.context, "外者"⟩], ⟨.advice, "外治"⟩⟩,
  ⟨1988, [⟨.context, "微者"⟩], ⟨.advice, "调"⟩⟩,
  ⟨1988, [⟨.context, "盛者"⟩], ⟨.advice, "夺"⟩⟩]

theorem insideRows : Supports insideRules := everyRow _

theorem insideTest1 : Test insideRules
    [⟨.context, "由内之外"⟩, ⟨.context, "盛于外"⟩]
    [⟨.context, "由内之外"⟩] ⟨.advice, "先内后外"⟩ :=
  test (by decide) (by decide)

theorem insideTest2 : Test insideRules
    [⟨.context, "由外之内"⟩, ⟨.context, "盛于内"⟩]
    [⟨.context, "由内之外"⟩, ⟨.context, "盛于外"⟩] ⟨.advice, "先外后内"⟩ :=
  test (by decide) (by decide)

theorem insideTest3 : Test insideRules
    [⟨.context, "阴多"⟩, ⟨.context, "阳少"⟩]
    [⟨.context, "阳多"⟩, ⟨.context, "阴少"⟩] ⟨.effect, "发日远"⟩ :=
  test (by decide) (by decide)

theorem insideTest4 : Test insideRules
    [⟨.context, "君一"⟩, ⟨.context, "臣三"⟩, ⟨.context, "佐五"⟩]
    [⟨.context, "君一"⟩, ⟨.context, "臣三"⟩, ⟨.context, "佐九"⟩] ⟨.title, "中制"⟩ :=
  test (by decide) (by decide)

def findings : List Finding := [
  { id := "SW74D.inside"
    question := "中外传变有无盛处时，治疗先后和单取内外能否互相替代？"
    premises := ["方向与盛处分别列前提，发日远近取阴阳相对多少。五味所先入不表明只入该脏。",
      "各条按列出的对象与条件单向读取。未载的判断不作否定，不跨表递推。"]
    evidence := [⟨"SW74D", 1958, "帝曰：「願聞病機何如？」"⟩,
      ⟨"SW74D", 1962, "帝曰：「善。五味陰陽之用何如？」"⟩,
      ⟨"SW74D", 1963, "歧伯曰：「辛甘發散為陽，酸苦涌泄為陰，鹹味涌泄為陰，淡味滲泄為陽。六者或收，或散，或緩，或急，或燥，或潤，或耎，或堅，以所利而行之，調其氣使其平也。」"⟩,
      ⟨"SW74D", 1964, "帝曰：「非調氣而得者，治之奈何？有毒無毒，何先何後？願聞其道。」"⟩,
      ⟨"SW74D", 1965, "歧伯曰：「有毒無毒，所治為主，適大小為制也。」"⟩,
      ⟨"SW74D", 1966, "帝曰：「請言其制？」"⟩,
      ⟨"SW74D", 1967, "歧伯曰：「君一臣二，制之小也。君一臣三佐五，制之中也。君一臣三佐九，制之大也。寒者熱之，熱者寒之，微者逆之，甚者從之。堅者削之，客者除之，勞者溫之，結者散之，留者攻之，燥者濡之，急者緩之，散者收之，損者溫之，逸者行之，驚者平之，上之下之，摩之浴之，薄之劫之，開之發之，適事為故。」"⟩,
      ⟨"SW74D", 1968, "帝曰：「何謂逆從。」"⟩,
      ⟨"SW74D", 1972, "帝曰：「善。氣調而得者何如？」"⟩,
      ⟨"SW74D", 1973, "歧伯曰：「逆之，從之，逆而從之，從而逆之，疎氣令調，則其道也。」"⟩,
      ⟨"SW74D", 1974, "帝曰：「善。病之中外，何如？」"⟩,
      ⟨"SW74D", 1975, "歧伯曰：「從內之外者，調其內。從外之內者，治其外。從內之外而盛於外者，先調其內而後治其外。從外之內而盛於內者，先治其外而後調其內。中外不相及，則治主病。」"⟩,
      ⟨"SW74D", 1976, "帝曰：「善。火熱復，惡寒發熱，有如瘧狀，或一日發，或間數日發，其故何也？」"⟩,
      ⟨"SW74D", 1977, "歧伯曰：「勝復之氣，會遇之時，有多少也。陰氣多而陽氣少，則其發日遠。陽氣多而陰氣少，則其發日近。此勝復相薄，盛衰之節，瘧亦同法。」"⟩,
      ⟨"SW74D", 1978, "帝曰：「論言治寒以熱，治熱以寒，而方士不能廢繩墨而更其道也。有病熱者，寒之而熱，有病寒者，熱之而寒，二者皆在，新病復起，奈何治？」"⟩,
      ⟨"SW74D", 1979, "歧伯曰：「諸寒之而熱者，取之陰。熱之而寒者，取之陽。所謂求其屬也。」"⟩,
      ⟨"SW74D", 1980, "歧伯曰：「治其王氣是以反也。」"⟩,
      ⟨"SW74D", 1981, "帝曰：「不治王而然者，何也？」"⟩,
      ⟨"SW74D", 1982, "歧伯曰：「悉乎哉問也！不治五味屬也。夫五味入胃，各歸所喜攻，酸先入肝，苦先入心，甘先入脾，辛先入肺，鹹先入腎。久而增氣，物化之常也。氣增而久，夭之由也。」"⟩,
      ⟨"SW74D", 1987, "帝曰：「善。病之中外何如？」"⟩,
      ⟨"SW74D", 1988, "歧伯曰：「調氣之方，必別陰陽，定其中外，各守其鄉，內者內治，外者外治，微者調之，其次平之，盛者奪之，汗者下之，寒熱溫涼，衰之以屬，隨其攸利。謹道如法，萬舉萬全，氣血正平，長有天命。」"⟩,
      ⟨"SW74D", 1989, "帝曰：「善。」"⟩]
    status := .proved
    result := "内出而盛外才列先内后外，单有方向不能推出两步次序。外入盛内次序相反。阴多阳少与阳多阴少分别发远、发近。"
    proofs := [``SWCore.coherent, ``insideRows, ``insideTest1, ``insideTest2, ``insideTest3, ``insideTest4]
    data := describe insideRules [
      [⟨.context, "由内之外"⟩, ⟨.context, "盛于外"⟩],
      [⟨.context, "由内之外"⟩],
      [⟨.context, "由外之内"⟩, ⟨.context, "盛于内"⟩],
      [⟨.context, "阴多"⟩, ⟨.context, "阳少"⟩],
      [⟨.context, "阳多"⟩, ⟨.context, "阴少"⟩],
      [⟨.context, "君一"⟩, ⟨.context, "臣三"⟩, ⟨.context, "佐五"⟩],
      [⟨.context, "君一"⟩, ⟨.context, "臣三"⟩, ⟨.context, "佐九"⟩]] [
      (1958,"病机问。"),
      (1962,"问味的阴阳用。"),
      (1964,"问非调气而得及有毒无毒先后。"),
      (1966,"请言制。"),
      (1968,"问逆从。"),
      (1972,"问调气。"),
      (1974,"问中外。"),
      (1976,"问火热复发作间隔。"),
      (1978,"寒热治后反见问。"),
      (1981,"不治王而然问。"),
      (1987,"复问中外。"),
      (1989,"赞语。")] }]

end MedicalHarness.Studies.SWMore74D

