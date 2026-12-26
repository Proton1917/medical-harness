import MedicalHarness.Studies.SWMoreCore

namespace MedicalHarness.Studies.SWMore70B
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.SWCore
open MedicalHarness.Studies.SWMoreCore

def governingRules : List Rule := [
  ⟨1588, [⟨.context, "阴精所奉"⟩], ⟨.expected, "其人寿"⟩⟩,
  ⟨1588, [⟨.context, "阳精所降"⟩], ⟨.expected, "其人夭"⟩⟩,
  ⟨1590, [⟨.subject, "西北之气"⟩], ⟨.advice, "散而寒之"⟩⟩,
  ⟨1590, [⟨.subject, "东南之气"⟩], ⟨.advice, "收而温之"⟩⟩,
  ⟨1590, [⟨.context, "假者"⟩], ⟨.advice, "反之"⟩⟩,
  ⟨1596, [⟨.context, "藏气不应不用本问"⟩], ⟨.cause, "天气制之"⟩⟩,
  ⟨1602, [⟨.subject, "厥阴"⟩, ⟨.context, "司天"⟩], ⟨.effect, "毛虫静"⟩⟩,
  ⟨1602, [⟨.subject, "厥阴"⟩, ⟨.context, "司天"⟩], ⟨.effect, "羽虫育"⟩⟩,
  ⟨1602, [⟨.subject, "厥阴"⟩, ⟨.context, "司天"⟩], ⟨.effect, "介虫不成"⟩⟩,
  ⟨1602, [⟨.subject, "厥阴"⟩, ⟨.context, "在泉"⟩], ⟨.effect, "毛虫育"⟩⟩,
  ⟨1602, [⟨.subject, "厥阴"⟩, ⟨.context, "在泉"⟩], ⟨.effect, "倮虫耗"⟩⟩,
  ⟨1602, [⟨.subject, "厥阴"⟩, ⟨.context, "在泉"⟩], ⟨.effect, "羽虫不育"⟩⟩,
  ⟨1602, [⟨.subject, "少阴"⟩, ⟨.context, "司天"⟩], ⟨.effect, "羽虫静"⟩⟩,
  ⟨1602, [⟨.subject, "少阴"⟩, ⟨.context, "司天"⟩], ⟨.effect, "介虫育"⟩⟩,
  ⟨1602, [⟨.subject, "少阴"⟩, ⟨.context, "司天"⟩], ⟨.effect, "毛虫不成"⟩⟩,
  ⟨1602, [⟨.subject, "少阴"⟩, ⟨.context, "在泉"⟩], ⟨.effect, "羽虫育"⟩⟩,
  ⟨1602, [⟨.subject, "少阴"⟩, ⟨.context, "在泉"⟩], ⟨.effect, "介虫耗不育"⟩⟩,
  ⟨1602, [⟨.subject, "太阴"⟩, ⟨.context, "司天"⟩], ⟨.effect, "倮虫静"⟩⟩,
  ⟨1602, [⟨.subject, "太阴"⟩, ⟨.context, "司天"⟩], ⟨.effect, "鳞虫育"⟩⟩,
  ⟨1602, [⟨.subject, "太阴"⟩, ⟨.context, "司天"⟩], ⟨.effect, "羽虫不成"⟩⟩,
  ⟨1602, [⟨.subject, "太阴"⟩, ⟨.context, "在泉"⟩], ⟨.effect, "倮虫育"⟩⟩,
  ⟨1602, [⟨.subject, "太阴"⟩, ⟨.context, "在泉"⟩], ⟨.effect, "鳞虫不成"⟩⟩,
  ⟨1603, [⟨.subject, "少阳"⟩, ⟨.context, "司天"⟩], ⟨.effect, "羽虫静"⟩⟩,
  ⟨1603, [⟨.subject, "少阳"⟩, ⟨.context, "司天"⟩], ⟨.effect, "毛虫育"⟩⟩,
  ⟨1603, [⟨.subject, "少阳"⟩, ⟨.context, "司天"⟩], ⟨.effect, "倮虫不成"⟩⟩,
  ⟨1603, [⟨.subject, "少阳"⟩, ⟨.context, "在泉"⟩], ⟨.effect, "羽虫育"⟩⟩,
  ⟨1603, [⟨.subject, "少阳"⟩, ⟨.context, "在泉"⟩], ⟨.effect, "介虫耗"⟩⟩,
  ⟨1603, [⟨.subject, "少阳"⟩, ⟨.context, "在泉"⟩], ⟨.effect, "毛虫不育"⟩⟩,
  ⟨1603, [⟨.subject, "阳明"⟩, ⟨.context, "司天"⟩], ⟨.effect, "介虫静"⟩⟩,
  ⟨1603, [⟨.subject, "阳明"⟩, ⟨.context, "司天"⟩], ⟨.effect, "羽虫育"⟩⟩,
  ⟨1603, [⟨.subject, "阳明"⟩, ⟨.context, "司天"⟩], ⟨.effect, "介虫不成"⟩⟩,
  ⟨1603, [⟨.subject, "阳明"⟩, ⟨.context, "在泉"⟩], ⟨.effect, "介虫育"⟩⟩,
  ⟨1603, [⟨.subject, "阳明"⟩, ⟨.context, "在泉"⟩], ⟨.effect, "毛虫耗"⟩⟩,
  ⟨1603, [⟨.subject, "阳明"⟩, ⟨.context, "在泉"⟩], ⟨.effect, "羽虫不成"⟩⟩,
  ⟨1603, [⟨.subject, "太阳"⟩, ⟨.context, "司天"⟩], ⟨.effect, "鳞虫静"⟩⟩,
  ⟨1603, [⟨.subject, "太阳"⟩, ⟨.context, "司天"⟩], ⟨.effect, "倮虫育"⟩⟩,
  ⟨1603, [⟨.subject, "太阳"⟩, ⟨.context, "在泉"⟩], ⟨.effect, "鳞虫耗"⟩⟩,
  ⟨1603, [⟨.subject, "太阳"⟩, ⟨.context, "在泉"⟩], ⟨.effect, "倮虫不育"⟩⟩,
  ⟨1604, [⟨.subject, "天"⟩], ⟨.relation, "制色"⟩⟩,
  ⟨1604, [⟨.subject, "地"⟩], ⟨.relation, "制形"⟩⟩]

theorem governingRows : Supports governingRules := everyRow _

theorem governingTest1 : Test governingRules
    [⟨.subject, "厥阴"⟩, ⟨.context, "司天"⟩]
    [⟨.subject, "厥阴"⟩, ⟨.context, "在泉"⟩] ⟨.effect, "毛虫静"⟩ :=
  test (by decide) (by decide)

theorem governingTest2 : Test governingRules
    [⟨.subject, "太阴"⟩, ⟨.context, "司天"⟩]
    [⟨.subject, "太阳"⟩, ⟨.context, "在泉"⟩] ⟨.effect, "鳞虫育"⟩ :=
  test (by decide) (by decide)

theorem governingTest3 : Test governingRules
    [⟨.subject, "阳明"⟩, ⟨.context, "司天"⟩]
    [⟨.subject, "阳明"⟩, ⟨.context, "在泉"⟩] ⟨.effect, "介虫静"⟩ :=
  test (by decide) (by decide)

theorem governingTest4 : Test governingRules
    [⟨.subject, "阳明"⟩, ⟨.context, "司天"⟩]
    [⟨.subject, "阳明"⟩, ⟨.context, "在泉"⟩] ⟨.effect, "介虫不成"⟩ :=
  test (by decide) (by decide)

def rootRules : List Rule := [
  ⟨1605, [⟨.subject, "生化之别"⟩], ⟨.relation, "五气五味五色五类五宜"⟩⟩,
  ⟨1607, [⟨.context, "根中"⟩], ⟨.title, "神机"⟩⟩,
  ⟨1607, [⟨.context, "根外"⟩], ⟨.title, "气立"⟩⟩,
  ⟨1607, [⟨.context, "神去"⟩], ⟨.effect, "机息"⟩⟩,
  ⟨1607, [⟨.context, "气止"⟩], ⟨.effect, "化绝"⟩⟩,
  ⟨1609, [⟨.context, "成熟少多不同"⟩], ⟨.cause, "地气制之"⟩⟩,
  ⟨1611, [⟨.context, "寒热燥湿"⟩], ⟨.relation, "不同其化"⟩⟩,
  ⟨1612, [⟨.context, "少阳在泉"⟩], ⟨.absence, "寒毒生"⟩⟩,
  ⟨1612, [⟨.context, "少阳在泉"⟩], ⟨.relation, "味辛"⟩⟩,
  ⟨1612, [⟨.context, "少阳在泉"⟩], ⟨.advice, "苦酸"⟩⟩,
  ⟨1612, [⟨.context, "阳明在泉"⟩], ⟨.absence, "湿毒生"⟩⟩,
  ⟨1612, [⟨.context, "阳明在泉"⟩], ⟨.relation, "味酸"⟩⟩,
  ⟨1612, [⟨.context, "阳明在泉"⟩], ⟨.advice, "辛苦甘"⟩⟩,
  ⟨1612, [⟨.context, "太阳在泉"⟩], ⟨.absence, "热毒生"⟩⟩,
  ⟨1612, [⟨.context, "太阳在泉"⟩], ⟨.relation, "味苦"⟩⟩,
  ⟨1612, [⟨.context, "太阳在泉"⟩], ⟨.advice, "淡咸"⟩⟩,
  ⟨1612, [⟨.context, "厥阴在泉"⟩], ⟨.absence, "清毒生"⟩⟩,
  ⟨1612, [⟨.context, "厥阴在泉"⟩], ⟨.relation, "味甘"⟩⟩,
  ⟨1612, [⟨.context, "厥阴在泉"⟩], ⟨.advice, "酸苦"⟩⟩,
  ⟨1612, [⟨.context, "少阴在泉"⟩], ⟨.absence, "寒毒生"⟩⟩,
  ⟨1612, [⟨.context, "少阴在泉"⟩], ⟨.relation, "味辛"⟩⟩,
  ⟨1612, [⟨.context, "少阴在泉"⟩], ⟨.advice, "辛苦甘"⟩⟩,
  ⟨1612, [⟨.context, "太阴在泉"⟩], ⟨.absence, "燥毒生"⟩⟩,
  ⟨1612, [⟨.context, "太阴在泉"⟩], ⟨.relation, "味咸"⟩⟩,
  ⟨1612, [⟨.context, "太阴在泉"⟩], ⟨.advice, "甘咸"⟩⟩,
  ⟨1613, [⟨.context, "补上下"⟩], ⟨.advice, "从"⟩⟩,
  ⟨1613, [⟨.context, "治上下"⟩], ⟨.advice, "逆"⟩⟩,
  ⟨1614, [⟨.context, "能毒"⟩], ⟨.advice, "厚药"⟩⟩,
  ⟨1614, [⟨.context, "不胜毒"⟩], ⟨.advice, "薄药"⟩⟩,
  ⟨1615, [⟨.context, "气反"⟩, ⟨.context, "病在上"⟩], ⟨.advice, "取下"⟩⟩,
  ⟨1615, [⟨.context, "气反"⟩, ⟨.context, "病在下"⟩], ⟨.advice, "取上"⟩⟩,
  ⟨1615, [⟨.context, "气反"⟩, ⟨.context, "病在中"⟩], ⟨.advice, "旁取"⟩⟩,
  ⟨1615, [⟨.context, "治热"⟩], ⟨.advice, "以寒"⟩⟩,
  ⟨1615, [⟨.context, "治热"⟩], ⟨.advice, "温行"⟩⟩,
  ⟨1615, [⟨.context, "治寒"⟩], ⟨.advice, "以热"⟩⟩,
  ⟨1615, [⟨.context, "治寒"⟩], ⟨.advice, "凉行"⟩⟩,
  ⟨1617, [⟨.context, "病在中"⟩, ⟨.context, "不实不坚"⟩, ⟨.context, "且聚且散"⟩, ⟨.absence, "积"⟩, ⟨.context, "藏虚"⟩], ⟨.advice, "补"⟩⟩]

theorem rootRows : Supports rootRules := everyRow _

theorem rootTest1 : Test rootRules
    [⟨.context, "根中"⟩]
    [⟨.context, "根外"⟩] ⟨.title, "神机"⟩ :=
  test (by decide) (by decide)

theorem rootTest2 : Test rootRules
    [⟨.context, "少阳在泉"⟩]
    [⟨.context, "少阴在泉"⟩] ⟨.advice, "苦酸"⟩ :=
  test (by decide) (by decide)

theorem rootTest3 : Test rootRules
    [⟨.context, "气反"⟩, ⟨.context, "病在上"⟩]
    [⟨.context, "气反"⟩, ⟨.context, "病在下"⟩] ⟨.advice, "取下"⟩ :=
  test (by decide) (by decide)

def findings : List Finding := [
  { id := "SW70B.governing"
    question := "五类的静、育、耗、不成和不育能否互相代替？"
    premises := ["保持各气司天和在泉两列。阳明司天同列介虫静及介虫不成，原样并存，静不释为育。",
      "各条按列出的对象与条件单向读取。未载的判断不作否定，不跨表递推。"]
    evidence := [⟨"SW70B", 1587, "帝曰：「其於壽夭何如？」"⟩,
      ⟨"SW70B", 1588, "歧伯曰：「陰精所奉，其人壽。陽精所降，其人夭。」"⟩,
      ⟨"SW70B", 1589, "帝曰：「善。其病也治之奈何？」"⟩,
      ⟨"SW70B", 1590, "歧伯曰：「西北之氣散而寒之，東南之氣收而溫之，所謂同病異治也。故曰：『氣寒氣涼，治以寒涼，行水漬之。氣溫氣熱，治以溫熱，強其內守，必同其氣，可使平也，假者反之。』」"⟩,
      ⟨"SW70B", 1591, "帝曰：「善。一州之氣，生化壽夭不同，其故何也？」"⟩,
      ⟨"SW70B", 1593, "帝曰：「其有壽夭乎？」"⟩,
      ⟨"SW70B", 1595, "帝曰：「善。其歲有不病而藏氣不應不用者何也？」"⟩,
      ⟨"SW70B", 1596, "歧伯曰：「天氣制之，氣有所從也。」"⟩,
      ⟨"SW70B", 1597, "帝曰：「願卒聞之！」"⟩,
      ⟨"SW70B", 1601, "帝曰：「歲有胎孕不育，治之不全，何氣使然？」"⟩,
      ⟨"SW70B", 1602, "歧伯曰：「六氣五類有相勝制也。同者盛之，異者衰之，此天地之道，生化之常也。故厥陰司天，毛蟲靜，羽蟲育，介蟲不成。在泉，毛蟲育，倮蟲耗，羽蟲不育。少陰司天，羽蟲靜，介蟲育，毛蟲不成。在泉，羽蟲育，介蟲耗不育。太陰司天，倮蟲靜，鱗蟲育，羽蟲不成。在泉，倮蟲育，鱗蟲不成。"⟩,
      ⟨"SW70B", 1603, "少陽司天，羽蟲靜，毛蟲育，倮蟲不成。在泉，羽蟲育，介蟲耗，毛蟲不育。陽明司天，介蟲靜，羽蟲育，介蟲不成。在泉，介蟲育，毛蟲耗，羽蟲不成。太陽司天，鱗蟲靜，倮蟲育。在泉，鱗蟲耗，倮蟲不育。諸乘所不成之運則甚也。"⟩,
      ⟨"SW70B", 1604, "故氣主有所制，歲立有所生，地氣制己勝，天氣制勝己，天制色，地制形。五類衰盛，各隨其氣之所宜也。故有胎孕不育，治之不全，此氣之常也。"⟩]
    status := .proved
    result := "厥阴毛虫司天静、在泉育。太阳在泉只有鳞虫耗之文，不因他气表格相似就补鳞虫育。阳明司天的两项可以并列。"
    proofs := [``SWCore.coherent, ``governingRows, ``governingTest1, ``governingTest2, ``governingTest3, ``governingTest4]
    data := describe governingRules [
      [⟨.subject, "厥阴"⟩, ⟨.context, "司天"⟩],
      [⟨.subject, "厥阴"⟩, ⟨.context, "在泉"⟩],
      [⟨.subject, "太阴"⟩, ⟨.context, "司天"⟩],
      [⟨.subject, "太阳"⟩, ⟨.context, "在泉"⟩],
      [⟨.subject, "阳明"⟩, ⟨.context, "司天"⟩],
      [⟨.subject, "阳明"⟩, ⟨.context, "在泉"⟩]] [
      (1587,"问精气与寿夭。"),
      (1589,"问同病异治。"),
      (1591,"一州寿夭问。"),
      (1593,"高下寿夭问。"),
      (1595,"不病而藏气不应问。"),
      (1597,"请详言。"),
      (1601,"胎孕不育问。")] },
  { id := "SW70B.root"
    question := "神机、气立和在泉六化有哪些不同的对象条件？"
    premises := ["根于中外按原段命名。在泉之毒不生与药毒程度分开，治热用寒与温而行之各记一项。",
      "各条按列出的对象与条件单向读取。未载的判断不作否定，不跨表递推。"]
    evidence := [⟨"SW70B", 1605, "所謂中根也。根于外者亦五。故生化之別，有五氣、五味、五色、五類、五宜也。」"⟩,
      ⟨"SW70B", 1606, "帝曰：「何謂也？」"⟩,
      ⟨"SW70B", 1607, "歧伯曰：「根于中者，命曰神機，神去則機息。根于外者，命曰：『氣立』，氣止則化絕。故各有制，各有勝，各有生，各有成。故曰：「不知年之所加，氣之同異，不足以言生化。」此之謂也。」"⟩,
      ⟨"SW70B", 1608, "帝曰：「氣始而生化，氣散而有形，氣布而蕃育，氣終而象變，其致一也。然而五味所資，生化有薄厚，成熟有少多，終始不同，其故何也？」"⟩,
      ⟨"SW70B", 1609, "歧伯曰：「地氣制之也，非天不生，地不長也。」"⟩,
      ⟨"SW70B", 1610, "帝曰：「願聞其道？」"⟩,
      ⟨"SW70B", 1611, "歧伯曰：「寒熱燥濕不同其化也。」"⟩,
      ⟨"SW70B", 1612, "故少陽在泉，寒毒不生，其味辛，其治苦酸，其穀蒼丹。陽明在泉，濕毒不生，其味酸，其氣濕，其治辛苦甘，其穀丹素。太陽在泉，熱毒不生，其味苦，其治淡鹹，其穀黅秬。厥陰在泉，清毒不生，其味甘，其治酸苦，其穀蒼赤，其氣專，其味正。少陰在泉，寒毒不生，其味辛，其治辛苦甘，其穀白丹。太陰在泉，燥毒不生，其味鹹，其其氣熱，其治甘鹹，其穀黅秬，化淳則鹹守，氣專則辛化而俱治。"⟩,
      ⟨"SW70B", 1613, "「故曰：『補上下者，從之。治上下者，逆之。以所在寒熱盛衰而調之。』"⟩,
      ⟨"SW70B", 1614, "「故曰：『上取下取，內取外取，以求其過。能毒者以厚藥，不勝毒者以薄藥，此之謂也。』"⟩,
      ⟨"SW70B", 1615, "「氣反者，病在上取之下，病在下取之上，病在中傍取之。治熱以寒，溫而行之。治寒以熱，涼而行之。治溫以清，冷而行之。治清以溫，熱而行之。故消之、削之、吐之、下之、補之、寫之，久新同法。」"⟩,
      ⟨"SW70B", 1616, "帝曰：「病在中，而不實不堅，且聚且散，奈何？」"⟩,
      ⟨"SW70B", 1617, "歧伯曰：「悉乎哉問也！無積者，求其藏虛則補之，藥以袪之，食以隨之，行水漬之，和其中外，可使畢已。」"⟩,
      ⟨"SW70B", 1623, "帝曰：「善。」"⟩]
    status := .proved
    result := "根中名神机，根外名气立。少阳、少阴同说寒毒不生，所治仍不同。气反时在上和在下所取相反。"
    proofs := [``SWCore.coherent, ``rootRows, ``rootTest1, ``rootTest2, ``rootTest3]
    data := describe rootRules [
      [⟨.context, "根中"⟩],
      [⟨.context, "根外"⟩],
      [⟨.context, "少阳在泉"⟩],
      [⟨.context, "少阴在泉"⟩],
      [⟨.context, "气反"⟩, ⟨.context, "病在上"⟩],
      [⟨.context, "气反"⟩, ⟨.context, "病在下"⟩]] [
      (1606,"问何谓。"),
      (1608,"成熟不同问。"),
      (1610,"问道。"),
      (1616,"中病聚散问。"),
      (1623,"赞语。")] }]

end MedicalHarness.Studies.SWMore70B

