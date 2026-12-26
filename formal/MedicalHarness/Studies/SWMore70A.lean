import MedicalHarness.Studies.SWMoreCore

namespace MedicalHarness.Studies.SWMore70A
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.SWCore
open MedicalHarness.Studies.SWMoreCore

def normalRules : List Rule := [
  ⟨1537, [⟨.subject, "敷和"⟩], ⟨.relation, "藏肝"⟩⟩,
  ⟨1537, [⟨.subject, "敷和"⟩], ⟨.relation, "畏清"⟩⟩,
  ⟨1537, [⟨.subject, "敷和"⟩], ⟨.relation, "主目"⟩⟩,
  ⟨1537, [⟨.subject, "敷和"⟩], ⟨.relation, "谷麻"⟩⟩,
  ⟨1537, [⟨.subject, "敷和"⟩], ⟨.relation, "果李"⟩⟩,
  ⟨1537, [⟨.subject, "敷和"⟩], ⟨.relation, "实核"⟩⟩,
  ⟨1537, [⟨.subject, "敷和"⟩], ⟨.relation, "应春"⟩⟩,
  ⟨1537, [⟨.subject, "敷和"⟩], ⟨.relation, "虫毛"⟩⟩,
  ⟨1537, [⟨.subject, "敷和"⟩], ⟨.relation, "畜犬"⟩⟩,
  ⟨1538, [⟨.subject, "敷和"⟩], ⟨.relation, "色苍"⟩⟩,
  ⟨1538, [⟨.subject, "敷和"⟩], ⟨.relation, "养筋"⟩⟩,
  ⟨1538, [⟨.subject, "敷和"⟩], ⟨.sign, "里急支满"⟩⟩,
  ⟨1538, [⟨.subject, "敷和"⟩], ⟨.relation, "味酸"⟩⟩,
  ⟨1538, [⟨.subject, "敷和"⟩], ⟨.relation, "音角"⟩⟩,
  ⟨1538, [⟨.subject, "敷和"⟩], ⟨.number, "八"⟩⟩,
  ⟨1540, [⟨.subject, "升明"⟩], ⟨.relation, "藏心"⟩⟩,
  ⟨1540, [⟨.subject, "升明"⟩], ⟨.relation, "畏寒"⟩⟩,
  ⟨1540, [⟨.subject, "升明"⟩], ⟨.relation, "主舌"⟩⟩,
  ⟨1540, [⟨.subject, "升明"⟩], ⟨.relation, "谷麦"⟩⟩,
  ⟨1540, [⟨.subject, "升明"⟩], ⟨.relation, "果杏"⟩⟩,
  ⟨1540, [⟨.subject, "升明"⟩], ⟨.relation, "实络"⟩⟩,
  ⟨1540, [⟨.subject, "升明"⟩], ⟨.relation, "应夏"⟩⟩,
  ⟨1540, [⟨.subject, "升明"⟩], ⟨.relation, "虫羽"⟩⟩,
  ⟨1540, [⟨.subject, "升明"⟩], ⟨.relation, "畜马"⟩⟩,
  ⟨1541, [⟨.subject, "升明"⟩], ⟨.relation, "色赤"⟩⟩,
  ⟨1541, [⟨.subject, "升明"⟩], ⟨.relation, "养血"⟩⟩,
  ⟨1541, [⟨.subject, "升明"⟩], ⟨.sign, "瞤瘛"⟩⟩,
  ⟨1541, [⟨.subject, "升明"⟩], ⟨.relation, "味苦"⟩⟩,
  ⟨1541, [⟨.subject, "升明"⟩], ⟨.relation, "音徵"⟩⟩,
  ⟨1541, [⟨.subject, "升明"⟩], ⟨.number, "七"⟩⟩,
  ⟨1543, [⟨.subject, "备化"⟩], ⟨.relation, "藏脾"⟩⟩,
  ⟨1543, [⟨.subject, "备化"⟩], ⟨.relation, "畏风"⟩⟩,
  ⟨1543, [⟨.subject, "备化"⟩], ⟨.relation, "主口"⟩⟩,
  ⟨1543, [⟨.subject, "备化"⟩], ⟨.relation, "谷稷"⟩⟩,
  ⟨1543, [⟨.subject, "备化"⟩], ⟨.relation, "果枣"⟩⟩,
  ⟨1543, [⟨.subject, "备化"⟩], ⟨.relation, "实肉"⟩⟩,
  ⟨1543, [⟨.subject, "备化"⟩], ⟨.relation, "应长夏"⟩⟩,
  ⟨1543, [⟨.subject, "备化"⟩], ⟨.relation, "虫倮"⟩⟩,
  ⟨1543, [⟨.subject, "备化"⟩], ⟨.relation, "畜牛"⟩⟩,
  ⟨1544, [⟨.subject, "备化"⟩], ⟨.relation, "色黄"⟩⟩,
  ⟨1544, [⟨.subject, "备化"⟩], ⟨.relation, "养肉"⟩⟩,
  ⟨1544, [⟨.subject, "备化"⟩], ⟨.sign, "否"⟩⟩,
  ⟨1544, [⟨.subject, "备化"⟩], ⟨.relation, "味甘"⟩⟩,
  ⟨1544, [⟨.subject, "备化"⟩], ⟨.relation, "音宫"⟩⟩,
  ⟨1544, [⟨.subject, "备化"⟩], ⟨.number, "五"⟩⟩,
  ⟨1546, [⟨.subject, "审平"⟩], ⟨.relation, "藏肺"⟩⟩,
  ⟨1546, [⟨.subject, "审平"⟩], ⟨.relation, "畏热"⟩⟩,
  ⟨1546, [⟨.subject, "审平"⟩], ⟨.relation, "主鼻"⟩⟩,
  ⟨1546, [⟨.subject, "审平"⟩], ⟨.relation, "谷稻"⟩⟩,
  ⟨1546, [⟨.subject, "审平"⟩], ⟨.relation, "果桃"⟩⟩,
  ⟨1546, [⟨.subject, "审平"⟩], ⟨.relation, "实壳"⟩⟩,
  ⟨1546, [⟨.subject, "审平"⟩], ⟨.relation, "应秋"⟩⟩,
  ⟨1546, [⟨.subject, "审平"⟩], ⟨.relation, "虫介"⟩⟩,
  ⟨1546, [⟨.subject, "审平"⟩], ⟨.relation, "畜鸡"⟩⟩,
  ⟨1546, [⟨.subject, "审平"⟩], ⟨.relation, "色白"⟩⟩,
  ⟨1546, [⟨.subject, "审平"⟩], ⟨.relation, "养皮毛"⟩⟩,
  ⟨1546, [⟨.subject, "审平"⟩], ⟨.sign, "咳"⟩⟩,
  ⟨1546, [⟨.subject, "审平"⟩], ⟨.relation, "味辛"⟩⟩,
  ⟨1546, [⟨.subject, "审平"⟩], ⟨.relation, "音商"⟩⟩,
  ⟨1546, [⟨.subject, "审平"⟩], ⟨.number, "九"⟩⟩,
  ⟨1548, [⟨.subject, "静顺"⟩], ⟨.relation, "藏肾"⟩⟩,
  ⟨1548, [⟨.subject, "静顺"⟩], ⟨.relation, "畏湿"⟩⟩,
  ⟨1548, [⟨.subject, "静顺"⟩], ⟨.relation, "主二阴"⟩⟩,
  ⟨1548, [⟨.subject, "静顺"⟩], ⟨.relation, "谷豆"⟩⟩,
  ⟨1548, [⟨.subject, "静顺"⟩], ⟨.relation, "果栗"⟩⟩,
  ⟨1548, [⟨.subject, "静顺"⟩], ⟨.relation, "实濡"⟩⟩,
  ⟨1548, [⟨.subject, "静顺"⟩], ⟨.relation, "应冬"⟩⟩,
  ⟨1548, [⟨.subject, "静顺"⟩], ⟨.relation, "虫鳞"⟩⟩,
  ⟨1548, [⟨.subject, "静顺"⟩], ⟨.relation, "畜彘"⟩⟩,
  ⟨1549, [⟨.subject, "静顺"⟩], ⟨.relation, "色黑"⟩⟩,
  ⟨1549, [⟨.subject, "静顺"⟩], ⟨.relation, "养骨髓"⟩⟩,
  ⟨1549, [⟨.subject, "静顺"⟩], ⟨.sign, "厥"⟩⟩,
  ⟨1549, [⟨.subject, "静顺"⟩], ⟨.relation, "味咸"⟩⟩,
  ⟨1549, [⟨.subject, "静顺"⟩], ⟨.relation, "音羽"⟩⟩,
  ⟨1549, [⟨.subject, "静顺"⟩], ⟨.number, "六"⟩⟩]

theorem normalRows : Supports normalRules := everyRow _

theorem normalTest1 : Test normalRules
    [⟨.subject, "敷和"⟩]
    [⟨.subject, "备化"⟩] ⟨.relation, "养筋"⟩ :=
  test (by decide) (by decide)

theorem normalTest2 : Test normalRules
    [⟨.subject, "审平"⟩]
    [⟨.subject, "静顺"⟩] ⟨.relation, "主鼻"⟩ :=
  test (by decide) (by decide)

def changesRules : List Rule := [
  ⟨1551, [⟨.subject, "委和"⟩], ⟨.relation, "藏肝"⟩⟩,
  ⟨1551, [⟨.subject, "委和"⟩], ⟨.relation, "果枣李"⟩⟩,
  ⟨1551, [⟨.subject, "委和"⟩], ⟨.relation, "谷稷稻"⟩⟩,
  ⟨1551, [⟨.subject, "委和"⟩], ⟨.relation, "味酸辛"⟩⟩,
  ⟨1551, [⟨.subject, "委和"⟩], ⟨.relation, "色白苍"⟩⟩,
  ⟨1551, [⟨.subject, "委和"⟩], ⟨.relation, "声角商"⟩⟩,
  ⟨1552, [⟨.subject, "委和"⟩], ⟨.sign, "摇动注恐"⟩⟩,
  ⟨1552, [⟨.subject, "委和"⟩], ⟨.relation, "从金化"⟩⟩,
  ⟨1553, [⟨.subject, "委和"⟩, ⟨.context, "萧飋肃杀"⟩], ⟨.effect, "炎赫沸腾"⟩⟩,
  ⟨1553, [⟨.subject, "委和"⟩, ⟨.context, "萧飋肃杀"⟩], ⟨.relation, "眚三"⟩⟩,
  ⟨1555, [⟨.subject, "伏明"⟩], ⟨.relation, "藏心"⟩⟩,
  ⟨1555, [⟨.subject, "伏明"⟩], ⟨.relation, "果栗桃"⟩⟩,
  ⟨1555, [⟨.subject, "伏明"⟩], ⟨.relation, "谷豆稻"⟩⟩,
  ⟨1555, [⟨.subject, "伏明"⟩], ⟨.relation, "味苦咸"⟩⟩,
  ⟨1555, [⟨.subject, "伏明"⟩], ⟨.relation, "色玄丹"⟩⟩,
  ⟨1556, [⟨.subject, "伏明"⟩], ⟨.relation, "声徵羽"⟩⟩,
  ⟨1556, [⟨.subject, "伏明"⟩], ⟨.sign, "昏惑悲忘"⟩⟩,
  ⟨1556, [⟨.subject, "伏明"⟩], ⟨.relation, "从水化"⟩⟩,
  ⟨1557, [⟨.subject, "伏明"⟩, ⟨.context, "凝惨凓冽"⟩], ⟨.effect, "暴雨霖霪"⟩⟩,
  ⟨1557, [⟨.subject, "伏明"⟩, ⟨.context, "凝惨凓冽"⟩], ⟨.relation, "眚九"⟩⟩,
  ⟨1559, [⟨.subject, "卑监"⟩], ⟨.relation, "藏脾"⟩⟩,
  ⟨1559, [⟨.subject, "卑监"⟩], ⟨.relation, "果李栗"⟩⟩,
  ⟨1559, [⟨.subject, "卑监"⟩], ⟨.relation, "谷豆麻"⟩⟩,
  ⟨1559, [⟨.subject, "卑监"⟩], ⟨.relation, "味酸甘"⟩⟩,
  ⟨1559, [⟨.subject, "卑监"⟩], ⟨.relation, "色苍黄"⟩⟩,
  ⟨1560, [⟨.subject, "卑监"⟩], ⟨.relation, "声宫角"⟩⟩,
  ⟨1560, [⟨.subject, "卑监"⟩], ⟨.sign, "留满否塞"⟩⟩,
  ⟨1560, [⟨.subject, "卑监"⟩], ⟨.relation, "从木化"⟩⟩,
  ⟨1561, [⟨.subject, "卑监"⟩, ⟨.context, "振拉飘扬"⟩], ⟨.effect, "苍干散落"⟩⟩,
  ⟨1561, [⟨.subject, "卑监"⟩, ⟨.context, "振拉飘扬"⟩], ⟨.relation, "眚四维"⟩⟩,
  ⟨1563, [⟨.subject, "从革"⟩], ⟨.relation, "藏肺"⟩⟩,
  ⟨1563, [⟨.subject, "从革"⟩], ⟨.relation, "果李杏"⟩⟩,
  ⟨1563, [⟨.subject, "从革"⟩], ⟨.relation, "谷麻麦"⟩⟩,
  ⟨1563, [⟨.subject, "从革"⟩], ⟨.relation, "味苦辛"⟩⟩,
  ⟨1563, [⟨.subject, "从革"⟩], ⟨.relation, "色白丹"⟩⟩,
  ⟨1564, [⟨.subject, "从革"⟩], ⟨.relation, "声商徵"⟩⟩,
  ⟨1564, [⟨.subject, "从革"⟩], ⟨.sign, "嚏咳鼽衄"⟩⟩,
  ⟨1564, [⟨.subject, "从革"⟩], ⟨.relation, "从火化"⟩⟩,
  ⟨1565, [⟨.subject, "从革"⟩, ⟨.context, "炎光赫烈"⟩], ⟨.effect, "冰雪霜雹"⟩⟩,
  ⟨1565, [⟨.subject, "从革"⟩, ⟨.context, "炎光赫烈"⟩], ⟨.relation, "眚七"⟩⟩,
  ⟨1567, [⟨.subject, "涸流"⟩], ⟨.relation, "藏肾"⟩⟩,
  ⟨1567, [⟨.subject, "涸流"⟩], ⟨.relation, "果枣杏"⟩⟩,
  ⟨1567, [⟨.subject, "涸流"⟩], ⟨.relation, "谷黍稷"⟩⟩,
  ⟨1567, [⟨.subject, "涸流"⟩], ⟨.relation, "味甘咸"⟩⟩,
  ⟨1567, [⟨.subject, "涸流"⟩], ⟨.relation, "色黅玄"⟩⟩,
  ⟨1568, [⟨.subject, "涸流"⟩], ⟨.relation, "声羽宫"⟩⟩,
  ⟨1568, [⟨.subject, "涸流"⟩], ⟨.sign, "痿厥坚下"⟩⟩,
  ⟨1568, [⟨.subject, "涸流"⟩], ⟨.relation, "从土化"⟩⟩,
  ⟨1569, [⟨.subject, "涸流"⟩, ⟨.context, "埃昏骤雨"⟩], ⟨.effect, "振拉摧拔"⟩⟩,
  ⟨1569, [⟨.subject, "涸流"⟩, ⟨.context, "埃昏骤雨"⟩], ⟨.relation, "眚一"⟩⟩,
  ⟨1571, [⟨.subject, "发生"⟩], ⟨.relation, "谷麻稻"⟩⟩,
  ⟨1571, [⟨.subject, "发生"⟩], ⟨.relation, "果李桃"⟩⟩,
  ⟨1571, [⟨.subject, "发生"⟩], ⟨.relation, "色青黄白"⟩⟩,
  ⟨1571, [⟨.subject, "发生"⟩], ⟨.relation, "味酸甘辛"⟩⟩,
  ⟨1571, [⟨.subject, "发生"⟩], ⟨.relation, "象春"⟩⟩,
  ⟨1572, [⟨.subject, "发生"⟩], ⟨.relation, "藏肝脾"⟩⟩,
  ⟨1572, [⟨.subject, "发生"⟩], ⟨.sign, "怒"⟩⟩,
  ⟨1574, [⟨.subject, "赫曦"⟩], ⟨.relation, "谷麦豆"⟩⟩,
  ⟨1574, [⟨.subject, "赫曦"⟩], ⟨.relation, "果杏栗"⟩⟩,
  ⟨1574, [⟨.subject, "赫曦"⟩], ⟨.relation, "色赤白玄"⟩⟩,
  ⟨1574, [⟨.subject, "赫曦"⟩], ⟨.relation, "味苦辛咸"⟩⟩,
  ⟨1574, [⟨.subject, "赫曦"⟩], ⟨.relation, "象夏"⟩⟩,
  ⟨1575, [⟨.subject, "赫曦"⟩], ⟨.relation, "藏心肺"⟩⟩,
  ⟨1575, [⟨.subject, "赫曦"⟩], ⟨.sign, "笑疟疮疡血流狂妄目赤"⟩⟩,
  ⟨1577, [⟨.subject, "敦阜"⟩], ⟨.relation, "谷稷麻"⟩⟩,
  ⟨1577, [⟨.subject, "敦阜"⟩], ⟨.relation, "果枣李"⟩⟩,
  ⟨1577, [⟨.subject, "敦阜"⟩], ⟨.relation, "色黅玄苍"⟩⟩,
  ⟨1577, [⟨.subject, "敦阜"⟩], ⟨.relation, "味甘咸酸"⟩⟩,
  ⟨1577, [⟨.subject, "敦阜"⟩], ⟨.relation, "象长夏"⟩⟩,
  ⟨1578, [⟨.subject, "敦阜"⟩], ⟨.relation, "藏脾肾"⟩⟩,
  ⟨1578, [⟨.subject, "敦阜"⟩], ⟨.sign, "腹满四肢不举"⟩⟩,
  ⟨1580, [⟨.subject, "坚成"⟩], ⟨.relation, "谷稻黍"⟩⟩,
  ⟨1580, [⟨.subject, "坚成"⟩], ⟨.relation, "果桃杏"⟩⟩,
  ⟨1580, [⟨.subject, "坚成"⟩], ⟨.relation, "色白青丹"⟩⟩,
  ⟨1580, [⟨.subject, "坚成"⟩], ⟨.relation, "味辛酸苦"⟩⟩,
  ⟨1580, [⟨.subject, "坚成"⟩], ⟨.relation, "象秋"⟩⟩,
  ⟨1581, [⟨.subject, "坚成"⟩], ⟨.relation, "藏肺肝"⟩⟩,
  ⟨1581, [⟨.subject, "坚成"⟩], ⟨.sign, "喘喝胸凭仰息"⟩⟩,
  ⟨1583, [⟨.subject, "流衍"⟩], ⟨.relation, "谷豆稷"⟩⟩,
  ⟨1583, [⟨.subject, "流衍"⟩], ⟨.relation, "果栗枣"⟩⟩,
  ⟨1583, [⟨.subject, "流衍"⟩], ⟨.relation, "色黑丹黅"⟩⟩,
  ⟨1583, [⟨.subject, "流衍"⟩], ⟨.relation, "味咸苦甘"⟩⟩,
  ⟨1583, [⟨.subject, "流衍"⟩], ⟨.relation, "象冬"⟩⟩,
  ⟨1584, [⟨.subject, "流衍"⟩], ⟨.relation, "藏肾心"⟩⟩,
  ⟨1584, [⟨.subject, "流衍"⟩], ⟨.sign, "胀"⟩⟩]

theorem changesRows : Supports changesRules := everyRow _

theorem changesTest1 : Test changesRules
    [⟨.subject, "委和"⟩]
    [⟨.subject, "发生"⟩] ⟨.relation, "从金化"⟩ :=
  test (by decide) (by decide)

theorem changesTest2 : Test changesRules
    [⟨.subject, "发生"⟩]
    [⟨.subject, "委和"⟩] ⟨.relation, "藏肝脾"⟩ :=
  test (by decide) (by decide)

theorem changesTest3 : Test changesRules
    [⟨.subject, "涸流"⟩, ⟨.context, "埃昏骤雨"⟩]
    [⟨.subject, "涸流"⟩] ⟨.effect, "振拉摧拔"⟩ :=
  test (by decide) (by decide)

def findings : List Finding := [
  { id := "SW70A.normal"
    question := "平气五纪中所主、所养、数与所畏能否跨纪沿用？"
    premises := ["按平气各纪逐列，主与养分开。静顺的主二阴照本句。",
      "各条按列出的对象与条件单向读取。未载的判断不作否定，不跨表递推。"]
    evidence := [⟨"SW70A", 1537, "其藏肝。肝其畏清。其主目。其穀麻。其果李。其實核。其應春。其蟲毛。其畜犬。"⟩,
      ⟨"SW70A", 1538, "其色蒼。其養筋。其病裏急支滿。其味酸。其音角。其物中堅。其數八。"⟩,
      ⟨"SW70A", 1540, "其藏心。心其畏寒。其主舌。其穀麥。其果杏。其實絡。其應夏。其蟲羽。其畜馬。"⟩,
      ⟨"SW70A", 1541, "其色赤。其養血，其病瞤瘛。其味苦。其音徵。其物脈。其數七。"⟩,
      ⟨"SW70A", 1543, "其藏脾。脾其畏風。其主口。其穀稷。其果棗。其實肉。其應長夏。其蟲倮。其畜牛。"⟩,
      ⟨"SW70A", 1544, "其色黃。其養肉。其病否。其味甘。其音宮。其物膚。其數五。"⟩,
      ⟨"SW70A", 1546, "其藏肺。肺其畏熱。其主鼻。其穀稻。其果桃。其實殼。其應秋。其蟲介。其畜雞。其色白。其養皮毛。其病欬。其味辛。其音商。其物外堅。其數九。"⟩,
      ⟨"SW70A", 1548, "其藏腎。腎其畏濕。其主二陰。其穀豆。其果栗。其實濡。其應冬。其蟲鱗。其畜彘。"⟩,
      ⟨"SW70A", 1549, "其色黑。其養骨髓。其病厥。其味鹹。其音羽。其物濡。其數六。故生而勿殺，長而勿罰，化而勿制，收而勿害，藏而勿抑，是謂平氣。"⟩]
    status := .proved
    result := "敷和主目而养筋。静顺主二阴，不能承审平的主鼻。各纪数值另列，不作年数。"
    proofs := [``SWCore.coherent, ``normalRows, ``normalTest1, ``normalTest2]
    data := describe normalRules [
      [⟨.subject, "敷和"⟩],
      [⟨.subject, "备化"⟩],
      [⟨.subject, "审平"⟩],
      [⟨.subject, "静顺"⟩]] [
      ] },
  { id := "SW70A.changes"
    question := "不及五纪的从化和太过五纪的所藏，能否互相补列？"
    premises := ["从化、眚、实列病候和色味各归本纪，双脏合称不当作单一新脏。",
      "各条按列出的对象与条件单向读取。未载的判断不作否定，不跨表递推。"]
    evidence := [⟨"SW70A", 1551, "其藏肝。其果棗李。其實核殼。其穀稷稻。其味酸辛。其色白蒼。其畜犬雞。其蟲毛介。其主霧露淒滄。其聲角商。"⟩,
      ⟨"SW70A", 1552, "其病搖動注恐。從金化也。少角與判商同。上角與正角同。上商與正商同。其病支廢、癰腫、瘡瘍。其甘蟲。邪傷肝也。上宮與正宮同。"⟩,
      ⟨"SW70A", 1553, "蕭飋肅殺，則炎赫沸騰。眚於三。所謂復也。其主飛蠹蛆雉。迺為雷霆。"⟩,
      ⟨"SW70A", 1555, "其藏心。其果栗桃。其實絡濡。其穀豆稻。其味苦鹹。其色玄丹。其畜馬彘。其蟲羽鱗。其主冰雪霜寒。"⟩,
      ⟨"SW70A", 1556, "其聲徵羽。其病昏惑悲忘。從水化也。少徵與少羽同。上商與正商同。邪傷心也。"⟩,
      ⟨"SW70A", 1557, "凝慘凓冽，則暴雨霖霪。眚於九。其主驟注，雷霆震驚。沉霠淫雨。"⟩,
      ⟨"SW70A", 1559, "其藏脾。其果李栗。其實濡核。穀豆麻。其味酸甘。其色蒼黃。其畜牛犬。其蟲倮毛。其主飄怒振發。"⟩,
      ⟨"SW70A", 1560, "其聲宮角。其病留滿否塞。從木化也。少宮與少角同。上宮與正宮同。上角與正角同。其病飧泄。邪傷脾也。"⟩,
      ⟨"SW70A", 1561, "振拉飄揚，則蒼乾散落。其眚四維。其主敗折虎狼。清氣迺用，生政迺辱。"⟩,
      ⟨"SW70A", 1563, "其藏肺。其果李杏。其實殼絡。其穀麻麥。其味苦辛。其色白丹。其畜雞羊。其蟲介羽。其主明曜炎爍。"⟩,
      ⟨"SW70A", 1564, "其聲商徵。其病嚏欬鼽衂。從火化也。少商與少徵同。上商與正商同。上角與正角同。邪傷肺也。"⟩,
      ⟨"SW70A", 1565, "炎光赫烈，則冰雪霜雹。眚於七。其主鱗伏彘鼠。歲氣早至，迺生大寒。"⟩,
      ⟨"SW70A", 1567, "其藏腎。其果棗杏。其實濡肉。其穀黍稷。其味甘鹹。其色黅玄。其畜彘牛。其蟲鱗倮。其主埃鬱昏翳。"⟩,
      ⟨"SW70A", 1568, "其聲羽宮。其病痿厥堅下。從土化也。少羽與少宮同。上宮與正宮同。其病癃閟。邪傷腎也。"⟩,
      ⟨"SW70A", 1569, "埃昏驟雨，則振拉摧拔。眚於一。其主毛顯，狐狢變化不藏。故乘危而行，不速而至，暴虐無德，災反及之，微者復微，甚者復甚，氣之常也。"⟩,
      ⟨"SW70A", 1571, "其穀麻稻。其畜雞犬。其果李桃。其色青黃白。其味酸甘辛。其象春。其經足厥陰少陽。"⟩,
      ⟨"SW70A", 1572, "其藏肝脾。其蟲毛介。其物中堅外堅。其病怒。太角與上商同。上徵則其氣逆，其病吐利。不務其德，則收氣復，秋氣勁切，甚則肅殺，清氣大至，草木凋零，邪迺傷肝。"⟩,
      ⟨"SW70A", 1574, "其穀麥豆。其畜羊彘。其果杏栗。其色赤白玄。其味苦辛鹹。其象夏。其經手少陰太陽。手厥陰少陽。"⟩,
      ⟨"SW70A", 1575, "其藏心肺。其蟲羽鱗。其物脈濡。其病笑、瘧、瘡瘍、血流、狂妄、目赤。上羽與正徵同，其收齊，其病痓。上徵而收氣後也。暴烈其政，藏氣迺復，時見凝慘，甚則雨水霜雹切，寒邪傷心也。"⟩,
      ⟨"SW70A", 1577, "其穀稷麻。其畜牛犬。其果棗李。其色黅玄蒼。其味甘鹹酸。其象長夏。其經足太陰陽明。"⟩,
      ⟨"SW70A", 1578, "其藏脾腎。其蟲倮毛。其物肌核。其病腹滿、四支不舉。大風迅至，邪傷脾也。"⟩,
      ⟨"SW70A", 1580, "其穀稻黍。其畜雞馬。其果桃杏。其色，白青丹。其味辛酸苦。其象秋。其經手太陰、陽明。"⟩,
      ⟨"SW70A", 1581, "其藏肺肝。其蟲介羽。其物殼絡。其病，喘喝胸憑、仰息。上徵與正商同，其生齊，其病欬。政暴變則名木不榮，柔脆焦首，長氣斯救，大火流炎，爍且至，蔓將槁，邪傷肺也。"⟩,
      ⟨"SW70A", 1583, "其穀豆稷。其畜彘牛。其果栗棗。其色黑丹黅。其味鹹苦甘。其象冬。其經足少陰、太陽。"⟩,
      ⟨"SW70A", 1584, "其藏腎心。其蟲鱗倮。其物濡滿。其病脹。上羽而長，氣不化也。政過則化氣大舉而埃昏，氣交大雨時降，邪傷腎也。故曰：『不恆其德，則所勝來復，政恆其理，則所勝同化。』此之謂也。」"⟩]
    status := .proved
    result := "同为木运，委和从金化、发生列藏肝脾，不能移用。涸流埃昏骤雨才接振拉摧拔，单有纪名不足。"
    proofs := [``SWCore.coherent, ``changesRows, ``changesTest1, ``changesTest2, ``changesTest3]
    data := describe changesRules [
      [⟨.subject, "委和"⟩],
      [⟨.subject, "发生"⟩],
      [⟨.subject, "涸流"⟩, ⟨.context, "埃昏骤雨"⟩],
      [⟨.subject, "涸流"⟩]] [
      ] }]

end MedicalHarness.Studies.SWMore70A

