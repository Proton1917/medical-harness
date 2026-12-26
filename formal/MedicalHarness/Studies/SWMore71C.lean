import MedicalHarness.Studies.SWMoreCore

namespace MedicalHarness.Studies.SWMore71C
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.SWCore
open MedicalHarness.Studies.SWMoreCore

def sixChangesRules : List Rule := [
  ⟨1737, [⟨.subject, "五常之气"⟩], ⟨.relation, "太过不及其发异"⟩⟩,
  ⟨1739, [⟨.degree, "太过"⟩], ⟨.effect, "发暴"⟩⟩,
  ⟨1739, [⟨.degree, "不及"⟩], ⟨.effect, "发徐"⟩⟩,
  ⟨1739, [⟨.context, "发暴"⟩], ⟨.effect, "病甚"⟩⟩,
  ⟨1739, [⟨.context, "发徐"⟩], ⟨.effect, "病持"⟩⟩,
  ⟨1741, [⟨.degree, "太过"⟩, ⟨.context, "非土"⟩], ⟨.relation, "成数"⟩⟩,
  ⟨1741, [⟨.degree, "不及"⟩], ⟨.relation, "生数"⟩⟩,
  ⟨1741, [⟨.subject, "土"⟩], ⟨.relation, "常以生"⟩⟩,
  ⟨1750, [⟨.degree, "微"⟩], ⟨.effect, "当其气"⟩⟩,
  ⟨1750, [⟨.degree, "甚"⟩], ⟨.effect, "兼其下"⟩⟩,
  ⟨1758, [⟨.absence, "太过"⟩, ⟨.absence, "不及"⟩], ⟨.effect, "至当时"⟩⟩,
  ⟨1760, [⟨.context, "太过"⟩], ⟨.effect, "当其时"⟩⟩,
  ⟨1760, [⟨.context, "不及"⟩], ⟨.effect, "归其已胜"⟩⟩,
  ⟨1767, [⟨.subject, "六气正纪"⟩], ⟨.relation, "化变胜复用病各有候"⟩⟩,
  ⟨1769, [⟨.subject, "厥阴"⟩, ⟨.context, "时化"⟩], ⟨.relation, "和平"⟩⟩,
  ⟨1769, [⟨.subject, "少阴"⟩, ⟨.context, "时化"⟩], ⟨.relation, "暄"⟩⟩,
  ⟨1769, [⟨.subject, "太阴"⟩, ⟨.context, "时化"⟩], ⟨.relation, "埃溽"⟩⟩,
  ⟨1769, [⟨.subject, "少阳"⟩, ⟨.context, "时化"⟩], ⟨.relation, "炎暑"⟩⟩,
  ⟨1769, [⟨.subject, "阳明"⟩, ⟨.context, "时化"⟩], ⟨.relation, "清劲"⟩⟩,
  ⟨1769, [⟨.subject, "太阳"⟩, ⟨.context, "时化"⟩], ⟨.relation, "寒雰"⟩⟩,
  ⟨1770, [⟨.subject, "厥阴"⟩, ⟨.context, "司化"⟩], ⟨.relation, "风府璺启"⟩⟩,
  ⟨1770, [⟨.subject, "少阴"⟩, ⟨.context, "司化"⟩], ⟨.relation, "火府舒荣"⟩⟩,
  ⟨1770, [⟨.subject, "太阴"⟩, ⟨.context, "司化"⟩], ⟨.relation, "雨府员盈"⟩⟩,
  ⟨1770, [⟨.subject, "少阳"⟩, ⟨.context, "司化"⟩], ⟨.relation, "热府行出"⟩⟩,
  ⟨1770, [⟨.subject, "阳明"⟩, ⟨.context, "司化"⟩], ⟨.relation, "司杀府庚苍"⟩⟩,
  ⟨1770, [⟨.subject, "太阳"⟩, ⟨.context, "司化"⟩], ⟨.relation, "寒府归藏"⟩⟩,
  ⟨1771, [⟨.subject, "厥阴"⟩, ⟨.context, "气化"⟩], ⟨.relation, "生风摇"⟩⟩,
  ⟨1771, [⟨.subject, "少阴"⟩, ⟨.context, "气化"⟩], ⟨.relation, "荣形见"⟩⟩,
  ⟨1771, [⟨.subject, "太阴"⟩, ⟨.context, "气化"⟩], ⟨.relation, "化云雨"⟩⟩,
  ⟨1771, [⟨.subject, "少阳"⟩, ⟨.context, "气化"⟩], ⟨.relation, "长蕃鲜"⟩⟩,
  ⟨1771, [⟨.subject, "阳明"⟩, ⟨.context, "气化"⟩], ⟨.relation, "收雾露"⟩⟩,
  ⟨1771, [⟨.subject, "太阳"⟩, ⟨.context, "气化"⟩], ⟨.relation, "藏周密"⟩⟩,
  ⟨1772, [⟨.subject, "厥阴"⟩, ⟨.context, "德化时序"⟩], ⟨.relation, "风生终肃"⟩⟩,
  ⟨1772, [⟨.subject, "少阴"⟩, ⟨.context, "德化时序"⟩], ⟨.relation, "热生中寒"⟩⟩,
  ⟨1772, [⟨.subject, "太阴"⟩, ⟨.context, "德化时序"⟩], ⟨.relation, "湿生终注雨"⟩⟩,
  ⟨1772, [⟨.subject, "少阳"⟩, ⟨.context, "德化时序"⟩], ⟨.relation, "火生终蒸溽"⟩⟩,
  ⟨1772, [⟨.subject, "阳明"⟩, ⟨.context, "德化时序"⟩], ⟨.relation, "燥生终凉"⟩⟩,
  ⟨1772, [⟨.subject, "太阳"⟩, ⟨.context, "德化时序"⟩], ⟨.relation, "寒生中温"⟩⟩,
  ⟨1773, [⟨.subject, "厥阴"⟩, ⟨.context, "德化虫类"⟩], ⟨.relation, "毛化"⟩⟩,
  ⟨1773, [⟨.subject, "少阴"⟩, ⟨.context, "德化虫类"⟩], ⟨.relation, "羽化"⟩⟩,
  ⟨1773, [⟨.subject, "太阴"⟩, ⟨.context, "德化虫类"⟩], ⟨.relation, "倮化"⟩⟩,
  ⟨1773, [⟨.subject, "少阳"⟩, ⟨.context, "德化虫类"⟩], ⟨.relation, "羽化"⟩⟩,
  ⟨1773, [⟨.subject, "阳明"⟩, ⟨.context, "德化虫类"⟩], ⟨.relation, "介化"⟩⟩,
  ⟨1773, [⟨.subject, "太阳"⟩, ⟨.context, "德化虫类"⟩], ⟨.relation, "鳞化"⟩⟩,
  ⟨1774, [⟨.subject, "厥阴"⟩, ⟨.context, "布政"⟩], ⟨.relation, "生化"⟩⟩,
  ⟨1774, [⟨.subject, "少阴"⟩, ⟨.context, "布政"⟩], ⟨.relation, "荣化"⟩⟩,
  ⟨1774, [⟨.subject, "太阴"⟩, ⟨.context, "布政"⟩], ⟨.relation, "濡化"⟩⟩,
  ⟨1774, [⟨.subject, "少阳"⟩, ⟨.context, "布政"⟩], ⟨.relation, "茂化"⟩⟩,
  ⟨1774, [⟨.subject, "阳明"⟩, ⟨.context, "布政"⟩], ⟨.relation, "坚化"⟩⟩,
  ⟨1774, [⟨.subject, "太阳"⟩, ⟨.context, "布政"⟩], ⟨.relation, "藏化"⟩⟩,
  ⟨1775, [⟨.subject, "厥阴"⟩, ⟨.context, "气变"⟩], ⟨.relation, "飘怒太凉"⟩⟩,
  ⟨1775, [⟨.subject, "少阴"⟩, ⟨.context, "气变"⟩], ⟨.relation, "大暄寒"⟩⟩,
  ⟨1775, [⟨.subject, "太阴"⟩, ⟨.context, "气变"⟩], ⟨.relation, "雷霆骤注烈风"⟩⟩,
  ⟨1775, [⟨.subject, "少阳"⟩, ⟨.context, "气变"⟩], ⟨.relation, "飘风燔燎霜凝"⟩⟩,
  ⟨1775, [⟨.subject, "阳明"⟩, ⟨.context, "气变"⟩], ⟨.relation, "散落温"⟩⟩,
  ⟨1775, [⟨.subject, "太阳"⟩, ⟨.context, "气变"⟩], ⟨.relation, "寒雪冰雹白埃"⟩⟩,
  ⟨1776, [⟨.subject, "厥阴"⟩, ⟨.context, "令行"⟩], ⟨.relation, "挠动迎随"⟩⟩,
  ⟨1776, [⟨.subject, "少阴"⟩, ⟨.context, "令行"⟩], ⟨.relation, "高明焰曛"⟩⟩,
  ⟨1776, [⟨.subject, "太阴"⟩, ⟨.context, "令行"⟩], ⟨.relation, "沉阴白埃晦暝"⟩⟩,
  ⟨1776, [⟨.subject, "少阳"⟩, ⟨.context, "令行"⟩], ⟨.relation, "光显彤云曛"⟩⟩,
  ⟨1776, [⟨.subject, "阳明"⟩, ⟨.context, "令行"⟩], ⟨.relation, "烟埃霜劲切凄鸣"⟩⟩,
  ⟨1776, [⟨.subject, "太阳"⟩, ⟨.context, "令行"⟩], ⟨.relation, "刚固坚芒立"⟩⟩]

theorem sixChangesRows : Supports sixChangesRules := everyRow _

theorem sixChangesTest1 : Test sixChangesRules
    [⟨.subject, "少阴"⟩, ⟨.context, "德化时序"⟩]
    [⟨.subject, "少阳"⟩, ⟨.context, "德化时序"⟩] ⟨.relation, "热生中寒"⟩ :=
  test (by decide) (by decide)

theorem sixChangesTest2 : Test sixChangesRules
    [⟨.subject, "少阴"⟩, ⟨.context, "德化虫类"⟩]
    [⟨.subject, "太阴"⟩, ⟨.context, "德化虫类"⟩] ⟨.relation, "羽化"⟩ :=
  test (by decide) (by decide)

theorem sixChangesTest3 : Test sixChangesRules
    [⟨.subject, "少阳"⟩, ⟨.context, "德化虫类"⟩]
    [⟨.subject, "阳明"⟩, ⟨.context, "德化虫类"⟩] ⟨.relation, "羽化"⟩ :=
  test (by decide) (by decide)

theorem sixChangesTest4 : Test sixChangesRules
    [⟨.subject, "厥阴"⟩, ⟨.context, "时化"⟩]
    [⟨.subject, "厥阴"⟩, ⟨.context, "司化"⟩] ⟨.relation, "和平"⟩ :=
  test (by decide) (by decide)

def constantRules : List Rule := [
  ⟨1777, [⟨.subject, "厥阴"⟩, ⟨.context, "病一"⟩], ⟨.relation, "里急"⟩⟩,
  ⟨1777, [⟨.subject, "少阴"⟩, ⟨.context, "病一"⟩], ⟨.relation, "疡胗身热"⟩⟩,
  ⟨1777, [⟨.subject, "太阴"⟩, ⟨.context, "病一"⟩], ⟨.relation, "积饮否隔"⟩⟩,
  ⟨1777, [⟨.subject, "少阳"⟩, ⟨.context, "病一"⟩], ⟨.relation, "嚏呕疮疡"⟩⟩,
  ⟨1777, [⟨.subject, "阳明"⟩, ⟨.context, "病一"⟩], ⟨.relation, "浮虚"⟩⟩,
  ⟨1777, [⟨.subject, "太阳"⟩, ⟨.context, "病一"⟩], ⟨.relation, "屈伸不利"⟩⟩,
  ⟨1778, [⟨.subject, "厥阴"⟩, ⟨.context, "病二"⟩], ⟨.relation, "支痛"⟩⟩,
  ⟨1778, [⟨.subject, "少阴"⟩, ⟨.context, "病二"⟩], ⟨.relation, "惊惑恶寒战栗谵妄"⟩⟩,
  ⟨1778, [⟨.subject, "太阴"⟩, ⟨.context, "病二"⟩], ⟨.relation, "蓄满"⟩⟩,
  ⟨1778, [⟨.subject, "少阳"⟩, ⟨.context, "病二"⟩], ⟨.relation, "惊躁瞀昧暴病"⟩⟩,
  ⟨1778, [⟨.subject, "阳明"⟩, ⟨.context, "病二"⟩], ⟨.relation, "鼽尻阴股膝髀腨䯒足病"⟩⟩,
  ⟨1778, [⟨.subject, "太阳"⟩, ⟨.context, "病二"⟩], ⟨.relation, "腰痛"⟩⟩,
  ⟨1779, [⟨.subject, "厥阴"⟩, ⟨.context, "病三"⟩], ⟨.relation, "緛戾"⟩⟩,
  ⟨1779, [⟨.subject, "少阴"⟩, ⟨.context, "病三"⟩], ⟨.relation, "悲妄衄衊"⟩⟩,
  ⟨1779, [⟨.subject, "太阴"⟩, ⟨.context, "病三"⟩], ⟨.relation, "中满霍乱吐下"⟩⟩,
  ⟨1779, [⟨.subject, "少阳"⟩, ⟨.context, "病三"⟩], ⟨.relation, "喉痹耳鸣呕涌"⟩⟩,
  ⟨1779, [⟨.subject, "阳明"⟩, ⟨.context, "病三"⟩], ⟨.relation, "皴揭"⟩⟩,
  ⟨1779, [⟨.subject, "太阳"⟩, ⟨.context, "病三"⟩], ⟨.relation, "寝汗痉"⟩⟩,
  ⟨1780, [⟨.subject, "厥阴"⟩, ⟨.context, "病四"⟩], ⟨.relation, "胁痛呕泄"⟩⟩,
  ⟨1780, [⟨.subject, "少阴"⟩, ⟨.context, "病四"⟩], ⟨.relation, "语笑"⟩⟩,
  ⟨1780, [⟨.subject, "太阴"⟩, ⟨.context, "病四"⟩], ⟨.relation, "重胕肿"⟩⟩,
  ⟨1780, [⟨.subject, "少阳"⟩, ⟨.context, "病四"⟩], ⟨.relation, "暴注瞤瘛暴死"⟩⟩,
  ⟨1780, [⟨.subject, "阳明"⟩, ⟨.context, "病四"⟩], ⟨.relation, "鼽嚏"⟩⟩,
  ⟨1780, [⟨.subject, "太阳"⟩, ⟨.context, "病四"⟩], ⟨.relation, "流泄禁止"⟩⟩,
  ⟨1780, [⟨.context, "风胜"⟩], ⟨.effect, "动"⟩⟩,
  ⟨1780, [⟨.context, "热胜"⟩], ⟨.effect, "肿"⟩⟩,
  ⟨1780, [⟨.context, "燥胜"⟩], ⟨.effect, "干"⟩⟩,
  ⟨1780, [⟨.context, "寒胜"⟩], ⟨.effect, "浮"⟩⟩,
  ⟨1780, [⟨.context, "湿胜"⟩], ⟨.effect, "濡泄"⟩⟩,
  ⟨1780, [⟨.context, "湿胜"⟩, ⟨.degree, "甚"⟩], ⟨.effect, "水闭胕肿"⟩⟩,
  ⟨1782, [⟨.context, "太阴雨化"⟩], ⟨.relation, "施太阳"⟩⟩,
  ⟨1782, [⟨.context, "太阳寒化"⟩], ⟨.relation, "施少阴"⟩⟩,
  ⟨1782, [⟨.context, "少阴热化"⟩], ⟨.relation, "施阳明"⟩⟩,
  ⟨1782, [⟨.context, "阳明燥化"⟩], ⟨.relation, "施厥阴"⟩⟩,
  ⟨1782, [⟨.context, "厥阴风化"⟩], ⟨.relation, "施太阴"⟩⟩,
  ⟨1784, [⟨.context, "自得其位"⟩], ⟨.title, "常化"⟩⟩,
  ⟨1786, [⟨.context, "命其位"⟩], ⟨.effect, "可知方月"⟩⟩,
  ⟨1788, [⟨.subject, "六位太"⟩], ⟨.effect, "徐而常"⟩⟩,
  ⟨1788, [⟨.subject, "六位少"⟩], ⟨.effect, "暴而亡"⟩⟩,
  ⟨1790, [⟨.context, "天气不足"⟩], ⟨.effect, "地气随"⟩⟩,
  ⟨1790, [⟨.context, "地气不足"⟩], ⟨.effect, "天气从"⟩⟩,
  ⟨1790, [⟨.context, "上胜"⟩], ⟨.effect, "天气降"⟩⟩,
  ⟨1790, [⟨.context, "下胜"⟩], ⟨.effect, "地气上迁"⟩⟩,
  ⟨1798, [⟨.context, "不远热"⟩], ⟨.effect, "热至"⟩⟩,
  ⟨1798, [⟨.context, "不远寒"⟩], ⟨.effect, "寒至"⟩⟩,
  ⟨1798, [⟨.context, "寒至"⟩], ⟨.effect, "坚否"⟩⟩,
  ⟨1798, [⟨.context, "寒至"⟩], ⟨.effect, "腹满痛急"⟩⟩,
  ⟨1798, [⟨.context, "寒至"⟩], ⟨.effect, "下利"⟩⟩,
  ⟨1802, [⟨.context, "重身"⟩, ⟨.context, "有故"⟩], ⟨.relation, "原答无殒"⟩⟩,
  ⟨1804, [⟨.context, "重身"⟩, ⟨.context, "大积大聚"⟩], ⟨.relation, "可犯"⟩⟩,
  ⟨1804, [⟨.context, "重身"⟩, ⟨.context, "大积大聚"⟩], ⟨.relation, "衰其太半而止"⟩⟩]

theorem constantRows : Supports constantRules := everyRow _

theorem constantTest1 : Test constantRules
    [⟨.subject, "厥阴"⟩, ⟨.context, "病二"⟩]
    [⟨.subject, "太阴"⟩, ⟨.context, "病二"⟩] ⟨.relation, "支痛"⟩ :=
  test (by decide) (by decide)

theorem constantTest2 : Test constantRules
    [⟨.subject, "太阳"⟩, ⟨.context, "病二"⟩]
    [⟨.subject, "太阳"⟩, ⟨.context, "病一"⟩] ⟨.relation, "腰痛"⟩ :=
  test (by decide) (by decide)

theorem constantTest3 : Test constantRules
    [⟨.context, "少阴热化"⟩]
    [⟨.context, "少阳热化"⟩] ⟨.relation, "施阳明"⟩ :=
  test (by decide) (by decide)

theorem constantTest4 : Test constantRules
    [⟨.context, "重身"⟩, ⟨.context, "大积大聚"⟩]
    [⟨.context, "重身"⟩] ⟨.relation, "可犯"⟩ :=
  test (by decide) (by decide)

def findings : List Finding := [
  { id := "SW71C.sixChanges"
    question := "时化、司化、德化与布政同列一气时能否混用？"
    premises := ["德化两行分时序与虫类。阴阳所至各依六项并列记录，合词只作同一栏摘录。",
      "各条按列出的对象与条件单向读取。未载的判断不作否定，不跨表递推。"]
    evidence := [⟨"SW71C", 1736, "帝曰：「請問其所謂也？」"⟩,
      ⟨"SW71C", 1737, "歧伯曰：「五常之氣太過不及，其發異也。」"⟩,
      ⟨"SW71C", 1738, "帝曰：「願卒聞之！」"⟩,
      ⟨"SW71C", 1739, "歧伯曰：「太過者暴，不及者徐。暴者為病甚，徐者為病持。」"⟩,
      ⟨"SW71C", 1740, "帝曰：「太過不及其數何如？」"⟩,
      ⟨"SW71C", 1741, "歧伯曰：「太過者，其數成。不及者，其數生。土常以生也。」"⟩,
      ⟨"SW71C", 1742, "帝曰：「其發也何如？」"⟩,
      ⟨"SW71C", 1749, "帝曰：「水發而雹雪，土發而飄驟，木發而毀折，金發而清明，火發而曛昧，何氣使然？」"⟩,
      ⟨"SW71C", 1750, "歧伯曰：「氣有多少，發有微甚，微者當其氣，甚者兼其下，徵其下氣而見可知也。」"⟩,
      ⟨"SW71C", 1753, "帝曰：「差有數乎！」"⟩,
      ⟨"SW71C", 1755, "帝曰：「氣至而先後者何？」"⟩,
      ⟨"SW71C", 1757, "帝曰：「當時而至者何也？」"⟩,
      ⟨"SW71C", 1758, "歧伯曰：「非太過非不及則至當時，非是者眚也。」"⟩,
      ⟨"SW71C", 1759, "帝曰：「善。氣有非時而化者何也？」"⟩,
      ⟨"SW71C", 1760, "歧伯曰：「太過者當其時，不及者歸其已勝也。」"⟩,
      ⟨"SW71C", 1761, "帝曰：「四時之氣至，有早晏高下，左右其候，何如？」"⟩,
      ⟨"SW71C", 1763, "帝曰：「願聞其行何謂也？」"⟩,
      ⟨"SW71C", 1765, "帝曰：「善。」"⟩,
      ⟨"SW71C", 1766, "黃帝問曰：「五運六氣之運，見六化之正，六變之紀，何如？」"⟩,
      ⟨"SW71C", 1767, "歧伯對曰：「夫六氣正紀，有化有變，有勝有復，有用有病，不同其候，帝欲何乎？」"⟩,
      ⟨"SW71C", 1768, "帝曰：「願盡聞之。」"⟩,
      ⟨"SW71C", 1769, "歧伯曰：「請遂言之。夫氣之所至也，厥陰所至為和平。少陰所至為暄。太陰所至為埃溽。少陽所至為炎暑。陽明所至為清勁。太陽所至為寒雰。時化之常也。"⟩,
      ⟨"SW71C", 1770, "厥陰所至為風府、為璺啟。少陰所至為火府、為舒榮。太陰所至為雨府、為員盈。少陽所至為熱府、為行出。陽明所至為司殺府、為庚蒼。太陽所至為寒府、為歸藏。司化之常也。"⟩,
      ⟨"SW71C", 1771, "厥陰所至為生、為風搖。少陰所至為榮、為形見。太陰所至為化、為雲雨。少陽所至為長、為蕃鮮。陽明所至為收、為霧露。太陽所至為藏、為周密。氣化之常也。"⟩,
      ⟨"SW71C", 1772, "厥陰所至為風生、終為肅。少陰所至為熱生、中為寒。太陰所至為濕生、終為注雨。少陽所至為火生、終為蒸溽。陽明所至為燥生、終為涼。太陽所至為寒生、中為溫。德化之常也。"⟩,
      ⟨"SW71C", 1773, "厥陰所至為毛化。少陰所至為羽化。太陰所至為倮化。少陽所至為羽化。陽明所至為介化。太陽所至為鱗化。德化之常也。"⟩,
      ⟨"SW71C", 1774, "厥陰所至為生化。少陰所至為榮化。太陰所至為濡化。少陽所至為茂化。陽明所至為堅化。太陽所至為藏化。布政之常也。"⟩,
      ⟨"SW71C", 1775, "厥陰所至為飄怒太涼。少陰所至為大暄寒。太陰所至為雷霆驟注烈風。少陽所至為飄風燔燎霜凝。陽明所至為散落溫。太陽所至為寒雪冰雹白埃。氣變之常也。"⟩,
      ⟨"SW71C", 1776, "厥陰所至為撓動、為迎隨。少陰所至為高明焰、為曛。太陰所至為沉陰、為白埃、為晦暝。少陽所至為光顯、為彤雲、為曛。陽明所至為煙埃、為霜、為勁切、為悽鳴。太陽所至為剛固、為堅芒、為立。令行之常也。"⟩]
    status := .proved
    result := "少阴少阳同为羽化，而少阴热生中寒与少阳火生终蒸溽不同。时化和平只在本表厥阴项。"
    proofs := [``SWCore.coherent, ``sixChangesRows, ``sixChangesTest1, ``sixChangesTest2, ``sixChangesTest3, ``sixChangesTest4]
    data := describe sixChangesRules [
      [⟨.subject, "少阴"⟩, ⟨.context, "德化时序"⟩],
      [⟨.subject, "少阳"⟩, ⟨.context, "德化时序"⟩],
      [⟨.subject, "少阴"⟩, ⟨.context, "德化虫类"⟩],
      [⟨.subject, "太阴"⟩, ⟨.context, "德化虫类"⟩],
      [⟨.subject, "少阳"⟩, ⟨.context, "德化虫类"⟩],
      [⟨.subject, "阳明"⟩, ⟨.context, "德化虫类"⟩],
      [⟨.subject, "厥阴"⟩, ⟨.context, "时化"⟩],
      [⟨.subject, "厥阴"⟩, ⟨.context, "司化"⟩]] [
      (1736,"问五运发郁。"),
      (1738,"请续言。"),
      (1740,"问数。"),
      (1742,"问发。"),
      (1749,"五郁所发问。"),
      (1753,"问差数。"),
      (1755,"先后问。"),
      (1757,"当时问。"),
      (1759,"非时化问。"),
      (1761,"早晏高下问。"),
      (1763,"问行。"),
      (1765,"赞语。"),
      (1766,"问六化六变。"),
      (1768,"请尽闻。")] },
  { id := "SW71C.constant"
    question := "四列病之常、六气之用和盈虚有何不同？"
    premises := ["病一至病四仅标行次，不视为时间先后。禁止在流泄禁止中照原词，不读作禁令。重身问答不推广为安全性判断。",
      "各条按列出的对象与条件单向读取。未载的判断不作否定，不跨表递推。"]
    evidence := [⟨"SW71C", 1777, "厥陰所至，為裏急。少陰所至，為瘍胗、身熱。太陰所至，為積飲、否隔。少陽所至，為嚏嘔，為瘡瘍。陽明所至，為浮虛。太陽所至，為屈伸不利。病之常也。"⟩,
      ⟨"SW71C", 1778, "厥陰所至，為支痛。少陰所至，為驚惑、惡寒、戰慄、譫妄。太陰所至，為蓄滿。少陽所至，為驚躁、瞀昧、暴病。陽明所至，為鼽、尻、陰、股、膝、髀、腨、䯒、足病。太陽所至，為腰痛。病之常也。"⟩,
      ⟨"SW71C", 1779, "厥陰所至為緛戾。少陰所至為悲妄衂衊。太陰所至，為中滿、霍亂、吐下。少陽所至，為喉痹、耳鳴、嘔、涌。陽明所至皴揭。太陽所至為寢汗痙。病之常也。"⟩,
      ⟨"SW71C", 1780, "厥陰所至為脇痛、嘔、泄。少陰所至為語、笑。太陰所至，為重、胕腫。少陽所至，為暴注、瞤、瘛、暴死。陽明所至，為鼽、嚏。太陽所至，為流泄、禁止。病之常也。凡此十二變者，報德以德，報化以化，報政以政，報令以令，氣高則高，氣下則下，氣後則後，氣前則前，氣中則中，氣外則外，位之常也。故風勝則動。熱勝則腫。燥勝則乾。寒勝則浮。濕勝則濡泄，甚則水閉胕腫。隨氣所在，以言其變耳。」"⟩,
      ⟨"SW71C", 1781, "帝曰：「願聞其用也。」"⟩,
      ⟨"SW71C", 1782, "歧伯曰：「夫六氣之用，各歸不勝而為化。故太陰雨化施於太陽，太陽寒化施於少陰。少陰熱化施於陽明，陽明燥化施於厥陰，厥陰風化施於太陰，各命其所在，以徵之也。」"⟩,
      ⟨"SW71C", 1783, "帝曰：「自得其位何如？」"⟩,
      ⟨"SW71C", 1784, "歧伯曰：「自得其位，常化也。」"⟩,
      ⟨"SW71C", 1785, "帝曰：「願聞所在也。」"⟩,
      ⟨"SW71C", 1786, "歧伯曰：「命其位，而方月可知也。」"⟩,
      ⟨"SW71C", 1787, "帝曰：「六位之氣盈虛何如？」"⟩,
      ⟨"SW71C", 1788, "歧伯曰：「太少異也。太者之至，徐而常。少者，暴而亡。」"⟩,
      ⟨"SW71C", 1789, "帝曰：「天地之氣盈虛何如？」"⟩,
      ⟨"SW71C", 1790, "歧伯曰：「天氣不足，地氣隨之。地氣不足，天氣從之。運居其中而常先也。惡所不勝，歸所同和，隨運歸從，而生其病也。故上勝則天氣降而下，下勝則地氣遷而上。多少而差其分。微者小差，甚者大差，甚則位易，氣交易則大變生而病作矣。〈大要〉曰：『甚紀五分，微紀七分，其差可見。』此之謂也。」"⟩,
      ⟨"SW71C", 1797, "帝曰：「生者何如？」"⟩,
      ⟨"SW71C", 1798, "歧伯曰：「不遠熱則熱至，不遠寒則寒至，寒至則堅否，腹滿痛急，下利之病生矣。熱至則身熱，吐下，霍亂，癰疽，瘡瘍，瞀鬱，注下，瞤瘛，腫脹，嘔，鼽衂，頭痛，骨節變，肉痛，血溢，血泄，淋閟之病生矣。」"⟩,
      ⟨"SW71C", 1799, "帝曰：「治之奈何？」"⟩,
      ⟨"SW71C", 1801, "黃帝問曰：「婦人重身，毒之何如？」"⟩,
      ⟨"SW71C", 1802, "歧伯曰：「有故無殞，亦無殞也。」"⟩,
      ⟨"SW71C", 1803, "帝曰：「願聞其故，何謂也？」"⟩,
      ⟨"SW71C", 1804, "歧伯曰：「大積大聚，其可犯也，衰其太半而止，過者死。」"⟩,
      ⟨"SW71C", 1809, "帝曰：「至哉聖人之道，天地大化，運行之節，臨御之紀，陰陽之政，寒暑之令，非夫子孰能通之，請藏之靈蘭之室，署曰：『六元正紀。』非齋戒不敢示，慎傳也。」"⟩]
    status := .proved
    result := "厥阴支痛不取代太阴蓄满。太阳腰痛与屈伸不利分栏。气用列五个施受关系，不从中补出少阳一项。"
    proofs := [``SWCore.coherent, ``constantRows, ``constantTest1, ``constantTest2, ``constantTest3, ``constantTest4]
    data := describe constantRules [
      [⟨.subject, "厥阴"⟩, ⟨.context, "病二"⟩],
      [⟨.subject, "太阴"⟩, ⟨.context, "病二"⟩],
      [⟨.subject, "太阳"⟩, ⟨.context, "病二"⟩],
      [⟨.subject, "太阳"⟩, ⟨.context, "病一"⟩],
      [⟨.context, "少阴热化"⟩],
      [⟨.context, "少阳热化"⟩],
      [⟨.context, "重身"⟩, ⟨.context, "大积大聚"⟩],
      [⟨.context, "重身"⟩]] [
      (1781,"问用。"),
      (1783,"得位问。"),
      (1785,"所在问。"),
      (1787,"盈虚问。"),
      (1789,"天地盈虚问。"),
      (1797,"追问生病。"),
      (1799,"问治。"),
      (1801,"重身问，单设语境。"),
      (1803,"追问有故。"),
      (1809,"藏传命篇。")] }]

end MedicalHarness.Studies.SWMore71C

