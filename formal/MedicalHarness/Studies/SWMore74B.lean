import MedicalHarness.Studies.SWMoreCore

namespace MedicalHarness.Studies.SWMore74B
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.SWCore
open MedicalHarness.Studies.SWMoreCore

def diseaseRules : List Rule := [
  ⟨1857, [⟨.subject, "厥阴"⟩, ⟨.context, "在泉"⟩, ⟨.context, "风淫所胜"⟩], ⟨.effect, "洒洒振寒"⟩⟩,
  ⟨1857, [⟨.subject, "厥阴"⟩, ⟨.context, "在泉"⟩, ⟨.context, "风淫所胜"⟩], ⟨.effect, "善伸"⟩⟩,
  ⟨1857, [⟨.subject, "厥阴"⟩, ⟨.context, "在泉"⟩, ⟨.context, "风淫所胜"⟩], ⟨.effect, "数欠"⟩⟩,
  ⟨1857, [⟨.subject, "厥阴"⟩, ⟨.context, "在泉"⟩, ⟨.context, "风淫所胜"⟩], ⟨.effect, "心痛"⟩⟩,
  ⟨1858, [⟨.subject, "少阴"⟩, ⟨.context, "在泉"⟩, ⟨.context, "热淫所胜"⟩], ⟨.effect, "腹中常鸣"⟩⟩,
  ⟨1858, [⟨.subject, "少阴"⟩, ⟨.context, "在泉"⟩, ⟨.context, "热淫所胜"⟩], ⟨.effect, "气上冲胸"⟩⟩,
  ⟨1858, [⟨.subject, "少阴"⟩, ⟨.context, "在泉"⟩, ⟨.context, "热淫所胜"⟩], ⟨.effect, "喘"⟩⟩,
  ⟨1858, [⟨.subject, "少阴"⟩, ⟨.context, "在泉"⟩, ⟨.context, "热淫所胜"⟩], ⟨.effect, "不能久立"⟩⟩,
  ⟨1859, [⟨.subject, "太阴"⟩, ⟨.context, "在泉"⟩, ⟨.context, "湿淫所胜"⟩], ⟨.effect, "饮积"⟩⟩,
  ⟨1859, [⟨.subject, "太阴"⟩, ⟨.context, "在泉"⟩, ⟨.context, "湿淫所胜"⟩], ⟨.effect, "心痛"⟩⟩,
  ⟨1859, [⟨.subject, "太阴"⟩, ⟨.context, "在泉"⟩, ⟨.context, "湿淫所胜"⟩], ⟨.effect, "耳聋"⟩⟩,
  ⟨1859, [⟨.subject, "太阴"⟩, ⟨.context, "在泉"⟩, ⟨.context, "湿淫所胜"⟩], ⟨.effect, "嗌肿"⟩⟩,
  ⟨1860, [⟨.subject, "少阳"⟩, ⟨.context, "在泉"⟩, ⟨.context, "火淫所胜"⟩], ⟨.effect, "注泄赤白"⟩⟩,
  ⟨1860, [⟨.subject, "少阳"⟩, ⟨.context, "在泉"⟩, ⟨.context, "火淫所胜"⟩], ⟨.effect, "少腹痛"⟩⟩,
  ⟨1860, [⟨.subject, "少阳"⟩, ⟨.context, "在泉"⟩, ⟨.context, "火淫所胜"⟩], ⟨.effect, "溺赤"⟩⟩,
  ⟨1861, [⟨.subject, "阳明"⟩, ⟨.context, "在泉"⟩, ⟨.context, "燥淫所胜"⟩], ⟨.effect, "喜呕"⟩⟩,
  ⟨1861, [⟨.subject, "阳明"⟩, ⟨.context, "在泉"⟩, ⟨.context, "燥淫所胜"⟩], ⟨.effect, "呕有苦"⟩⟩,
  ⟨1861, [⟨.subject, "阳明"⟩, ⟨.context, "在泉"⟩, ⟨.context, "燥淫所胜"⟩], ⟨.effect, "善大息"⟩⟩,
  ⟨1861, [⟨.subject, "阳明"⟩, ⟨.context, "在泉"⟩, ⟨.context, "燥淫所胜"⟩], ⟨.effect, "心胁痛不可反侧"⟩⟩,
  ⟨1862, [⟨.subject, "太阳"⟩, ⟨.context, "在泉"⟩, ⟨.context, "寒淫所胜"⟩], ⟨.effect, "少腹控睪"⟩⟩,
  ⟨1862, [⟨.subject, "太阳"⟩, ⟨.context, "在泉"⟩, ⟨.context, "寒淫所胜"⟩], ⟨.effect, "引腰脊"⟩⟩,
  ⟨1862, [⟨.subject, "太阳"⟩, ⟨.context, "在泉"⟩, ⟨.context, "寒淫所胜"⟩], ⟨.effect, "上冲心痛"⟩⟩,
  ⟨1860, [⟨.subject, "少阳"⟩, ⟨.context, "在泉"⟩, ⟨.context, "火淫所胜"⟩, ⟨.degree, "甚"⟩], ⟨.effect, "血便"⟩⟩,
  ⟨1861, [⟨.subject, "阳明"⟩, ⟨.context, "在泉"⟩, ⟨.context, "燥淫所胜"⟩, ⟨.degree, "甚"⟩], ⟨.effect, "嗌干"⟩⟩,
  ⟨1866, [⟨.subject, "厥阴"⟩, ⟨.context, "司天"⟩, ⟨.context, "风淫所胜"⟩], ⟨.effect, "胃脘当心痛"⟩⟩,
  ⟨1866, [⟨.subject, "厥阴"⟩, ⟨.context, "司天"⟩, ⟨.context, "风淫所胜"⟩], ⟨.effect, "饮食不下"⟩⟩,
  ⟨1866, [⟨.subject, "厥阴"⟩, ⟨.context, "司天"⟩, ⟨.context, "风淫所胜"⟩], ⟨.relation, "病本脾"⟩⟩,
  ⟨1866, [⟨.subject, "厥阴"⟩, ⟨.context, "司天"⟩, ⟨.context, "风淫所胜"⟩, ⟨.context, "冲阳绝"⟩], ⟨.expected, "死不治"⟩⟩,
  ⟨1867, [⟨.subject, "少阴"⟩, ⟨.context, "司天"⟩, ⟨.context, "热淫所胜"⟩], ⟨.effect, "胸中烦热"⟩⟩,
  ⟨1867, [⟨.subject, "少阴"⟩, ⟨.context, "司天"⟩, ⟨.context, "热淫所胜"⟩], ⟨.effect, "嗌干"⟩⟩,
  ⟨1867, [⟨.subject, "少阴"⟩, ⟨.context, "司天"⟩, ⟨.context, "热淫所胜"⟩], ⟨.effect, "皮肤痛"⟩⟩,
  ⟨1867, [⟨.subject, "少阴"⟩, ⟨.context, "司天"⟩, ⟨.context, "热淫所胜"⟩], ⟨.relation, "病本肺"⟩⟩,
  ⟨1867, [⟨.subject, "少阴"⟩, ⟨.context, "司天"⟩, ⟨.context, "热淫所胜"⟩, ⟨.context, "尺泽绝"⟩], ⟨.expected, "死不治"⟩⟩,
  ⟨1868, [⟨.subject, "太阴"⟩, ⟨.context, "司天"⟩, ⟨.context, "湿淫所胜"⟩], ⟨.effect, "胕肿"⟩⟩,
  ⟨1868, [⟨.subject, "太阴"⟩, ⟨.context, "司天"⟩, ⟨.context, "湿淫所胜"⟩], ⟨.effect, "骨痛"⟩⟩,
  ⟨1868, [⟨.subject, "太阴"⟩, ⟨.context, "司天"⟩, ⟨.context, "湿淫所胜"⟩], ⟨.effect, "阴痹"⟩⟩,
  ⟨1868, [⟨.subject, "太阴"⟩, ⟨.context, "司天"⟩, ⟨.context, "湿淫所胜"⟩], ⟨.relation, "病本肾"⟩⟩,
  ⟨1868, [⟨.subject, "太阴"⟩, ⟨.context, "司天"⟩, ⟨.context, "湿淫所胜"⟩, ⟨.context, "太溪绝"⟩], ⟨.expected, "死不治"⟩⟩,
  ⟨1869, [⟨.subject, "少阳"⟩, ⟨.context, "司天"⟩, ⟨.context, "火淫所胜"⟩], ⟨.effect, "头痛"⟩⟩,
  ⟨1869, [⟨.subject, "少阳"⟩, ⟨.context, "司天"⟩, ⟨.context, "火淫所胜"⟩], ⟨.effect, "发热"⟩⟩,
  ⟨1869, [⟨.subject, "少阳"⟩, ⟨.context, "司天"⟩, ⟨.context, "火淫所胜"⟩], ⟨.effect, "恶寒"⟩⟩,
  ⟨1869, [⟨.subject, "少阳"⟩, ⟨.context, "司天"⟩, ⟨.context, "火淫所胜"⟩], ⟨.relation, "病本肺"⟩⟩,
  ⟨1869, [⟨.subject, "少阳"⟩, ⟨.context, "司天"⟩, ⟨.context, "火淫所胜"⟩, ⟨.context, "天府绝"⟩], ⟨.expected, "死不治"⟩⟩,
  ⟨1870, [⟨.subject, "阳明"⟩, ⟨.context, "司天"⟩, ⟨.context, "燥淫所胜"⟩], ⟨.effect, "左胠胁痛"⟩⟩,
  ⟨1870, [⟨.subject, "阳明"⟩, ⟨.context, "司天"⟩, ⟨.context, "燥淫所胜"⟩], ⟨.effect, "寒清于中"⟩⟩,
  ⟨1870, [⟨.subject, "阳明"⟩, ⟨.context, "司天"⟩, ⟨.context, "燥淫所胜"⟩], ⟨.relation, "病本肝"⟩⟩,
  ⟨1870, [⟨.subject, "阳明"⟩, ⟨.context, "司天"⟩, ⟨.context, "燥淫所胜"⟩, ⟨.context, "太冲绝"⟩], ⟨.expected, "死不治"⟩⟩,
  ⟨1871, [⟨.subject, "太阳"⟩, ⟨.context, "司天"⟩, ⟨.context, "寒淫所胜"⟩], ⟨.effect, "厥心痛"⟩⟩,
  ⟨1871, [⟨.subject, "太阳"⟩, ⟨.context, "司天"⟩, ⟨.context, "寒淫所胜"⟩], ⟨.effect, "呕血"⟩⟩,
  ⟨1871, [⟨.subject, "太阳"⟩, ⟨.context, "司天"⟩, ⟨.context, "寒淫所胜"⟩], ⟨.effect, "血泄"⟩⟩,
  ⟨1871, [⟨.subject, "太阳"⟩, ⟨.context, "司天"⟩, ⟨.context, "寒淫所胜"⟩], ⟨.relation, "病本心"⟩⟩,
  ⟨1871, [⟨.subject, "太阳"⟩, ⟨.context, "司天"⟩, ⟨.context, "寒淫所胜"⟩, ⟨.context, "神门绝"⟩], ⟨.expected, "死不治"⟩⟩]

theorem diseaseRows : Supports diseaseRules := everyRow _

theorem diseaseTest1 : Test diseaseRules
    [⟨.subject, "厥阴"⟩, ⟨.context, "在泉"⟩, ⟨.context, "风淫所胜"⟩]
    [⟨.subject, "厥阴"⟩, ⟨.context, "司天"⟩, ⟨.context, "风淫所胜"⟩] ⟨.effect, "洒洒振寒"⟩ :=
  test (by decide) (by decide)

theorem diseaseTest2 : Test diseaseRules
    [⟨.subject, "少阴"⟩, ⟨.context, "司天"⟩, ⟨.context, "热淫所胜"⟩, ⟨.context, "尺泽绝"⟩]
    [⟨.subject, "少阴"⟩, ⟨.context, "司天"⟩, ⟨.context, "热淫所胜"⟩, ⟨.context, "天府绝"⟩] ⟨.expected, "死不治"⟩ :=
  test (by decide) (by decide)

theorem diseaseTest3 : Test diseaseRules
    [⟨.subject, "少阳"⟩, ⟨.context, "司天"⟩, ⟨.context, "火淫所胜"⟩, ⟨.context, "天府绝"⟩]
    [⟨.subject, "少阳"⟩, ⟨.context, "司天"⟩, ⟨.context, "火淫所胜"⟩] ⟨.expected, "死不治"⟩ :=
  test (by decide) (by decide)

theorem diseaseTest4 : Test diseaseRules
    [⟨.subject, "少阳"⟩, ⟨.context, "在泉"⟩, ⟨.context, "火淫所胜"⟩, ⟨.degree, "甚"⟩]
    [⟨.subject, "少阳"⟩, ⟨.context, "在泉"⟩, ⟨.context, "火淫所胜"⟩] ⟨.effect, "血便"⟩ :=
  test (by decide) (by decide)

def findings : List Finding := [
  { id := "SW74B.disease"
    question := "同是淫胜，司天和在泉是否给出相同病候及脉绝条件？"
    premises := ["各段以所问气位和淫胜为联合前件。司天末段动气绝另设条件，未据病本推出绝。少阴同候的范围暂不扩展。",
      "各条按列出的对象与条件单向读取。未载的判断不作否定，不跨表递推。"]
    evidence := [⟨"SW74B", 1856, "帝曰：「善。天地之氣，內淫而病，何如？」"⟩,
      ⟨"SW74B", 1857, "歧伯曰：「歲厥陰在泉，風淫所勝，則地氣不明，平野昧，草迺早秀，民病洒洒振寒，善伸，數欠，心痛，支滿，兩脇裏急，飲食不下，鬲咽不通，食則嘔，腹脹，善噫，得後與氣則快然如衰，身體皆重。"⟩,
      ⟨"SW74B", 1858, "「歲少陰在泉，熱淫所勝則焰浮川澤，陰處反明，民病腹中常鳴，氣上衝胸，喘，不能久立，寒熱，皮膚痛，目暝，齒痛，䪼腫，惡寒發熱如瘧，少腹中痛，腹大，蟄蟲不藏。"⟩,
      ⟨"SW74B", 1859, "「歲太陰在泉，草乃早榮。濕淫所勝則埃昏巖谷，黃反見黑，至陰之交，民病飲積，心痛，耳聾，渾渾焞焞，嗌腫，喉痹，陰病血見少腹，痛腫不得小便，病衝頭痛，目似脫，項似拔，腰似折，髀不可以回，膕如結，腨如別。"⟩,
      ⟨"SW74B", 1860, "「歲少陽在泉，火淫所勝則焰明郊野，寒熱更至，民病注泄赤白，少腹痛，溺赤，甚則血便，少陰同候。"⟩,
      ⟨"SW74B", 1861, "「歲陽明在泉，燥淫所勝則霿霧清暝，民病喜嘔，嘔有苦，善大息，心脇痛不能反側，甚則嗌乾，面塵，身無膏澤，足外反熱。"⟩,
      ⟨"SW74B", 1862, "「歲太陽在泉，寒淫所勝則凝肅慘慄，民病少腹控睪，引腰脊，上衝心痛，血見，嗌痛，頷腫。」"⟩,
      ⟨"SW74B", 1863, "帝曰：「善。治之奈何？」"⟩,
      ⟨"SW74B", 1865, "帝曰：「善。天氣之變何如？」"⟩,
      ⟨"SW74B", 1866, "歧伯曰：「厥陰司天，風淫所勝，則太虛埃昏，雲物以擾，寒生春氣，流水不冰，民病胃脘當心而痛，上支兩脇鬲咽不通，飲食不下，舌本強，食則嘔，冷泄，腹脹，溏泄，瘕，水閉，蟄蟲不去，病本于脾。衝陽絕，死不治。"⟩,
      ⟨"SW74B", 1867, "「少陰司天，熱淫所勝，怫熱至，火行其政，民病胸中煩熱，嗌乾，右胠滿，皮膚痛，寒熱，欬喘，大雨且至，唾血，血泄，鼽衂，嚏，嘔，溺色變，甚則瘡瘍，胕腫，肩背臂臑及缺盆中痛，心痛，肺䐜，腹大滿，膨膨而喘欬，病本于肺。尺澤絕，死不治。"⟩,
      ⟨"SW74B", 1868, "「太陰司天，濕淫所勝，則沉陰且布，雨變枯槁，胕腫、骨痛、陰痹。陰痹者按之不得，腰脊頭項痛，時眩大便難，陰氣不用，饑不欲食，欬唾則有血，心如懸，病本于腎。太谿絕，死不治。"⟩,
      ⟨"SW74B", 1869, "「少陽司天，火淫所勝則溫氣流行，金政不平，民病頭痛、發熱、惡寒而瘧熱，上皮膚痛、色變黃赤，傳而為水，身面胕腫、腹滿、仰息、泄注赤白、瘡瘍、欬唾血、煩心、胸中熱，甚則鼽衂，病本于肺。天府絕，死不治。"⟩,
      ⟨"SW74B", 1870, "「陽明司天，燥淫所勝，則木迺晚榮，草迺晚生，筋骨內變，民病左胠脇痛，寒清于中，感而瘧，大涼革候，欬，腹中鳴，注泄，鶩溏，名木歛生，菀于下、草焦上首，心脇暴痛，不可反側，嗌乾，面塵，腰痛，丈夫頹疝，婦人少腹痛，目昧，眥瘍、瘡、痤、癰，蟄蟲來見，病本于肝。太衝絕，死不治。"⟩,
      ⟨"SW74B", 1871, "「太陽司天，寒淫所勝，則寒氣反至，水且冰，血變于中，發為癰瘍，民病厥心痛，嘔血，血泄，鼽衂，善悲，時眩仆，運火炎烈，雨暴迺雹，胸腹滿，手熱，肘攣，掖腫，心澹澹大動，胸脇胃脘不安，面赤目黃，善噫，嗌乾，甚則色炲，渴而欲飲，病本于心。神門絕、死不治。所謂動氣知其藏也。」"⟩,
      ⟨"SW74B", 1872, "帝曰：「善。治之奈何？」"⟩,
      ⟨"SW74B", 1874, "帝曰：「善。邪氣反勝，治之奈何？」"⟩,
      ⟨"SW74B", 1876, "帝曰：「其司天邪勝何如？」"⟩,
      ⟨"SW74B", 1878, "帝曰：「六氣相勝奈何？」"⟩,
      ⟨"SW74B", 1885, "帝曰：「治之奈何？」"⟩,
      ⟨"SW74B", 1887, "帝曰：「六氣之復何如？」"⟩,
      ⟨"SW74B", 1894, "帝曰：「善。治之奈何？」"⟩,
      ⟨"SW74B", 1896, "帝曰：「善。氣之上下，何謂也？」"⟩]
    status := .proved
    result := "在泉风淫列振寒，司天风淫病本于脾。少阴、少阳虽同列肺，本段所候分别尺泽和天府。未见脉绝不能以本气直接断死。"
    proofs := [``SWCore.coherent, ``diseaseRows, ``diseaseTest1, ``diseaseTest2, ``diseaseTest3, ``diseaseTest4]
    data := describe diseaseRules [
      [⟨.subject, "厥阴"⟩, ⟨.context, "在泉"⟩, ⟨.context, "风淫所胜"⟩],
      [⟨.subject, "厥阴"⟩, ⟨.context, "司天"⟩, ⟨.context, "风淫所胜"⟩],
      [⟨.subject, "少阴"⟩, ⟨.context, "司天"⟩, ⟨.context, "热淫所胜"⟩, ⟨.context, "尺泽绝"⟩],
      [⟨.subject, "少阴"⟩, ⟨.context, "司天"⟩, ⟨.context, "热淫所胜"⟩, ⟨.context, "天府绝"⟩],
      [⟨.subject, "少阳"⟩, ⟨.context, "司天"⟩, ⟨.context, "火淫所胜"⟩, ⟨.context, "天府绝"⟩],
      [⟨.subject, "少阳"⟩, ⟨.context, "司天"⟩, ⟨.context, "火淫所胜"⟩],
      [⟨.subject, "少阳"⟩, ⟨.context, "在泉"⟩, ⟨.context, "火淫所胜"⟩, ⟨.degree, "甚"⟩],
      [⟨.subject, "少阳"⟩, ⟨.context, "在泉"⟩, ⟨.context, "火淫所胜"⟩]] [
      (1856,"内淫病问。"),
      (1863,"内淫治问。"),
      (1865,"天变问。"),
      (1872,"司天淫胜治问。"),
      (1874,"邪气反胜问。"),
      (1876,"司天邪胜问。"),
      (1878,"六气相胜问。"),
      (1885,"胜治问。"),
      (1887,"六气之复问。"),
      (1894,"复治问。"),
      (1896,"上下问。")] }]

end MedicalHarness.Studies.SWMore74B

