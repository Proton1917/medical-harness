import MedicalHarness.Research
import MedicalHarness.Studies.SWCore

namespace MedicalHarness.Studies.SW73
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.SWCore

def rules : List Rule := [
  ⟨2120, [⟨.context, "上不前"⟩, ⟨.context, "下不前"⟩], ⟨.title, "失守"⟩⟩,
  ⟨2122, [⟨.direction, "欲降"⟩, ⟨.absence, "得降"⟩], ⟨.cause, "地窒"⟩⟩,
  ⟨2122, [⟨.degree, "五运太过"⟩, ⟨.time, "先天而至"⟩], ⟨.relation, "交不前"⟩⟩,
  ⟨2128, [⟨.subject, "厥阴"⟩, ⟨.context, "不迁正"⟩], ⟨.sign, "风暄不时"⟩⟩,
  ⟨2128, [⟨.subject, "少阴"⟩, ⟨.context, "不迁正"⟩], ⟨.sign, "冷气不退"⟩⟩,
  ⟨2128, [⟨.subject, "太阴"⟩, ⟨.context, "不迁正"⟩], ⟨.sign, "云雨失令"⟩⟩,
  ⟨2128, [⟨.subject, "少阳"⟩, ⟨.context, "不迁正"⟩], ⟨.sign, "炎灼弗令"⟩⟩,
  ⟨2128, [⟨.subject, "阳明"⟩, ⟨.context, "不迁正"⟩], ⟨.sign, "暑化于前"⟩⟩,
  ⟨2128, [⟨.subject, "太阳"⟩, ⟨.context, "不迁正"⟩], ⟨.sign, "冬清反寒"⟩⟩,
  ⟨2130, [⟨.subject, "厥阴"⟩, ⟨.context, "不退位"⟩], ⟨.sign, "大风早举"⟩⟩,
  ⟨2130, [⟨.subject, "少阴"⟩, ⟨.context, "不退位"⟩], ⟨.sign, "温生春冬"⟩⟩,
  ⟨2130, [⟨.subject, "太阴"⟩, ⟨.context, "不退位而取"⟩], ⟨.sign, "寒暑不时"⟩⟩,
  ⟨2130, [⟨.subject, "少阳"⟩, ⟨.context, "不退位"⟩], ⟨.sign, "热生于春"⟩⟩,
  ⟨2130, [⟨.subject, "阳明"⟩, ⟨.context, "不退位"⟩], ⟨.sign, "春生清冷"⟩⟩,
  ⟨2136, [⟨.context, "一脏不足"⟩, ⟨.context, "会天虚"⟩], ⟨.relation, "感邪之至"⟩⟩,
  ⟨2136, [⟨.context, "少阴司天"⟩, ⟨.context, "天数不及"⟩, ⟨.event, "太阴作接间至"⟩], ⟨.title, "天虚"⟩⟩,
  ⟨2136, [⟨.context, "心已伤"⟩, ⟨.context, "少阴司天"⟩, ⟨.context, "天数不及"⟩, ⟨.event, "太阴作接间至"⟩], ⟨.relation, "人气天气同虚"⟩⟩,
  ⟨2136, [⟨.context, "心已伤"⟩, ⟨.context, "少阴司天"⟩, ⟨.context, "天数不及"⟩, ⟨.event, "太阴作接间至"⟩, ⟨.event, "惊而夺精"⟩, ⟨.event, "汗出于心"⟩], ⟨.title, "三虚"⟩⟩,
  ⟨2136, [⟨.context, "心已伤"⟩, ⟨.context, "少阴司天"⟩, ⟨.context, "天数不及"⟩, ⟨.event, "太阴作接间至"⟩, ⟨.event, "惊而夺精"⟩, ⟨.event, "汗出于心"⟩], ⟨.relation, "神明失守"⟩⟩,
  ⟨2136, [⟨.context, "肝已伤"⟩, ⟨.context, "厥阴司天"⟩, ⟨.context, "天数不及"⟩, ⟨.event, "少阴作接间至"⟩, ⟨.event, "疾走恐惧"⟩, ⟨.event, "汗出于肝"⟩], ⟨.relation, "神位失守"⟩⟩]

theorem halt :
    (∀ m, Valid rules [⟨.context, "上不前"⟩, ⟨.context, "下不前"⟩] m → m ⟨.title, "失守"⟩) ∧
    OpenAt rules [⟨.context, "上不前"⟩] ⟨.title, "失守"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem exit :
    (∀ m, Valid rules [⟨.subject, "少阴"⟩, ⟨.context, "不迁正"⟩] m → m ⟨.sign, "冷气不退"⟩) ∧
    OpenAt rules [⟨.subject, "少阴"⟩, ⟨.context, "不退位"⟩] ⟨.sign, "冷气不退"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem two :
    (∀ m, Valid rules [⟨.context, "一脏不足"⟩, ⟨.context, "会天虚"⟩] m → m ⟨.relation, "感邪之至"⟩) ∧
    OpenAt rules [⟨.context, "一脏不足"⟩] ⟨.relation, "感邪之至"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem heaven :
    (∀ m, Valid rules [⟨.context, "少阴司天"⟩, ⟨.context, "天数不及"⟩, ⟨.event, "太阴作接间至"⟩] m → m ⟨.title, "天虚"⟩) ∧
    OpenAt rules [⟨.context, "少阴司天"⟩, ⟨.context, "天数不及"⟩] ⟨.title, "天虚"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem heart :
    (∀ m, Valid rules [⟨.context, "心已伤"⟩, ⟨.context, "少阴司天"⟩, ⟨.context, "天数不及"⟩, ⟨.event, "太阴作接间至"⟩, ⟨.event, "惊而夺精"⟩, ⟨.event, "汗出于心"⟩] m → m ⟨.title, "三虚"⟩) ∧
    OpenAt rules [⟨.context, "心已伤"⟩, ⟨.context, "少阴司天"⟩, ⟨.context, "天数不及"⟩, ⟨.event, "太阴作接间至"⟩] ⟨.title, "三虚"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem liver :
    (∀ m, Valid rules [⟨.context, "肝已伤"⟩, ⟨.context, "厥阴司天"⟩, ⟨.context, "天数不及"⟩, ⟨.event, "少阴作接间至"⟩, ⟨.event, "疾走恐惧"⟩, ⟨.event, "汗出于肝"⟩] m → m ⟨.relation, "神位失守"⟩) ∧
    OpenAt rules [⟨.context, "肝已伤"⟩, ⟨.context, "厥阴司天"⟩, ⟨.context, "天数不及"⟩, ⟨.event, "少阴作接间至"⟩, ⟨.event, "疾走恐惧"⟩] ⟨.relation, "神位失守"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

def examples := records rules [
  [⟨.context, "上不前"⟩, ⟨.context, "下不前"⟩],
  [⟨.context, "上不前"⟩],
  [⟨.subject, "少阴"⟩, ⟨.context, "不迁正"⟩],
  [⟨.subject, "少阴"⟩, ⟨.context, "不退位"⟩],
  [⟨.context, "一脏不足"⟩, ⟨.context, "会天虚"⟩],
  [⟨.context, "一脏不足"⟩],
  [⟨.context, "少阴司天"⟩, ⟨.context, "天数不及"⟩, ⟨.event, "太阴作接间至"⟩],
  [⟨.context, "少阴司天"⟩, ⟨.context, "天数不及"⟩],
  [⟨.context, "心已伤"⟩, ⟨.context, "少阴司天"⟩, ⟨.context, "天数不及"⟩, ⟨.event, "太阴作接间至"⟩, ⟨.event, "惊而夺精"⟩, ⟨.event, "汗出于心"⟩],
  [⟨.context, "心已伤"⟩, ⟨.context, "少阴司天"⟩, ⟨.context, "天数不及"⟩, ⟨.event, "太阴作接间至"⟩],
  [⟨.context, "肝已伤"⟩, ⟨.context, "厥阴司天"⟩, ⟨.context, "天数不及"⟩, ⟨.event, "少阴作接间至"⟩, ⟨.event, "疾走恐惧"⟩, ⟨.event, "汗出于肝"⟩],
  [⟨.context, "肝已伤"⟩, ⟨.context, "厥阴司天"⟩, ⟨.context, "天数不及"⟩, ⟨.event, "少阴作接间至"⟩, ⟨.event, "疾走恐惧"⟩]]

def findings : List Finding := [
  { id := "SW73.move"
    question := "遗编中的失守、不迁正、不退位是否可以互用？"
    evidence := [⟨"SW73", 2117, "本病論篇第七十三"⟩,
      ⟨"SW73", 2119, "黃帝問曰：「天元九窒，余已知之，願聞氣交，何名失守？」"⟩,
      ⟨"SW73", 2120, "歧伯曰：「謂其上下升降，遷正退位，各有經論，上下各有不前，故名失守也。是故氣交失易位，氣交乃變，變易非常，即四時失序，萬化不安，變民病也。」"⟩,
      ⟨"SW73", 2122, "歧伯曰：「昭乎問哉！明乎道矣。氣交有變，是為天地機，但欲降而不得降者，地窒刑之。又有五運太過，而先天而至者，即交不前，但欲升而不得其升，中運抑之，但欲降而不得其降，中運抑之。於是有升之不前，降之不下者，有降之不下，升而至天者，有升降俱不前，作如此之分別，即氣交之變，變之有異，常各各不同，災有微甚者也。」"⟩,
      ⟨"SW73", 2127, "帝曰：「升降不前，晰知其宗，願聞遷正，可得明乎？」"⟩,
      ⟨"SW73", 2128, "歧伯曰：「正司中位，是謂遷正位，司天不得其遷正者，即前司天以過交司之。即遇司天太過有餘日也，即仍舊治天數，新司天未得遷正也。厥陰不遷正，即風暄不時，花卉萎瘁，民病淋溲，目系轉，轉筋喜怒，小便赤。風欲令而寒由不去，溫暄不正，春正失時。少陰不遷正，即冷氣不退，春冷後寒，暄暖不時。民病寒熱，四肢煩痛，腰脊強直。木氣雖有餘，位不過於君火也。太陰不遷正，即雲雨失令，萬物枯焦，當生不發。民病手足肢節腫滿，大腹水腫，䐜（一作「填」）臆不食，飧泄脇滿，四肢不舉。雨化欲令，熱猶治之，溫煦於氣，亢而不澤。少陽不遷正，即炎灼弗令，苗莠不榮，酷暑於秋，肅殺晚至，霜露不時。民病痎瘧骨熱，心悸驚駭，甚時血溢。陽明不遷正，則暑化於前，肅殺於後，草木反榮。民病寒熱鼽嚏，皮毛折，爪甲枯焦，甚則喘嗽息高，悲傷不樂。熱化乃布，燥化未令，即清勁未行，肺金復病。太陽不遷正，即冬清反寒，易令於春，殺霜在前，寒冰於後，陽光復治，凜冽不作，雰雲待時。民病溫癘至，喉閉，溢乾，煩躁而渴，喘息而有音也。寒化待燥，猶治天氣，過失序，與民作災。」"⟩,
      ⟨"SW73", 2129, "帝曰：「遷正早晚，以命其旨，願聞退位，可得明哉？」"⟩,
      ⟨"SW73", 2130, "歧伯曰：「所謂不退者，即天數未終，即天數有餘，名曰『復布政』，故名曰『再治天』也。即天令如故而不退位也。厥陰不退位，即大風早舉，時雨不降，濕令不化，民病瘟疫，疵廢風生，民病皆肢節痛，頭目痛，伏熱，內煩，咽喉乾引飲。少陰不退位，即溫生春冬，蟄蟲早至，草木發生，民病膈熱咽乾，血溢驚駭，小便赤澀，丹瘤𤺋瘡瘍留毒。太陰不退位而取，寒暑不時，埃昏布作，濕令不去，民病四肢少力，食飲不下，泄注，淋滿，足脛寒，陰萎閉塞，失溺小便數。少陽不退位，即熱生於春，暑乃後化，冬溫不凍，流水不冰，蟄蟲出見，民病少氣，寒熱更作，便血上熱，小腹堅滿，小便赤沃，甚則血溢。陽明不退位，即春生清冷，草木睌榮，寒熱閒作，民病嘔吐暴注，食飲不下，大便乾燥，四肢不舉，目瞑掉眩。」"⟩,
      ⟨"SW73", 2132, "歧伯曰：「地下遷正升天及退位不前之法，即地土產化，萬物失時之化也。」"⟩]
    premises := ["上下各有不前试按合取读，作充分条件。另段允许降不下而升至天，故不强定必要性。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "单有上不前尚不够用本读法得失守。少阴不迁正为冷气不退，不退位却另列温生春冬。不退位段未照补太阳项。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``halt, ``exit]
    data := examples },
  { id := "SW73.conditions"
    question := "篇末一脏不足是否已足以推出三虚与失守？"
    evidence := [⟨"SW73", 2135, "黃帝曰：「人氣不足，天氣如虛，人神失守，神光不聚，邪鬼干人，致有夭亡，可得聞乎？」"⟩,
      ⟨"SW73", 2136, "歧伯曰：「人之五藏，一藏不足，又會天虛，感邪之至也。人憂愁思慮即傷心，又或遇少陰司天，天數不及，太陰作接閒至，即謂天虛也，此即人氣天氣同虛也。又遇驚而奪精，汗出於心，因而三虛，神明失守，心為君主之官，神明出焉，神失守位，即神游上丹田，在帝太一帝君泥丸君（一作「宮」）下，神既失守，神光不聚，卻遇火不及之歲，有黑尸鬼見之，令人暴亡。人飲食勞倦即傷脾，又或遇太陰司天，天數不及，即少陽作接閒至，即謂之虛也，此即人氣虛而天氣虛也。又遇飲食飽甚，汗出於胃，醉飽行房，汗出於脾，因而三虛，脾神失守，脾為諫議之官，智周出焉，神既失守，神光失位而不聚也，卻遇土不及之年，或己年或甲午失守，或太陰天虛，青尸鬼見之，令人卒亡。人久坐濕地，強力入水即傷腎，腎為作強之官，伎巧出焉，因而三虛，腎神失守，神志失位，神光不聚，卻遇水不及之年，或辛不會符，或丙年失守，或太陽司天虛，有黃尸鬼至，見之令人暴亡。人或恚怒，氣逆上而不下，即傷肝也。又遇厥陰司天，天數不及，即少陰作接閒至，是謂天虛也，此謂天虛人虛也。又遇疾走恐懼，汗出於肝，肝為將軍之官，諜慮出焉，神位失守，神光不聚，又遇木不及年，或丁年不符，或壬年失守，或厥陰司天虛也，有白尸鬼見之，令人暴亡也。已上五失守者，天虛而人虛也，神游失守其位，即有五尸鬼干人，令人暴亡也，謂之曰尸厥。人犯五神易位，即神光不圓也，非但尸鬼，即一切邪犯者，皆是神失守位故也。此謂得守者生，失守者死，得神者昌，失神者亡。」"⟩]
    premises := ["一脏不足又会天虚按并见处理。心、肝两例的接间与出汗各限其主体。只分析原文条件，不断言鬼神与病因。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "一脏不足不能替代人天同虚，心例还列惊而夺精和汗出于心。肝例删汗出于肝则本读法不决定神位失守。底本列心脾肾肝四段，已上五失守者与实列数的差异保留。"
    status := .insufficient
    proofs := [``SWCore.coherent, ``SWCore.entails, ``two, ``heaven, ``heart, ``liver]
    data := examples }]

end MedicalHarness.Studies.SW73

