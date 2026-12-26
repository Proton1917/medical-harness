import MedicalHarness.Research
import MedicalHarness.Studies.SWCore

namespace MedicalHarness.Studies.SW46
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.SWCore

def rules : List Rule := [
  ⟨964, [⟨.context, "厥"⟩, ⟨.time, "冬"⟩, ⟨.sign, "右沉紧"⟩, ⟨.sign, "左浮迟"⟩], ⟨.site, "主病在肾"⟩⟩,
  ⟨964, [⟨.context, "厥"⟩, ⟨.time, "冬"⟩, ⟨.sign, "右沉紧"⟩, ⟨.sign, "左浮迟"⟩], ⟨.expected, "腰痛"⟩⟩,
  ⟨978, [⟨.sign, "身热解惰"⟩, ⟨.sign, "汗出如浴"⟩, ⟨.sign, "恶风"⟩, ⟨.sign, "少气"⟩], ⟨.title, "酒风"⟩⟩,
  ⟨992, [⟨.sign, "胁下满"⟩, ⟨.sign, "气逆"⟩, ⟨.time, "二三岁不已"⟩], ⟨.title, "息积"⟩⟩,
  ⟨992, [⟨.sign, "胁下满"⟩, ⟨.sign, "气逆"⟩, ⟨.time, "二三岁不已"⟩], ⟨.ban, "灸刺"⟩⟩,
  ⟨992, [⟨.sign, "胁下满"⟩, ⟨.sign, "气逆"⟩, ⟨.time, "二三岁不已"⟩], ⟨.absence, "妨食"⟩⟩,
  ⟨994, [⟨.sign, "身体髀股胫皆肿"⟩, ⟨.sign, "环脐痛"⟩], ⟨.title, "伏梁"⟩⟩,
  ⟨998, [⟨.sign, "头痛"⟩, ⟨.time, "数岁不已"⟩], ⟨.title, "厥逆"⟩⟩,
  ⟨1001, [⟨.context, "口甘问例"⟩, ⟨.sign, "口甘"⟩], ⟨.title, "脾瘅"⟩⟩,
  ⟨1003, [⟨.context, "口苦问例"⟩, ⟨.sign, "口苦"⟩], ⟨.title, "胆瘅"⟩⟩,
  ⟨1011, [⟨.sign, "如水状"⟩, ⟨.sign, "脉大紧"⟩, ⟨.absence, "身痛"⟩, ⟨.absence, "形瘦"⟩, ⟨.sign, "不能食食少"⟩], ⟨.title, "肾风"⟩⟩,
  ⟨1019, [⟨.site, "脾"⟩, ⟨.sign, "脉外鼓沉"⟩], ⟨.title, "肠澼"⟩⟩,
  ⟨1019, [⟨.site, "脾"⟩, ⟨.sign, "脉外鼓沉"⟩], ⟨.expected, "久自已"⟩⟩,
  ⟨1019, [⟨.site, "肝"⟩, ⟨.sign, "脉小缓"⟩], ⟨.title, "肠澼"⟩⟩,
  ⟨1019, [⟨.site, "肝"⟩, ⟨.sign, "脉小缓"⟩], ⟨.expected, "易治"⟩⟩,
  ⟨1019, [⟨.site, "肾"⟩, ⟨.sign, "脉小搏沉"⟩], ⟨.title, "肠澼"⟩⟩,
  ⟨1019, [⟨.site, "肾"⟩, ⟨.sign, "脉小搏沉"⟩], ⟨.sign, "下血"⟩⟩,
  ⟨1029, [⟨.subject, "少阳"⟩, ⟨.sign, "心胁痛"⟩], ⟨.relation, "少阳盛"⟩⟩,
  ⟨1031, [⟨.subject, "太阴"⟩, ⟨.sign, "病胀"⟩], ⟨.relation, "十一月气藏于中"⟩⟩]

theorem winter :
    (∀ m, Valid rules [⟨.context, "厥"⟩, ⟨.time, "冬"⟩, ⟨.sign, "右沉紧"⟩, ⟨.sign, "左浮迟"⟩] m → m ⟨.site, "主病在肾"⟩) ∧
    OpenAt rules [⟨.context, "厥"⟩, ⟨.sign, "右沉紧"⟩, ⟨.sign, "左浮迟"⟩] ⟨.site, "主病在肾"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem duration :
    (∀ m, Valid rules [⟨.sign, "胁下满"⟩, ⟨.sign, "气逆"⟩, ⟨.time, "二三岁不已"⟩] m → m ⟨.title, "息积"⟩) ∧
    OpenAt rules [⟨.sign, "胁下满"⟩, ⟨.sign, "气逆"⟩] ⟨.title, "息积"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem negative :
    (∀ m, Valid rules [⟨.sign, "如水状"⟩, ⟨.sign, "脉大紧"⟩, ⟨.absence, "身痛"⟩, ⟨.absence, "形瘦"⟩, ⟨.sign, "不能食食少"⟩] m → m ⟨.title, "肾风"⟩) ∧
    OpenAt rules [⟨.sign, "如水状"⟩, ⟨.sign, "脉大紧"⟩, ⟨.absence, "形瘦"⟩, ⟨.sign, "不能食食少"⟩] ⟨.title, "肾风"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem question :
    (∀ m, Valid rules [⟨.context, "口苦问例"⟩, ⟨.sign, "口苦"⟩] m → m ⟨.title, "胆瘅"⟩) ∧
    OpenAt rules [⟨.context, "口苦问例"⟩, ⟨.sign, "口苦"⟩] ⟨.advice, "阳陵泉"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem pulse :
    (∀ m, Valid rules [⟨.site, "肝"⟩, ⟨.sign, "脉小缓"⟩] m → m ⟨.expected, "易治"⟩) ∧
    OpenAt rules [⟨.site, "肾"⟩, ⟨.sign, "脉小缓"⟩] ⟨.expected, "易治"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem month :
    (∀ m, Valid rules [⟨.subject, "太阴"⟩, ⟨.sign, "病胀"⟩] m → m ⟨.relation, "十一月气藏于中"⟩) ∧
    OpenAt rules [⟨.sign, "病胀"⟩] ⟨.relation, "十一月气藏于中"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

def examples := records rules [
  [⟨.context, "厥"⟩, ⟨.time, "冬"⟩, ⟨.sign, "右沉紧"⟩, ⟨.sign, "左浮迟"⟩],
  [⟨.context, "厥"⟩, ⟨.sign, "右沉紧"⟩, ⟨.sign, "左浮迟"⟩],
  [⟨.sign, "胁下满"⟩, ⟨.sign, "气逆"⟩, ⟨.time, "二三岁不已"⟩],
  [⟨.sign, "胁下满"⟩, ⟨.sign, "气逆"⟩],
  [⟨.sign, "如水状"⟩, ⟨.sign, "脉大紧"⟩, ⟨.absence, "身痛"⟩, ⟨.absence, "形瘦"⟩, ⟨.sign, "不能食食少"⟩],
  [⟨.sign, "如水状"⟩, ⟨.sign, "脉大紧"⟩, ⟨.absence, "形瘦"⟩, ⟨.sign, "不能食食少"⟩],
  [⟨.context, "口苦问例"⟩, ⟨.sign, "口苦"⟩],
  [⟨.site, "肝"⟩, ⟨.sign, "脉小缓"⟩],
  [⟨.site, "肾"⟩, ⟨.sign, "脉小缓"⟩],
  [⟨.subject, "太阴"⟩, ⟨.sign, "病胀"⟩],
  [⟨.sign, "病胀"⟩]]

def findings : List Finding := [
  { id := "SW46.cases"
    question := "厥、胁满和肾风问例若缺时令、病程或否定项，能否照搬答语？"
    evidence := [⟨"SW46", 963, "帝曰：「有病厥者，診右脈沉而緊，左脈浮而遲，不然病主安在？」"⟩,
      ⟨"SW46", 964, "歧伯曰：「冬診之，右脈固當沉緊，此應四時，左脈浮而遲，此逆四時，在左當主病在腎，頗關在肺，當腰痛也。」"⟩,
      ⟨"SW46", 966, "歧伯曰：「少陰脈貫腎絡肺，今得肺脈，腎為之病，故腎為腰痛之病也。」"⟩,
      ⟨"SW46", 977, "帝曰：「善。有病身熱解墯，汗出如浴，惡風，少氣，此為何病？」"⟩,
      ⟨"SW46", 978, "歧伯曰：「病名曰酒風。」"⟩,
      ⟨"SW46", 991, "帝曰：「病脇下滿，氣逆，二三歲不已，是為何病？」"⟩,
      ⟨"SW46", 992, "歧伯曰：「病名曰息積，此不妨於食，不可灸刺，積為導引服藥，藥不能獨治也。」"⟩,
      ⟨"SW46", 993, "帝曰：「人有身體髀股䯒皆腫，環齊而痛，是為何病？」"⟩,
      ⟨"SW46", 994, "歧伯曰：「病名曰伏梁。此風根也，其氣溢於大腸而著於肓，肓之原在齊下，故環齊而痛也。不可動之，動之為水溺濇之病也。」"⟩,
      ⟨"SW46", 997, "帝曰：「人有病頭痛，以數歲不已，此安得之？名為何病？」"⟩,
      ⟨"SW46", 998, "歧伯曰：「當有所犯大寒，內至骨髓，髓者以腦為主，腦逆故令頭痛，齒亦痛。病名曰：『厥逆。』」"⟩,
      ⟨"SW46", 1000, "帝曰：「有病口甘者，病名為何？何以得之？」"⟩,
      ⟨"SW46", 1001, "歧伯曰：「此五氣之溢也，名曰脾癉。夫五味入口，藏於胃，脾為之行其精氣，津液在脾，故令人口甘也。此肥美之所發也。此人必數食甘美而多肥也。肥者令人內熱，甘者令人中滿，故其氣上溢，轉為消渴。治之以蘭，除陳氣也。」"⟩,
      ⟨"SW46", 1002, "帝曰：「有病口苦，取陽陵泉，口苦者病名為何？何以得之？」"⟩,
      ⟨"SW46", 1003, "歧伯曰：「病名曰膽癉。夫肝者，中之將也，取決於膽，咽為之使。此人者，數謀慮不決，故膽虛氣上溢而口為之苦，治之以膽募俞。治在陰陽十二官相使中。」"⟩,
      ⟨"SW46", 1010, "帝曰：「有病痝然如有水狀，切其脈大緊，身無痛者，形不瘦，不能食，食少，名為何病？」"⟩,
      ⟨"SW46", 1011, "歧伯曰：「病生在腎，名為腎風。腎風而不能食，善驚，驚已，心氣痿者，死。」"⟩]
    premises := ["问中表现作个案条件，答中附加的冬诊一并保留。取阳陵泉只见于问句。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "三例分别去冬诊、二三岁不已或身无痛后，均不再确定原答。口苦案有胆瘅答名，不从问句得取阳陵泉之宜。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``winter, ``duration, ``negative, ``question]
    data := examples },
  { id := "SW46.pulse"
    question := "同名肠澼能否传递易治，病胀可否一概作太阴解？"
    evidence := [⟨"SW46", 1019, "脾脈外鼓沉為腸澼，久自已。肝脈小緩為腸澼，易治。腎脈小搏沉為腸澼，下血。血溫、身熱者，死。心肝澼，亦下血。二藏同病者，可治。其脈小沉濇為腸澼。其身熱者，死。熱見七日，死。"⟩,
      ⟨"SW46", 1029, "少陽所謂心脇痛者，言少陽盛也。盛者，心之所表也。九月陽氣盡而陰氣盛，故心脇痛也。所謂不可反側者，陰氣藏物也。物藏則不動，故不可反側也。所謂甚則躍者，九月萬物盡衰，草木畢落而墮，則氣去陽而之陰，氣盛而陽之下長，故謂躍。"⟩,
      ⟨"SW46", 1031, "太陰所謂病脹者。太陰，子也，十一月，萬物氣皆藏於中，故曰病脹。所謂上走心為噫者，陰盛而上走於陽明，陽明絡屬心，故曰上走心為噫也。所謂食則嘔者，物盛滿而上溢，故嘔也。所謂得後與氣，則快然如衰者，十二月，陰氣下衰而陽氣且出，故曰得後與氣，則快然如衰也。"⟩]
    premises := ["肠澼保留脏别与脉形。脉解仅记解释所在的论述对象。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "同样小缓，换为肾脉不能由肝脉条得易治。病胀缺少太阴语境也不自动采用十一月的解释。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``pulse, ``month]
    data := examples }]

end MedicalHarness.Studies.SW46

