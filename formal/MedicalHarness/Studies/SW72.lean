import MedicalHarness.Research
import MedicalHarness.Studies.SWCore

namespace MedicalHarness.Studies.SW72
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.SWCore

def rules : List Rule := [
  ⟨2095, [⟨.subject, "木"⟩, ⟨.direction, "欲升"⟩, ⟨.context, "天柱窒抑"⟩], ⟨.relation, "发郁待时"⟩⟩,
  ⟨2097, [⟨.subject, "木"⟩, ⟨.direction, "欲降"⟩, ⟨.context, "地皛窒抑"⟩], ⟨.relation, "降而不入"⟩⟩,
  ⟨2095, [⟨.subject, "火"⟩, ⟨.direction, "欲升"⟩, ⟨.context, "天蓬窒抑"⟩], ⟨.relation, "发郁待时"⟩⟩,
  ⟨2097, [⟨.subject, "火"⟩, ⟨.direction, "欲降"⟩, ⟨.context, "地玄窒抑"⟩], ⟨.relation, "降而不入"⟩⟩,
  ⟨2095, [⟨.subject, "土"⟩, ⟨.direction, "欲升"⟩, ⟨.context, "天冲窒抑"⟩], ⟨.relation, "发郁待时"⟩⟩,
  ⟨2097, [⟨.subject, "土"⟩, ⟨.direction, "欲降"⟩, ⟨.context, "地苍窒抑"⟩], ⟨.relation, "降而不下"⟩⟩,
  ⟨2095, [⟨.subject, "金"⟩, ⟨.direction, "欲升"⟩, ⟨.context, "天英窒抑"⟩], ⟨.relation, "发郁待时"⟩⟩,
  ⟨2097, [⟨.subject, "金"⟩, ⟨.direction, "欲降"⟩, ⟨.context, "地彤窒抑"⟩], ⟨.relation, "降而不下"⟩⟩,
  ⟨2095, [⟨.subject, "水"⟩, ⟨.direction, "欲升"⟩, ⟨.context, "天内窒抑"⟩], ⟨.relation, "发郁待时"⟩⟩,
  ⟨2097, [⟨.subject, "水"⟩, ⟨.direction, "欲降"⟩, ⟨.context, "地阜窒抑"⟩], ⟨.relation, "降而不下"⟩⟩,
  ⟨2099, [⟨.degree, "太过"⟩], ⟨.advice, "取之"⟩⟩,
  ⟨2099, [⟨.degree, "不及"⟩], ⟨.advice, "资之"⟩⟩,
  ⟨2101, [⟨.subject, "厥阴"⟩, ⟨.event, "复布"⟩], ⟨.relation, "少阴不迁正"⟩⟩,
  ⟨2103, [⟨.time, "巳亥之岁"⟩, ⟨.context, "天数有余"⟩], ⟨.relation, "厥阴不退位"⟩⟩,
  ⟨2101, [⟨.subject, "少阴"⟩, ⟨.event, "复布"⟩], ⟨.relation, "太阴不迁正"⟩⟩,
  ⟨2103, [⟨.time, "子午之岁"⟩, ⟨.context, "天数有余"⟩], ⟨.relation, "少阴不退位"⟩⟩,
  ⟨2101, [⟨.subject, "太阴"⟩, ⟨.event, "复布"⟩], ⟨.relation, "少阳不迁正"⟩⟩,
  ⟨2103, [⟨.time, "丑未之岁"⟩, ⟨.context, "天数有余"⟩], ⟨.relation, "太阴不退位"⟩⟩,
  ⟨2101, [⟨.subject, "少阳"⟩, ⟨.event, "复布"⟩], ⟨.relation, "阳明不迁正"⟩⟩,
  ⟨2103, [⟨.time, "寅申之岁"⟩, ⟨.context, "天数有余"⟩], ⟨.relation, "少阳不退位"⟩⟩,
  ⟨2101, [⟨.subject, "阳明"⟩, ⟨.event, "复布"⟩], ⟨.relation, "太阳不迁正"⟩⟩,
  ⟨2103, [⟨.time, "卯酉之岁"⟩, ⟨.context, "天数有余"⟩], ⟨.relation, "阳明不退位"⟩⟩,
  ⟨2101, [⟨.subject, "太阳"⟩, ⟨.event, "复布"⟩], ⟨.relation, "厥阴不迁正"⟩⟩,
  ⟨2103, [⟨.time, "辰戌之岁"⟩, ⟨.context, "天数有余"⟩], ⟨.relation, "太阳不退位"⟩⟩]

theorem wood :
    (∀ m, Valid rules [⟨.subject, "木"⟩, ⟨.direction, "欲升"⟩, ⟨.context, "天柱窒抑"⟩] m → m ⟨.relation, "发郁待时"⟩) ∧
    OpenAt rules [⟨.subject, "木"⟩, ⟨.direction, "欲降"⟩, ⟨.context, "天柱窒抑"⟩] ⟨.relation, "发郁待时"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem metal :
    (∀ m, Valid rules [⟨.subject, "金"⟩, ⟨.direction, "欲降"⟩, ⟨.context, "地彤窒抑"⟩] m → m ⟨.relation, "降而不下"⟩) ∧
    OpenAt rules [⟨.subject, "金"⟩, ⟨.direction, "欲降"⟩] ⟨.relation, "降而不下"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem excess :
    (∀ m, Valid rules [⟨.degree, "太过"⟩] m → m ⟨.advice, "取之"⟩) ∧
    OpenAt rules [⟨.degree, "不及"⟩] ⟨.advice, "取之"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem migrate0 :
    (∀ m, Valid rules [⟨.subject, "厥阴"⟩, ⟨.event, "复布"⟩] m → m ⟨.relation, "少阴不迁正"⟩) ∧
    OpenAt rules [⟨.subject, "厥阴"⟩, ⟨.event, "复布"⟩] ⟨.relation, "厥阴不迁正"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem migrate1 :
    (∀ m, Valid rules [⟨.subject, "少阴"⟩, ⟨.event, "复布"⟩] m → m ⟨.relation, "太阴不迁正"⟩) ∧
    OpenAt rules [⟨.subject, "少阴"⟩, ⟨.event, "复布"⟩] ⟨.relation, "少阴不迁正"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem migrate2 :
    (∀ m, Valid rules [⟨.subject, "太阴"⟩, ⟨.event, "复布"⟩] m → m ⟨.relation, "少阳不迁正"⟩) ∧
    OpenAt rules [⟨.subject, "太阴"⟩, ⟨.event, "复布"⟩] ⟨.relation, "太阴不迁正"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem migrate3 :
    (∀ m, Valid rules [⟨.subject, "少阳"⟩, ⟨.event, "复布"⟩] m → m ⟨.relation, "阳明不迁正"⟩) ∧
    OpenAt rules [⟨.subject, "少阳"⟩, ⟨.event, "复布"⟩] ⟨.relation, "少阳不迁正"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem migrate4 :
    (∀ m, Valid rules [⟨.subject, "阳明"⟩, ⟨.event, "复布"⟩] m → m ⟨.relation, "太阳不迁正"⟩) ∧
    OpenAt rules [⟨.subject, "阳明"⟩, ⟨.event, "复布"⟩] ⟨.relation, "阳明不迁正"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem migrate5 :
    (∀ m, Valid rules [⟨.subject, "太阳"⟩, ⟨.event, "复布"⟩] m → m ⟨.relation, "厥阴不迁正"⟩) ∧
    OpenAt rules [⟨.subject, "太阳"⟩, ⟨.event, "复布"⟩] ⟨.relation, "太阳不迁正"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem linger :
    (∀ m, Valid rules [⟨.time, "巳亥之岁"⟩, ⟨.context, "天数有余"⟩] m → m ⟨.relation, "厥阴不退位"⟩) ∧
    OpenAt rules [⟨.time, "巳亥之岁"⟩] ⟨.relation, "厥阴不退位"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

def examples := records rules [
  [⟨.subject, "木"⟩, ⟨.direction, "欲升"⟩, ⟨.context, "天柱窒抑"⟩],
  [⟨.subject, "木"⟩, ⟨.direction, "欲降"⟩, ⟨.context, "天柱窒抑"⟩],
  [⟨.subject, "金"⟩, ⟨.direction, "欲降"⟩, ⟨.context, "地彤窒抑"⟩],
  [⟨.subject, "金"⟩, ⟨.direction, "欲降"⟩],
  [⟨.degree, "太过"⟩],
  [⟨.degree, "不及"⟩],
  [⟨.subject, "厥阴"⟩, ⟨.event, "复布"⟩],
  [⟨.subject, "少阴"⟩, ⟨.event, "复布"⟩],
  [⟨.subject, "太阴"⟩, ⟨.event, "复布"⟩],
  [⟨.subject, "少阳"⟩, ⟨.event, "复布"⟩],
  [⟨.subject, "阳明"⟩, ⟨.event, "复布"⟩],
  [⟨.subject, "太阳"⟩, ⟨.event, "复布"⟩],
  [⟨.time, "巳亥之岁"⟩, ⟨.context, "天数有余"⟩],
  [⟨.time, "巳亥之岁"⟩]]

def findings : List Finding := [
  { id := "SW72.direction"
    question := "遗编所列欲升、欲降能以同一窒抑条件替代吗？"
    evidence := [⟨"SW72", 2088, "黃帝內經素問遺編"⟩,
      ⟨"SW72", 2090, "刺法論第七十二"⟩,
      ⟨"SW72", 2092, "黃帝問曰：「升降不前，氣交有變，即成暴鬱，余已知之。如何預救生靈，可得卻乎？」"⟩,
      ⟨"SW72", 2093, "歧伯稽首再拜對曰：「昭乎哉問！臣聞夫子言，既明天元，須窮法刺（疑『刺法』之誤），可以折鬱扶運，補弱全真，寫盛蠲餘，令除斯苦。」"⟩,
      ⟨"SW72", 2095, "歧伯曰：「升之不前，即有甚凶也。木欲升而天柱窒抑之，木欲發鬱，亦須待時，當刺足厥陰之井。火欲升而天蓬窒抑之，火欲發鬱，亦須待時，君火相火同，刺包絡之滎。土欲升而天衝窒抑之，土欲發鬱，亦須待時，當刺足太陰之俞。金欲升而天英窒抑之，金欲發鬱，亦須待時，當刺手太陰之經。水欲升而天內窒抑之，水欲發鬱，亦須待時，當刺足少陰之合。」"⟩,
      ⟨"SW72", 2096, "帝曰：「升之不前，可以預備，願聞其降，可以先防。」"⟩,
      ⟨"SW72", 2097, "歧伯曰：「既明其升，必達其降也。升降之道，皆可先治也。木欲降而地皛窒抑之，降而不入，抑之鬱，發散而可得位。降而鬱，發暴如天閒之待時也，降而不下，鬱可速矣。降，可折其所勝也。當刺手太陰之所出，刺手陽明之所入。火欲降而地玄窒抑之，降而不入，抑之鬱，發散而可矣，當折其所勝，可散其鬱，當刺足少陰之所出，刺足太陽之所入。土欲降而地蒼窒抑之，降而不下，抑之鬱，發散而可入，當折其勝，可散其鬱，當刺足厥陰之所出，刺足少陽之所入。金欲降而地彤窒抑之，降而不下，抑之鬱，發散而可入，當折其勝，可散其鬱，當刺心包絡所出，刺手少陽所入也。水欲降而地阜窒抑之，降而不下，抑之鬱，發散而可入，當折其土，可散其鬱，當刺足太陰之所出，刺足陽明之所入。」"⟩,
      ⟨"SW72", 2098, "帝曰：「五運之至，有前後與升降往來，有所承抑之，可得聞乎刺法？」"⟩,
      ⟨"SW72", 2099, "歧伯曰：「當取其化源也。是故太過取之，不及資之。太過取之，次抑其鬱，取其運之化源，令折鬱氣。不及扶資，以扶運氣，以避虛邪也。資取之法，令出《密語》。」"⟩,
      ⟨"SW71C", 1735, "歧伯曰：「鬱極迺發，待時而作也。」"⟩,
      ⟨"SW71C", 1806, "歧伯曰：「木鬱達之，火鬱發之，土鬱奪之，金鬱泄之，水鬱折之，然調其氣。過者折之，以其畏也，所謂寫之。」"⟩]
    premises := ["第七十二篇只取卷末遗编。疑刺法之误按校语另看。第七十一篇郁极待时与木郁达之各保留原出处。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "五项欲升另列天窒，欲降另列地窒。单换方向不能沿用待时，金欲降缺地彤窒抑尚不得降而不下。太过取之与不及资之不同。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``wood, ``metal, ``excess]
    data := examples },
  { id := "SW72.migrate"
    question := "复布之气就是不能迁正的同一气吗？"
    evidence := [⟨"SW72", 2100, "黃帝問曰：「升降之刺，以知要，願聞司天，未得遷正，使司化之，失其常政，即萬化之，或其皆妄。然與民為病，可得先除，欲濟群生，願聞其說。」"⟩,
      ⟨"SW72", 2101, "歧伯稽首再拜曰：「悉乎哉問！言其至理，聖念慈憫，欲濟群生，臣乃盡陳斯道，可申洞微。太陽復布，即厥陰不遷正，不遷正，氣塞於上，當寫足厥陰之所流。厥陰復布，少陰不遷正，不遷正，即氣塞於上，當刺心包絡脈之所流。少陰復布，太陰不遷正，不遷正，即氣留於上，當刺足太陰之所流。太陰復布，少陽不遷正，不遷正，則氣塞未通，當刺手少陽之所流。少陽復布，則陽明不遷正，不遷正，則氣未通上，當刺手太陰之所流。陽明復布，太陽不遷正，不遷正則復塞其氣，當刺足少陰之所流。」"⟩,
      ⟨"SW72", 2102, "帝曰：「遷正不前，以通其要，願聞不退，欲折其餘，無令過失，可得明乎？」"⟩,
      ⟨"SW72", 2103, "歧伯曰：「氣過有餘，復作布正，是名不退位也。使地氣不得後化，新司天未可遷正，故復布化，令如故也。巳亥之歲，天數有餘，故厥陰不退位也，風行於上，木化布天，當刺足厥陰之所入。子午之歲，天數有餘，故少陰不退位也，熱行於上，火餘化布天，當刺手厥陰之所入。丑未之歲，天數有餘，故太陰不退位也，濕行於上，雨化布天，當刺足太陰之所入。寅申之歲，天數有餘，故少陽不退位也，熱行於上，火化布天，當刺手少陽之所入。卯酉之歲，天數有餘，故陽明不退位也，金行於上，燥化布天，當刺手太陰之所入。辰戌之歲，天數有餘，故太陽不退位也，寒行於上，凜水化布天，當刺足少陰之所入。故天地氣逆，化成民病，以法刺之，預可平痾。」"⟩]
    premises := ["把复布者与下一位不能迁正者分列为两个对象。年位不退另须天数有余。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "六组均指向下一位而非原位。以巳亥为例，仅有岁名不能推出厥阴不退位。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``migrate0, ``migrate1, ``migrate2, ``migrate3, ``migrate4, ``migrate5, ``linger]
    data := examples }]

end MedicalHarness.Studies.SW72

