import MedicalHarness.Research
import MedicalHarness.Studies.SWCore

namespace MedicalHarness.Studies.SW08
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.SWCore

def rules : List Rule := [
  ⟨168, [⟨.subject, "心"⟩], ⟨.analogy, "君主"⟩⟩,
  ⟨168, [⟨.subject, "心"⟩], ⟨.function, "神明出"⟩⟩,
  ⟨168, [⟨.subject, "肺"⟩], ⟨.analogy, "相傅"⟩⟩,
  ⟨168, [⟨.subject, "肺"⟩], ⟨.function, "治节出"⟩⟩,
  ⟨168, [⟨.subject, "肝"⟩], ⟨.analogy, "将军"⟩⟩,
  ⟨168, [⟨.subject, "肝"⟩], ⟨.function, "谋虑出"⟩⟩,
  ⟨168, [⟨.subject, "胆"⟩], ⟨.analogy, "中正"⟩⟩,
  ⟨168, [⟨.subject, "胆"⟩], ⟨.function, "决断出"⟩⟩,
  ⟨168, [⟨.subject, "膻中"⟩], ⟨.analogy, "臣使"⟩⟩,
  ⟨168, [⟨.subject, "膻中"⟩], ⟨.function, "喜乐出"⟩⟩,
  ⟨169, [⟨.subject, "脾胃"⟩], ⟨.analogy, "仓廪"⟩⟩,
  ⟨169, [⟨.subject, "脾胃"⟩], ⟨.function, "五味出"⟩⟩,
  ⟨169, [⟨.subject, "大肠"⟩], ⟨.analogy, "传道"⟩⟩,
  ⟨169, [⟨.subject, "大肠"⟩], ⟨.function, "变化出"⟩⟩,
  ⟨169, [⟨.subject, "小肠"⟩], ⟨.analogy, "受盛"⟩⟩,
  ⟨169, [⟨.subject, "小肠"⟩], ⟨.function, "化物出"⟩⟩,
  ⟨169, [⟨.subject, "肾"⟩], ⟨.analogy, "作强"⟩⟩,
  ⟨169, [⟨.subject, "肾"⟩], ⟨.function, "伎巧出"⟩⟩,
  ⟨169, [⟨.subject, "三焦"⟩], ⟨.analogy, "决渎"⟩⟩,
  ⟨169, [⟨.subject, "三焦"⟩], ⟨.function, "水道出"⟩⟩,
  ⟨169, [⟨.subject, "膀胱"⟩], ⟨.analogy, "州都"⟩⟩,
  ⟨169, [⟨.subject, "膀胱"⟩], ⟨.function, "津液藏"⟩⟩,
  ⟨169, [⟨.subject, "膀胱"⟩, ⟨.context, "气化"⟩], ⟨.function, "能出"⟩⟩,
  ⟨204, [⟨.subject, "心"⟩], ⟨.relation, "通夏气"⟩⟩,
  ⟨204, [⟨.subject, "肺"⟩], ⟨.relation, "通秋气"⟩⟩,
  ⟨205, [⟨.subject, "肾"⟩], ⟨.relation, "通冬气"⟩⟩,
  ⟨205, [⟨.subject, "肝"⟩], ⟨.relation, "通春气"⟩⟩,
  ⟨206, [⟨.subject, "脾胃大肠小肠三焦膀胱"⟩], ⟨.title, "器"⟩⟩,
  ⟨206, [⟨.subject, "脾胃大肠小肠三焦膀胱"⟩], ⟨.relation, "通土气"⟩⟩,
  ⟨211, [⟨.subject, "心"⟩], ⟨.relation, "合脉"⟩⟩,
  ⟨211, [⟨.subject, "肺"⟩], ⟨.relation, "合皮"⟩⟩,
  ⟨212, [⟨.subject, "肝"⟩], ⟨.relation, "合筋"⟩⟩,
  ⟨212, [⟨.subject, "脾"⟩], ⟨.relation, "合肉"⟩⟩,
  ⟨212, [⟨.subject, "肾"⟩], ⟨.relation, "合骨"⟩⟩,
  ⟨231, [⟨.subject, "胆"⟩], ⟨.kind, "奇恒之府"⟩⟩,
  ⟨232, [⟨.subject, "胃"⟩], ⟨.kind, "传化之府"⟩⟩,
  ⟨232, [⟨.event, "水谷入口"⟩], ⟨.sign, "胃实"⟩⟩,
  ⟨232, [⟨.event, "水谷入口"⟩], ⟨.sign, "肠虚"⟩⟩,
  ⟨232, [⟨.event, "食下"⟩], ⟨.sign, "肠实"⟩⟩,
  ⟨232, [⟨.event, "食下"⟩], ⟨.sign, "胃虚"⟩⟩]

theorem role :
    (∀ m, Valid rules [⟨.subject, "胆"⟩] m → m ⟨.function, "决断出"⟩) ∧
    OpenAt rules [⟨.analogy, "中正"⟩] ⟨.function, "决断出"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem cavity :
    (∀ m, Valid rules [⟨.subject, "胃"⟩] m → m ⟨.kind, "传化之府"⟩) ∧
    OpenAt rules [⟨.subject, "胆"⟩] ⟨.kind, "传化之府"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem change :
    (∀ m, Valid rules [⟨.event, "水谷入口"⟩] m → m ⟨.sign, "胃实"⟩) ∧
    OpenAt rules [⟨.event, "食下"⟩] ⟨.sign, "胃实"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem passage :
    (∀ m, Valid rules [⟨.subject, "膀胱"⟩, ⟨.context, "气化"⟩] m → m ⟨.function, "能出"⟩) ∧
    OpenAt rules [⟨.subject, "膀胱"⟩] ⟨.function, "能出"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

def examples := records rules [
  [⟨.subject, "胆"⟩],
  [⟨.analogy, "中正"⟩],
  [⟨.subject, "胃"⟩],
  [⟨.event, "水谷入口"⟩],
  [⟨.event, "食下"⟩],
  [⟨.subject, "膀胱"⟩, ⟨.context, "气化"⟩],
  [⟨.subject, "膀胱"⟩]]


def subjects := [1,1,1,1,1,2,1,1,1,1,1]
theorem counts : subjects.length = 11 ∧ subjects.sum = 12 := by decide
def days (daysPerPeriod periodsPerQi qiPerSeason seasons : Nat) :=
  daysPerPeriod * periodsPerQi * qiPerSeason * seasons
theorem year : days 5 3 6 4 = 10 * 6 * 6 ∧ 365 - days 5 3 6 4 = 5 := by decide
theorem notSame (d : Nat) (a : d = days 5 3 6 4) (b : d = 365) : False := by
  unfold days at a
  omega

def findings : List Finding := [
  { id := "SW08.official"
    question := "官职、所出、通气、所合和府类能否相互代换？"
    evidence := [⟨"SW08", 167, "黃帝問曰：「願聞十二藏之相使貴賤何如？」"⟩,
      ⟨"SW08", 168, "歧伯對曰：「悉乎哉問也！請遂言之。心者，君主之官也，神明出焉。肺者，相傅之官，治節出焉。肝者，將軍之官，謀慮出焉。膽者，中正之官，決斷出焉。膻中者，臣使之官，喜樂出焉。"⟩,
      ⟨"SW08", 169, "脾胃者，倉廩之官，五味出焉。大腸者，傳道之官，變化出焉。小腸者，受盛之官，化物出焉。腎者，作強之官，伎巧出焉。三焦者，決瀆之官，水道出焉。膀胱者，州都之官，津液藏焉，氣化則能出矣。"⟩,
      ⟨"SW08", 170, "凡此十二官者，不得相失也。"⟩,
      ⟨"SW08", 204, "歧伯曰：「心者，生之本，神之變也，其華在面，其充在血脈，為陽中之太陽，通於夏氣。肺者，氣之本魄之處也，其華在毛，其充在皮，為陽中之太陰，通於秋氣。"⟩,
      ⟨"SW08", 205, "「腎者，主蟄封藏之本，精之處也，其華在髮，其充在骨，為陰中之少陰，通於冬氣。肝者，罷極之本，魂之居也，其華在爪，其充在筋，以生血氣，其味酸，其色蒼。此為陽中之少陽，通於春氣。"⟩,
      ⟨"SW08", 206, "「脾胃、大腸、小腸、三焦、膀胱者，倉廩之本，營之居也，名曰器，能化糟粕，轉味而入出者也。其華在脣四白，其充在肌，其味甘，其色黃。此至陰之類，通於土氣。凡十一藏，取決於膽也。"⟩,
      ⟨"SW08", 211, "心之合脈也。其榮色也。其主腎也。肺之合皮也。其榮毛也。其主心也。"⟩,
      ⟨"SW08", 212, "肝之合筋也。其榮爪也。其主肺也。脾之合肉也。其榮脣也。其主肝也。腎之合骨也。其榮髮也。其主脾也。"⟩,
      ⟨"SW08", 231, "歧伯對曰：「腦、髓、骨、脈、膽、女子胞，此六者地氣之所生也，皆藏於陰而象於地，故藏而不寫，名曰奇恆之府。"⟩,
      ⟨"SW08", 232, "「夫胃、大腸、小腸、三焦、膀胱，此五者，天氣之所生也。其氣象天，故寫而不藏，此受五藏濁氣，名曰傳化之府，此不能久留，輸寫者也。魄門亦為五藏使，水穀不得久藏。所謂五藏者，藏精氣而不寫也，故滿而不能實。六府者，傳化物而不藏，故實而不能滿也。所以然者，水穀入口，則胃實而腸虛。食下則腸實而胃虛。故曰：『實而不滿，滿而不實』也。」"⟩]
    premises := ["脾胃官名照合称登记，器按第九篇所列整体。奇恒、传化各取一例，均不穷举对象。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "胆的决断和奇恒之府分别有据。仅取中正比拟不传递功能，胃实也不能沿用到食下时点。膀胱能出另需气化。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``role, ``cavity, ``change, ``passage]
    data := examples },
  { id := "SW08.counts"
    question := "十二官与官名数、候气折日与大小月岁日是否分别相等？"
    evidence := [⟨"SW08", 168, "歧伯對曰：「悉乎哉問也！請遂言之。心者，君主之官也，神明出焉。肺者，相傅之官，治節出焉。肝者，將軍之官，謀慮出焉。膽者，中正之官，決斷出焉。膻中者，臣使之官，喜樂出焉。"⟩,
      ⟨"SW08", 169, "脾胃者，倉廩之官，五味出焉。大腸者，傳道之官，變化出焉。小腸者，受盛之官，化物出焉。腎者，作強之官，伎巧出焉。三焦者，決瀆之官，水道出焉。膀胱者，州都之官，津液藏焉，氣化則能出矣。"⟩,
      ⟨"SW08", 178, "「天為陽，地為陰，日為陽，月為陰。行有分紀，周有道理，日行一度，月行十三度而有奇焉。故大小月三百六十五日而成歲，積氣餘而盈閏矣。立端於始，表正於中，推餘於終而天度畢矣。」"⟩,
      ⟨"SW08", 180, "歧伯曰：「天以六六為節，地以九九制會。天有十日，日六竟而周甲，甲六復而終歲，三百六十日法也。"⟩,
      ⟨"SW08", 185, "歧伯曰：「五日謂之候，三候謂之氣，六氣謂之時，四時謂之歲，而各從其主治焉。五運相襲，而皆治之。終朞之日，周而復始，時立氣布，如環無端，候亦同法，故曰：『不知年之所加，氣之盛衰，虛實之所起，不可以為工矣。』」"⟩]
    premises := ["合称脾胃计二体一官名。",
      "候气按固定单位连乘，未补闰。"]
    result := "十一组官名对应十二体。候气合三百六十日，合日法，比大小月所述少五日。强令两种岁日同值才矛盾。"
    status := .refuted
    proofs := [``counts, ``year, ``notSame]
    data := Json.obj [("各组", Json.array (subjects.map Json.num)), ("候气日数", Json.num (days 5 3 6 4))] }]

end MedicalHarness.Studies.SW08

