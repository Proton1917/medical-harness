import MedicalHarness.Research
import MedicalHarness.Studies.SWCore

namespace MedicalHarness.Studies.SW39
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.SWCore

def rules : List Rule := [
  ⟨812, [⟨.context, "寒客"⟩, ⟨.site, "脉外"⟩, ⟨.event, "得炅"⟩], ⟨.effect, "痛立止"⟩⟩,
  ⟨812, [⟨.context, "寒客"⟩, ⟨.site, "脉外"⟩, ⟨.event, "重中于寒"⟩], ⟨.effect, "痛久"⟩⟩,
  ⟨812, [⟨.context, "寒客"⟩, ⟨.site, "经脉中"⟩, ⟨.context, "与炅气相薄"⟩], ⟨.sign, "痛不可按"⟩⟩,
  ⟨812, [⟨.context, "寒客"⟩, ⟨.site, "肠胃间膜原下"⟩, ⟨.event, "按"⟩], ⟨.effect, "痛止"⟩⟩,
  ⟨812, [⟨.context, "寒客"⟩, ⟨.site, "侠脊之脉"⟩, ⟨.event, "按"⟩], ⟨.effect, "无益"⟩⟩,
  ⟨813, [⟨.context, "寒客"⟩, ⟨.site, "冲脉"⟩], ⟨.sign, "喘动应手"⟩⟩,
  ⟨813, [⟨.context, "寒客"⟩, ⟨.site, "背俞之脉"⟩, ⟨.event, "按"⟩], ⟨.effect, "痛止"⟩⟩,
  ⟨813, [⟨.context, "寒客"⟩, ⟨.site, "厥阴脉"⟩], ⟨.sign, "胁肋少腹相引痛"⟩⟩,
  ⟨813, [⟨.context, "寒客"⟩, ⟨.site, "肠胃"⟩, ⟨.context, "厥逆上出"⟩], ⟨.sign, "痛而呕"⟩⟩,
  ⟨813, [⟨.context, "热留"⟩, ⟨.site, "小肠"⟩, ⟨.context, "瘅热焦渴"⟩], ⟨.sign, "痛闭不通"⟩⟩,
  ⟨835, [⟨.sign, "少腹盛"⟩, ⟨.sign, "上下左右有根"⟩], ⟨.title, "伏梁"⟩⟩,
  ⟨837, [⟨.subject, "伏梁"⟩, ⟨.context, "裹大脓血居肠胃外"⟩, ⟨.event, "切按"⟩], ⟨.effect, "死"⟩⟩,
  ⟨859, [⟨.subject, "足太阳"⟩], ⟨.sign, "腰痛引项脊尻背"⟩⟩,
  ⟨860, [⟨.subject, "少阳"⟩], ⟨.sign, "腰痛如针刺"⟩⟩,
  ⟨861, [⟨.subject, "阳明"⟩], ⟨.sign, "腰痛不可顾"⟩⟩,
  ⟨862, [⟨.subject, "足少阴"⟩], ⟨.sign, "腰痛引脊内廉"⟩⟩,
  ⟨863, [⟨.subject, "厥阴"⟩], ⟨.sign, "腰如张弓弩弦"⟩⟩,
  ⟨873, [⟨.sign, "腰痛"⟩, ⟨.sign, "上寒"⟩], ⟨.advice, "足太阳阳明"⟩⟩,
  ⟨873, [⟨.sign, "腰痛"⟩, ⟨.sign, "上热"⟩], ⟨.advice, "足厥阴"⟩⟩,
  ⟨873, [⟨.sign, "腰痛"⟩, ⟨.sign, "上热"⟩], ⟨.advice, "足太阴"⟩⟩,
  ⟨873, [⟨.sign, "腰痛"⟩, ⟨.sign, "上寒"⟩, ⟨.sign, "不可顾"⟩], ⟨.advice, "足阳明"⟩⟩]

theorem press :
    (∀ m, Valid rules [⟨.context, "寒客"⟩, ⟨.site, "肠胃间膜原下"⟩, ⟨.event, "按"⟩] m → m ⟨.effect, "痛止"⟩) ∧
    OpenAt rules [⟨.context, "寒客"⟩, ⟨.site, "侠脊之脉"⟩, ⟨.event, "按"⟩] ⟨.effect, "痛止"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem returnCold :
    (∀ m, Valid rules [⟨.context, "寒客"⟩, ⟨.site, "脉外"⟩, ⟨.event, "得炅"⟩] m → m ⟨.effect, "痛立止"⟩) ∧
    OpenAt rules [⟨.context, "寒客"⟩, ⟨.site, "脉外"⟩, ⟨.event, "重中于寒"⟩] ⟨.effect, "痛立止"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem mass :
    (∀ m, Valid rules [⟨.subject, "伏梁"⟩, ⟨.context, "裹大脓血居肠胃外"⟩, ⟨.event, "切按"⟩] m → m ⟨.effect, "死"⟩) ∧
    OpenAt rules [⟨.subject, "伏梁"⟩, ⟨.context, "裹大脓血居肠胃外"⟩] ⟨.effect, "死"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem turn :
    (∀ m, Valid rules [⟨.sign, "腰痛"⟩, ⟨.sign, "上寒"⟩, ⟨.sign, "不可顾"⟩] m → m ⟨.advice, "足阳明"⟩) ∧
    OpenAt rules [⟨.sign, "腰痛"⟩, ⟨.sign, "上寒"⟩] ⟨.advice, "足阳明"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

def examples := records rules [
  [⟨.context, "寒客"⟩, ⟨.site, "肠胃间膜原下"⟩, ⟨.event, "按"⟩],
  [⟨.context, "寒客"⟩, ⟨.site, "侠脊之脉"⟩, ⟨.event, "按"⟩],
  [⟨.context, "寒客"⟩, ⟨.site, "脉外"⟩, ⟨.event, "得炅"⟩],
  [⟨.context, "寒客"⟩, ⟨.site, "脉外"⟩, ⟨.event, "重中于寒"⟩],
  [⟨.subject, "伏梁"⟩, ⟨.context, "裹大脓血居肠胃外"⟩, ⟨.event, "切按"⟩],
  [⟨.subject, "伏梁"⟩, ⟨.context, "裹大脓血居肠胃外"⟩],
  [⟨.sign, "腰痛"⟩, ⟨.sign, "上寒"⟩, ⟨.sign, "不可顾"⟩],
  [⟨.sign, "腰痛"⟩, ⟨.sign, "上寒"⟩]]


theorem variants :
    (⟨.advice,"足厥阴"⟩ : Fact) ∈ run rules [⟨.sign,"腰痛"⟩,⟨.sign,"上热"⟩] ∧
    (⟨.advice,"足太阴"⟩ : Fact) ∈ run rules [⟨.sign,"腰痛"⟩,⟨.sign,"上热"⟩] := by decide

def findings : List Finding := [
  { id := "SW39.press"
    question := "同为按压或腰痛，能否删去部位与兼候？"
    evidence := [⟨"SW39", 811, "帝曰：「其痛或卒然而止者，或痛甚不休者，或痛甚不可按者，或按之而痛止者，或按之無益者，或喘動應手者，或心與背相引而痛者，或脇肋與少腹相引而痛者，或腹痛引陰股者，或痛宿昔而成積者，或卒然痛死不知人，有少閒復生者，或痛而嘔者，或腹痛而後泄者，或痛而閉不通者，凡此諸痛各不同形，別之奈何？」"⟩,
      ⟨"SW39", 812, "歧伯曰：「寒氣客於脈外則脈寒，脈寒則縮踡，縮踡則脈絀急，則外引小絡，故卒然而痛，得炅則痛立止，因重中於寒則痛久矣。寒氣客於經脈之中，與炅氣相薄則脈滿，滿則痛而不可按也。寒氣稽留，炅氣從上則脈充大，而血氣亂，故痛甚不可按也。寒氣客於腸胃之間，膜原之下，血不得散，小絡急引故痛，按之則血氣散，故按之痛止。寒氣客於俠脊之脈，則深按之不能及，故按之無益也。"⟩,
      ⟨"SW39", 813, "寒氣客於衝脈，衝脈起於關元，隨腹直上，寒氣客則脈不通，脈不通則氣因之，故喘動應手矣。寒氣客於背俞之脈則脈泣，脈泣則血虛，血虛則痛，其俞注於心，故相引而痛，按之則熱氣至，熱氣至則痛止矣。寒氣客於厥陰之脈，厥陰之脈者，絡陰器，繫於肝，寒氣客於脈中則血泣脈急，故脇肋與少腹相引痛矣。厥氣客於陰股，寒氣上及少腹，血泣在下相引，故腹痛引陰股。寒氣客於小腸，膜原之間，絡血之中，血泣不得注於大經，血氣稽留不得行，故宿昔而成積矣。寒氣客於五藏，厥逆上泄，陰氣竭，陽氣未入，故卒然痛死不知人，氣復反則生矣。寒氣客於腸胃，厥逆上出，故痛而嘔也。寒氣客於小腸，小腸不得成聚，故後泄腹痛矣。熱氣留於小腸，腸中痛，癉熱焦渴，則堅乾不得出，故痛而閉不通矣。」"⟩,
      ⟨"SW39", 834, "帝曰：「病有少腹盛，上下左右皆有根，此為何病？可治不？」"⟩,
      ⟨"SW39", 835, "歧伯曰：「病名曰伏梁。」"⟩,
      ⟨"SW39", 836, "帝曰：「伏梁何因而得之？」"⟩,
      ⟨"SW39", 837, "歧伯曰：「裹大膿血，居腸胃之外，不可治。治之，每切按之致死。」"⟩,
      ⟨"SW39", 859, "足太陽脈，令人腰痛引項、脊、尻、背，如重狀。刺其郄中，太陽正經出血，春無見血。"⟩,
      ⟨"SW39", 860, "少陽令人腰痛，如以鍼刺其皮中，循循然不可以俛仰，不可以顧。刺少陽成骨之端出血。成骨，在膝外廉之骨獨起者，夏無見血。"⟩,
      ⟨"SW39", 861, "陽明令人腰痛不可以顧，顧如有見者，善悲。刺陽明於䯒前三痏上，下和之出血，秋無見血。"⟩,
      ⟨"SW39", 862, "足少陰令人腰痛，痛引脊內廉。刺少陰於內踝上二痏，春無見血，出血太多，不可復也。"⟩,
      ⟨"SW39", 863, "厥陰之脈，令人腰痛，腰中如張弓弩弦。刺厥陰之脈，在腨踵魚腹之外，循之累累然乃刺之。其病令人善言，默默然，不慧，刺之三痏。"⟩,
      ⟨"SW39", 873, "腰痛俠脊，而痛至頭几几然，目䀮䀮欲僵仆，刺足太陽郄中出血。腰痛，上寒，刺足太陽陽明。上熱，刺足厥陰。不可以俛仰，刺足少陽。中熱而喘，刺足少陰，刺郄中出血。腰痛，上寒，不可顧，刺足陽明。上熱，刺足太陰。中熱而喘，刺足少陰。大便難，刺足少陰。少腹滿，刺足厥陰。引脊內廉，刺足少陰。如折，不可以俛仰，不可舉，刺足太陽。"⟩]
    premises := ["问者列举只作待答范围，寒客条取答语。伏梁按问答承接，腰痛上热的两种所指并列，暂不裁断。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "膜原下按之痛止，换侠脊则无益。伏梁未见切按不得套用其后果。上寒而不可顾的单列足阳明与普通上寒的合称有别。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``press, ``returnCold, ``mass, ``turn]
    data := examples },
  { id := "SW39.variants"
    question := "上热两处若都只承腰痛，能否只保留一个所指？"
    evidence := [⟨"SW39", 873, "腰痛俠脊，而痛至頭几几然，目䀮䀮欲僵仆，刺足太陽郄中出血。腰痛，上寒，刺足太陽陽明。上熱，刺足厥陰。不可以俛仰，刺足少陽。中熱而喘，刺足少陰，刺郄中出血。腰痛，上寒，不可顧，刺足陽明。上熱，刺足太陰。中熱而喘，刺足少陰。大便難，刺足少陰。少腹滿，刺足厥陰。引脊內廉，刺足少陰。如折，不可以俛仰，不可舉，刺足太陽。"⟩]
    premises := ["两处上热均承腰痛，暂不将后一次额外限定为不可顾。"]
    result := "足厥阴和足太阴两项同时触发。这是合读结果。校读以足厥阴为主，足太阴句另存为有衍文争议的分支。"
    status := .proved
    proofs := [``variants]
    data := records rules [[⟨.sign,"腰痛"⟩,⟨.sign,"上热"⟩]] }]

end MedicalHarness.Studies.SW39

