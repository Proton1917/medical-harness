import MedicalHarness.Studies.SWMoreCore

namespace MedicalHarness.Studies.SWMore65
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.SWCore
open MedicalHarness.Studies.SWMoreCore

def locationsRules : List Rule := [
  ⟨1317, [⟨.context, "在标"⟩], ⟨.expected, "可有求标例"⟩⟩,
  ⟨1317, [⟨.context, "在标"⟩], ⟨.expected, "可有求本例"⟩⟩,
  ⟨1317, [⟨.context, "在本"⟩], ⟨.expected, "可有求标例"⟩⟩,
  ⟨1317, [⟨.context, "在本"⟩], ⟨.expected, "可有求本例"⟩⟩,
  ⟨1327, [⟨.context, "病传"⟩, ⟨.context, "以次相传"⟩], ⟨.ban, "刺"⟩⟩]

theorem locationsRows : Supports locationsRules := everyRow _

theorem locationsTest1 : Test locationsRules
    [⟨.context, "在本"⟩]
    [⟨.context, "病传"⟩] ⟨.expected, "可有求标例"⟩ :=
  test (by decide) (by decide)

theorem locationsTest2 : Test locationsRules
    [⟨.context, "在本"⟩]
    [⟨.context, "病传"⟩] ⟨.expected, "可有求本例"⟩ :=
  test (by decide) (by decide)

theorem locationsTest3 : Test locationsRules
    [⟨.context, "病传"⟩, ⟨.context, "以次相传"⟩]
    [⟨.context, "病传"⟩] ⟨.ban, "刺"⟩ :=
  test (by decide) (by decide)

def findings : List Finding := [
  { id := "SW65.locations"
    question := "标本所在和所求是否固定同名对应？"
    premises := ["有其读作列举可成立的情形，不保证处置成功。病传之禁单取以次相传的情形。",
      "各条按列出的对象与条件单向读取。未载的判断不作否定，不跨表递推。"]
    evidence := [⟨"SW65", 1317, "歧伯對曰：「凡刺之方，必別陰陽，前後相應，逆從得施，標本相移，故曰：『有其在標而求之於標，有其在本而求之於本，有其在本而求之於標，有其在標而求之於本。』」故治有取標而得者，有取本而得者，有逆取而得者，有從取而得者。故知逆與從，正行無問，知標本者，萬舉萬當。不知標本，是謂妄行。"⟩,
      ⟨"SW65", 1318, "夫陰陽逆從標本之為道也，小而大，言一而知百病之害。少而多，淺而博，可以言一而知百也。以淺而知深，察近而知遠，言標與本易而勿及。"⟩,
      ⟨"SW65", 1327, "諸病以次是相傳，如是者皆有死期，不可刺。間一藏止。及至三四藏者，乃可刺也。"⟩]
    status := .proved
    result := "在本可列求本和求标两种情形，所在不能单定所求。只知病传而次序未明，不能据末段判不可刺。"
    proofs := [``SWCore.coherent, ``locationsRows, ``locationsTest1, ``locationsTest2, ``locationsTest3]
    data := describe locationsRules [
      [⟨.context, "在本"⟩],
      [⟨.context, "病传"⟩],
      [⟨.context, "病传"⟩, ⟨.context, "以次相传"⟩]] [
      (1318,"以浅知深、察近知远是方法说明，不另作医学前提。"),
      (1327,"间传与前段以次相传分开，间一脏止与至三四脏并列。")] }]

end MedicalHarness.Studies.SWMore65

