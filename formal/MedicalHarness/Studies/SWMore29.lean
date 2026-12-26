import MedicalHarness.Studies.SWMoreCore

namespace MedicalHarness.Studies.SWMore29
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.SWCore
open MedicalHarness.Studies.SWMoreCore

def movementRules : List Rule := [
  ⟨631, [⟨.subject, "阴气"⟩], ⟨.relation, "从足至头"⟩⟩,
  ⟨631, [⟨.subject, "阴气"⟩], ⟨.relation, "循臂至指端"⟩⟩,
  ⟨631, [⟨.subject, "阳气"⟩], ⟨.relation, "从手至头"⟩⟩,
  ⟨631, [⟨.subject, "阳气"⟩], ⟨.relation, "下至足"⟩⟩,
  ⟨631, [⟨.context, "伤风"⟩], ⟨.effect, "上先受"⟩⟩,
  ⟨631, [⟨.context, "伤湿"⟩], ⟨.effect, "下先受"⟩⟩,
  ⟨635, [⟨.subject, "脾"⟩], ⟨.relation, "治中央"⟩⟩,
  ⟨635, [⟨.subject, "脾"⟩], ⟨.number, "四时各十八日"⟩⟩,
  ⟨635, [⟨.subject, "脾"⟩], ⟨.absence, "独主一时"⟩⟩,
  ⟨650, [⟨.context, "阳盛"⟩], ⟨.effect, "四肢实"⟩⟩,
  ⟨650, [⟨.context, "四肢实"⟩], ⟨.effect, "能登高"⟩⟩,
  ⟨652, [⟨.context, "热盛于身"⟩], ⟨.effect, "弃衣欲走"⟩⟩,
  ⟨654, [⟨.context, "阳盛"⟩], ⟨.effect, "妄言"⟩⟩,
  ⟨654, [⟨.context, "阳盛"⟩], ⟨.effect, "罔顾亲疏"⟩⟩,
  ⟨654, [⟨.context, "阳盛"⟩], ⟨.effect, "不欲食"⟩⟩,
  ⟨654, [⟨.context, "不欲食"⟩], ⟨.effect, "妄走"⟩⟩]

theorem movementRows : Supports movementRules := everyRow _

theorem movementTest1 : Test movementRules
    [⟨.context, "四肢实"⟩]
    [⟨.context, "热盛于身"⟩] ⟨.effect, "能登高"⟩ :=
  test (by decide) (by decide)

theorem movementTest2 : Test movementRules
    [⟨.subject, "阴气"⟩]
    [⟨.subject, "阳气"⟩] ⟨.relation, "从足至头"⟩ :=
  test (by decide) (by decide)

def findings : List Finding := [
  { id := "SW29.movement"
    question := "寄治四时、运行方向和阳明问例能否转成同一断语？"
    premises := ["四时各十八日只记寄治。能登高、欲走与已走分开，解释前件与问中所见分开。",
      "各条按列出的对象与条件单向读取。未载的判断不作否定，不跨表递推。"]
    evidence := [⟨"SW29", 630, "帝曰：「願聞其異狀也。」"⟩,
      ⟨"SW29", 631, "歧伯曰：「陽者，天氣也，主外。陰者，地氣也，主內。故陽道實，陰道虛。故犯賊風虛邪者，陽受之。食飲不節，起居不時者，陰受之。陽受之則入六府，陰受之則入五藏。入六府則身熱，不時臥，上為喘呼。入五藏則䐜滿閉塞，下為飧泄，久為腸澼。故喉主天氣，咽主地氣，故陽受風氣，陰受濕氣。故陰氣從足上行至頭，而下行循臂至指端。陽氣從手上行至頭，而下行至足。故曰：『陽病者，上行極而下。陰病者，下行極而上。』故傷於風者，上先受之。傷於濕者，下先受之。」"⟩,
      ⟨"SW29", 634, "帝曰：「脾不主時，何也？」"⟩,
      ⟨"SW29", 635, "歧伯曰：「脾者，土也，治中央常以四時，長四藏各十八日寄治，不得獨主於時也。脾藏者，常著胃土之精也。土者，生萬物而法天地，故上下至頭足，不得主時也。」"⟩,
      ⟨"SW29", 636, "帝曰：「脾與胃以膜相連耳，而能為之行其津液，何也？」"⟩,
      ⟨"SW29", 643, "帝曰：「善。其惡火，何也？」"⟩,
      ⟨"SW29", 645, "帝曰：「其惡人，何也？」"⟩,
      ⟨"SW29", 649, "帝曰：「善。病甚則棄衣而走，登高而歌，或至不食數日，踰垣上屋，所上之處，皆非其素所能也，病反能者，何也？」"⟩,
      ⟨"SW29", 650, "歧伯曰：「四支者，諸陽之本也。陽盛則四支實，實則能登高也。」"⟩,
      ⟨"SW29", 651, "帝曰：「其棄衣而走者，何也？」"⟩,
      ⟨"SW29", 652, "歧伯曰：「熱盛於身，故棄衣欲走也。」"⟩,
      ⟨"SW29", 653, "帝曰：「其妄言，罵詈不避親疏而歌者，何也？」"⟩,
      ⟨"SW29", 654, "歧伯曰：「陽盛則使人妄言，罵詈不避親疏而不欲食，不欲食故妄走也。」"⟩]
    status := .proved
    result := "四肢实可得能登高，热盛于身只据本句得弃衣欲走。阴气从足而阳气从手，脾非独主一时。"
    proofs := [``SWCore.coherent, ``movementRows, ``movementTest1, ``movementTest2]
    data := describe movementRules [
      [⟨.context, "四肢实"⟩],
      [⟨.context, "热盛于身"⟩],
      [⟨.subject, "阴气"⟩],
      [⟨.subject, "阳气"⟩]] [
      (630,"问内外异状。"),
      (634,"问脾不主时。"),
      (636,"膜相连是帝问中的说明。"),
      (643,"问恶火。"),
      (645,"问恶人。"),
      (649,"弃衣、登高、不食等属问中病状。"),
      (651,"追问弃衣。"),
      (653,"问妄言。")] }]

end MedicalHarness.Studies.SWMore29

