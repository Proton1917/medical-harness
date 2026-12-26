import MedicalHarness.Research
import MedicalHarness.Studies.SWCore

namespace MedicalHarness.Studies.SW60
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.SWCore

def rules : List Rule := [
  ⟨1163, [⟨.subject, "任脉病"⟩, ⟨.group, "男子"⟩], ⟨.sign, "内结七疝"⟩⟩,
  ⟨1163, [⟨.subject, "任脉病"⟩, ⟨.group, "女子"⟩], ⟨.sign, "带下瘕聚"⟩⟩,
  ⟨1163, [⟨.subject, "冲脉病"⟩], ⟨.sign, "逆气里急"⟩⟩,
  ⟨1163, [⟨.subject, "督脉病"⟩], ⟨.sign, "脊强反折"⟩⟩,
  ⟨1168, [⟨.context, "骨空"⟩, ⟨.site, "髓空"⟩], ⟨.relation, "脑后三分（摘一处）"⟩⟩,
  ⟨1181, [⟨.event, "肾汗出"⟩, ⟨.event, "逢风"⟩, ⟨.context, "内不得入外不得越"⟩, ⟨.context, "客玄府行皮里"⟩], ⟨.title, "风水"⟩⟩,
  ⟨1183, [⟨.context, "水病"⟩, ⟨.site, "下"⟩], ⟨.sign, "胕肿大腹"⟩⟩,
  ⟨1183, [⟨.context, "水病"⟩, ⟨.site, "上"⟩], ⟨.sign, "喘呼"⟩⟩,
  ⟨1184, [⟨.context, "水俞"⟩, ⟨.site, "踝上"⟩], ⟨.title, "太冲"⟩⟩,
  ⟨1195, [⟨.context, "热俞"⟩, ⟨.site, "髓空"⟩], ⟨.relation, "四肢热组"⟩⟩]

theorem sex :
    (∀ m, Valid rules [⟨.subject, "任脉病"⟩, ⟨.group, "男子"⟩] m → m ⟨.sign, "内结七疝"⟩) ∧
    OpenAt rules [⟨.subject, "任脉病"⟩, ⟨.group, "女子"⟩] ⟨.sign, "内结七疝"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem upper :
    (∀ m, Valid rules [⟨.context, "水病"⟩, ⟨.site, "上"⟩] m → m ⟨.sign, "喘呼"⟩) ∧
    OpenAt rules [⟨.context, "水病"⟩, ⟨.site, "下"⟩] ⟨.sign, "喘呼"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem skull :
    (∀ m, Valid rules [⟨.context, "热俞"⟩, ⟨.site, "髓空"⟩] m → m ⟨.relation, "四肢热组"⟩) ∧
    OpenAt rules [⟨.context, "骨空"⟩, ⟨.site, "髓空"⟩] ⟨.relation, "四肢热组"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

def examples := records rules [
  [⟨.subject, "任脉病"⟩, ⟨.group, "男子"⟩],
  [⟨.subject, "任脉病"⟩, ⟨.group, "女子"⟩],
  [⟨.context, "水病"⟩, ⟨.site, "上"⟩],
  [⟨.context, "水病"⟩, ⟨.site, "下"⟩],
  [⟨.context, "热俞"⟩, ⟨.site, "髓空"⟩],
  [⟨.context, "骨空"⟩, ⟨.site, "髓空"⟩]]


def bone (extraRows : Nat) := 5*5 + 2*5 + extraRows*5 + 2*6
def water (sides : Nat) := 5*5 + sides*2*5 + sides*6
def heat (groups : Nat) := 5*5 + groups*8
theorem agreement : bone 2 = 57 ∧ water 2 = 57 ∧ bone 0 = 47 ∧ water 1 = 41 := by decide
theorem forced (n : Nat) (h : water n = 57) : n = 2 := by unfold water at h; omega
theorem mismatch : heat 3 = 49 ∧ ∀ k, heat k ≠ 59 := by
  refine ⟨rfl, ?_⟩
  unfold heat
  omega
def numbers := Json.obj [("骨空分列",Json.num (bone 2)),("骨空合读",Json.num (bone 0)),
  ("水热双侧",Json.num (water 2)), ("水热单侧",Json.num (water 1)),
  ("热俞列数",Json.num (heat 3)), ("热俞差",Json.num (59-heat 3))]

def findings : List Finding := [
  { id := "SW60.sites"
    question := "同脉、同名及同病时能否略去人群、归属或分部？"
    evidence := [⟨"SW60", 1163, "任脈為病，男子內結、七疝，女子帶下、瘕聚。衝脈為病，逆氣裏急。督脈為病，脊強反折。"⟩,
      ⟨"SW60", 1168, "水俞五十七穴者，尻上五行，行五。伏菟上兩行，行五。左右各一行，行五。踝上各一行，行六穴。髓空在腦後三分，在顱際銳骨之下。一在齗基下。一在項後中，復骨下。一在脊骨上空，在風府上。脊骨下空，在尻骨下。空數髓空，在面俠鼻。或骨空在口下，當兩肩。"⟩,
      ⟨"SW60", 1181, "歧伯曰：「腎者，牝藏也。地氣上者，屬於腎而生水液也，故曰至陰。勇而勞甚則腎汗出，腎汗出逢於風，內不得入於藏府，外不得越於皮膚，客於玄府，行於皮裏，傳為胕腫，本之於腎，名曰風水。所謂玄府者，汗空也。」"⟩,
      ⟨"SW60", 1183, "歧伯曰：「腎俞五十七穴，積陰之所聚也，水所從出入也。尻上五行，行五者，此腎俞。故水病下為胕腫，大腹，上為喘呼。不得臥者，標本俱病。故肺為喘呼，腎為水腫，肺為逆，不得臥，分為相輸俱受者，水氣之所留也。"⟩,
      ⟨"SW60", 1184, "伏菟上各二行，行五者，此腎之街也。三陰之所交，結於腳也，踝上各一行，行六者，此腎脈之下行也，名曰太衝。凡五十七穴者，皆藏之陰絡，水之所客也。」"⟩,
      ⟨"SW60", 1195, "氣街、三里、巨虛上下廉，此八者以寫胃中之熱也。雲門、髃骨、委中、髓空，此八者以寫四支之熱也。凡此五十九穴者，皆熱之左右也。」"⟩]
    premises := ["骨空所述髓空只取脑后三分一处，热俞髓空保留原属组。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "任脉病分男女，水病分上下。骨空中的髓空不能仅因同名就定为四肢热组之穴。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``sex, ``upper, ``skull]
    data := examples },
  { id := "SW60.water"
    question := "水俞两篇各按怎样的行数可合五十七？"
    evidence := [⟨"SW60", 1168, "水俞五十七穴者，尻上五行，行五。伏菟上兩行，行五。左右各一行，行五。踝上各一行，行六穴。髓空在腦後三分，在顱際銳骨之下。一在齗基下。一在項後中，復骨下。一在脊骨上空，在風府上。脊骨下空，在尻骨下。空數髓空，在面俠鼻。或骨空在口下，當兩肩。"⟩,
      ⟨"SW60", 1182, "帝曰：「水俞五十七處者，是何主也？」"⟩,
      ⟨"SW60", 1183, "歧伯曰：「腎俞五十七穴，積陰之所聚也，水所從出入也。尻上五行，行五者，此腎俞。故水病下為胕腫，大腹，上為喘呼。不得臥者，標本俱病。故肺為喘呼，腎為水腫，肺為逆，不得臥，分為相輸俱受者，水氣之所留也。"⟩,
      ⟨"SW60", 1184, "伏菟上各二行，行五者，此腎之街也。三陰之所交，結於腳也，踝上各一行，行六者，此腎脈之下行也，名曰太衝。凡五十七穴者，皆藏之陰絡，水之所客也。」"⟩]
    premises := ["骨空的左右各一行试另加两行或并入前两行。水热的各二行与各一行按相同侧数展开。"]
    result := "骨空分列得57，合读得47。水热按双侧得57，按单侧得41，等侧条件下57要求计两侧。"
    status := .proved
    proofs := [``agreement, ``forced]
    data := numbers },
  { id := "SW60.heat"
    question := "热俞明列数按头上五五与三个八相加能得五十九吗？"
    evidence := [⟨"SW60", 1193, "帝曰：「夫子言治熱病，五十九俞，余論其意，未能領別其處，願聞其處，因聞其意。」"⟩,
      ⟨"SW60", 1194, "歧伯曰：「頭上五行，行五者，以越諸陽之熱逆也。大杼、膺俞、缺盆、背俞，此八者以寫胸中之熱也。"⟩,
      ⟨"SW60", 1195, "氣街、三里、巨虛上下廉，此八者以寫胃中之熱也。雲門、髃骨、委中、髓空，此八者以寫四支之熱也。凡此五十九穴者，皆熱之左右也。」"⟩]
    premises := ["每个此八者计八，不另倍乘左右。"]
    result := "只得49，差10。保留五五且只调整整组八的组数也无解，不补写缺穴。"
    status := .refuted
    proofs := [``mismatch]
    data := numbers }]

end MedicalHarness.Studies.SW60

