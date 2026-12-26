import MedicalHarness.Research
import MedicalHarness.Studies.SWCore

namespace MedicalHarness.Studies.SW71C
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.SWCore

def rules : List Rule := [
  ⟨1735, [⟨.context, "郁极"⟩, ⟨.context, "待时"⟩], ⟨.event, "发"⟩⟩,
  ⟨1743, [⟨.context, "土郁之发"⟩], ⟨.sign, "岩谷震惊"⟩⟩,
  ⟨1744, [⟨.context, "金郁之发"⟩], ⟨.sign, "天洁地明"⟩⟩,
  ⟨1745, [⟨.context, "水郁之发"⟩], ⟨.sign, "大寒乃至"⟩⟩,
  ⟨1746, [⟨.context, "木郁之发"⟩], ⟨.sign, "大风乃至"⟩⟩,
  ⟨1747, [⟨.context, "火郁之发"⟩], ⟨.sign, "大暑至"⟩⟩,
  ⟨1752, [⟨.context, "五气之发"⟩, ⟨.absence, "当位"⟩], ⟨.title, "差"⟩⟩,
  ⟨1756, [⟨.degree, "运太过"⟩], ⟨.relation, "至先"⟩⟩,
  ⟨1756, [⟨.degree, "运不及"⟩], ⟨.relation, "至后"⟩⟩,
  ⟨1762, [⟨.degree, "太过"⟩], ⟨.relation, "化先天"⟩⟩,
  ⟨1762, [⟨.degree, "不及"⟩], ⟨.relation, "化后天"⟩⟩,
  ⟨1764, [⟨.time, "春"⟩], ⟨.direction, "西行"⟩⟩,
  ⟨1764, [⟨.time, "夏"⟩], ⟨.direction, "北行"⟩⟩,
  ⟨1764, [⟨.time, "秋"⟩], ⟨.direction, "东行"⟩⟩,
  ⟨1764, [⟨.time, "冬"⟩], ⟨.direction, "南行"⟩⟩,
  ⟨1806, [⟨.context, "木郁"⟩, ⟨.degree, "甚"⟩], ⟨.advice, "达之"⟩⟩,
  ⟨1806, [⟨.context, "火郁"⟩, ⟨.degree, "甚"⟩], ⟨.advice, "发之"⟩⟩,
  ⟨1806, [⟨.context, "土郁"⟩, ⟨.degree, "甚"⟩], ⟨.advice, "夺之"⟩⟩,
  ⟨1806, [⟨.context, "金郁"⟩, ⟨.degree, "甚"⟩], ⟨.advice, "泄之"⟩⟩,
  ⟨1806, [⟨.context, "水郁"⟩, ⟨.degree, "甚"⟩], ⟨.advice, "折之"⟩⟩]

theorem wrong :
    (∀ m, Valid rules [⟨.context, "五气之发"⟩, ⟨.absence, "当位"⟩] m → m ⟨.title, "差"⟩) ∧
    OpenAt rules [⟨.context, "五气之发"⟩, ⟨.context, "当位"⟩] ⟨.title, "差"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem lag :
    (∀ m, Valid rules [⟨.degree, "运不及"⟩] m → m ⟨.relation, "至后"⟩) ∧
    OpenAt rules [⟨.degree, "运太过"⟩] ⟨.relation, "至后"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem spring :
    (∀ m, Valid rules [⟨.time, "春"⟩] m → m ⟨.direction, "西行"⟩) ∧
    OpenAt rules [⟨.time, "秋"⟩] ⟨.direction, "西行"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem release :
    (∀ m, Valid rules [⟨.context, "木郁"⟩, ⟨.degree, "甚"⟩] m → m ⟨.advice, "达之"⟩) ∧
    OpenAt rules [⟨.context, "木郁"⟩] ⟨.advice, "达之"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

def examples := records rules [
  [⟨.context, "五气之发"⟩, ⟨.absence, "当位"⟩],
  [⟨.context, "五气之发"⟩, ⟨.context, "当位"⟩],
  [⟨.degree, "运不及"⟩],
  [⟨.degree, "运太过"⟩],
  [⟨.time, "春"⟩],
  [⟨.time, "秋"⟩],
  [⟨.context, "木郁"⟩, ⟨.degree, "甚"⟩],
  [⟨.context, "木郁"⟩]]


inductive Climate where | heat | cold
  deriving DecidableEq
structure Context where
  climate : Climate
  exterior : Bool
  interior : Bool
  hostLow : Bool
  guestWins : Bool

def waived (c : Context) : Bool :=
  (c.hostLow && c.guestWins) ||
  match c.climate with
  | .heat => c.exterior
  | .cold => c.interior
def avoid (c : Context) : Bool := !waived c

def base (w : Climate) : Context := ⟨w,false,false,false,false⟩
theorem ordinary (w : Climate) : avoid (base w) = true := by cases w <;> decide
theorem special (c : Context) (h : c.hostLow = true) (g : c.guestWins = true) :
    avoid c = false := by simp [avoid,waived,h,g]
theorem splitCases :
    avoid {base .heat with exterior := true} = false ∧
    avoid {base .cold with exterior := true} = true ∧
    avoid {base .cold with interior := true} = false ∧
    avoid {base .heat with interior := true} = true ∧
    avoid {base .heat with hostLow := true} = true ∧
    avoid {base .heat with guestWins := true} = true := by decide
def comparison := Json.array ([base .heat, {base .heat with exterior := true},
  {base .cold with exterior := true}, {base .heat with hostLow := true, guestWins := true}].map
    fun c => Json.obj [("热",Json.flag (c.climate == .heat)),("发表",Json.flag c.exterior),
      ("主不足",Json.flag c.hostLow), ("客胜",Json.flag c.guestWins), ("仍远",Json.flag (avoid c))])

def findings : List Finding := [
  { id := "SW71C.delay"
    question := "失位、迟早和五郁之甚能否共用一个触发条件？"
    evidence := [⟨"SW71C", 1734, "帝曰：「善。五運之氣亦復歲乎？」"⟩,
      ⟨"SW71C", 1735, "歧伯曰：「鬱極迺發，待時而作也。」"⟩,
      ⟨"SW71C", 1743, "歧伯曰：「土鬱之發，巖谷震驚，雷殷氣交，埃昏黃黑，化為白氣，飄驟高深。擊石飛空，洪水迺從，川流漫衍，田牧土駒。化氣迺敷善，為時始生始長，始化始成。故民病心腹脹、腸鳴而為數後，甚則心痛、脇䐜、嘔吐、霍亂、飲發、注下、胕腫、身重。雲奔雨府，霞擁朝陽，山澤埃昏，其迺發也。以其四氣，雲橫天山，浮游生滅，怫之先兆。"⟩,
      ⟨"SW71C", 1744, "金鬱之發，天潔地明，風清氣切，大涼迺舉，草樹浮煙，燥氣以行，霿霧數起，殺氣來至，草木蒼乾，金迺有聲。故民病欬逆、心脇滿引少腹、善暴痛、不可反側、嗌乾、面塵、色惡。山澤焦枯，土凝霜鹵，怫迺發也。其氣五，夜零白露，林莽聲悽，怫之兆也。"⟩,
      ⟨"SW71C", 1745, "水鬱之發，陽氣迺辟，陰氣暴舉，大寒迺至，川澤嚴凝，寒雰結為霜雪。甚則黃黑昏翳流行，氣交迺為霜殺，水迺見祥。故民病寒客、心痛、腰脽痛、大關節不利、屈伸不便、善厥逆、痞堅、腹滿。陽光不治，空積沉陰，白埃昏暝而迺發也。其氣二火前後。太虛深玄，氣猶麻散，微見而隱，色黑微黃，怫之先兆也。"⟩,
      ⟨"SW71C", 1746, "木鬱之發，太虛埃昏，雲物以擾，大風迺至，屋發折木，木有變。故民病胃脘當心而痛，上支兩脇鬲咽不通，食飲不下，甚則耳鳴，眩轉，目不識人，善暴僵仆。太虛蒼埃，天山一色，或氣濁色黃黑鬱，若橫雲不起，雨而迺發也，其氣無常。長川草偃，柔葉呈陰，松吟高山，虎嘯巖岫，怫之先兆也。"⟩,
      ⟨"SW71C", 1747, "火鬱之發，太虛腫翳，大明不彰。炎火行，大暑至，山澤燔燎，材木流津，廣厦騰煙，土浮霜鹵，止水迺減，蔓草焦黃，風行惑言，濕化迺後。故民病少氣，瘡瘍，癰腫，脇腹、胸背、面首、四支䐜憤臚脹，瘍疿，嘔逆，瘛瘲，骨痛，節迺有動，注下，溫瘧，腹中暴痛，血溢流注，精液迺少，目赤心熱，甚則瞀悶懊憹，善暴死。刻終大溫，汗濡玄府，其迺發也。其氣四。動復則靜，陽極反陰，濕令迺化迺成。華發水凝，山川冰雪，焰陽午澤，怫之先兆也。"⟩,
      ⟨"SW71C", 1748, "有怫之應而後報也。皆觀其極而迺發也。木發無時，水隨火也。謹候其時，病可與期，失時反歲，五氣不行，生化收藏政無恆也。」"⟩,
      ⟨"SW71C", 1751, "帝曰：「善。五氣之發，不當位者何也？」"⟩,
      ⟨"SW71C", 1752, "歧伯曰：「命其差。」"⟩,
      ⟨"SW71C", 1754, "歧伯曰：「後皆三十度而有奇也。」"⟩,
      ⟨"SW71C", 1756, "歧伯曰：「運太過則其至先，運不及則其至後，此候之常也。」"⟩,
      ⟨"SW71C", 1762, "歧伯曰：「行有逆順，至有遲速，故太過者化先天，不及者化後天。」"⟩,
      ⟨"SW71C", 1764, "歧伯曰：「春氣西行，夏氣北行，秋氣東行，冬氣南行。故春氣始於下，秋氣始於上，夏氣始於中，冬氣始於標，春氣始於左，秋氣始於右，冬氣始於後，夏氣始於前，此四時正化之常。故至高之地，冬氣常在，至下之地，春氣常在。必謹察之。」"⟩,
      ⟨"SW71C", 1805, "帝曰：「善。鬱之甚者，治之奈何？」"⟩,
      ⟨"SW71C", 1806, "歧伯曰：「木鬱達之，火鬱發之，土鬱奪之，金鬱泄之，水鬱折之，然調其氣。過者折之，以其畏也，所謂寫之。」"⟩]
    premises := ["差取五气发不当位之答。三十度而有奇保留余数不明。木发无时不强配一季。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "失位名差，换当位不再据此得差。运不及至后，运太过至先。郁治承接甚字，不能略去。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``wrong, ``lag, ``spring, ``release]
    data := examples },
  { id := "SW71C.exception"
    question := "一般远寒热的读法如何容纳发表、攻里及有假其气？"
    evidence := [⟨"SW71C", 1791, "帝曰：「善。論言熱無犯熱，寒無犯寒，余欲不遠寒不遠熱，奈何？」"⟩,
      ⟨"SW71C", 1792, "歧伯曰：「悉乎哉問也。發表不遠熱，攻裏不遠寒。」"⟩,
      ⟨"SW71C", 1793, "帝曰：「不發不攻而犯寒犯熱，何如？」"⟩,
      ⟨"SW71C", 1794, "歧伯曰：「寒熱內賊，其病益甚。」"⟩,
      ⟨"SW71C", 1795, "帝曰：「願聞無病者何如？」"⟩,
      ⟨"SW71C", 1796, "歧伯曰：「無者生之，有者甚之。」"⟩,
      ⟨"SW71C", 1800, "歧伯曰：「時必順之，犯者治以勝也。」"⟩,
      ⟨"SW71C", 1807, "帝曰：「假者何如？」"⟩,
      ⟨"SW71C", 1808, "歧伯曰：「有假其氣則無禁也。所謂主氣不足，客氣勝也。」"⟩]
    premises := ["限已知是否发表、攻里、主气不足、客气胜的同气相犯情形。主不足且客胜合读为假。无禁不推出应行。"]
    result := "主客两项俱全时解除本条限制。仅发表解除远热，攻里解除远寒，互换所对气则原限制仍在。重身问答不并入此模型。"
    status := .proved
    proofs := [``ordinary, ``special, ``splitCases]
    data := comparison }]

end MedicalHarness.Studies.SW71C

