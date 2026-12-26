import MedicalHarness.Research
import MedicalHarness.Studies.JGCore

namespace MedicalHarness.Studies.JG04
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.JGCore

def q1700 : Quote := ⟨"JG04", 1700, "〔4.1〕師曰：瘧脈自弦，弦數者多熱，弦遲者多寒，弦小緊者下之差，弦遲者可溫之，弦緊者可發汗、鍼灸也，浮大者可吐之，弦數者風發也，以飲食消息止之。"⟩
def q1702 : Quote := ⟨"JG04", 1702, "〔4.2〕病瘧以月，一日發，當以十五日愈；設不差，當月盡解；如其不差，當云何？師曰：此結為癥瘕，名曰瘧母，急治之，宜鱉甲煎丸。"⟩
def q1703 : Quote := ⟨"JG04", 1703, "鱉甲煎丸方："⟩
def q1704 : Quote := ⟨"JG04", 1704, "鱉甲（十二分，炙）　烏扇（三分，燒）　黃芩（三分）　柴胡（六分）　鼠婦（三分，熬）　乾薑（三分）　大黃（三分）　芍藥（五分）　桂枝（三分）　葶藶（一分，熬）　石葦（三分，去毛）　厚朴（三分）　牡丹（五分，去心）　瞿麥（二分）　紫葳（三分）　半夏（一分）　人參（一分）　䗪蟲（五分，熬）　阿膠（三分，炙）　蜂窩（四分，炙）　赤硝（十二分）　蜣螂（六分，熬）　桃仁（二分）"⟩
def q1705 : Quote := ⟨"JG04", 1705, "右二十三味，為末，取鍛灶下灰一斗，清酒一斛五斗，浸灰，候酒盡一半，著鱉甲於中，煮令泛爛如膠漆，絞取汁，內諸藥，煎為丸，如梧子大，空心服七丸，日三服。"⟩
def q1707 : Quote := ⟨"JG04", 1707, "〔4.3〕師曰：陰氣孤絕，陽氣獨發，則熱而少氣煩冤，手足熱而欲嘔，名曰癉瘧，若但熱不寒者，邪氣內藏於心，外舍分肉之間，令人消鑠脫肉。"⟩
def q1709 : Quote := ⟨"JG04", 1709, "〔4.4〕溫瘧者，其脈如平，身無寒但熱，骨節疼煩，時嘔，白虎加桂枝湯主之。"⟩
def q1710 : Quote := ⟨"JG04", 1710, "白虎加桂枝湯方："⟩
def q1711 : Quote := ⟨"JG04", 1711, "知母（六兩）　甘草（炙，二兩）　石膏（一斤）　粳米（二合）　桂枝（去皮，三兩）"⟩
def q1712 : Quote := ⟨"JG04", 1712, "右銼，每五錢，水一盞半，煎至八分，去滓，溫服，汗出愈。"⟩
def q1714 : Quote := ⟨"JG04", 1714, "〔4.5〕瘧多寒者，名曰牝瘧，蜀漆散主之。"⟩
def q1715 : Quote := ⟨"JG04", 1715, "蜀漆散方："⟩
def q1716 : Quote := ⟨"JG04", 1716, "蜀漆（洗去腥）　雲母（燒二日夜）　龍骨（等分）"⟩
def q1717 : Quote := ⟨"JG04", 1717, "右三味，杵為散，未發前以漿水服半錢匕。溫瘧加蜀漆半分，臨發時服一錢匕。"⟩
def q1719 : Quote := ⟨"JG04", 1719, "附注：《外臺秘要》方"⟩
def q1720 : Quote := ⟨"JG04", 1720, "牡蠣湯：治牝瘧"⟩
def q1721 : Quote := ⟨"JG04", 1721, "牡蠣（四兩）　麻黃（四兩，去節）　甘草（二兩）　蜀漆（三兩）"⟩
def q1722 : Quote := ⟨"JG04", 1722, "右四味以水八升，先煮蜀漆、麻黃，去上沫，得六升，內諸藥，煮取二升，溫服一升，若吐則勿更服。"⟩
def q1723 : Quote := ⟨"JG04", 1723, "柴胡去半夏加栝蔞湯，治瘧病以發渴者，亦治勞瘧。"⟩
def q1724 : Quote := ⟨"JG04", 1724, "柴胡（八兩）　人參　黃芩　甘草（各三兩）　栝蔞根（四兩）　生薑（二兩）　大棗（十二枚）"⟩
def q1725 : Quote := ⟨"JG04", 1725, "右七味，以水一斗二升，煮取六升，去渣，再煎，取三升，溫服一升，日二服。"⟩
def q1726 : Quote := ⟨"JG04", 1726, "柴胡桂薑湯：治瘧寒多微有熱，或但寒不熱。（服一劑如神。）"⟩
def q1727 : Quote := ⟨"JG04", 1727, "柴胡（半斤）　桂枝（三兩，去皮）　乾薑（二兩）　栝蔞根（四兩）　黃芩（三兩）　牡蠣（三兩熬）　甘草（三兩，炙）"⟩
def q1728 : Quote := ⟨"JG04", 1728, "右七味，以水一斗二升，煮取六升，去渣，再煎，取三升，溫服一升，日三服，初服微煩，復服汗出便愈。"⟩

def branches : List Branch := [
  ⟨q1700, ["疟","脉弦","脉数"], "多热，风发", "正文"⟩,
  ⟨q1700, ["疟","脉弦","脉迟"], "多寒，可温之", "正文"⟩,
  ⟨q1700, ["疟","脉弦","脉小","脉紧"], "下之差", "正文"⟩,
  ⟨q1700, ["疟","脉弦","脉紧"], "可发汗、针灸", "正文"⟩,
  ⟨q1700, ["疟","脉浮","脉大"], "可吐之", "正文"⟩,
  ⟨q1702, ["疟","一日发"], "当十五日愈", "正文"⟩,
  ⟨q1702, ["疟","一日发","十五日不差"], "当月尽解", "正文"⟩,
  ⟨q1702, ["疟","一日发","十五日不差","月尽不差"], "疟母，宜鳖甲煎丸", "正文"⟩,
  ⟨q1707, ["阴气孤绝","阳气独发","热而少气烦冤","手足热而欲呕"], "瘅疟", "正文"⟩,
  ⟨q1707, ["瘅疟","但热不寒"], "邪内藏心外舍分肉", "正文"⟩,
  ⟨q1709, ["温疟","脉如平","身无寒但热","骨节疼烦","时呕"], "白虎加桂枝汤", "正文"⟩,
  ⟨q1714, ["疟","多寒"], "牝疟，蜀漆散", "正文"⟩,
  ⟨q1717, ["蜀漆散","未发前"], "半钱匕", "方后"⟩,
  ⟨q1717, ["蜀漆散","温疟","临发"], "加蜀漆半分，服一钱匕", "方后"⟩,
  ⟨q1720, ["牝疟"], "牡蛎汤", "外台秘要"⟩,
  ⟨q1722, ["牡蛎汤","吐"], "勿更服", "外台方后"⟩,
  ⟨q1723, ["疟","发渴"], "柴胡去半夏加栝蒌汤", "外台秘要"⟩,
  ⟨q1723, ["劳疟"], "柴胡去半夏加栝蒌汤", "外台秘要"⟩,
  ⟨q1726, ["疟","寒多微有热"], "柴胡桂姜汤", "外台秘要"⟩,
  ⟨q1726, ["疟","但寒不热"], "柴胡桂姜汤", "外台秘要"⟩
]

def casesToCompare : List Context := [
  ["疟","脉弦","脉迟"],
  ["疟","多寒"],
  ["疟","一日发","十五日不差"],
  ["疟","一日发","十五日不差","月尽不差"],
  ["牝疟"],
  ["疟","但寒不热"]
]

theorem compatible : ∀ b ∈ branches, Applies b b.needs := fun b _ => witness b
theorem per_branch : branches.all test = true := all_tests branches

theorem comparisons :
    casesToCompare.map (fun x => (select branches x).map (·.conclusion)) =
    [["多寒，可温之"],
     ["牝疟，蜀漆散"],
     ["当十五日愈","当月尽解"],
     ["当十五日愈","当月尽解","疟母，宜鳖甲煎丸"],
     ["牡蛎汤"],
     ["柴胡桂姜汤"]] := by decide

def Rules (slow cold female : Prop) := (slow → cold) ∧ (cold → female)
theorem models : Rules True True True ∧ Rules False True True :=
  ⟨⟨id,id⟩,⟨fun _ => trivial,id⟩⟩
theorem classify {s c f : Prop} (h : Rules s c f) (hs : s) : f := h.2 (h.1 hs)
theorem reverse_fails : ¬∀ s c f, Rules s c f → f → s :=
  fun h => h False True True models.2 trivial

def evidence : List Quote := [q1700, q1702, q1703, q1704, q1705, q1707, q1709, q1710, q1711, q1712, q1714, q1715, q1716, q1717, q1719, q1720, q1721, q1722, q1723, q1724, q1725, q1726, q1727, q1728]
def readings : List String := ["把第一条多寒与第五条疟多寒限定在同一疟病人，允许一次接续。","一日发暂按月内一日起病，两次不差按先后累积。方后与外台秘要另列。","各分支只检验所列明文条件，缺项不作否定，触发只表示本文有相应判断。"]
def details := report branches casesToCompare

def findings : List Finding := [
  { id := "JG04.branches", question := "疟脉弦迟到牝疟需哪一中间判断，十五日未差是否已成疟母？"
    evidence := evidence, premises := readings
    result := "弦迟可经多寒接至牝疟，不能逆推必弦迟。十五日不差只接到月尽预期，再加月尽不差才入疟母分支。附方不能倒填进第五条。"
    status := .proved
    proofs := [``compatible, ``per_branch, ``comparisons, ``exact_select, ``exact_support, ``withdraw, ``models, ``classify]
    data := details }
  , { id := "JG04.reverse", question := "牝疟一定反推脉弦迟吗？"
      evidence := [q1700, q1714], premises := readings
      result := "多寒、牝疟成立而弦迟不成立的模型仍满足两条单向规则。"
      status := .refuted, proofs := [``compatible, ``comparisons, ``models, ``reverse_fails]
      data := .array (casesToCompare.map (traceJson branches)) }
]

end MedicalHarness.Studies.JG04
