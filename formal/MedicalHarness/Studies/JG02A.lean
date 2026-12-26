import MedicalHarness.Research
import MedicalHarness.Studies.JGCore

namespace MedicalHarness.Studies.JG02A
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.JGCore

def q1542 : Quote := ⟨"JG02A", 1542, "〔2.1〕太陽病，發熱無汗，反惡寒者，名曰剛痙。"⟩
def q1544 : Quote := ⟨"JG02A", 1544, "〔2.2〕太陽病，發熱汗出，而不惡寒，名曰柔痙。"⟩
def q1546 : Quote := ⟨"JG02A", 1546, "〔2.3〕太陽病，發熱，脈沉而細者，名曰痙，為難治。"⟩
def q1548 : Quote := ⟨"JG02A", 1548, "〔2.4〕太陽病，發汗太多，因致痙。"⟩
def q1550 : Quote := ⟨"JG02A", 1550, "〔2.5〕夫風病，下之則痙，復發汗，必拘急。"⟩
def q1552 : Quote := ⟨"JG02A", 1552, "〔2.6〕瘡家雖身疼痛，不可發汗，汗出則痙。"⟩
def q1554 : Quote := ⟨"JG02A", 1554, "〔2.7〕病者身熱足寒，頸項強急，惡寒，時頭熱，面赤，目赤，獨頭動搖，卒口噤，背反張者，痙病也。若發其汗者，寒濕相得，其表益虛，即惡寒甚。發其汗已，其脈如蛇。（一云其脈浛。）"⟩
def q1556 : Quote := ⟨"JG02A", 1556, "〔2.8〕暴腹脹大者，為欲解。脈如故，反伏弦者，痙。"⟩
def q1558 : Quote := ⟨"JG02A", 1558, "〔2.9〕夫痙脈，按之緊如弦，直上下行。（一作築築而弦。《脈經》云：痙家其脈伏堅，直上下。）"⟩
def q1560 : Quote := ⟨"JG02A", 1560, "〔2.10〕痙病有灸瘡，難治。"⟩
def q1562 : Quote := ⟨"JG02A", 1562, "〔2.11〕太陽病，其證備，身體強，𠘧𠘧然，脈反沉遲，此為痙，栝蔞桂枝湯主之。"⟩
def q1565 : Quote := ⟨"JG02A", 1565, "右六味，以水九升，煮取三升，分溫三服，取微汗。汗不出，食頃，啜熱粥發之。"⟩
def q1567 : Quote := ⟨"JG02A", 1567, "〔2.12〕太陽病，無汗而小便反少，氣上衝胸，口噤不得語，欲作剛痙，葛根湯主之。"⟩
def q1570 : Quote := ⟨"JG02A", 1570, "右七味，㕮咀，以水一斗，先煮麻黃、葛根，減二升，去沫，內諸藥，煮取三升，去滓，溫服一升，覆取微似汗，不須啜粥，餘如桂枝湯法將息及禁忌。"⟩
def q1572 : Quote := ⟨"JG02A", 1572, "〔2.13〕痙為病（一本痙字上有剛字）。胸滿口噤，臥不著席，腳攣急，必齘齒，可與大承氣湯。"⟩
def q1575 : Quote := ⟨"JG02A", 1575, "右四味，以水一斗，先煮枳樸，取五升，去滓，內大黃，煮取二升，去滓，內芒硝，更上微火一二沸，分溫再服，得下止服。"⟩
def q1563 : Quote := ⟨"JG02A", 1563, "栝蔞桂枝湯方："⟩
def q1564 : Quote := ⟨"JG02A", 1564, "栝蔞根（二兩）　桂枝（三兩）　芍藥（三兩）　甘草（二兩）　生薑（三兩）　大棗（十二枚）"⟩
def q1568 : Quote := ⟨"JG02A", 1568, "葛根湯方："⟩
def q1569 : Quote := ⟨"JG02A", 1569, "葛根（四兩）　麻黃（三兩，去節）　桂枝（二兩，去皮）　芍藥（二兩）　甘草（二兩，炙）　生薑（三兩，切）　大棗（十二枚，擘）"⟩
def q1573 : Quote := ⟨"JG02A", 1573, "大承氣湯方："⟩
def q1574 : Quote := ⟨"JG02A", 1574, "大黃（四兩，酒洗）　厚朴（半斤，炙去皮）　枳實（五枚）　芒硝（三合）"⟩

def branches : List Branch := [
  ⟨q1542, ["太阳病","发热","无汗","反恶寒"], "刚痉", "正文"⟩,
  ⟨q1544, ["太阳病","发热","汗出","不恶寒"], "柔痉", "正文"⟩,
  ⟨q1546, ["太阳病","发热","脉沉","脉细"], "痉且难治", "正文"⟩,
  ⟨q1548, ["太阳病","发汗太多"], "致痉", "正文"⟩,
  ⟨q1550, ["风病","下之"], "痉", "正文"⟩,
  ⟨q1550, ["风病","下之","复发汗"], "必拘急", "正文"⟩,
  ⟨q1552, ["疮家","身疼痛"], "不可发汗", "正文"⟩,
  ⟨q1552, ["疮家","身疼痛","汗出"], "痉", "正文"⟩,
  ⟨q1554, ["身热足寒","颈项强急","恶寒","时头热","面赤","目赤","独头动摇","卒口噤","背反张"], "痉病", "正文"⟩,
  ⟨q1554, ["本条痉病","发汗已"], "脉如蛇", "正文"⟩,
  ⟨q1554, ["本条痉病","发汗已"], "脉浛", "一云"⟩,
  ⟨q1556, ["暴腹胀大"], "欲解", "正文"⟩,
  ⟨q1556, ["脉如故","反伏弦"], "痉", "正文"⟩,
  ⟨q1558, ["痉脉","按之"], "紧如弦直上下行", "正文"⟩,
  ⟨q1558, ["痉脉","按之"], "筑筑而弦", "一作"⟩,
  ⟨q1558, ["痉家"], "脉伏坚直上下", "脉经"⟩,
  ⟨q1560, ["痉病","有灸疮"], "难治", "正文"⟩,
  ⟨q1562, ["太阳病","其证备","身体强","𠘧𠘧然","脉反沉迟"], "痉，栝蒌桂枝汤主之", "正文"⟩,
  ⟨q1565, ["栝蒌桂枝汤已服","汗不出","食顷"], "啜热粥", "方后"⟩,
  ⟨q1567, ["太阳病","无汗","小便反少","气上冲胸","口噤不得语"], "欲作刚痉，葛根汤主之", "正文"⟩,
  ⟨q1570, ["葛根汤已服"], "不须啜粥", "方后"⟩,
  ⟨q1572, ["痉病","胸满口噤","卧不着席","脚挛急"], "必齘齿，可与大承气汤", "正文"⟩,
  ⟨q1572, ["刚痉","胸满口噤","卧不着席","脚挛急"], "必齘齿，可与大承气汤", "一本"⟩,
  ⟨q1575, ["大承气汤已服","得下"], "止服", "方后"⟩
]

def casesToCompare : List Context := [
  ["太阳病","发热","无汗","反恶寒"],
  ["太阳病","发热","汗出","不恶寒"],
  ["太阳病","发热","无汗","不恶寒"],
  ["太阳病","发热","汗出","反恶寒"],
  ["太阳病","无汗","小便反少","气上冲胸","口噤不得语"],
  ["疮家","身疼痛"],
  ["疮家","身疼痛","汗出"]
]

theorem compatible : ∀ b ∈ branches, Applies b b.needs := fun b _ => witness b
theorem per_branch : branches.all test = true := all_tests branches

theorem comparisons :
    casesToCompare.map (fun x => (select branches x).map (·.conclusion)) =
    [["刚痉"],
     ["柔痉"],
     [],
     [],
     ["欲作刚痉，葛根汤主之"],
     ["不可发汗"],
     ["不可发汗","痉"]] := by decide

def Rigid (sun fever sweat cold : Prop) := sun ∧ fever ∧ ¬sweat ∧ cold
def Soft (sun fever sweat cold : Prop) := sun ∧ fever ∧ sweat ∧ ¬cold

theorem examples : Rigid True True False True ∧ Soft True True True False :=
  ⟨⟨trivial,trivial,id,trivial⟩,⟨trivial,trivial,trivial,id⟩⟩

theorem exclusive {s f w c : Prop} (r : Rigid s f w c) : ¬Soft s f w c :=
  fun h => h.2.2.2 r.2.2.2

theorem mismatch {s f : Prop} : ¬Rigid s f False False ∧ ¬Soft s f False False :=
  ⟨fun h => h.2.2.2, fun h => h.2.2.1⟩

def evidence : List Quote := [q1542, q1544, q1546, q1548, q1550, q1552, q1554, q1556, q1558, q1560, q1562, q1565, q1567, q1570, q1572, q1575, q1563, q1564, q1568, q1569, q1573, q1574]
def readings : List String := ["反恶寒与不恶寒按同次明确相反记录处理。汗出与发汗分开。","底本作刚痉、柔痉，保留与《伤寒论》第四篇刚痓、柔痓的字形差别，不承接该篇校语。","各分支只检验所列明文条件，缺项不作否定，触发只表示本文有相应判断。"]
def details := report branches casesToCompare

def findings : List Finding := [
  { id := "JG02A.branches", question := "太阳病发热时，无汗和汗出各还需哪项条件才符合刚柔之名？"
    evidence := evidence, premises := readings
    result := "四项齐备各触发一支，交换寒证后均不触发。欲作与已成分开，方后啜粥条件各异。方量与制法留原文，未作剂量换算。"
    status := .proved
    proofs := [``compatible, ``per_branch, ``comparisons, ``exact_select, ``exact_support, ``withdraw, ``examples, ``exclusive, ``mismatch]
    data := details }
]

end MedicalHarness.Studies.JG02A
