import MedicalHarness.Studies.WBMoreLogic
import MedicalHarness.Studies.WB02A
import MedicalHarness.Studies.WB02B
import MedicalHarness.Studies.WB02F
import MedicalHarness.Studies.WB02H
import MedicalHarness.Studies.WB02I
import MedicalHarness.Studies.WBMoreRecipes2
import MedicalHarness.Studies.WBMoreChanges

namespace MedicalHarness.Studies.WBPassagesMiddle
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.WBCore
open MedicalHarness.Studies.WBMoreLogic MedicalHarness.Evidence

def fiveCausesTable : List Path := [
  ⟨518, ["正虚不运药","邪实"], ["邪正合治"]⟩,
  ⟨518, ["肺气不降","里证又实"], ["脏腑合治"]⟩,
  ⟨518, ["火腑不通","小肠热下注"], ["二肠同治"]⟩,
  ⟨518, ["邪闭心包","已下不通","舌短神昏","饮不解渴"], ["两少阴合治"]⟩,
  ⟨518, ["阳明太热","津液枯燥","结粪不下"], ["一腑中气血合治"]⟩,
  ⟨518, ["本证服增液两剂"], ["法当自下"]⟩,
  ⟨518, ["已服增液两剂","脏燥太甚","竟不下"], ["注称增液合调胃承气汤缓服"]⟩,
  ⟨518, ["论气闭","前第五条"], ["先牛黄丸再承气"]⟩,
  ⟨518, ["论三焦俱急","注文前第九条"], ["原称承气陷胸合用"]⟩]

theorem fiveCausesChecked : valid fiveCausesTable = true := by decide

theorem fiveCausesModels (p : Path) (member : p ∈ fiveCausesTable) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  checked_row fiveCausesChecked p member

def clause (number : Nat) : List Path :=
  match number with
  | 5 => (WB02A.paths.drop 10).take 2
  | 9 => (WB02A.paths.drop 17).take 3
  | 10 => [WB02B.paths[0]]
  | _ => []

def combination (number : Nat) :=
  (clause number).any (fun p => p.options.contains "承气合小陷胸汤")

theorem referent :
    combination 9 = false ∧ combination 10 = true ∧
    (clause 5).map Path.options = [["先牛黄丸"],["再调胃承气汤"]] := by decide

theorem expected_not_observed :
    answers fiveCausesTable[6] ["已服增液两剂","脏燥太甚"] = [] ∧
    answers fiveCausesTable[6] fiveCausesTable[6].needs ≠ [] ∧
    (fiveCausesTable.take 5).length = WB02B.five.length := by decide


def combinedTable : List Path := [
  ⟨629, ["湿入中焦","内外相合"], ["原文列为可能来路"]⟩,
  ⟨629, ["湿入中焦","两伤脾胃"], ["原文列为可能受伤对象"]⟩,
  ⟨629, ["伤脾胃之阳"], ["十常八九"]⟩,
  ⟨629, ["伤脾胃之阴"], ["十居一二"]⟩,
  ⟨629, ["作者警语"], ["彼此混淆易治不中款"]⟩]

theorem combinedChecked : valid combinedTable = true := by decide

theorem combinedModels (p : Path) (member : p ∈ combinedTable) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  checked_row combinedChecked p member

def Comparison (yang yin : Nat) := (yang = 8 ∨ yang = 9) ∧ (yin = 1 ∨ yin = 2)

theorem totals :
    Comparison 8 1 ∧ Comparison 9 2 ∧ (8+1 : Nat) ≠ 10 ∧ (9+2 : Nat) ≠ 10 :=
  ⟨⟨.inl rfl,.inl rfl⟩,⟨.inr rfl,.inr rfl⟩,by decide,by decide⟩

theorem complement {a b : Nat} (h : Comparison a b) (total : a + b = 10) :
    (a = 8 ∧ b = 2) ∨ (a = 9 ∧ b = 1) := by
  unfold Comparison at h
  omega


def versionsTable : List Path := [
  ⟨686, ["吴氏说明"], ["前方无参而本方独加"]⟩,
  ⟨686, ["本条诸阳欲脱","中虚急"], ["以人参固内"]⟩,
  ⟨686, ["柯氏注所举协热下利","脉微弱"], ["用参"]⟩,
  ⟨686, ["柯氏注所举汗后身痛","脉沉迟"], ["加参"]⟩,
  ⟨686, ["论脉迟利清谷","不烦不咳"], ["以中气大虚元气已脱解"]⟩,
  ⟨686, ["由茯苓四逆类推通脉四逆"], ["疑人参脱落"]⟩,
  ⟨704, ["非善针者"], ["不可令针"]⟩,
  ⟨710, ["独胜散主列"], ["马粪且年久弥佳"]⟩,
  ⟨712, ["九江个案","求马粪不得"], ["用骡粪且非陈者"]⟩,
  ⟨712, ["方讱庵择日说"], ["问句存疑"]⟩]

theorem versionsChecked : valid versionsTable = true := by decide

theorem versionsModels (p : Path) (member : p ∈ versionsTable) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  checked_row versionsChecked p member

def Original (used suspected had : Prop) := used ∧ suspected ∧ (had → used)

theorem no_restoration :
    (∃ a, Original True True a ∧ a) ∧ (∃ b, Original True True b ∧ ¬b) :=
  ⟨⟨True,⟨trivial,trivial,id⟩,trivial⟩,⟨False,⟨trivial,trivial,False.elim⟩,id⟩⟩

theorem different_material :
    WBMoreCore.names WBMoreRecipes2.form02G[6] = ["馬糞"] ∧
    "騾糞" ∉ WBMoreCore.names WBMoreRecipes2.form02G[6] ∧
    "人參" ∈ WBMoreCore.names WBMoreRecipes2.form02G[1] := by decide


def sinkingTable : List Path := [
  ⟨718, ["湿在上焦","中阳不虚"], ["始终在上不内陷"]⟩,
  ⟨718, ["湿在上焦","中阳本虚"], ["势必内陷"]⟩,
  ⟨718, ["湿在上焦","误伤于药"], ["势必内陷"]⟩,
  ⟨718, ["里虚"], ["人参护里阳白芍护真阴"]⟩,
  ⟨718, ["湿陷于里"], ["干姜枳实辛通"]⟩,
  ⟨718, ["湿中兼热"], ["黄芩黄连苦降"]⟩,
  ⟨718, ["本条已内陷"], ["不能还表、从里通降"]⟩,
  ⟨764, ["正气散五法"], ["加法各异、不宜统治四时感冒"]⟩,
  ⟨765, ["内外湿热相合","徒清热"], ["湿不退"]⟩,
  ⟨765, ["内外湿热相合","徒祛湿"], ["热愈炽"]⟩]

theorem sinkingChecked : valid sinkingTable = true := by decide

theorem sinkingModels (p : Path) (member : p ∈ sinkingTable) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  checked_row sinkingChecked p member

def Sink (before after injury enters : Prop) :=
  (¬after → ¬enters) ∧ (before → enters) ∧ (injury → enters)

theorem successive :
    Sink False False False False ∧ Sink True True False True ∧ Sink False True True True :=
  ⟨⟨fun _ => id,id,id⟩,⟨fun h _ => h trivial,id,False.elim⟩,⟨fun h _ => h trivial,False.elim,id⟩⟩

theorem persistence_conflict {b a i e} (h : Sink b a i e)
    (harm : i) (still : ¬a) : False := h.1 still (h.2.2 harm)

theorem five_distinct :
    (((WB02H.paths.drop 4).take 5).map Path.options).Nodup ∧
    ((WB02H.paths.drop 4).take 5).flatMap (answers · ["四时感冒"]) = [] := by decide


def jaundiceTable : List Path := [
  ⟨799, ["吴述金匮"], ["疸辨证三十五条出治十二方"]⟩,
  ⟨799, ["黄之发不发"], ["审小便利与不利"]⟩,
  ⟨799, ["疸之易难"], ["审口渴与不渴"]⟩,
  ⟨799, ["脉弦胁痛","少阳未罢"], ["和"]⟩,
  ⟨799, ["渴饮水浆","阳明化燥"], ["泻热"]⟩,
  ⟨799, ["湿在上"], ["辛散风胜"]⟩,
  ⟨799, ["湿在下"], ["苦泄淡渗"]⟩,
  ⟨799, ["如狂蓄血"], ["论攻"]⟩,
  ⟨799, ["汗后溺白"], ["论补"]⟩,
  ⟨799, ["酒客多蕴热"], ["先清中兼分利后顾脾阳"]⟩,
  ⟨799, ["女劳有秽浊"], ["先解毒继滑窍终补真阴"]⟩,
  ⟨799, ["表虚"], ["实卫"]⟩,
  ⟨799, ["里虚"], ["建中"]⟩,
  ⟨799, ["阴黄寒湿相搏"], ["吴氏主辛热、取罗谦甫法化裁"]⟩,
  ⟨799, ["始即寒湿","阳气未甚衰","得燥热药数帖","转为阳证"], ["从阳黄例"]⟩,
  ⟨817, ["七十三条两感"], ["连翘赤豆饮解外保和丸和中"]⟩,
  ⟨817, ["积劳"], ["伤阳"]⟩,
  ⟨817, ["脾阳伤"], ["四肢倦而无力"]⟩,
  ⟨817, ["外阳伤"], ["中阳不能独运"]⟩,
  ⟨817, ["中阳不运"], ["反为食湿所困"]⟩]

theorem jaundiceChecked : valid jaundiceTable = true := by decide

theorem jaundiceModels (p : Path) (member : p ∈ jaundiceTable) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  checked_row jaundiceChecked p member

def Switch (cold preserved treated changed follow : Prop) :=
  cold → preserved → treated → changed → follow

theorem not_automatic :
    (∃ c f, Switch True True True c f ∧ c ∧ f) ∧
    (∃ c f, Switch True True True c f ∧ ¬c ∧ ¬f) :=
  ⟨⟨True,True,fun _ _ _ => id,trivial,trivial⟩,
    ⟨False,False,fun _ _ _ => id,id,id⟩⟩

theorem change_required :
    answers jaundiceTable[14] ["始即寒湿","阳气未甚衰","得燥热药数帖"] = [] ∧
    answers jaundiceTable[14] jaundiceTable[14].needs = ["从阳黄例"] := by decide


def drugPairTable : List Path := [
  ⟨870, ["少阳疟","如伤寒证","渴甚"], ["去半夏加栝蒌根"]⟩,
  ⟨871, ["脉弦迟","寒更重"], ["以干姜陈皮温中、由中达外"]⟩,
  ⟨877, ["小柴胡汤方后渴甚"], ["去半夏加栝蒌根三钱"]⟩,
  ⟨879, ["小柴胡加干姜陈皮汤"], ["各加二钱"]⟩]

theorem drugPairChecked : valid drugPairTable = true := by decide

theorem drugPairModels (p : Path) (member : p ∈ drugPairTable) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  checked_row drugPairChecked p member

def thirsty : WBMoreChanges.Change :=
  ⟨877,875,WBMoreCore.names WBMoreRecipes2.form02J[8],["半夏"],["栝蔞根"]⟩

theorem retained_ginger :
    "半夏" ∉ WBMoreChanges.after thirsty ∧
    "半夏" ∈ WBMoreChanges.after WBMoreChanges.c878 ∧
    "生薑" ∈ WBMoreChanges.after WBMoreChanges.c878 ∧
    "乾薑" ∈ WBMoreChanges.after WBMoreChanges.c878 ∧
    "栝蔞根" ∉ WBMoreChanges.after WBMoreChanges.c878 := by decide


def proverbTable : List Path := [
  ⟨886, ["中焦疟法略举"], ["上焦究来路下焦阅归路"]⟩,
  ⟨888, ["时人释伤寒"], ["当令饥饿"]⟩,
  ⟨888, ["时人释痢疾"], ["令多食"]⟩,
  ⟨888, ["吴引热病禁食"], ["所在为少愈非初受病"]⟩,
  ⟨888, ["吴按","伤寒初病"], ["不宜重浊肥腻"]⟩,
  ⟨888, ["伤卫未及营","知饿思食"], ["作者以为病机尚浅"]⟩,
  ⟨888, ["痢疾","脏气有余","与邪相争"], ["䐜而邪机向外"]⟩,
  ⟨888, ["痢疾","脏气已虚","纯逊邪气"], ["不䐜而寇深"]⟩]

theorem proverbChecked : valid proverbTable = true := by decide

theorem proverbModels (p : Path) (member : p ∈ proverbTable) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  checked_row proverbChecked p member

/-- “病者能食”与“必须令病者多食”之间没有从征象到命令的桥接。 -/
structure Meal where
  hungry : Prop
  mild : Prop
  forceHunger : Prop
  prescribeFood : Prop

def Descriptive (m : Meal) :=
  (m.hungry → m.mild) ∧ (m.forceHunger → ¬m.prescribeFood)

theorem not_an_order :
    (∃ m, Descriptive m ∧ m.hungry ∧ m.mild ∧ m.forceHunger) ∧
    (∃ m, Descriptive m ∧ m.hungry ∧ m.mild ∧ ¬m.forceHunger) :=
  ⟨⟨⟨True,True,True,False⟩,⟨id,fun _ => id⟩,trivial,trivial,trivial⟩,
   ⟨⟨True,True,False,True⟩,⟨id,False.elim⟩,trivial,trivial,id⟩⟩

theorem separate_speakers :
    answers proverbTable[1] ["伤卫未及营","知饿思食"] = [] ∧
    answers proverbTable[2] ["痢疾","脏气有余","与邪相争"] = [] ∧
    answers proverbTable[5] ["伤卫未及营","知饿思食"] ≠ [] := by decide


def findings : List Finding := [
  { id := "WB02B.fiveCauses"
    question := "中焦第十七条注文指前第九条承气、陷胸合法，和本篇实列次序是否相合？"
    evidence := [
      ⟨"WB02A", 461, "五、陽明溫病，無汗，小便不利，譫語者，先與牛黃丸；不大便，再與調胃承氣湯。"⟩,
      ⟨"WB02A", 470, "九、陽明溫病，下利譫語，陽明脈實，或滑疾者，小承氣湯主之；脈不實者，牛黃丸主之，紫雪丹亦主之。"⟩,
      ⟨"WB02B", 479, "十、溫病三焦俱急，大熱大渴，舌燥。脈不浮而燥甚，舌色金黃，痰涎壅甚，不可單行承氣者，承氣合小陷胸湯主之。"⟩,
      ⟨"WB02B", 517, "十七、陽明溫病，下之不通，其證有五：應下失下，正虛不能運藥，不運藥者死，新加黃龍湯主之。喘促不寧，痰涎壅滯，右寸實大，肺氣不降者，宣白承氣湯主之。左尺牢堅，小便赤痛，時煩渴甚，導赤承氣湯主之。邪閉心包，神昏舌短，內竅不通，飲不解渴者，牛黃承氣湯主之。津液不足，無水舟停者，間服增液，再不下者，增液承氣湯主之。"⟩,
      ⟨"WB02B", 518, "經謂下不通者死，蓋下而至於不通，其為危險可知，不忍因其危險難治而遂棄之。茲按溫病中下之不通者共有五因：其因正虛不運藥者，正氣既虛，邪氣復實，勉擬黃龍法，以人參補正，以大黃逐邪，以冬、地增液，邪退正存一線，即可以大隊補陰而生，此邪正合治法也。其因肺氣不降，而里證又實者，必喘促寸實，則以杏仁、石膏宣肺氣之痹，以大黃逐腸胃之結，此臟腑合治法也。其因火腑不通，左尺必現牢堅之脈（左尺，小腸脈也，俗候於左寸者非，細考《內經》自知），小腸熱盛，下注膀胱、小便必涓滴赤且痛也，則以導赤去淡通之陽藥，加連、柏之苦通火腑，大黃、芒硝承胃氣而通大腸，此二腸同治法也。其因邪閉心包，內竅不通者，前第五條已有先與牛黃丸，再與承氣之法，此條系已下而不通，舌短神昏，閉已甚矣，飲不解渴，消亦甚矣，較前條僅僅譫語，則更急而又急，立刻有閉脫之虞，陽明大實不通，有消亡腎液之虞，其勢不可少緩須臾，則以牛黃丸開手少陰之閉，以承氣急瀉陽明，救足少陰之消，此兩少陰合治法也。再此條亦系三焦俱急，當與前第九條用承氣、陷胸合法者參看。其因陽明太熱，津液枯燥，水不足以行舟，而結糞不下者，非增液不可。服增液兩劑，法當自下，其或臟燥太甚之人，竟有不下者，則以增液合調胃承氣湯，緩緩與服，約二時服半杯沃之，此一腑中氣血合治法也。"⟩,
      ⟨"WB02B", 531, "增液承氣湯"⟩,
      ⟨"WB02B", 532, "即於增液湯內，加大黃（三錢），芒硝（一錢五分）。"⟩]
    premises := [
      "复用中焦第五、九、十条的既有方证路径，比较所给序号与实际出现合方的条目。第五条有不大便这一再与条件。",
      "法当自下按预期读，不能代替复查。注文写合调胃承气汤，方下增液承气汤实列加大黄芒硝，二者不强行视为同方。"]
    result := "本篇第九条没有承气合小陷胸汤，第十条有。底本注文仍作第九条，依另一传本与本篇方证改读第十条。第五条先后次序吻合。第十七条注中即便已服两剂、脏燥太甚，仍要有未下依据。"
    status := .refuted
    proofs := [``fiveCausesChecked, ``fiveCausesModels, ``answers_iff, ``missing_evidence, ``referent, ``expected_not_observed, ``WB02B.isolation, ``WB02B.review]
    data := describeAll fiveCausesTable },
  { id := "WB02F.combined"
    question := "十常八九与十居一二能否使内外相合或两伤脾胃成为不可能？"
    evidence := [
      ⟨"WB02F", 629, "四三、濕之入中焦，有寒濕，有熱濕，有自表傳來，有水穀內蘊，有內外相合。其中傷也，有傷脾陽，有傷脾陰，有傷胃陽，有傷胃陰，有兩傷脾胃。傷脾胃之陽者十常八、九，傷脾胃之陰者十居一、二。彼此混淆，治不中款，遺患無窮，臨證細推，不可泛論。"⟩]
    premises := [
      "原句仅为常见程度。为测试互补性，另试把两语各限为所列整数，暂不假定同一批人且互斥穷尽。",
      "从表、内蕴、内外相合是来路。脾胃两伤是脏腑范围。阳与阴是所伤之别。三个维度分开。"]
    result := "两个整数范围本身连总和十都不保证。加总和十才剩八与二、九与一两种配对，仍不能取消原文另列的内外相合或两伤脾胃。未从约数估计发生率。"
    status := .proved
    proofs := [``combinedChecked, ``combinedModels, ``answers_iff, ``missing_evidence, ``totals, ``complement, ``WB02F.examples]
    data := describeAll combinedTable },
  { id := "WB02G.versions"
    question := "霍乱附方的人参与独胜散个案，能否直接覆写所引旧方？"
    evidence := [
      ⟨"WB02G", 683, "四逆湯方（辛甘熱法，分量臨時斟酌）"⟩,
      ⟨"WB02G", 684, "炙甘草（二兩）　乾薑（一兩半）　生附子（一枚，去皮）　加人參（一兩）"⟩,
      ⟨"WB02G", 686, "按：原方無人參，此獨加人參者，前條寒多不飲水，較厥逆尚輕，仲景已用人參；此條諸陽欲脫，中虛更急，不用人參，何以固內。柯韻伯傷寒注云：仲景凡治虛證，以里為重，協熱下利，脈微弱者，便用人參；汗後身痛，脈沉遲者，便加人參。此脈遲而利清穀，且不煩不咳，中氣大虛，元氣已脫，但溫不補，何以救逆乎！觀茯苓四逆之煩躁，且以人參；況通脈四逆，豈得無參。是必有脫落耳，備錄於此存參。"⟩,
      ⟨"WB02G", 704, "按《醫方集解》中，治霍亂用陰陽水一法，有協和陰陽，使不相爭之義。又治乾霍亂用鹽湯探吐一法，蓋閉塞至極之證，除針灸之外，莫如吐法通陽最速。夫嘔，厥陰氣也，寒痛，太陽寒水氣也，否，冬象也，冬令太陽寒水，得厥陰氣至，風能上升，則一陽開泄，萬象皆有生機矣。至針法，治病最速，取禍亦不緩，當於《甲乙經》中求之，非善針者，不可令針也。"⟩,
      ⟨"WB02G", 709, "獨勝散（治絞腸痧痛急，指甲唇俱青，危在頃刻）"⟩,
      ⟨"WB02G", 710, "馬糞（年久彌佳）"⟩,
      ⟨"WB02G", 712, "此方妙在以濁攻濁。馬性剛善走，在卦為乾，糞乃濁陰所結，其象圓，其性通，故能摩蕩濁陰之邪，仍出下竅。憶昔年濟南方訒庵蒞任九江，臨行，一女子忽患痧證，就地滾嚎，聲嘶欲絕。訒庵云：偶因擇日不謹，誤犯紅痧，或應此乎？余急授此方，求馬糞不得；即用騾糞，並非陳者，亦隨手奏功。"⟩]
    premises := [
      "本书实际加参与猜测旧方脱文分开。即使另给原有则本书使用的弱关系，也不提供与原方相同的反向保证。",
      "独胜散方下明列与九江个案临时改用分别记。择日误犯红痧是疑问，随手奏功是叙事。"]
    result := "本方加参与怀疑脱落都成立时，假设原来有参或无参仍能分别成模。独胜散主列并无个案代用物。不能据这些文字补改前书或把代用扩大为通例。"
    status := .insufficient
    proofs := [``versionsChecked, ``versionsModels, ``answers_iff, ``missing_evidence, ``no_restoration, ``different_material]
    data := describeAll versionsTable },
  { id := "WB02H.sinking"
    question := "中阳不虚则不内陷，与误伤于药可致内陷能否相容？"
    evidence := [
      ⟨"WB02H", 717, "五四、濕熱上焦未清，裡虛內陷，神識如蒙，舌滑脈緩，人參瀉心湯加白芍主之。"⟩,
      ⟨"WB02H", 718, "濕在上焦，若中陽不虛者，必始終在上焦，斷不內陷；或因中陽本虛，或因誤傷於藥，其勢必致內陷。濕之中人也，首如裹，目如蒙，熱能令人昏，故神識如蒙，此與熱邪直入包絡譫語神昏有間。裡虛故用人參護里陽，白芍以護真陰；濕陷於裡，故用乾薑、枳實之辛通；濕中兼熱，故用黃芩、黃連之苦降。此邪已內陷，其勢不能還表，法用通降，從里治也。"⟩,
      ⟨"WB02H", 764, "按今人以藿香正氣散，統治四時感冒，試問四時止一氣行令乎？抑各司一氣，且有兼氣乎？況受病之身軀臟腑，又各有不等乎？歷觀前五法，均用正氣散，而加法各有不同，亦可知用藥非絲絲入扣，不能中病，彼泛論四時不正之氣，與統治一切諸病之方，皆未望見軒岐之堂室者也，烏可云醫乎！"⟩,
      ⟨"WB02H", 765, "六三、脈緩身痛，舌淡黃而滑，渴不多飲，或竟不渴，汗出熱解，繼而復熱，內不能運水穀之濕，外復感時令之濕，發表攻裡，兩不可施，誤認傷寒，必轉壞證，徒清熱則濕不退，徒祛濕則熱愈熾，黃芩滑石湯主之。"⟩]
    premises := [
      "固定湿在上焦。中阳本虚为原先情况，中阳不虚暂按内陷判断时仍不虚，误伤是期间事件。暂取势必为充分条件。",
      "不增设药伤必然造成何种虚证。正气散五种加法按各条已有证候分别检验，黄芩滑石汤的末字接回第六十三条。"]
    result := "原本不虚、后来有虚且药伤内陷，与原本即虚的模型都相容。若再要求同一次判断既有药伤又保持中阳不虚，则推出矛盾。单凭四时感冒也不触发正气散五法。"
    status := .conflict
    proofs := [``sinkingChecked, ``sinkingModels, ``answers_iff, ``missing_evidence, ``successive, ``persistence_conflict, ``five_distinct]
    data := describeAll sinkingTable },
  { id := "WB02I.jaundice"
    question := "阴黄起初寒湿相搏，能直接推出后来必须从阳黄例吗？"
    evidence := [
      ⟨"WB02I", 798, "六九、濕熱不解，久釀成疸，古有成法，不及備載，聊列數則，以備規矩（下瘧、痢等證仿此）。"⟩,
      ⟨"WB02I", 799, "本論之作，原補前人之未備，已有成法可循者，安能盡錄。因橫列四時雜感，不能不列濕溫，連類而及，又不能不列黃疸、瘧、痢，不過略標法則而已。按濕溫門中，其證最多，其方最夥；蓋土居中位，穢濁所歸，四方皆至，悉可兼證，故錯綜參伍，無窮極也。即以黃疸一證而言，《金匱》有辨證三十五條，出治一十二方，先審黃之必發不發，在於小便之利與不利；疸之易治難治，在於口之渴與不渴；再察瘀熱入胃之因，或因外並，或因內發，或因食谷，或固酣酒，或因勞色，有隨經蓄血，入水黃汗；上盛者一身盡熱，下郁者小便為難；又有表虛里虛，熱除作噦，火劫致黃。知病有不之因，故治有不紊之法：於是脈弦脅痛，少陽未罷，仍主以和；渴飲水漿，陽明化燥，急當瀉熱；濕在上，以辛散，以風勝；濕在下，以苦泄，以淡滲；如狂蓄血，勢以必攻；汗後溺白，自宜投補；酒客多蘊熱，先用清中，加之分利，後必顧其脾陽；女勞有穢濁，始以解毒，繼以滑竅，終當峻補真陰；表虛者實衛，裡虛者建中；入水火劫，以及治逆變證，各立方論，以為後學津梁。至寒濕在裡之治，陽明篇中，惟見一則，不出方論，指人以寒濕中求之。蓋脾本畏木而喜風燥，制水而惡寒濕。今陰黃一證，寒濕相摶，譬如卑監之土，須暴風日之陽，純陰之病，療以辛熱無疑，方雖不出，法已顯然。奈丹溪云：不必分五疸，總是如盦醬相似。以為得治黃之扼要，殊不知以之治陽黃，猶嫌其混，以之治陰黃，惡乎可哉！喻嘉言於陰黃一證。竟謂仲景方論亡失，恍若無所循從。惟羅謙甫具有卓識，力辨陰陽，遵仲景寒濕之旨，出茵陳四逆湯之治。塘於陰黃一證，究心有年，悉用羅氏法而化裁之，無不應手取效。間有始即寒濕，從太陽寒水之化，繼因其人陽氣尚未十分衰敗，得燥熱藥數帖，陽明轉燥金之化而為陽證者，即從陽黃例治之。"⟩,
      ⟨"WB02I", 816, "七三、素積勞倦，再感濕溫，誤用發表，身面俱黃，不飢溺赤，連翹赤豆飲煎送保和丸。"⟩,
      ⟨"WB02I", 817, "前第七十條，由黃而變他病，此則由他病而變黃，亦遙相對待。證系兩感，故方用連翹赤豆飲以解其外，保和丸以和其中，俾濕溫、勞倦、治逆，一齊解散矣。保和丸苦溫而運脾陽，行在裡之濕；陳皮、連翹由中達外，其行濕固然矣。兼治勞倦者何？經云：勞者溫之。蓋人身之動作云為，皆賴陽氣為之主張，積勞傷陽。勞倦者，困勞而倦也，倦者，四肢倦怠也。脾主四肢，脾陽傷，則四肢倦而無力也。再肺屬金而主氣，氣者陽也；脾屬土而生金，陽氣雖分內外，其實特一氣之轉輸耳。勞雖自外而來，外陽既傷，則中陽不能獨運，中陽不運，是人之賴食濕以生者，反為食濕所困，脾即困所食濕，安能不失牝馬之貞，而上承乾健乎！古人善治勞者，前者有仲景，後則有東垣，均從此處得手。奈之何後世醫者，但云勞病，輒用補陰，非惑于丹溪一家之說哉！本論原為外感而設，並不及內傷，茲特因兩感而略言之。"⟩]
    premises := [
      "间有读为存在这种转变，未将服药与转阳写成必然因果。适用阳黄例还须实际见转为阳证。",
      "金匮条方数、丹溪五疸说、喻氏亡失说与罗氏辨阴阳均作吴瑭转述，未按本地金匮的条号重排。第七十三条的劳倦史仍用原证据。"]
    result := "保持初病、阳气与既服经历相同，有转阳而从阳黄例的模型，也有未转而未从该例的模型。作者对劳病皆补阴的批评限于所论两感。"
    status := .insufficient
    proofs := [``jaundiceChecked, ``jaundiceModels, ``answers_iff, ``missing_evidence, ``not_automatic, ``change_required, ``WB02I.prior_required]
    data := describeAll jaundiceTable },
  { id := "WB02J.drugPair"
    question := "少阳疟两处加减是一组药并加到原方吗？"
    evidence := [
      ⟨"WB02J", 870, "八四、少陽瘧如傷寒證者，小柴胡湯主之。渴甚者去半夏，加栝蔞根；脈弦遲者，小柴胡加乾薑陳皮湯主之。"⟩,
      ⟨"WB02J", 871, "少陽瘧如傷寒少陽證，乃偏於寒重而熱輕，故仍從小柴胡法。若內躁渴甚，則去半夏之燥，加栝蔞根生津止渴。脈弦遲則寒更重矣，金匱謂脈弦遲者，當溫之，故於小柴胡湯內，加乾薑、陳皮溫中，且能由中達外，使中陽得伸，逐邪外出也。"⟩,
      ⟨"WB02J", 875, "小柴胡湯方（苦辛甘溫法）"⟩,
      ⟨"WB02J", 876, "柴胡（三錢）　黃芩（一錢五分）　半夏（二錢）　人參（一錢）炙甘草（一錢五分）　生薑（三片）　大棗（去核，二枚）"⟩,
      ⟨"WB02J", 877, "水五杯，煮取二杯，分二次，溫服。加減如傷寒論中法。渴甚者去半夏，加栝蔞根三錢。"⟩,
      ⟨"WB02J", 878, "小柴胡加乾薑陳皮湯方（苦辛溫法）"⟩,
      ⟨"WB02J", 879, "即於小柴胡湯內，加乾薑（二錢），陳皮（二錢）。"⟩]
    premises := [
      "条文和方下按渴甚、脉弦迟分别登记。原方生姜与加味干姜须按炮制名称分开。仅按明文增删，不默认另换生姜。"]
    result := "渴甚一支去半夏加栝蒌根，弦迟支仍列半夏，另有生姜和干姜两个原名。未证明兼见两项时应如何合方。"
    status := .proved
    proofs := [``drugPairChecked, ``drugPairModels, ``answers_iff, ``missing_evidence, ``retained_ginger, ``WBMoreChanges.membership]
    data := Json.obj [("readings",describeAll drugPairTable),("thirst",WBMoreChanges.changeJson thirsty),("slow",WBMoreChanges.changeJson WBMoreChanges.c878)] },
  { id := "WB02K.proverb"
    question := "谚语中知饿和腹胀是在指示禁食、多食吗？"
    evidence := [
      ⟨"WB02K", 886, "按中焦之瘧，脾胃正當其沖。偏於熱者胃受之，法則偏於救胃；偏於濕者脾受之，法則偏於救脾。胃，陽腑也，救胃必用甘寒苦寒；脾，陰臟也救脾必用甘溫苦辛。兩平者，兩救之。本論列瘧證，寥寥數則，略備大綱，不能偏載。然於此數條反復對勘，彼此互印，再從上焦篇究來路，下焦篇閱歸路，其規矩準繩，亦可知其大略矣。"⟩,
      ⟨"WB02K", 887, "八六、濕溫內蘊，夾雜飲食停滯，氣不得運，血不得行，遂成滯下，俗名痢疾，古稱重證，以其深入臟腑也。初起腹痛脹者易治；日久不痛並不脹者難治。脈小弱者易治；脈實大數者難治。老年久衰，實大小弱並難治；脈調和者易治。日數十行者易治；一、二行或有或無者難治。面色便色鮮明者易治；穢暗者難治。噤口痢屬實者尚可治；屬虛者難治。先滯（俗所謂痢疾）後利（俗謂之泄瀉）者易治；先利後滯者難治。先滯後瘧者易治；先瘧後滯者難治。本年新受者易治；上年伏暑，酒客積熱，老年陽虛積濕者難治。季脅少腹無動氣疝瘕者易治，有者難治。"⟩,
      ⟨"WB02K", 888, "此痢疾之大綱。雖羅列難治易治十數條，總不出邪機向外者易治，深入臟絡者難治也。諺云：餓不死的傷寒，撐不死的痢疾。時人解云：凡病傷寒者，當禁其食，令病者餓，則不至與外邪相搏而死也。痢疾日下數十行，下者既多，腸胃空虛，必令病者多食，則不至腸胃盡空而死也。不知此二語，乃古之賢醫金針度人處，後人不審病情，不識句讀，以致妄解耳。按《內經》熱病禁食，在少愈之際，不在受病之初。仲景《傷寒論》中，現有食粥卻病之條，但不可食重濁肥膩耳。痢疾暑濕夾飲食內傷，邪非一端，腸胃均受其殃！古人每云淡薄滋味，如何可以恣食，與邪氣團成一片，病久不解耶！吾見痢疾不戒口腹而死者，不可勝數。蓋此二語，餓字䐜字，皆自為一句，謂患傷寒之人，尚知餓而思食，是不死之證；其死者，醫殺之也。蓋傷寒暴發之病，自外而來，若傷衛而未及於營，病人知餓，病機尚淺，醫者助胃氣，捍外侮，則愈，故云不死，若不餓則重矣。仲景謂：「風病能食，寒病不能食」是也。痢疾久伏之邪，由內下注，若臟氣有餘；不肯容留邪氣，彼此互爭則䐜，邪機向外，醫者順水推舟則愈，故云不死。若臟氣已虛，純遜邪氣則不䐜而寇深矣。"⟩]
    premises := [
      "原谚作撑，解释中另作䐜，保留原字，暂读后者为腹胀。按作者句读以知饿、䐜记录病情征象，时人读法另列。",
      "只从征象与轻重关系推论，另要求同一时点强令饥饿和嘱进食不同时成立。少愈限制不前移至初病。中焦疟法的篇间阅读提示与痢疾谚语分开。"]
    result := "知饿与病机尚浅可以和两种相反的命令取值共存，单凭征象不能推出禁食。痢疾一支同样不触发时人的多食主张。谚语依作者解释读作邪正相争而胀，不作多进食。"
    status := .insufficient
    proofs := [``proverbChecked, ``proverbModels, ``answers_iff, ``missing_evidence, ``not_an_order, ``separate_speakers]
    data := describeAll proverbTable }]

end MedicalHarness.Studies.WBPassagesMiddle
