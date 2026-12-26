import MedicalHarness.Studies.WBMoreLogic
import MedicalHarness.Studies.WBMoreChanges
import MedicalHarness.Studies.WB03F
import MedicalHarness.Studies.WB03G
import MedicalHarness.Studies.WB03H
import MedicalHarness.Studies.WB03I

namespace MedicalHarness.Studies.WBPassagesRecovery
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.WBCore
open MedicalHarness.Studies.WBMoreLogic MedicalHarness.Evidence

def rootTable : List Path := [
  ⟨1174, ["寒湿痔疮下血"], ["本方两补脾肾两阳"]⟩,
  ⟨1185, ["脉紧无汗"], ["解释为遇寒而发"]⟩,
  ⟨1185, ["自汗脉数"], ["作者解释遇风、数不作火数"]⟩,
  ⟨1185, ["有汗脉数"], ["小青龙汤去麻黄细辛、不去干姜"]⟩,
  ⟨1185, ["大汗"], ["倍桂枝减干姜加麻黄根"]⟩,
  ⟨1185, ["比较干姜与麻黄"], ["干姜较缓而能守中阳"]⟩,
  ⟨1206, ["吴释溢饮","脉洪数面赤喉哑"], ["大青龙治热饮"]⟩,
  ⟨1206, ["吴释溢饮","脉弦紧不渴"], ["小青龙治寒饮"]⟩,
  ⟨1206, ["吴释胸中微饮","外饮治脾"], ["苓桂术甘"]⟩,
  ⟨1206, ["吴释胸中微饮","内饮治肾"], ["肾气丸"]⟩,
  ⟨1206, ["吴释胸痹","寒湿痰饮实证"], ["宜通阳忌徒补"]⟩,
  ⟨1206, ["吴释胸痹","无风寒痰饮等外因","清阳不足"], ["人参汤"]⟩,
  ⟨1219, ["本段述张子和疝瘕取法"], ["以复发当下及大黄附子汤为据"]⟩,
  ⟨1219, ["本段述叶氏妇科久病疝瘕"], ["通补奇经温养肝肾"]⟩]

theorem rootChecked : valid rootTable = true := by decide

theorem rootModels (p : Path) (member : p ∈ rootTable) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  checked_row rootChecked p member

open MedicalHarness.Studies.WBMoreCore
def origin := WBMoreRecipes3.form03F[4]
def removal : WBMoreChanges.Change :=
  ⟨1183,1186,names origin,["麻黃","細辛"],["麻黃根"]⟩
def sameName (s : String) := if s == "麻黃根" then "麻黃" else s

theorem root_before :
    "麻黃" ∈ names origin ∧ "細辛" ∈ names origin ∧
    "乾薑" ∈ names origin ∧ "麻黃根" ∉ names origin := by decide

theorem root_after :
    "麻黃" ∉ WBMoreChanges.after removal ∧ "細辛" ∉ WBMoreChanges.after removal ∧
    "乾薑" ∈ WBMoreChanges.after removal ∧ "麻黃根" ∈ WBMoreChanges.after removal ∧
    "麻黃" ∈ (WBMoreChanges.after removal).map sameName := by decide


def thirstTable : List Path := [
  ⟨1258, ["疟论问答","邪客六腑","与卫气相失"], ["休数日乃作"]⟩,
  ⟨1258, ["疟论问答","阴阳更胜"], ["随轻重或渴或不渴"]⟩,
  ⟨1258, ["刺疟篇所引","足少阴疟"], ["甚呕吐、热多寒少、欲闭户牖而处"]⟩,
  ⟨1258, ["本书少阴三疟","久不愈"], ["作者谓气血耗散"]⟩,
  ⟨1258, ["形寒嗜卧"], ["少阴本证"]⟩,
  ⟨1258, ["舌淡脉微","不渴"], ["阳微之象"]⟩,
  ⟨1258, ["扶阳汤用鹿茸"], ["补督脉以实卫气之本"]⟩,
  ⟨1258, ["扶阳汤中当归"], ["补血中之气"]⟩,
  ⟨1258, ["扶阳汤中蜀漆"], ["提邪由卫而出"]⟩,
  ⟨1267, ["所附疟痢"], ["只示暑湿之原未尽其证"]⟩]

theorem thirstChecked : valid thirstTable = true := by decide

theorem thirstModels (p : Path) (member : p ∈ thirstTable) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  checked_row thirstChecked p member

def renal := WB03G.paths[7]
theorem keep_sign :
    answers renal renal.needs = ["扶阳汤"] ∧
    answers renal (renal.needs.filter (· != "发时不渴")) = [] ∧
    answers renal ("发时渴" :: renal.needs.filter (· != "发时不渴")) = [] := by decide


def recurrentTable : List Path := [
  ⟨1313, ["休息痢","正虚留邪在络","至年月日时复发","积滞腹痛"], ["论虚中有实"]⟩,
  ⟨1313, ["虚中有实","用丸缓攻"], ["积尽即补"]⟩,
  ⟨1313, ["虚中有实"], ["亦可少少温下兼通络或攻补兼施"]⟩,
  ⟨1313, ["休息痢","滑泄太过","下焦阴阳两伤","气结似癥瘕"], ["纯虚温补而实非癥瘕"]⟩,
  ⟨1313, ["参芍汤用参苓炙草"], ["守补中焦"]⟩,
  ⟨1313, ["参芍汤用参附白芍五味"], ["兼固下焦阴阳"]⟩,
  ⟨1320, ["噤口痢湿热重","脉细数"], ["温热着里"]⟩,
  ⟨1320, ["噤口痢湿热重","右手弦"], ["木入土中"]⟩,
  ⟨1320, ["加减泻心汤","白芍"], ["收阴且土中拔木"]⟩,
  ⟨1324, ["积少痛缓"], ["邪少"]⟩,
  ⟨1324, ["形衰不渴","不饥不食"], ["胃关欲闭"]⟩,
  ⟨1324, ["引灵枢","诸小脉","阴阳形气俱不足"], ["勿取以针、调以甘药"]⟩,
  ⟨1324, ["述叶氏噤口痢","虚多脉弦"], ["加减参苓白术散急复胃气"]⟩,
  ⟨1330, ["噤口日久","肾关不开致胃关愈闭"], ["以下焦为主"]⟩,
  ⟨1330, ["本经之强阴益精"], ["作者分别解为火气水气"]⟩,
  ⟨1330, ["噤口痢","阴阳俱损","水土两伤","积聚未清"], ["本段以蓉为宜"]⟩,
  ⟨1330, ["肉苁蓉汤","白芍桂制"], ["作者以防呆滞且入少阴血分解释"]⟩]

theorem recurrentChecked : valid recurrentTable = true := by decide

theorem recurrentModels (p : Path) (member : p ∈ recurrentTable) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  checked_row recurrentChecked p member

theorem two_types :
    answers recurrentTable[0] recurrentTable[3].needs = [] ∧
    answers recurrentTable[3] recurrentTable[0].needs = [] ∧
    answers recurrentTable[0] ["休息痢"] = [] ∧
    answers recurrentTable[3] recurrentTable[3].needs ≠ [] := by decide

theorem not_renal_by_default :
    answers WB03H.paths[16] ["噤口痢","胃关不开"] = [] ∧
    answers WB03H.paths[16] WB03H.paths[16].needs = ["肉苁蓉汤"] ∧
    "白芍" ∈ WBMoreCore.names WBMoreRecipes3.form03H[12] := by decide


def sourceOfDrynessTable : List Path := [
  ⟨1338, ["外感邪气久羁","伤及肾阴"], ["以培养津液为主"]⟩,
  ⟨1338, ["不由外感","内伤致燥"], ["以培养津液为主"]⟩,
  ⟨1338, ["肾水枯竭"], ["以肝赖肾养解释兼称肝肾"]⟩,
  ⟨1338, ["暴虚易复"], ["两汤从急"]⟩,
  ⟨1338, ["久虚难复"], ["专翕熬膏为丸从缓"]⟩,
  ⟨1338, ["作者论专翕"], ["与丹溪知柏地黄作比较"]⟩,
  ⟨1338, ["作者论苦先入心"], ["其化以燥"]⟩,
  ⟨1338, ["肾水足"], ["静"]⟩,
  ⟨1338, ["肾水亏"], ["动而燥"]⟩]

theorem sourceOfDrynessChecked : valid sourceOfDrynessTable = true := by decide

theorem sourceOfDrynessModels (p : Path) (member : p ∈ sourceOfDrynessTable) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  checked_row sourceOfDrynessChecked p member

theorem not_unique :
    answers sourceOfDrynessTable[0] sourceOfDrynessTable[0].needs =
      answers sourceOfDrynessTable[1] sourceOfDrynessTable[1].needs ∧
    sourceOfDrynessTable[0].needs ≠ sourceOfDrynessTable[1].needs ∧
    answers sourceOfDrynessTable[3] ["以培养津液为主"] = [] ∧
    answers sourceOfDrynessTable[4] ["以培养津液为主"] = [] := by decide


def findings : List Finding := [
  { id := "WB03F.root"
    question := "小青龙汤有汗去麻、辛与大汗出加麻黄根会抵消吗？"
    evidence := [
      ⟨"WB03F", 1174, "按痔瘡有寒濕、熱濕之分，下血亦有寒濕、熱濕之分，本論不及備載，但載寒濕痔瘡下者，以世醫但知有熱濕痔瘡下血，悉以槐花、地榆從事，並不知有寒濕之因，畏薑、附如虎，故因下焦寒濕而類及之，方則兩補脾腎兩陽也。"⟩,
      ⟨"WB03F", 1183, "四十七、秋濕內伏，冬寒外加，脈緊無汗，惡寒身病，喘咳稀痰，胸滿舌白滑，惡水不欲飲，甚則倚息不得臥，腹中微脹，小青龍湯主之；脈數有汗，小青龍去麻、辛主之；大汗出者，倍桂枝，減乾薑，加麻黃根。"⟩,
      ⟨"WB03F", 1185, "以脈緊無汗，為遇寒而發，故用仲景先師辛溫甘酸之小青龍，外發寒而內蠲飲，龍行而火隨，故寒可去；龍動而水行，故飲可蠲。以自汗脈數（此因飲邪上衝肺氣之數，不可認為火數），為遇風而發，不可再行誤汗傷陽，使飲無畏忌，故去湯中之麻黃、細辛，發太陽、少陰之表者。倍桂枝以安其表。汗甚則以麻黃根收表疏之汗。夫根有歸束之義，麻黃能行太陽之表，即以其根歸束太陽之氣也。大汗出減乾薑者，畏其辛而致汗也。有汗去麻、辛不去乾薑者，乾薑根而中實，色黃而園（土象也，土性緩），不比麻黃干而中空，色青而直（木象也，木性急，乾薑豈性緩藥哉！較之麻黃為緩耳。且乾薑得丙火煅煉而成，能守中陽，麻黃則純行衛陽，故其剽急之性，遠甚於乾薑也），細辛細而辛竄，走絡最急也（且少陰經之報使，誤發少陰汗者，必伐血）。"⟩,
      ⟨"WB03F", 1186, "小青龍湯方（辛甘復酸法）"⟩,
      ⟨"WB03F", 1187, "麻黃（去節，三錢）　甘草（炙，三錢）　桂枝（去皮，五錢）　芍藥（三錢）　五味（二錢）　乾薑（三錢）　半夏（五錢）　細辛（二錢）"⟩,
      ⟨"WB03F", 1206, "按痰飲有四，除久留之伏飲，非因暑濕暴得者不議外；懸飲已見於伏暑例中，暑飲相搏，見上焦篇第二十九條；茲特補支飲、溢飲之由，及暑濕暴得者，望醫者及時去病，以免留伏之患。並補《金匱》所未及者二條，以開後學讀書之法。《金匱》溢飲條下，謂大青龍湯主之，小青龍湯亦主之。注傢俱不甚晰，何以同一溢飲，而用寒用熱，兩不相伴哉？按大青龍有石膏、杏仁、生薑、大棗，而無干薑、細辛、五味、半夏、白芍、蓋大青龍主脈洪數面赤喉啞之熱飲，小青龍主脈弦緊不渴之寒飲也。由此類推，「胸中有微飲，苓桂朮甘湯主之，腎氣丸亦主之，」苓桂術甘，外飲治脾也；腎氣丸，內飲治腎也。再胸痹門中，「胸痹心中痞，留氣結在胸，胸滿，脅下逆搶心，枳實薤白湯主之，人參湯亦主之，」又何以一通一補，而主一胸痹乎？蓋胸痹因寒濕痰飲之實證，則宜通陽，補之不惟不愈，人參增氣且致喘滿；若無風寒痰飲之外因、不內外因，但系胸中清陽之氣不足而痹痛者，如苦讀書而妄想，好歌曲而無度，重傷胸中陽氣者，老人清陽日薄者，若再以薤白、栝蔞、枳實，滑之、瀉之、通之，是速之成勞也，斷非人參湯不可。學者能從此類推，方不死於句下，方可與言讀書也。"⟩,
      ⟨"WB03F", 1219, "按疝瘕之證尚多，以其因於寒濕，故因下焦寒濕而類及三條，略示門徑，直接中焦篇腹滿腹痛等證。古人良法甚夥，而張子和專主於下，本之《金匱》病至其年月日時復發者當下之例，而方則從大黃附子湯悟入，並將淋、帶、痔瘡、癃閉等證，悉收入疝門，蓋皆下焦寒濕、濕熱居多。而葉氏於婦科久病疝瘕，則以通補奇經。溫養肝腎為主，蓋本之《內經》「任脈為病，男子七疝，女子帶下瘕聚」也。此外良法甚多，學者當於各家求之，茲不備載。"⟩]
    premises := [
      "取同时有汗脉数且汗甚的情形，把去麻辛与大汗加减连续应用。麻辛按本段所释为麻黄、细辛。减干姜仍留其名，桂枝倍量不增药味。",
      "另试错将麻黄根按麻黄检索。饮家、胸痹、疝瘕三组为按语类推，未把同一病名的并列方处理成任意通用。"]
    result := "依药用部位分列，去麻黄、细辛而加麻黄根可以相容。强行并名会把已经移除的麻黄报作仍在方内。痔血注末说明的是寒湿一支。"
    status := .proved
    proofs := [``rootChecked, ``rootModels, ``answers_iff, ``missing_evidence, ``root_before, ``root_after, ``WBMoreChanges.membership, ``WB03F.trials]
    data := Json.obj [("readings",describeAll rootTable),("change",WBMoreChanges.changeJson removal)] },
  { id := "WB03G.thirst"
    question := "《疟论》所引或渴或不渴，能让少阴三疟本条省略发时不渴吗？"
    evidence := [
      ⟨"WB03G", 1257, "六十一、少陰三瘧，久而不愈，形寒嗜臥，舌淡脈微，發時不渴，氣血兩虛，扶陽湯主之。"⟩,
      ⟨"WB03G", 1258, "《瘧論》篇：黃帝問曰：時有間二日，或至數日發，或渴或不渴，其故何也？岐伯曰：其間日者，邪氣客於六腑，而有時與衛氣相失，不能相得，故休數日乃作也。瘧者，陰陽更勝也。或甚或不甚，故或渴或不渴。《刺瘧篇》曰：足少陰之瘧，令人嘔吐甚，多寒熱，熱多寒少，欲閉戶牖而處，其病難已。夫少陰瘧，邪入至深，本難速已；三瘧又系積重難反，與衛氣相失之證，久不愈，其常也。既已久不愈矣，氣也血也，有不隨時日耗散也哉！形寒嗜臥，少陰本證，舌淡脈微不渴，陽微之象。故以鹿茸為君，峻補督脈，一者八脈麗於肝腎，少陰虛，則八脈亦虛；一者督脈總督諸陽，為衛氣之根本。人參、附子、桂枝，隨鹿茸而峻補太陽，以實衛氣；當歸隨鹿茸以補血中之氣，通陰中之陽；單以蜀漆一味，急提難出之瘧邪，隨諸陽藥努力奮爭，由衛而出。陰臟陰證，故湯以扶陽為名。"⟩,
      ⟨"WB03G", 1260, "鹿茸（生銼末，先用黃酒煎得，五錢）　熟附子（三錢）　人參（二錢）　粗桂枝（三錢）　當歸（二錢）　蜀漆（炒黑，三錢）"⟩,
      ⟨"WB03G", 1267, "按瘧痢兩門，日久不治，暑濕之邪，與下焦氣血混處者：或偏陰、偏陽、偏剛、偏柔；或宜補、宜瀉，宜通、宜澀；或從太陰、或從少陰、或從厥陰、或護陽明，其證至雜至多，不及備載。本論原為溫暑而設，附錄數條於濕溫門中者，以見瘧痢之原起於暑濕，俾學者識得原頭，使雜症有所統屬，粗具規模而已。欲求美備，勤繹各家。"⟩]
    premises := [
      "两篇引文与本书少阴三疟支分开。一般有渴的可能不替代本条在发作时不渴的正面条件。",
      "末按列疟痢治法有补泻通涩之别，未声称本门穷尽所有变化。"]
    result := "本条全给时有扶阳汤依据。撤去发时不渴或换为发时渴，原支都不再触发。并未据此推出其他疟证也须不渴。"
    status := .proved
    proofs := [``thirstChecked, ``thirstModels, ``answers_iff, ``missing_evidence, ``keep_sign, ``WB03G.trials]
    data := describeAll thirstTable },
  { id := "WB03H.recurrent"
    question := "仅凭休息痢时作时止，是否应按积滞腹痛的实证一路处理？"
    evidence := [
      ⟨"WB03H", 1312, "七十三、休息痢經年不愈，下焦陰陽皆短，不能收攝，少腹氣結，有似癥瘕，參芍湯主之。"⟩,
      ⟨"WB03H", 1313, "休息痢者，或作或止，止而復作，故名休息，古稱難治。所以然者，正氣尚旺之人，即受暑、濕、水、谷、血、食之邪太重，必日數十行，而為脹、為痛、為裡急後重等證，必不或作或輟也。其成休息證者，大抵有二，皆以正虛之故。一則正虛留邪在絡，至其年月日時復發，而見積滯腹痛之實證者，可遵仲景凡病至其年月日時復發者當下之例，而用少少溫下法，兼通絡脈，以去其隱伏之邪；或丸藥緩攻，俟積盡而即補之；或攻補兼施，中下並治，此虛中之實證也。一則純然虛證，以痢久滑泄太過，下焦陰陽兩傷，氣結似乎癥瘕，而實非癥瘕，舍溫補其何從！故以參、苓、炙草守補中焦，參、附固下焦之陽，白芍、五味收三陰之陰，而以少陰為主，蓋腎司二便也。湯名參芍者，取陰陽兼固之義也。"⟩,
      ⟨"WB03H", 1319, "七十五、噤口痢，左脈細數，右手脈弦，乾嘔腹痛，裡急後重，積下不爽，加減瀉心湯主之。"⟩,
      ⟨"WB03H", 1320, "此亦噤口痢之實證，而偏於濕熱太重者也。脈細數，溫熱著里之象；右手弦者，木入土中之象也。故以瀉心去守中之品，而補以運之，辛以開之，苦以降之；加銀花之敗熱毒，楂炭之克血積，木香之通氣積，白芍以收陰氣，更能於土中拔木也。"⟩,
      ⟨"WB03H", 1323, "七十六、噤口痢，嘔惡不飢，積少痛緩，形衰脈弦，舌白不渴，加味參苓白朮散主之。"⟩,
      ⟨"WB03H", 1324, "此噤口痢邪少虛多，治中焦之法也。積少痛緩，則知邪少；舌白者無熱；形衰不渴，不飢不食，則知胃關欲閉矣；脈弦者，《金匱》謂：弦則為減，蓋謂陰精陽氣俱不足也。《靈樞》謂：諸小脈者，陰陽形氣俱不足，勿取以針，調以甘藥也。仲景實本於此而作建中湯，治諸虛不足為一切虛勞之祖方。李東垣又從此化出補中益氣、升陽益氣，清暑益氣等湯，皆甘溫除大熱法，究不若建中之純，蓋建中以德勝，而補中以才勝者也。調以甘藥者，十二經皆秉氣於胃，胃復則十二經之諸虛不足，皆可復也。葉氏治虛多脈弦之噤口痢，仿古之參苓白朮散而加之者，亦同諸虛不足調以甘藥之義，又從仲景、東垣兩法化出，而以急復胃氣為要者也。"⟩,
      ⟨"WB03H", 1329, "七十七、噤口痢，胃關不開，由於腎關不開者，肉蓯蓉湯主之。"⟩,
      ⟨"WB03H", 1330, "此噤口痢邪少虛多，治下焦之法也。蓋噤口日久，有責在胃者，上條是也；亦有由於腎關不開，而胃關愈閉者，則當以下焦為主。方之重用蓯蓉者，以蓯蓉感馬精而生，精血所生之草而有肉者也。馬為火畜，精為水陰，稟少陰水火之氣而歸於太陰坤土之藥，其性溫潤平和，有從容之意，故得從容之名，補下焦陽中之陰有殊功。《本經》稱其強陰益精，消癥瘕，強陰者，火氣也，益精者，水氣也，癥瘕乃氣血積聚有形之邪，水火既濟，中土氣盛，而積聚自消。茲以噤口痢陰陽俱損，水土兩傷，而又滯下之積聚未清，蓯蓉乃確當之品也；佐以附子補陰中之陽，人參、乾薑補土，當歸、白芍補肝腎，芍用桂制者，恐其呆滯，且束入少陰血分也。"⟩,
      ⟨"WB03H", 1332, "肉蓯蓉（泡淡，一兩）　附子（二錢）　人參（二錢）　乾薑炭（二錢）　當歸（二錢）　白芍（肉桂湯浸炒，三錢）"⟩]
    premises := [
      "依按语分虚中之实和纯虚。纯虚支似癥瘕而实非癥瘕，不将其并为器质积块。",
      "噤口痢另按篇中湿热实、虚多治中、肾关所致治下分列。方行白芍有肉桂汤浸炒，药性源流及蓉名解释只按作者说。"]
    result := "时作时止不够确定有积滞腹痛的实证，纯虚支也不能自动转入攻法。胃关不开同样不能单独满足肾关所致这一支。"
    status := .proved
    proofs := [``recurrentChecked, ``recurrentModels, ``answers_iff, ``missing_evidence, ``two_types, ``not_renal_by_default, ``WB03H.groups]
    data := describeAll recurrentTable },
  { id := "WB03I.sourceOfDryness"
    question := "外感久羁与内伤致燥都以培养津液为主，能反推出唯一病因或唯一方剂吗？"
    evidence := [
      ⟨"WB03I", 1337, "七十八、燥久傷及肝腎之陰，上盛下虛，晝涼夜熱，或乾咳，或不咳，甚則痙厥者，三甲復脈湯主之，定風珠亦主之，專翕大生膏亦主之。"⟩,
      ⟨"WB03I", 1338, "腎主五液而惡燥，或由外感邪氣久羈而傷及腎陰，或不由外感而內傷致燥，均以培養津液為主。肝木全賴腎水滋養，腎水枯竭，肝斷不能獨治。所謂乙癸同源，故肝腎並稱也。三方由淺入深，定風濃於復脈，皆用湯，從急治。專翕取乾坤之靜，多用血肉之品，熬膏為丸，從緩治。蓋下焦深遠，草木無情，故用有情緩治。再暴虛易復者，則用二湯；久虛難復者，則用專翕。專翕之妙，以下焦喪失皆腥臭脂膏，即以腥臭脂膏補之，較之丹溪之知柏地黃，云治雷龍之火而安腎燥，明眼自能辨之。蓋凡甘能補，凡苦能瀉，獨不知苦先入心，其化以燥乎！再雷龍不能以剛藥直折也，腎水足則靜，自能安其專翕之性；腎水虧則動而燥，因燥而燥也。善安雷龍者，莫如專翕，觀者察之。"⟩]
    premises := [
      "病因两支共用同一治法表述，各有不同的完整前件。暴虚易复与久虚难复另作为选择急缓的条件。",
      "本段看重血肉之品及批评苦药的意见不移作所有方药的普遍性质。"]
    result := "两组不同前件给出同一治法，反向并不唯一。仅得培养津液，不能代替急缓所需的虚损病程。"
    status := .refuted
    proofs := [``sourceOfDrynessChecked, ``sourceOfDrynessModels, ``answers_iff, ``missing_evidence, ``not_unique, ``WB03I.both]
    data := describeAll sourceOfDrynessTable }]

end MedicalHarness.Studies.WBPassagesRecovery
