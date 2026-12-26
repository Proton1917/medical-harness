import MedicalHarness.Studies.WBMoreLogic
import MedicalHarness.Studies.WB06B

namespace MedicalHarness.Studies.WBPassagesClosing
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.WBCore
open MedicalHarness.Studies.WBMoreLogic MedicalHarness.Evidence

def figuresTable : List Path := [
  ⟨1397, ["治外感如将"], ["取神速机活、去邪尽而善后细"]⟩,
  ⟨1397, ["治内伤如相"], ["取从容默运"]⟩,
  ⟨1397, ["上焦如羽"], ["非轻不举"]⟩,
  ⟨1397, ["中焦如衡"], ["非平不安"]⟩,
  ⟨1397, ["下焦如权"], ["非重不沉"]⟩,
  ⟨1418, ["形体论","形直与人之行直"], ["由形体引申行谊的比拟"]⟩,
  ⟨1418, ["形体论末","引孟子孝经"], ["以践形及人贵为劝学之辞"]⟩]

theorem figuresChecked : valid figuresTable = true := by decide

theorem figuresModels (p : Path) (member : p ∈ figuresTable) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  checked_row figuresChecked p member

def Necessary (quality result : Prop) := ¬quality → ¬result

theorem not_sufficient :
    Necessary True False ∧ Necessary True True ∧ Necessary False False :=
  ⟨fun _ => id,fun h _ => h trivial,fun _ => id⟩

theorem blocks (quality result : Prop) (n : Necessary quality result) (r : result) :
    ¬¬quality := fun a => n a r


def pediatricsTable : List Path := [
  ⟨1505, ["儿童","疾痛烦苦不能自达"], ["哑科之称"]⟩,
  ⟨1505, ["儿童","用药稍呆"], ["滞"]⟩,
  ⟨1505, ["儿童","用药稍重"], ["伤"]⟩,
  ⟨1505, ["儿童与成人之比较"], ["作者概括外六淫内饮食胎毒"]⟩,
  ⟨1505, ["作者论儿科之学"], ["须精方脉妇科而透彻生化之源"]⟩]

theorem pediatricsChecked : valid pediatricsTable = true := by decide

theorem pediatricsModels (p : Path) (member : p ∈ pediatricsTable) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  checked_row pediatricsChecked p member

def Qualification (medicine cause practice : Prop) :=
  (¬medicine ∨ ¬cause) → ¬practice

theorem no_guarantee :
    Qualification True True True ∧ Qualification True True False ∧
    Qualification False True False :=
  ⟨fun h _ => h.elim (· trivial) (· trivial),fun _ => id,fun _ => id⟩

theorem prerequisite {a b c} (q : Qualification a b c) (expert : c) :
    ¬¬a ∧ ¬¬b := ⟨fun h => q (.inl h) expert,fun h => q (.inr h) expert⟩


def preventTable : List Path := [
  ⟨1534, ["无汗刚痉","葛根汤虽有麻黄"], ["吴氏以病至阳明解释立名"]⟩,
  ⟨1539, ["风温痉","神昏谵语"], ["芳香开膻中、清宫汤牛黄丸紫雪丹为例"]⟩,
  ⟨1539, ["风温痉","愈后"], ["六味三才复脉之类复津液"]⟩,
  ⟨1555, ["秋燥","伏暑内发兼湿"], ["宜苦辛淡甚则苦辛寒"]⟩,
  ⟨1555, ["燥气化寒","胁痛呕吐"], ["苦温佐甘辛"]⟩,
  ⟨1559, ["吐泻内伤","虚寒甚"], ["理中加丁香肉桂肉果诃子之类"]⟩,
  ⟨1559, ["因他病伤寒凉药"], ["本段称亦同此例"]⟩,
  ⟨1559, ["吴评叶案","见吐泻时"], ["先防其痉"]⟩,
  ⟨1559, ["作者推及六淫之痉"], ["举上工治未病为理据"]⟩]

theorem preventChecked : valid preventTable = true := by decide

theorem preventModels (p : Path) (member : p ∈ preventTable) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  checked_row preventChecked p member

def prior (noticed action onset : Nat) := noticed ≤ action ∧ action < onset

theorem not_after (a b c : Nat) (h : prior a b c) : a < c ∧ ¬ c ≤ b :=
  ⟨Nat.lt_of_le_of_lt h.1 h.2,Nat.not_le.mpr h.2⟩

theorem possibilities :
    prior 1 1 2 ∧ prior 1 2 3 ∧ ¬ prior 1 2 2 ∧ ¬ prior 1 3 2 := by
  unfold prior
  decide


def fewerTable : List Path := [
  ⟨1572, ["小儿肌肤薄弱","脏腑嫩小"], ["传变速"]⟩,
  ⟨1572, ["外感","不辨所感","即与发表"], ["作者列为易痉的人事之因"]⟩,
  ⟨1572, ["作者述误汗致痉"], ["壮年亦有、小儿更多"]⟩,
  ⟨1572, ["作者自述"], ["留心此证几三十年"]⟩,
  ⟨1572, ["作者主张六气明"], ["痉必少"]⟩]

theorem fewerChecked : valid fewerTable = true := by decide

theorem fewerModels (p : Path) (member : p ∈ fewerTable) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  checked_row fewerChecked p member

def Fewer (first next : Nat) := next < first

theorem still_possible (n : Nat) :
    Fewer (n+2) 0 ∧ Fewer (n+2) 1 ∧ (1 : Nat) ≠ 0 := by
  unfold Fewer
  omega


def findings : List Finding := [
  { id := "WB04C.figures"
    question := "治中焦如衡、治下焦如权是充分条件还是必要条件的比拟？"
    evidence := [
      ⟨"WB04C", 1397, "治外感如將（兵貴神速，機圓法活，去邪務盡，善後務細，蓋早平一日，則人少受一日之害）；治內傷如相（坐鎮從容，神機默運，無功可言，無德可見，而人登壽域）。治上焦如羽（非輕不舉）；治中焦如衡（非平不安）；治下焦如權（非重不沉）。"⟩,
      ⟨"WB04C", 1418, "人之形體，頂天立地，端直以長，不偏不倚，木之象也。在天為元，在五常為仁，是天以仁付之人也，故使其體直，而麟鳳龜龍之屬莫與焉。孔子曰：人之生也直，罔之生也幸而免，蘧筱戚施，直之對也。程子謂生理本直，味本字之義。蓋言天以本直之理，生此端直之形，人自當行公直之行也，人之形體，無鱗介毛羽，謂之倮蟲。倮者，土也。土主信，是地以信付之人也。人之受天之仁，受地之信，備健順五常之德，而有精、神、魂、魄、心，意、志、思、智、慮，以行孝、悌、忠、信，以期不負天地付畀之重，自別麟鳳龜龍之屬。故孟子曰：萬物皆備於我矣。又曰：惟聖人然後可以踐形。《孝經》曰：天地之道，人為貴。人可不識人之形體以為生哉！醫可不識人之形體以為治哉！"⟩]
    premises := [
      "非平不安、非重不沉依原句解释为缺此条件就无相应结果。暂不定义轻、平、重的现代计量标准。",
      "形体论末引孟子、孝经作劝学及人伦说明。魂、魄、心、意等列举不单独派生成疗法或剂量。"]
    result := "比拟中给定安或沉可排除相应条件不具备。即使具备条件，结果为真和为假也各有模型，不能倒推满足条件便保证结果。"
    status := .insufficient
    proofs := [``figuresChecked, ``figuresModels, ``answers_iff, ``missing_evidence, ``not_sufficient, ``blocks]
    data := describeAll figuresTable },
  { id := "WB06A.pediatrics"
    question := "儿科总论列出从业所需学问，是否等于具备这些学问就足以胜任？"
    evidence := [
      ⟨"WB06A", 1505, "古稱難治者，莫如小兒，名之曰啞科。以其疾痛煩苦，不能自達；且其臟腑薄，藩籬疏，易於傳變；肌膚嫩，神氣怯，易於感觸；其用藥也，稍呆則滯，稍重則傷，稍不對證，則莫知其鄉，捉風捕影，轉救轉劇，轉去轉遠；惟較之成人，無七情六慾之傷，外不過六淫，內不過飲食胎毒而已。然不精於方脈婦科，透徹生化之源者，斷不能作兒科也。"⟩]
    premises := [
      "不精于方脉妇科、透彻生化之源者暂按须兼具二者理解，若连读为一整项则不能逐项分解。",
      "与成人比较及病因概括仅记录吴说，不据此排除作者未讨论的儿科病因。"]
    result := "此读法下，胜任不能和明确缺少任一项相容。两项都有仍不能推出胜任。"
    status := .insufficient
    proofs := [``pediatricsChecked, ``pediatricsModels, ``answers_iff, ``missing_evidence, ``no_guarantee, ``prerequisite]
    data := describeAll pediatricsTable },
  { id := "WB06B.prevent"
    question := "内伤饮食痉的先防能等到已经发痉再做吗？"
    evidence := [
      ⟨"WB06B", 1534, "仲景先師所述方法具在，但須對證細加尋繹，如所云太陽證體強，𠘧𠘧然，脈沉遲之類，有汗為柔痙，為風多寒少，而用桂枝湯加法；無汗為剛痙，為寒痙，而用葛根湯，湯內有麻黃，乃不以桂枝立名，亦不以麻黃立名者，以其病已至陽明也。諸如此類，須平時熟讀其書，臨時再加謹慎，手下自有準的矣。"⟩,
      ⟨"WB06B", 1539, "乃風之正令，陽氣發泄之候，君火主氣之時，宜用辛涼正法。輕者用辛涼輕劑，重者用辛涼重劑，如本論上焦篇銀翹散、白虎湯之類；傷津液者加甘涼，如銀翹加生地、麥冬，玉女煎以白虎合冬、地之類；神昏譫語，兼用芳香以開膻中，如清宮湯、牛黃丸、紫雪丹之類；愈後用六味、三才、復脈輩，以復其喪失之津液。"⟩,
      ⟨"WB06B", 1555, "燥氣化火，消爍津液，亦能致痙，其治略似風溫，學者當於本論前三焦篇秋燥門中求之。但正秋之時，有伏暑內發，新涼外加之證，燥者宜辛涼甘潤，有伏暑則兼濕矣，兼濕則宜苦辛淡，甚則苦辛寒矣，不可不細加察焉。燥氣化寒，脅痛嘔吐，法用苦溫，佐以甘辛。"⟩,
      ⟨"WB06B", 1559, "按此證必先由於吐瀉，有脾胃兩傷者、有專傷脾陽者、有專傷胃陽者、有傷及腎陽者，參苓白朮散、四君、六君、異功、補中益氣、理中等湯，皆可選用。虛寒甚者，理中加丁香、肉桂、肉果、訶子之類，因他病傷寒涼藥者，亦同此例。葉案中有陰風入脾絡一條，方在小兒癇痙厥門中，其小兒吐瀉門中，言此證最為詳細。案後華岫云駁俗論最妙，學者不可不靜心體察焉！再參之錢仲陽、薛立齋、李東垣、張景岳諸家，可無餘蘊矣。再按此證最險，最為難治，世之訛傳妄治已久，四海同風，歷有年所，方中行駁之於前，諸君子暢論於後。至今日而其偽風不息，是所望於後之強有力者，悉取其偽書而焚耳。細觀葉案治法之妙，全在見吐瀉時，先防其痙，非於既痙而後設法也。故余前治六淫之痙，亦同此法，所謂上工不治已病治未病。聖人不治已亂治未亂也。"⟩]
    premises := [
      "只在后来确有发作时点的比较模型中，先防须在见吐泻时或之后、发痉之前。未见发作的情形不强补一个时点。",
      "叶案、华岫云及诸家书名是作者的阅读指引，所述批评不另作诊断。寒痉立名、风温痉恢复和燥痉寒化分别归原分题。"]
    result := "见吐泻即防或其后而尚未痉均可满足时序。与发作同时或发作后才采取的处置不符合这里的先防。未证明先防有效或所有吐泻一定发痉。"
    status := .proved
    proofs := [``preventChecked, ``preventModels, ``answers_iff, ``missing_evidence, ``not_after, ``possibilities, ``WB06B.distinguish]
    data := describeAll preventTable },
  { id := "WB06C.fewer"
    question := "吴瑭说六气明而痉必少，能推出以后完全没有痉吗？"
    evidence := [
      ⟨"WB06C", 1572, "按小兒易痙之故，一由於肌膚薄弱，臟腑嫩小，傳變最速；一由於近世不明六氣感人之理，一見外感無論何邪，即與發表。既痙之後，重用苦寒，雖在壯男壯女，二、三十歲，誤汗致痙而死者，何可勝數！小兒薄弱，則更多矣。余於醫學，不敢自信，然留心此證幾三十年，自覺洞徹此理，嘗謂六氣明而痙必少，敢以質之明賢，共商救世之術也。"⟩]
    premises := [
      "少先试作同一总体下例数减少。取任意至少二例的初数，比较降至零和仍余一例两种逻辑可能。",
      "近三十年为作者留心经历，不能代作样本量。没有给出同一总体、观察前后事件数或实际比较。"]
    result := "保持初数相同，后为零和后为一都可减少。故即使接受减少的主张，也不能推出绝无痉。示例数不是临床数据。"
    status := .insufficient
    proofs := [``fewerChecked, ``fewerModels, ``answers_iff, ``missing_evidence, ``still_possible]
    data := describeAll fewerTable }]

end MedicalHarness.Studies.WBPassagesClosing
