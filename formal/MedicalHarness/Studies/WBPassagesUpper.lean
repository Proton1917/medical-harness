import MedicalHarness.Studies.WBMoreLogic
import MedicalHarness.Exceptions

namespace MedicalHarness.Studies.WBPassagesUpper
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.WBCore
open MedicalHarness.Studies.WBMoreLogic MedicalHarness.Evidence

def kindNotesTable : List Path := [
  ⟨90, ["风温"], ["初春厥阴行令风夹温"]⟩,
  ⟨90, ["温热"], ["春末夏初温盛为热"]⟩,
  ⟨90, ["温疫"], ["厉气流行多兼秽浊"]⟩,
  ⟨90, ["温毒"], ["诸温夹毒秽浊太甚"]⟩,
  ⟨90, ["暑温"], ["正夏暑病偏热"]⟩,
  ⟨90, ["湿温"], ["长夏初秋暑病偏湿"]⟩,
  ⟨90, ["秋燥"], ["秋金燥烈之气"]⟩,
  ⟨90, ["冬温"], ["冬反温而阳不潜藏"]⟩,
  ⟨90, ["温疟"], ["阴气先伤又因暑阳气独发"]⟩,
  ⟨98, ["太阴温病","恶风寒"], ["作者解释温自内发风寒从外搏"]⟩,
  ⟨98, ["温热之邪","不恶风寒"], ["作者谓不兼寒风"]⟩,
  ⟨98, ["吴释桂枝汤"], ["桂枝化浊芍药敛液甘草和中姜枣调营卫"]⟩,
  ⟨98, ["桂枝辛温解肌"], ["所期为微汗"]⟩,
  ⟨98, ["吴按所称太阳病"], ["解释为如太阳证"]⟩]

theorem kindNotesChecked : valid kindNotesTable = true := by decide

theorem kindNotesModels (p : Path) (member : p ∈ kindNotesTable) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  checked_row kindNotesChecked p member

open MedicalHarness.Exceptions

def orderedKinds := roster.zip (kindNotesTable.take 9)
def descriptors (m : Mention) :=
  (orderedKinds.filter (fun p => text p.1 == m)).map (fun p => p.2.needs)

theorem joined : orderedKinds.length = 9 ∧
    descriptors .included = [["风温"],["温热"],["温疫"],["冬温"]] ∧
    descriptors .excluded = [["温毒"],["暑温"],["湿温"],["温疟"]] ∧
    descriptors .silent = [["秋燥"]] := by decide

theorem timing (s : Scope) (h : Faithful s) (k : Kind) (yes : text k = .included) :
    ByFourth s .firstOnly k lateHeat .yinqiao ∧ ¬ ByFourth s .both k lateHeat .yinqiao :=
  timing_changes_result h yes


def yinqiaoTable : List Path := [
  ⟨105, ["作者论温病误汗"], ["伤阳之外亦伤阴"]⟩,
  ⟨105, ["汗为心液","心阳受伤"], ["忧神明内乱"]⟩,
  ⟨105, ["本段引伤寒论","尺脉微"], ["里虚禁汗"]⟩,
  ⟨105, ["吴又可达原饮立意"], ["直透膜原使邪速溃"]⟩,
  ⟨105, ["吴瑭评达原饮","藜藿壮实","温疫"], ["容有愈者"]⟩,
  ⟨105, ["吴瑭评达原饮","膏粱纨绔或不甚壮实"], ["称未有不败"]⟩,
  ⟨105, ["达原饮之槟榔"], ["作者列为中下焦药"]⟩,
  ⟨105, ["达原饮之草果"], ["作者归太阴脾经"]⟩,
  ⟨105, ["达原饮之厚朴"], ["作者归中焦"]⟩,
  ⟨105, ["吴瑭评上焦初治"], ["苦温诸味有劫少阴津液之虞"]⟩,
  ⟨105, ["三消饮加大黄芒硝","邪入阳明","气体稍壮"], ["或下而解或战汗而解"]⟩,
  ⟨105, ["三消饮","虚甚"], ["作者列为死征"]⟩,
  ⟨105, ["邪在卫胸营血"], ["质疑妄下"]⟩,
  ⟨105, ["吴瑭引王安道"], ["温暑宜辛凉不宜辛温"]⟩,
  ⟨105, ["吴瑭引张凤逵"], ["暑病首辛凉继甘寒再酸泄酸敛"]⟩,
  ⟨105, ["初起银翘散"], ["去入里黄芩不犯中焦"]⟩,
  ⟨105, ["加银花芥穗"], ["辛凉芳香散热解毒"]⟩,
  ⟨105, ["牛蒡子"], ["辛平润肺解热散结除风利咽"]⟩,
  ⟨105, ["本方立意"], ["预护其虚清肃上焦"]⟩]

theorem yinqiaoChecked : valid yinqiaoTable = true := by decide

theorem yinqiaoModels (p : Path) (member : p ∈ yinqiaoTable) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  checked_row yinqiaoChecked p member

/-- 同时给定方论的三句引用，仍须另立“不藏精”与“精气先虚”的桥接。 -/
structure State where
  stored : Prop
  spring : Prop
  severe : Prop
  death : Prop
  prior : Prop

def Quoted (s : State) :=
  (¬s.stored → s.spring) ∧ (s.stored → ¬s.spring) ∧ (s.spring → s.severe → s.death)

def exampleCase (p : Prop) : State := ⟨False,True,False,False,p⟩

theorem alternate (p : Prop) : Quoted (exampleCase p) :=
  ⟨fun _ => trivial,False.elim,fun _ => id⟩

theorem no_prior :
    (∃ s, Quoted s ∧ s.spring ∧ s.prior) ∧ (∃ s, Quoted s ∧ s.spring ∧ ¬s.prior) :=
  ⟨⟨exampleCase True,alternate _,trivial,trivial⟩,
   ⟨exampleCase False,alternate _,trivial,id⟩⟩

theorem local_link (s : State) (h : Quoted s) (ill : s.spring)
    (link : ¬s.stored → s.prior) : s.prior :=
  link (fun kept => h.2.1 kept ill)


def sweatTable : List Path := [
  ⟨157, ["热甚血燥","误发","不能蒸汗"], ["温邪郁于肌表血分而发斑疹"]⟩,
  ⟨157, ["表疏","误发","汗出不止"], ["误汗亡阳"]⟩,
  ⟨157, ["心阳伤","神明乱","中无所主"], ["神昏"]⟩,
  ⟨157, ["心液伤","心血虚","心阴不能济阳"], ["心阳独亢"]⟩,
  ⟨157, ["心阳独亢","心主言"], ["谵语不休"]⟩,
  ⟨157, ["手太阴温病","不解"], ["吴氏论逆传手厥阴心包"]⟩,
  ⟨166, ["疹为血络中病"], ["芳香透络辛凉解肌甘寒清血"]⟩,
  ⟨166, ["吴氏评托里举斑汤"], ["质疑温燥灼津及升药下竭上厥"]⟩,
  ⟨166, ["作者引前说"], ["痘宜温疹宜凉"]⟩,
  ⟨182, ["紫雪丹诸香"], ["化秽浊或开上下窍"]⟩,
  ⟨182, ["紫雪丹中丹砂"], ["作者以补心通火释坐镇"]⟩,
  ⟨182, ["紫雪丹中硝"], ["作者以用质释泻火散结"]⟩]

theorem sweatChecked : valid sweatTable = true := by decide

theorem sweatModels (p : Path) (member : p ∈ sweatTable) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  checked_row sweatChecked p member

def TwoRoutes (yang fluid cloud speech : Prop) :=
  (yang → cloud) ∧ (fluid → speech)

theorem routes :
    TwoRoutes True False True False ∧ TwoRoutes False True False True ∧
    TwoRoutes True True True True :=
  ⟨⟨id,id⟩,⟨id,id⟩,⟨id,id⟩⟩

theorem both {a b c d : Prop} (h : TwoRoutes a b c d) (one : a) (two : b) :
    c ∧ d := ⟨h.1 one,h.2 two⟩


def substituteTable : List Path := [
  ⟨212, ["本条太阳中暍"], ["可与东垣清暑益气汤"]⟩,
  ⟨213, ["张石顽注","小便已洒然毛耸"], ["阳明本证"]⟩,
  ⟨213, ["吴氏括按","小便已洒然毛耸"], ["似为足太阳膀胱证"]⟩,
  ⟨213, ["发汗后恶寒加重"], ["注文字有伤阳校读"]⟩,
  ⟨213, ["温针后热甚"], ["解释为伤液助火"]⟩,
  ⟨213, ["数下后淋甚"], ["解释为劫阴热陷"]⟩,
  ⟨213, ["吴按","本段未见仲景方"], ["不立方与后世脱简未决"]⟩,
  ⟨213, ["吴按","身重疼痛兼寒湿"], ["不同意沈氏辛凉甘寒说"]⟩,
  ⟨218, ["本条汗不能自出"], ["表实与有汗异"]⟩,
  ⟨218, ["鲜扁豆花"], ["芳香而散兼保肺液"]⟩,
  ⟨218, ["无鲜扁豆花"], ["用鲜扁豆皮"]⟩,
  ⟨218, ["无鲜扁豆花","又无鲜扁豆皮"], ["用生扁豆皮"]⟩,
  ⟨218, ["暑病初起"], ["黄连甘草且不必用改取连翘银花"]⟩,
  ⟨225, ["汗多脉散大","喘喝欲脱"], ["所属生脉散支"]⟩]

theorem substituteChecked : valid substituteTable = true := by decide

theorem substituteModels (p : Path) (member : p ∈ substituteTable) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  checked_row substituteChecked p member

/-- 只编码本文明确写出的两级替代。缺货、在手和未问分开。 -/
def select (flower peel : Option Bool) : Option String :=
  match flower, peel with
  | some true,_ => some "鲜扁豆花"
  | some false,some true => some "鲜扁豆皮"
  | some false,some false => some "生扁豆皮"
  | _,_ => none

theorem hierarchy (f p : Option Bool) :
    select f p = some "生扁豆皮" ↔ f = some false ∧ p = some false := by
  cases f with
  | none => simp [select]
  | some f =>
    cases f
    · cases p with
      | none => decide
      | some v => cases v <;> decide
    · simp [select]

theorem contrast :
    select (some false) none = none ∧
    select (some false) (some true) = some "鲜扁豆皮" ∧
    select (some true) (some false) = some "鲜扁豆花" := by decide


def findings : List Finding := [
  { id := "WB01A.kindNotes"
    question := "九类的随文说明会不会改变第四条按病名划定的适用范围？"
    evidence := [
      ⟨"WB01A", 88, "一、溫病者：有風溫、有溫熱、有溫疫、有溫毒、有暑溫、有濕溫、有秋燥、有冬溫、有溫瘧。"⟩,
      ⟨"WB01A", 90, "風溫者，初春陽氣始開，厥陰行令，風夾溫也。溫熱者，春末夏初，陽氣弛張，溫盛為熱也。溫疫者，厲氣流行，多兼穢濁，家家如是，若役使然也。溫毒者，諸溫夾毒，穢濁太甚也。暑溫者，正夏之時，暑病之偏於熱者也。濕溫者，長夏初秋，濕中生熱，即暑病之偏於濕者也。秋燥者，秋金燥烈之氣也。冬溫者，冬應寒而反溫，陽不潛藏，民病溫也。溫瘧者，陰氣先傷，又因於暑，陽氣獨發也。"⟩,
      ⟨"WB01A", 97, "四、太陰風溫、溫熱、溫疫、冬溫，初起惡風寒者，桂枝湯主之；但熱不惡寒而渴者，辛涼平劑銀翹散主之。溫毒、暑溫、濕溫、溫瘧，不在此例。"⟩,
      ⟨"WB01A", 98, "按仲景《傷寒論》原文，太陽病（謂如太陽證，即上文頭痛身熱惡風自汗也），但惡熱不惡寒而渴者，名曰溫病，桂枝湯主之。蓋溫病忌汗，最喜解肌，桂枝本為解肌，且桂枝芳香化濁，芍藥收陰斂液，甘草敗毒和中、薑、棗調和營衛，溫病初起，原可用之。此處卻變易前法，惡風寒者主以桂枝，不惡風寒主以辛涼者，非敢擅違古訓也。仲景所云不惡風寒者，非全不惡風寒也，其先亦惡風寒，迨既熱之後，乃不惡風寒耳，古文簡、質，且對太陽中風熱時亦惡風寒言之，故不暇詳耳。蓋寒水之病，冬氣也，非辛溫春夏之氣，不足以解之，雖曰溫病，既惡風寒，明是溫自內發，風寒從外搏，成內熱外寒之證，故仍舊用桂枝辛溫解肌法，俾得微汗，而寒熱之邪皆解矣。溫熱之邪，春夏氣也，不惡風寒，則不兼寒風可知，此非辛涼秋金之氣，不足以解之。桂枝辛溫，以之治溫，是以火濟火也，故改從內經「風淫於內、治以辛涼、佐以苦甘」法。"⟩]
    premises := [
      "解释行按第一条病名次序挂接既有九类，与第四条逐名核对。多兼不读成必兼，未加按季节反推唯一病类的规则。",
      "第九十七行补足句末标点。第九十八行仲景原文等为吴按的转引与解释，解肌、微汗、发汗不作同义替换。"]
    result := "九组解释与原名次序相合。第四条仍为四入、四出、秋燥未提。明列范围内，晚见但热不恶寒而渴的例子仍随初起管辖范围改变。"
    status := .proved
    proofs := [``kindNotesChecked, ``kindNotesModels, ``answers_iff, ``missing_evidence, ``joined, ``timing, ``all_nine, ``excluded_cannot_trigger]
    data := describeAll kindNotesTable },
  { id := "WB01A.yinqiao"
    question := "银翘散方论能否单由藏精者春不病温推出凡病温者精气先虚？"
    evidence := [
      ⟨"WB00B", 31, "三、《金匱真言論》曰：夫精者身之本也，故藏於精者，春不病溫。"⟩,
      ⟨"WB00B", 32, "《易》曰：履霜堅冰至，聖人恆示戒於早，必謹於微。記曰：凡事豫則立。經曰：上工不治已病治未病，聖人不治已亂治未亂。此一節當與月令參看，與上條冬傷於寒互看，蓋謂冬傷寒則春病溫，惟藏精者足以避之。故《素問》首章《上古天真論》，即言男女陰精之所以生，所以長，所以枯之理；次章緊椄《四氣調神大論》，示人春養生以為夏奉長之地，夏養長以為秋奉收之地，秋養收以為冬奉藏之地，冬養藏以為春奉生之地。蓋能藏精者一切病患皆可卻，豈獨溫病為然哉！《金匱》謂五臟元真通暢，人即安和是也。何喻氏不明此理，將冬傷於寒作一大扇文字，將不藏精又作一大扇文字，將不藏精而傷於寒，又總作一大扇文字，勉強割裂《傷寒論》原文以實之，未免有過慮則鑿之弊。不藏精三字須活看，不專主房勞說，一切人事之能搖動其精者皆是，即冬日天氣應寒而陽不潛藏，如春日之發泄，甚至桃李反花之類亦是。"⟩,
      ⟨"WB00C", 79, "十八、《玉板論要》曰：病溫虛甚死。"⟩,
      ⟨"WB01A", 105, "方論按溫病忌汗，汗之不惟不解，反生他患。蓋病在手經，徒傷足太陽無益；病自口鼻吸受而生，徒發其表亦無益也。且汗為心液，心陽受傷，必有神明內亂，譫語癲狂、內閉外脫之變。再，誤汗雖曰傷陽，汗乃五液之一，未始不傷陰也。《傷寒論》曰：「尺脈微者為裡虛，禁汗，」其義可見。其曰傷陽者，特舉其傷之重者而言之耳。溫病最善傷陰，用藥又復傷陰，豈非為賊立幟乎？此古來用傷寒法治溫病之大錯也。至若吳又可開首立一達原飲，其意以為直透膜原，使邪速潰，其方施於藜藿壯實人之溫疫病，容有愈者，芳香闢穢之功也；若施於膏粱紈絝及不甚壯實人，未有不敗者。蓋其方中首用檳榔、草果、厚朴為君：夫檳榔，子之堅者也，諸子皆降，檳榔苦辛而溫，體重而堅，由中走下，直達肛門，中下焦藥也。草果亦子也，其氣臭烈大熱，其味苦，太陰脾經之劫藥也；厚朴苦溫，亦中焦藥也，豈有上焦溫病，首用中下焦苦溫雄烈劫奪之品，先劫少陰津液之理！知母、黃芩，亦皆中焦苦燥里藥，豈可用乎？況又有溫邪遊溢三陽之說，而有三陽經之羌活、葛根、柴胡加法，是仍以傷寒之法雜之，全不知溫病治法，後人止謂其不分三焦，猶淺說也。其三消飲加入大黃、芒硝，惟邪入陽明，氣體稍壯者，幸得以下而解，或戰汗而解，然往往成弱證，虛甚者則死矣。況邪有在衛者，在胸中者，在營者，入血者，妄用下法，其害可勝言耶？豈視人與鐵石一般，並非氣血生成者哉？究其始意，原以矯世醫以傷寒法治病溫之弊，頗能正陶氏之失，奈學未精純，未足為法。至喻氏、張氏多以傷寒三陰經法治溫病，其說亦非，以世醫從之者少。而宗又可者多，故不深辨耳。本方謹遵內經「風淫於內，治以辛涼，佐以苦甘；熱淫於內，治以鹹寒，佐以甘苦」之訓（王安道《溯洄集》，亦有溫暑當用辛涼不當用辛溫之論，謂仲景之書，為即病之傷寒而設，並未嘗為不即病之溫暑而設。張鳳逵集治暑方，亦有暑病首用辛涼，繼用甘寒，再用酸泄酸斂，不必用下之論。皆先得我心者）。又宗喻嘉言芳香逐穢之說，用東垣清心涼膈散，辛涼苦甘。病初起，且去入里之黃芩，勿犯中焦；加銀花辛涼，芥穗芳香，散熱解毒；牛蒡子辛平潤肺，解熱散結，除風利咽；皆手太陰藥也。合而論之，經謂「冬不藏精，春必溫病」又謂「藏於精者，春不病溫」又謂「病溫虛甚死」，可見病溫者，精氣先虛。此方之妙，預護其虛，純然清肅上焦，不犯中下，無開門揖盜之弊，有輕以去實之能，用之得法，自然奏效，此葉氏立法，所以迥出諸家也。"⟩]
    premises := [
      "三句引文限同人同一冬春。试将不藏精、藏精按互否处理。病温虚甚死另保留虚甚条件。",
      "精气先虚与未藏精先不合并。另试仅本段由未藏精到精气先虚的单向桥接。诸家方论与作者评价分别登记。"]
    result := "即使同为春温，三个引文也容许先虚与不先虚两种模型。可推出未藏精，加入单向桥接才可推出先虚。更未给出从春温推广到任意季节的前提。"
    status := .insufficient
    proofs := [``yinqiaoChecked, ``yinqiaoModels, ``answers_iff, ``missing_evidence, ``alternate, ``no_prior, ``local_link]
    data := describeAll yinqiaoTable },
  { id := "WB01C.sweat"
    question := "误汗后神昏、谵语的解释能否只取一条伤心路径便合并推出？"
    evidence := [
      ⟨"WB01C", 156, "十六、太陰溫病，不可發汗，發汗而汗不出者，必發斑疹，汗出過多者，必神昏譫語。發斑者，化斑湯主之；發疹者，銀翹散去豆豉，加細生地、丹皮、大青葉，倍元參主之。禁升麻、柴胡、當歸、防風、羌活、白芷、葛根、三春柳。神昏譫語者，清宮湯主之，牛黃丸、紫雪丹、局方至寶丹亦主之。"⟩,
      ⟨"WB01C", 157, "溫病忌汗者，病由口鼻而入，邪不在足太陽之表，故不得傷太陽經也。時醫不知而誤發之，若其人熱甚血燥，不能蒸汗，溫邪鬱於肌表血分，故必發斑疹也。若其表疏，一發而汗出不止，汗為心液，誤汗亡陽，心陽傷而神明亂，中無所主，故神昏。心液傷而心血虛，心以陰為體，心陰不能濟陽，則心陽獨亢，心主言，故譫語不休也。且手經逆傳，世罕知之，手太陰病不解，本有必傳手厥陰心包之理，況又傷其氣血乎！"⟩,
      ⟨"WB01C", 166, "按：吳又可有托裡舉斑湯，不言疹者，混斑疹為一氣也。考溫病中發疹者，十之七、八。發斑者十之二、三。蓋斑乃純赤，或大片，為肌肉之病，故主以化斑湯，專治肌肉；疹系紅點高起，麻、瘄、痧皆一類，系血絡中病，故主以芳香透絡，辛涼解肌，甘寒清血也。其托裡舉斑湯方中用歸、升、柴、芷、穿山甲，皆溫燥之品，豈不畏其灼津液乎？且前人有痘宜溫、疹宜涼之論，實屬確見。況溫疹更甚於小兒之風熱疹乎！其用升、柴，取其升發之義，不知溫病多見於春夏發生之候，天地之氣，有升無降，豈用再以升藥升之乎？且經謂「冬藏精者，春不病溫」，是溫病之人，下焦精氣久已不固，安庸再升其少陽之氣，使下竭上厥乎！經謂「無實實，無虛虛，必先歲氣，無伐天和」，可不知耶？後人皆尤而效之，實不讀經文之過也。"⟩,
      ⟨"WB01C", 182, "〔方論〕諸石利水火而通下竅。磁石、元參補肝腎之陰，而上濟君火。犀角、羚羊瀉心、膽之火。甘草和諸藥而敗毒，且緩肝急。諸藥皆降，獨用一味升麻，蓋欲降先升也。諸香化穢濁，或開上竅，或開下竅，使神明不致坐困於濁邪而終不克復其明也。丹砂色赤，補心而通心火，內含汞而補心體，為坐鎮之用。諸藥用氣，硝獨用質者，以其水滷結成，性峻而易消，瀉火而散結也。"⟩]
    premises := [
      "仅抽取第十六条注文解释，把心阳受伤神明内乱一链和心液受伤阴不济阳一链分别作为完整前件。未加原条汗出过多的直接判断。",
      "斑与疹的部位、吴又可处方及吴瑭对升药的批评各有语境。方论的药性说只记作者意见。"]
    result := "只给第一链可有神昏无谵语，只给第二链可有谵语无神昏。两链都给时可合取。这一对照不撤销原条汗出过多的直接规则。"
    status := .proved
    proofs := [``sweatChecked, ``sweatModels, ``answers_iff, ``missing_evidence, ``routes, ``both]
    data := describeAll sweatTable },
  { id := "WB01D.substitute"
    question := "新加香薷饮无鲜扁豆花时，能直接跳到生扁豆皮吗？"
    evidence := [
      ⟨"WB01D", 212, "二三、《金匱》謂太陽中暍，發熱惡寒，身重而疼痛，其脈弦細芤遲，小便已，灑然毛聳，手足逆冷，小有勞，身即熱，口開前板齒燥，若發其汗，則惡寒甚，加溫針，則發熱甚，數下，則淋甚，可與東垣清暑益氣湯。"⟩,
      ⟨"WB01D", 213, "張石頑注：謂太陽中暍，發熱惡寒身重而疼痛，此因暑而傷風露之邪，手太陽標證也。手太陽小腸屬火，上應心包，二經皆能制金爍肺，肺受火刑，所以發熱惡寒似足太陽證。其脈或見弦細，或見芤遲，小便已，灑然毛聳，此熱傷肺胃之氣，陽明本證也（愚按：小便已，灑然毛聳，似乎非陽明證，乃足太陽膀胱證也。蓋膀胱主水，火邪太甚而制金，則寒水來為金母復仇也。所謂五行之極，反兼勝已之化）。發汗則惡寒甚者，氣虛重奪（當作傷）其津（當作陽）也。溫針則發熱甚者，重傷經中之液，轉助時火。肄虐於外也。數下之則淋甚者，劫其在裡之陰，熱勢乘機內陷也。此段經文，本無方治，東垣特立清暑益氣湯，足補仲景之未逮，愚按：此言太過。仲景當日，必有不可立方之故，或曾立方而後世脫簡，皆未可知，豈東垣能立而仲景反不能立乎？但細按此證，恰可與清暑益氣湯，曰可者，僅可而有所未盡之詞，尚望遇是證者，臨時斟酌盡善。至沈目南《金匱要略注》，謂當用辛涼甘寒，實於此證不合。蓋身重疼痛，證兼寒濕也。即目南自注，謂發熱惡寒身重疼痛，其脈弦細芤遲，內暑而兼陰濕之變也。豈有陰濕而用甘寒柔以濟柔之理？既曰陰濕，豈辛涼所能勝任！不待辯而自明。"⟩,
      ⟨"WB01D", 218, "證如上條，指形似傷寒，右脈洪大，左手反小，面赤口渴而言。但以汗不能自出，表實為異，故用香薷飲發暑邪之表也。按香薷辛溫芳香，能由肺之經而達其絡。鮮扁豆花，凡花皆散，取其芳香而散，且保肺液，以花易豆者，惡其呆滯也，夏日所生之物，多能解暑，惟扁豆花為最，如無花時，用鮮扁豆皮，若再無此，用生扁豆皮。厚朴苦溫，能泄食滿，厚朴皮也，雖走中焦，究竟肺主皮毛，以皮從皮，不為治上犯中。若黃連甘草，純然里藥，暑病初起，且不必用，恐引邪深入，故易以連翹、銀花，取其辛涼達肺經之表，純從外走，不必走中也。"⟩,
      ⟨"WB01D", 225, "二六、手太陰暑溫，或已經發汗，或未發汗，而汗不止，煩渴而喘，脈洪大有力者，白虎湯主之；脈洪大而芤者，白虎加人參湯主之；身重者，濕也，白虎加蒼朮湯主之；汗多脈散大，喘喝欲脫者，生脈散主之。"⟩]
    premises := [
      "再无此回指紧邻的鲜扁豆皮。鲜花、鲜皮、生皮分别保留原词。未知不当成缺货。",
      "第二十三条清暑益气汤依据本书可与，吴按说临时斟酌。张注、吴按和沈氏意见不合并。第二十六条末尾只补足生脉散后的主之，不另立方。"]
    result := "在本段替代顺序下，明示两项皆无才到生扁豆皮。只知无花，鲜皮未明时没有足够依据。仲景是否另有佚方仍未决。"
    status := .proved
    proofs := [``substituteChecked, ``substituteModels, ``answers_iff, ``missing_evidence, ``hierarchy, ``contrast]
    data := describeAll substituteTable }]

end MedicalHarness.Studies.WBPassagesUpper
