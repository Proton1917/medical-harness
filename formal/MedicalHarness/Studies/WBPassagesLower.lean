import MedicalHarness.Studies.WBMoreLogic
import MedicalHarness.Studies.WBMoreRecipes3
import MedicalHarness.Studies.WB03B
import MedicalHarness.Studies.WB03C
import MedicalHarness.Studies.WB03D
import MedicalHarness.Studies.WB03E

namespace MedicalHarness.Studies.WBPassagesLower
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.WBCore
open MedicalHarness.Studies.WBMoreLogic MedicalHarness.Evidence

def preparationTable : List Path := [
  ⟨991, ["生地","鲜而未晒干"], ["甘凉、可煮或取汁"]⟩,
  ⟨991, ["干地黄","晒干"], ["甘平"]⟩,
  ⟨991, ["熟地","酒砂仁制","九蒸九晒"], ["甘温"]⟩,
  ⟨991, ["当时称干地黄为生地"], ["吴氏明确反对"]⟩,
  ⟨997, ["下后便溏频数","一甲煎"], ["牡蛎存阴涩大便清余热"]⟩]

theorem preparationChecked : valid preparationTable = true := by decide

theorem preparationModels (p : Path) (member : p ∈ preparationTable) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  checked_row preparationChecked p member

def traditional := [("生地","甘凉"),("干地黄","甘平"),("熟地","甘温")]

def collapse (label : String) := if label == "干地黄" then "生地" else label

theorem distinct_labels :
    (traditional.map Prod.fst).Nodup ∧ ¬(traditional.map (collapse ∘ Prod.fst)).Nodup ∧
    "乾地黃" ∈ WBMoreCore.names WBMoreRecipes3.form03A[0] ∧
    WBMoreCore.names WBMoreRecipes3.form03A[1] = ["生牡蠣"] := by decide

theorem ambiguity (taste : String → String)
    (fresh : taste (collapse "生地") = "甘凉") (dry : taste (collapse "干地黄") = "甘平") :
    False := by
  have bad : "甘凉" = "甘平" := fresh.symm.trans dry
  exact (by decide : "甘凉" ≠ "甘平") bad


def priorityTable : List Path := [
  ⟨1036, ["痉厥神昏","舌蹇烦躁"], ["统称厥阴证仍分手足"]⟩,
  ⟨1036, ["上焦厥阴证"], ["清邪为主、清后继存阴"]⟩,
  ⟨1036, ["下焦厥阴证"], ["存阴为主"]⟩,
  ⟨1036, ["下焦厥阴证","邪尚有余"], ["存阴之前先搜邪"]⟩,
  ⟨1036, ["手少阴证未罢"], ["举寸脉大口气重颧赤白睛赤热壮为例"]⟩]

theorem priorityChecked : valid priorityTable = true := by decide

theorem priorityModels (p : Path) (member : p ∈ priorityTable) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  checked_row priorityChecked p member

def MainYin (remaining : Prop) (search nourish : Nat) := remaining → search < nourish

theorem priority :
    MainYin True 1 2 ∧ MainYin False 2 1 ∧
    ∀ x y, MainYin True x y → ¬y < x :=
  ⟨fun _ => by decide,False.elim,fun _ _ h => Nat.lt_asymm (h trivial)⟩


def throatTable : List Path := [
  ⟨1064, ["柯氏说","少阴下利"], ["下焦虚"]⟩,
  ⟨1064, ["柯氏说","咽痛胸满心烦"], ["肾火不藏循经上走"]⟩,
  ⟨1064, ["火不交肾","水不上承心"], ["未济"]⟩,
  ⟨1064, ["猪肤汤","猪肤"], ["除上浮之虚火"]⟩,
  ⟨1064, ["猪肤汤","白蜜白粉"], ["泻心润肺和脾"]⟩,
  ⟨1077, ["王晋三说","少阴水亏","咽生疮声不出"], ["论苦酒汤"]⟩,
  ⟨1077, ["王晋三说","半夏","鸡子清"], ["利窍通声"]⟩,
  ⟨1077, ["王晋三说","苦酒"], ["摄入阴分劫涎敛疮"]⟩]

theorem throatChecked : valid throatTable = true := by decide

theorem throatModels (p : Path) (member : p ∈ throatTable) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  checked_row throatChecked p member

theorem same_region :
    answers WB03C.paths[10] ["温病少阴","咽痛"] = [] ∧
    answers WB03C.paths[13] ["温病入少阴","咽中伤","声不出"] = [] ∧
    answers WB03C.paths[10] WB03C.paths[10].needs ≠ [] ∧
    answers WB03C.paths[13] WB03C.paths[13].needs ≠ [] := by decide


def fiveMethodsTable : List Path := [
  ⟨1100, ["第一法","经水适断","寒热"], ["小柴胡提少阳邪"]⟩,
  ⟨1100, ["第二法","伤寒发热","经水适来","昼明夜剧","谵语见鬼"], ["戒犯胃气及上二焦"]⟩,
  ⟨1100, ["第三法","中风寒热","经水适来","七八日脉迟身凉","胸胁满","谵语"], ["急刺期门"]⟩,
  ⟨1100, ["第四法","阳明病","下血谵语","但头汗出"], ["亦刺期门"]⟩,
  ⟨1100, ["第五法","痰潮上脘","昏冒不知"], ["先化痰后除热"]⟩,
  ⟨1100, ["热甚血瘀"], ["桃仁承气及山甲归尾之属"]⟩,
  ⟨1100, ["血舍空而热"], ["犀角地黄汤加丹参木通之属"]⟩,
  ⟨1100, ["表邪未尽","兼表证"], ["可借温通为使"]⟩,
  ⟨1100, ["血结胸"], ["桂枝红花汤参海蛤桃仁"]⟩,
  ⟨1100, ["昏狂甚"], ["牛黄膏调清气化结之煎"]⟩,
  ⟨1100, ["述叶案","气血燔蒸"], ["玉女煎两解"]⟩,
  ⟨1100, ["述叶案","热甚阴伤"], ["复脉育阴养气"]⟩]

theorem fiveMethodsChecked : valid fiveMethodsTable = true := by decide

theorem fiveMethodsModels (p : Path) (member : p ∈ fiveMethodsTable) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  checked_row fiveMethodsChecked p member

def methods := fiveMethodsTable.take 5

theorem separate_methods :
    methods.length = 5 ∧ (methods.map Path.needs).Nodup ∧
    methods.map (fun p => methods.flatMap (answers · p.needs)) =
      [["小柴胡提少阳邪"],["戒犯胃气及上二焦"],["急刺期门"],["亦刺期门"],["先化痰后除热"]] := by decide

theorem phlegm_first (a b : Nat) (h : a < b) : ¬ b < a := Nat.lt_asymm h


def convalescenceTable : List Path := [
  ⟨1123, ["吴又可所说","病后与其调理不善"], ["莫若静以待动"]⟩,
  ⟨1123, ["吴瑭按","初治得法","解后无余邪","未受大伤"], ["饮食调理足矣"]⟩,
  ⟨1123, ["初病重","误表攻燥凉","气血受损"], ["外感或变内伤"]⟩,
  ⟨1123, ["病后","余邪药伤"], ["退杀气"]⟩,
  ⟨1123, ["病后","护先后天"], ["迎生气"]⟩,
  ⟨1123, ["温病后调理"], ["常以养阴为主、坚硬浓厚不可骤进"]⟩,
  ⟨1123, ["热退","阳素虚而露旧亏"], ["不可固执养阴"]⟩,
  ⟨1123, ["阳素虚或凉药误伤"], ["建中半夏桂枝为变法"]⟩]

theorem convalescenceChecked : valid convalescenceTable = true := by decide

theorem convalescenceModels (p : Path) (member : p ∈ convalescenceTable) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  checked_row convalescenceChecked p member

theorem food_after :
    answers convalescenceTable[1] ["吴瑭按","初治得法","解后无余邪"] = [] ∧
    answers convalescenceTable[1] convalescenceTable[1].needs = ["饮食调理足矣"] ∧
    answers convalescenceTable[6] ["热退","阳素虚而露旧亏"] = ["不可固执养阴"] := by decide

theorem diet_not_none {diet drug : Prop} (d : diet) (_ : ¬drug) :
    ¬(¬diet ∧ ¬drug) := fun n => n.1 d


def newDrinkTable : List Path := [
  ⟨1141, ["晋三王氏解释来复丹"], ["元精石硫黄寒热相配"]⟩,
  ⟨1141, ["方论灵脂"], ["引经入肝内走厥阴外达少阳"]⟩,
  ⟨1141, ["方论桔红青皮"], ["以利气为纳气之先"]⟩,
  ⟨1149, ["所引水在肝","里水久积"], ["论十枣峻法"]⟩,
  ⟨1149, ["时令之邪","里水新搏","根不固"], ["不必用十枣之峻"]⟩,
  ⟨1149, ["香附旋覆"], ["通肝络逐胁下饮"]⟩,
  ⟨1149, ["注称苏子杏仁"], ["降肺气化饮"]⟩,
  ⟨1149, ["广皮半夏"], ["消痰饮"]⟩,
  ⟨1149, ["茯苓薏仁"], ["开太阳阖阳明"]⟩,
  ⟨1149, ["前治不合","水无出路","久居胁下"], ["议控涎丹缓攻"]⟩]

theorem newDrinkChecked : valid newDrinkTable = true := by decide

theorem newDrinkModels (p : Path) (member : p ∈ newDrinkTable) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  checked_row newDrinkChecked p member

theorem duration_matters :
    answers newDrinkTable[3] newDrinkTable[4].needs = [] ∧
    answers newDrinkTable[9] newDrinkTable[4].needs = [] ∧
    answers newDrinkTable[9] ["水无出路","久居胁下"] = [] ∧
    answers newDrinkTable[9] newDrinkTable[9].needs ≠ [] := by decide

theorem absent_apricot :
    "蘇子霜" ∈ WBMoreCore.names WBMoreRecipes3.form03E[4] ∧
    "杏仁" ∉ WBMoreCore.names WBMoreRecipes3.form03E[4] := by decide


def findings : List Finding := [
  { id := "WB03A.preparation"
    question := "本段把干地黄叫作生地的俗称，能保留作者对制法与性味的三分吗？"
    evidence := [
      ⟨"WB03A", 990, "炙甘草（六錢）　乾地黃（六錢）"⟩,
      ⟨"WB03A", 991, "按地黃三種用法：生地者，鮮地黃未曬乾者也，可入藥煮用，可取汁用，其性甘涼，上中焦用以退熱存津；乾地黃者，乃生地曬乾，已為丙火煉過，去其寒涼之性，本草稱其甘平；熟地制以酒與砂仁，九蒸九曬而成，是又以丙火、丁火合煉之也，故其性甘溫。奈何今人悉以乾地黃為生地，北人並不知世有生地，僉謂乾地黃為生地，而曰寒涼，指鹿為馬，不可不辨。"⟩,
      ⟨"WB03A", 992, "生白芍（六錢）　麥冬（不去心，五錢）　阿膠（三錢）　麻仁（三錢，按柯韻伯謂：舊傳麻仁者誤，當系棗仁。彼從心悸動三字中看出傳寫之誤，不為無見，今治溫熱，有取於麻仁甘益氣，潤去燥，故仍從麻仁）"⟩,
      ⟨"WB03A", 997, "下後法當數日不大便，今反溏而頻數，非其人真陽素虛，即下之不得其道，有亡陰之慮。若以復脈滑潤，是以存陰之品，反為瀉陰之用。故以牡蠣一味，單用則力大，即能存陰，又澀大便，且清在裡之餘熱，一物而三用之。"⟩,
      ⟨"WB03A", 998, "一甲煎（鹹寒兼澀法）"⟩,
      ⟨"WB03A", 999, "生牡蠣（二兩，碾細）"⟩]
    premises := [
      "按本段限定，生地指未晒干，干地黄指晒干，熟地另有制法。另试把干地黄统一写作生地并强求每名只有一个性味。",
      "一甲煎一物三用指一项主列与三种解释，未从作用数增加药味数。"]
    result := "三种原名的对应相容。并名后生地与干地黄共用一键，若仍要求一名一性味，就必须把甘凉与甘平相等，产生冲突。加减复脉汤药行原字为“乾地黃”。"
    status := .conflict
    proofs := [``preparationChecked, ``preparationModels, ``answers_iff, ``missing_evidence, ``distinct_labels, ``ambiguity]
    data := describeAll preparationTable },
  { id := "WB03B.priority"
    question := "下焦以存阴为主是否意味着存阴永远排在搜邪之前？"
    evidence := [
      ⟨"WB03B", 1035, "十八、痙厥神昏，舌短，煩躁，手少陰證未罷者，先與牛黃紫雪輩，開竅搜邪；再與復脈湯存陰，三甲潛陽，臨證細參，勿致倒亂。"⟩,
      ⟨"WB03B", 1036, "痙厥神昏，舌蹇煩躁，統而言之為厥陰證。然有手經足經之分，在上焦以清邪為主，清邪之後必繼以存陰；在下焦以存陰為主，存陰之先，若邪尚有餘，必先以搜邪。手少陰證未罷，如寸脈大，口氣重，顴赤，白睛赤，熱壯之類。"⟩]
    premises := [
      "为主记录治法重心。先、继记录顺序。邪尚有余是下焦先搜邪的独立条件。未给该条件时只表示此句不定先后。",
      "如字之后只作例举，不设寸脉、口气、颧色、眼色等全部同时具备。"]
    result := "下焦存阴为主与先搜邪后存阴可以同真。若尚有余邪，把存阴提前反而违反本段先后约束。未见余邪不能据此单句另立反向次序。"
    status := .refuted
    proofs := [``priorityChecked, ``priorityModels, ``answers_iff, ``missing_evidence, ``priority, ``WB03B.stages]
    data := describeAll priorityTable },
  { id := "WB03C.throat"
    question := "猪肤汤与苦酒汤的注文都说少阴，是否可以只凭咽部症候通用？"
    evidence := [
      ⟨"WB03C", 1063, "二十四、溫病少陰下利，咽痛胸滿心煩者，豬膚湯主之。"⟩,
      ⟨"WB03C", 1064, "此《傷寒論》原文。按溫病熱入少陰，逼液下走，自利咽痛，亦復不少，故採錄於此。柯氏云：少陰下利，下焦虛矣。少陰脈循喉嚨，其支者出絡心，注胸中，咽痛胸滿心煩者，腎火不藏，循經而上走於陽分也；陽並於上，陰並於下，火不下交於腎，水不上承於心，此未濟之象。豬為水畜而津液在膚，用其膚以除上浮之虛火，佐白蜜、白粉之甘，瀉心潤肺而和脾，滋化源，培母氣，水升火降，上熱自除，而下利自止矣。"⟩,
      ⟨"WB03C", 1066, "豬膚（一斤，用白皮從內刮去肥，令如紙薄）"⟩,
      ⟨"WB03C", 1067, "上一味，以水一斗，煮取五升，去渣，加白蜜一升，白米粉五合，熬香，和令相得。"⟩,
      ⟨"WB03C", 1076, "二十六、溫病入少陰，嘔而咽中傷，生瘡不能語，聲不出者，苦酒湯主之。"⟩,
      ⟨"WB03C", 1077, "王氏晉三云：苦酒湯治少陰水虧不能上濟君火，而咽生瘡聲不出者。瘡者，疳也。半夏之辛滑，佐以雞子清之甘潤，有利竅通聲之功，無燥津涸液之慮；然半夏之功能，全賴苦酒，攝入陰分，劫涎斂瘡，即陰火沸騰，亦可因苦酒而降矣，故以為名。"⟩,
      ⟨"WB03C", 1079, "半夏（制，二錢）　雞子（一枚，去黃，納上苦酒雞子殼中）"⟩]
    premises := [
      "沿用第二十四、二十六条原有条件。猪肤汤柯氏说与苦酒汤王氏说不混作仲景原文。白粉沿用释文，方后实际写白米粉。"]
    result := "即便保留少阴，单给咽痛不能满足猪肤汤支，只给咽中伤与声不出也未满足苦酒汤支。两支各有满足全部前提的实例。"
    status := .proved
    proofs := [``throatChecked, ``throatModels, ``answers_iff, ``missing_evidence, ``same_region, ``WB03C.trials]
    data := describeAll throatTable },
  { id := "WB03D.fiveMethods"
    question := "邵新甫所述血室五法是否都在用小柴胡汤？"
    evidence := [
      ⟨"WB03D", 1086, "二十八、熱入血室，醫與兩清氣血，邪去其半，脈數，餘邪不解者，護陽和陰湯主之。"⟩,
      ⟨"WB03D", 1091, "二十九、熱入血室，邪去八、九，右脈虛數，暮微寒熱者，加減復脈湯，仍用參主之。"⟩,
      ⟨"WB03D", 1095, "三十、熱病經水適至，十餘日不解，舌萎飲冷，心煩熱，神氣忽清忽亂，脈右長左沉，瘀熱在裡也，加減桃仁承氣湯主之。"⟩,
      ⟨"WB03D", 1100, "按邵新甫云：考熱入血室，《金匱》有五法：第一條主小柴胡，因寒熱而用，雖經水適斷，急提少陽之邪，勿令下陷為最。第二條傷寒發熱，經水適來，已現晝明夜劇，譫語見鬼，恐人認陽明實證，故有無犯胃氣及上二焦之戒。第三條中風寒熱，經水適來，七、八日脈遲身涼，胸脅滿如結胸狀，譫語者，顯無表證，全露熱入血室之候，自當急刺期門，使人知針力比藥力尤捷。第四條陽明病下血譫語，但頭汗出，亦為熱入血室，亦刺期門，汗出而愈。第五條明其一證而有別因為害，如痰潮上脘，昏冒不知，當先化其痰，後除其熱。仲景教人當知變通，故不厭推廣其義，乃今人一遇是證，不辨熱入之輕重，血室之盈虧，遽與小柴胡湯，貽害必多。要之熱甚而血瘀者，與桃仁承氣及山甲、歸尾之屬；血舍空而熱者用犀角地黃湯，加丹參、木通之屬；表邪未盡而表證仍兼者，不妨借溫通為使；血結胸，有桂枝紅花湯，參入海蛤、桃仁之治；昏狂甚，進牛黃膏，調入清氣化結之煎。再觀葉案中有兩解氣血燔蒸之玉女煎法；熱甚陰傷，有育陰養氣之復脈法；又有護陰滌熱之緩攻法。先聖後賢，其治條分縷析，學者審證定方，慎毋拘乎柴胡一法也。"⟩]
    premises := [
      "五法限本段所引邵氏之分法，不作为校定《金匮》条次的依据。经水适断与适来分开，第三与第四虽同指期门，取证不同。",
      "另举热甚血瘀、血舍空而热与叶案，不加入前五法的数目。引用结束处无清楚引号，后段只按本段所述。"]
    result := "五法各自给齐最小证据时分别引出不同文句，只有第一法明言小柴胡。第五法有先后次序。仅凭热入血室不自动援引第一法。"
    status := .proved
    proofs := [``fiveMethodsChecked, ``fiveMethodsModels, ``answers_iff, ``missing_evidence, ``separate_methods, ``phlegm_first, ``WB03D.progression]
    data := describeAll fiveMethodsTable },
  { id := "WB03D.convalescence"
    question := "吴又可静以待动与吴瑭食养足矣，是否都允许一概不调理？"
    evidence := [
      ⟨"WB03D", 1101, "三十一、溫病愈後，嗽稀痰而不咳，徹夜不寐者，半夏湯主之。"⟩,
      ⟨"WB03D", 1111, "三十三、溫病解後，脈遲，身涼如水，冷汗自出者，桂枝湯主之。"⟩,
      ⟨"WB03D", 1114, "三十四、溫病愈後，面色萎黃，舌淡，不欲飲水，脈遲而弦，不食者，小建中湯主之。"⟩,
      ⟨"WB03D", 1119, "三十五、溫病愈後，或一月，至一年，面微赤，脈數，暮熱，常思飲不欲食者，五汁飲主之，牛乳飲亦主之。病後肌膚枯燥，小便溺管痛，或微燥咳，或不思食，皆胃陰虛也，與益胃、五汁輩。"⟩,
      ⟨"WB03D", 1123, "按吳又可云：病後與其調理不善，莫若靜以待動。是不知要領之言也。夫病後調理，較易於治病，豈有能治病，反不能調理之理乎！但病後調理，不輕於治病，若其治病之初，未曾犯逆，處處得法，輕者三、五日而解，重者七、八日而解，解後無餘邪，病者未受大傷，原可不必以藥調理，但以飲食調理足矣，經所謂食養盡之是也。若病之始受既重，醫者又有誤表、誤攻、誤燥，誤涼之弊，遺殃於病者之氣血，將見外感變而為內傷矣。全賴醫者善補其過（謂未犯他醫之逆；或其人陽素虛，陰素虧；或前因邪氣太盛，故劑不得不重；或本虛邪不能張，須隨清隨補之類）而補人之過（謂已犯前醫之治逆），退殺氣（謂餘邪或藥傷）；迎生氣（或養胃陰，或護胃陽，或填腎陰，或兼固腎陽，以迎其先後天之生氣），活人於萬全，豈得聽之而已哉！萬一變生不測，推委於病者之家，能不愧於心乎！至調理大要，溫病後一以養陰為主。飲食之堅硬濃厚者，不可驟進。間有陽氣素虛之體質，熱病一退，即露舊虧，又不可固執養陰之說，而滅其陽火。故本論中焦篇列益胃、增液、清燥等湯，下焦篇列復脈、三甲、五汁等復陰之法，乃熱病調理之常理也；下焦篇又列建中、半夏、桂枝數法，以為陽氣素虛，或誤傷涼藥之用，乃其變也。經所謂：「有者求之，無者求之，微者責之，盛者責之」，全賴司其任者，心誠求之也。"⟩]
    premises := [
      "吴又可的话是有调理不善这一比较对象的引述。可不必以药与完全不调理分开。初治得法、无余邪、未受大伤均保留。",
      "轻三五日重七八日仅随原叙述，不设无条件期限。下焦恢复期原有各方另核其适用条件。"]
    result := "无余邪本身不足以进入食养足矣一支。即使不再用药，仍可有饮食调理。阳素虚有反例，不能把常以养阴读成无例外。"
    status := .proved
    proofs := [``convalescenceChecked, ``convalescenceModels, ``answers_iff, ``missing_evidence, ``food_after, ``diet_not_none, ``WB03D.not_initial]
    data := describeAll convalescenceTable },
  { id := "WB03E.newDrink"
    question := "胁下新搏、久积与前治不合后久居，能否只据同一部位推出同一治法？"
    evidence := [
      ⟨"WB03E", 1141, "〔方論〕晉三王氏云：《易》言一陽來復於下，在人則為少陽生氣所出之臟。病上盛下虛，則陽氣去，生氣竭，此丹能復陽於下，故曰來復。元精石乃鹽滷至陰之精，硫黃乃純陽石火之精，寒熱相配，陰陽互濟，有扶危拯逆之功，硝石化硫為水，亦可佐元、硫以降逆；靈脂引經入肝最速，能引石性內走厥陰，外達少陽，以交陰陽之樞紐；使以桔紅、青皮者，納氣必先利氣，用以為肝膽之嚮導也。"⟩,
      ⟨"WB03E", 1148, "四十一、伏暑、濕溫脅痛，或咳，或不咳，無寒，但潮熱，或竟寒熱如瘧狀，不可誤認柴胡證，香附旋覆花湯主之；久不解者，間用控涎丹。"⟩,
      ⟨"WB03E", 1149, "按伏暑、濕溫，積留支飲，懸於脅下，而成脅痛之證甚多，即《金匱》水在肝而用十棗之證。彼因里水久積，非峻敗不可；此因時令之邪，與里水新搏，其根不固，不必用十棗之太峻，只以香附、旋覆，善通肝絡而逐脅下之飲，蘇子，杏仁，降肺氣而化飲，所謂建金以平木；廣皮、半夏消痰飲之正，茯苓、薏仁，開太陽而闔陽明，所謂治水者必實土，中流漲者開支河之法也。用之得當，不過三、五日自愈。其或前醫不識病因，不合治法，致使水無出路，久居脅下，恐成懸飲內痛之證，為患非輕，雖不必用十棗之峻，然不能出其範圍，故改用陳無擇之控涎丹，緩攻其飲。"⟩,
      ⟨"WB03E", 1150, "香附旋覆花湯方（苦辛淡合芳香開絡法）"⟩,
      ⟨"WB03E", 1151, "生香附（三錢）　旋覆花（絹包，三錢）　蘇子霜（三錢）　廣皮（二錢）　半夏（五錢）　茯苓塊（三錢）　薏仁（五錢）"⟩]
    premises := [
      "十枣是所引里水久积例。新搏与久居分别取证。久不解间用控涎丹另按第四十一条。此处只检验注文展开的那一种经过。",
      "来复丹王氏方论与香附旋覆花汤按语分开，方义提及不等于方内实列。"]
    result := "新搏最低条件不足以触发久积及前治不合两支。缓攻解释要保留该条所述的前治经过，不能从同一部位补足。按语提苏子、杏仁，本地及 CM069 的药行均列苏子霜而不列杏仁。按语不增补药表。"
    status := .proved
    proofs := [``newDrinkChecked, ``newDrinkModels, ``answers_iff, ``missing_evidence, ``duration_matters, ``WB03E.duration, ``absent_apricot]
    data := describeAll newDrinkTable }]

end MedicalHarness.Studies.WBPassagesLower
