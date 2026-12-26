import MedicalHarness.Studies.WBMoreLogic
import MedicalHarness.Studies.WB00B
import MedicalHarness.Studies.WB00C

namespace MedicalHarness.Studies.WBPassagesOrigin
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.WBCore
open MedicalHarness.Studies.WBMoreLogic MedicalHarness.Evidence

def principlesTable : List Path := [
  ⟨10, ["伤寒"], ["以仲景为祖并可参考诸家注述"]⟩,
  ⟨10, ["温病"], ["于辨似处究心"]⟩,
  ⟨11, ["吴评王安道"], ["论未详立法未备"]⟩,
  ⟨11, ["吴评吴又可"], ["单论温病而立论立法未纯"]⟩,
  ⟨11, ["吴评叶天士"], ["持论平和而医案多属南方"]⟩,
  ⟨16, ["两书合参"], ["作者主张横看纵看互补但所述不及内伤"]⟩,
  ⟨18, ["不兼湿","愈后胃阳不复"], ["间可少用刚"]⟩,
  ⟨18, ["兼湿","湿退热存"], ["论用柔"]⟩,
  ⟨21, ["选方次序"], ["识证在知法前、知法在择方前"]⟩,
  ⟨21, ["同法"], ["允许方异"]⟩,
  ⟨21, ["方似同"], ["仍可法异"]⟩,
  ⟨22, ["为学立规矩"], ["反对门户偏执、盼后学补遗"]⟩]

theorem principlesChecked : valid principlesTable = true := by decide

theorem principlesModels (p : Path) (member : p ∈ principlesTable) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  checked_row principlesChecked p member

/-- 两个方、两种法。所同为法，不给同法强加唯一方名。 -/
def Unique (uses : Nat → Nat → Prop) :=
  ∀ f p q, uses f p → uses f q → p = q

def many (f p : Nat) := (f = 0 ∧ p ≤ 1) ∨ (f = 1 ∧ p = 2)

theorem same_method :
    many 0 0 ∧ many 0 1 ∧ many 1 2 ∧ ¬Unique many :=
  ⟨.inl ⟨rfl,by decide⟩,.inl ⟨rfl,by decide⟩,.inr ⟨rfl,rfl⟩,
   fun u => Nat.zero_ne_one (u 0 0 1 (.inl ⟨rfl,by decide⟩) (.inl ⟨rfl,by decide⟩))⟩

theorem stage_order {signs method prescription : Nat}
    (sm : signs < method) (mp : method < prescription) :
    signs < prescription ∧ ¬ prescription < signs :=
  ⟨Nat.lt_trans sm mp, Nat.lt_asymm (Nat.lt_trans sm mp)⟩


def measureTable : List Path := [
  ⟨17, ["书中方量"], ["大概而须临证斟酌"]⟩,
  ⟨17, ["病重药轻"], ["作者警告不愈而生疑"]⟩,
  ⟨17, ["病轻药重"], ["作者警告伤及无辜"]⟩,
  ⟨17, ["古人攻伐剂"], ["每用多备少服"]⟩,
  ⟨17, ["拘于约方"], ["以甘草三五分为批评之例"]⟩,
  ⟨17, ["小儿痘证","逐日递增大黄"], ["吴氏举咬牙寒战灰白塌陷为戒"]⟩,
  ⟨17, ["引经大毒"], ["十衰其六"]⟩,
  ⟨17, ["引经中毒"], ["十衰其七"]⟩,
  ⟨17, ["引经小毒"], ["十衰其八"]⟩,
  ⟨17, ["引经无毒"], ["十衰其九"]⟩,
  ⟨17, ["既达所述程度"], ["食养尽之、勿使过剂"]⟩]

theorem measureChecked : valid measureTable = true := by decide

theorem measureModels (p : Path) (member : p ∈ measureTable) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  checked_row measureChecked p member

def progress := [6,7,8,9]
def Course (bound reduced amount : Nat) := bound ∈ progress ∧ reduced = bound ∧ 0 < amount

theorem ordered : progress.Pairwise (· < ·) ∧ progress.map (10 - ·) = [4,3,2,1] := by decide

theorem free_amount (n : Nat) (h : n ∈ progress) :
    ∃ a b, Course n n a ∧ Course n n b ∧ a ≠ b :=
  ⟨1,2,⟨h,rfl,by decide⟩,⟨h,rfl,by decide⟩,by decide⟩


def climateTable : List Path := [
  ⟨26, ["子午之岁","五之气"], ["引文称其病温"]⟩,
  ⟨26, ["己亥之岁","终之气"], ["引文称其病温厉"]⟩,
  ⟨27, ["时和岁稔","天气以宁","民气以和"], ["虽当盛之岁亦微"]⟩,
  ⟨27, ["凶荒兵火后"], ["虽应微之岁亦盛"]⟩,
  ⟨30, ["吴评张景岳"], ["以伤寒化热混温病为伤寒"]⟩,
  ⟨30, ["吴评喻嘉言"], ["以初春多寒误认伤寒为温病"]⟩,
  ⟨30, ["吴评吴又可"], ["因兵荒多疫非议冬伤春温"]⟩,
  ⟨30, ["吴瑭论常"], ["伏气及司天时令现行之气"]⟩,
  ⟨30, ["吴瑭论变"], ["非时而有其气如戾气"]⟩,
  ⟨32, ["冬养藏"], ["为春奉生之地"]⟩,
  ⟨32, ["吴释不藏精"], ["不专指房劳"]⟩,
  ⟨32, ["人事摇动其精"], ["吴释不藏精之例"]⟩,
  ⟨32, ["冬应寒而阳不潜藏"], ["吴释另含天时之例"]⟩]

theorem climateChecked : valid climateTable = true := by decide

theorem climateModels (p : Path) (member : p ∈ climateTable) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  checked_row climateChecked p member

def SeasonCase (forecast peaceful war actual : Bool) :=
  (forecast = true → peaceful = true → actual = false) ∧
  (forecast = false → war = true → actual = true)

theorem reversals : SeasonCase true true false false ∧ SeasonCase false false true true ∧
    ¬ (∀ f p w a, SeasonCase f p w a → f = a) := by
  have quiet : SeasonCase true true false false := by simp [SeasonCase]
  exact ⟨quiet,by simp [SeasonCase],fun eq => Bool.noConfusion (eq _ _ _ _ quiet)⟩

theorem outside_labor :
    answers climateTable[12] ["冬应寒而阳不潜藏"] ≠ [] ∧
    "房劳" ∉ climateTable[12].needs := by decide


def needlingTable : List Path := [
  ⟨42, ["热病七八日","脉微小","溲血口干","脉代"], ["引文另列一日死"]⟩,
  ⟨42, ["得汗后","脉躁喘复热","喘甚"], ["另记死征"]⟩,
  ⟨42, ["本段后候","三日不汗"], ["引文称四日死"]⟩,
  ⟨42, ["未曾汗"], ["勿腠刺"]⟩,
  ⟨44, ["阳脉躁甚","尚留正气","救阴得法"], ["括注容有活者"]⟩,
  ⟨44, ["阴阳俱静"], ["括注谓正无捍邪之意"]⟩,
  ⟨57, ["汗不出","颧赤"], ["邪盛不得解"]⟩,
  ⟨57, ["泄","腹满甚"], ["脾阴病重"]⟩,
  ⟨57, ["目不明"], ["精散气脱"]⟩,
  ⟨57, ["老人或婴儿","热","腹满"], ["不必至于满甚"]⟩,
  ⟨57, ["呕"], ["下文解释正阳衰"]⟩,
  ⟨57, ["下血"], ["解释阴阳两伤"]⟩,
  ⟨57, ["舌本烂","热退"], ["犹可生"]⟩,
  ⟨57, ["舌本烂","热仍不止"], ["故曰死"]⟩,
  ⟨57, ["咳而衄","汗出邪泄"], ["可生"]⟩,
  ⟨57, ["髓热"], ["邪深至肾"]⟩,
  ⟨57, ["热而痉"], ["邪深至肝"]⟩,
  ⟨57, ["太阳脉色荣颧骨"], ["解释为两太阳交处"]⟩,
  ⟨57, ["少阳脉色荣颊前"], ["解释为两少阳交处"]⟩,
  ⟨57, ["少阳与少阴争见"], ["二火相炽、死期不出三日"]⟩]

theorem needlingChecked : valid needlingTable = true := by decide

theorem needlingModels (p : Path) (member : p ∈ needlingTable) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  checked_row needlingChecked p member

theorem no_degree :
    answers WB00B.paths[33] ["热病","老人或婴儿","热","腹满"] = ["不可刺"] ∧
    answers WB00B.paths[31] ["热病","泄","腹满"] = [] ∧
    answers WB00B.paths[31] ["热病","泄","腹满甚"] = ["不可刺"] := by decide

theorem separate_outcomes :
    (∃ ban live : Bool → Prop, (∀ i, ban i) ∧ (∃ i, live i) ∧ (∃ i, ¬live i)) ∧
    ¬ (∀ b l : Bool → Prop, (∀ i, b i) → (∃ i, l i) → ∀ i, b i → ¬ l i) := by
  exact ⟨⟨fun _ => True,(· = true),fun _ => trivial,⟨true,rfl⟩,⟨false,by decide⟩⟩,
    fun k => k (fun _ => True) (fun _ => True) (fun _ => trivial)
      ⟨true,trivial⟩ true trivial trivial⟩


def recurrenceTable : List Path := [
  ⟨59, ["汗后脉仍躁盛"], ["引热论作死征"]⟩,
  ⟨59, ["狂言"], ["解释为失志"]⟩,
  ⟨59, ["失志"], ["所引判断为死"]⟩,
  ⟨74, ["热甚","强食之"], ["热有所遗"]⟩,
  ⟨74, ["病有遗"], ["视虚实调逆从"]⟩,
  ⟨82, ["脉动躁","兼涩"], ["解释为气有余而血不足、痹"]⟩]

theorem recurrenceChecked : valid recurrenceTable = true := by decide

theorem recurrenceModels (p : Path) (member : p ∈ recurrenceTable) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  checked_row recurrenceChecked p member

theorem after_food :
    answers WB00C.paths[19] ["病热少愈","食肉"] = ["复"] ∧
    answers WB00C.paths[20] ["病热少愈","食肉"] = [] ∧
    answers WB00C.paths[20] ["病热少愈","多食"] = ["遗"] ∧
    answers WB00C.paths[19] ["病热少愈","多食"] = [] ∧
    answers WB00C.paths[19] ["病热少愈","食肉","多食"] = ["复"] ∧
    answers WB00C.paths[20] ["病热少愈","食肉","多食"] = ["遗"] := by decide


def findings : List Finding := [
  { id := "WB00A.principles"
    question := "先知治法是否意味着治法唯一决定方名？"
    evidence := [
      ⟨"WB00A", 10, "一、是書雖為溫病而設，實可羽翼傷寒。若真能識得傷寒，斷不致疑麻桂之法不可用；若真能識得溫病，斷不致以辛溫治傷寒之法治溫病。傷寒自以仲景為祖，參考諸家註述可也；溫病當於是書中之辨似處究心焉。"⟩,
      ⟨"WB00A", 11, "一、晉唐以來諸名家，其識見學問工夫，未易窺測，瑭豈敢輕率毀謗乎？奈溫病一症，諸賢悉未能透過此關，多所彌縫補救，皆未得其本真，心雖疑慮，未敢直斷明確，其故皆由不能脫卻《傷寒論》去藍本。其心以為推戴仲景，不知反晦仲景之法，至王安道始能脫卻傷寒，辯證溫病，惜其論之未詳，立法未備；吳又可力為卸卻傷寒，單論溫病，惜其立論不精，立法不純，又不可從。惟葉天士持論平和，立法精細，然葉氏吳人，所治多南方證，又立論甚簡，但有醫案，散見於雜症之中，人多忽之而不深究。瑭故厲取諸賢精妙，考之《內經》，參以心得，為是編之作，諸賢如木工鑽眼已至九分，瑭特透此一分作圓滿會耳，非敢謂高過前賢也。至於駁證處，不得不下直言，恐誤來學，《禮》云：事師無犯無隱，瑭謹遵之。"⟩,
      ⟨"WB00A", 16, "一、《傷寒論》六經，由表入裏，由淺及深，須橫看；《本論》論三焦，由上及下，亦由淺入深，須豎看，與《傷寒論》為對待文字，有一縱一橫之妙，學者誠能合二書而細心體察，自無難識之證，雖不及內傷，而萬病診法，實不出此一縱一橫之外。"⟩,
      ⟨"WB00A", 18, "一、此書須前後互參，徃徃義詳於前，而畧於後，詳於後而略於前。再則法有定而病無定；如溫病之不兼濕者，忌剛喜柔，愈後胃陽不復，或因前醫過用苦寒，致傷胃陽，亦間有少用剛者。溫病之兼濕者，忌柔喜剛，濕退熱存之際，烏得不用柔哉？全在臨證者，善察病情，毫無差忒也。"⟩,
      ⟨"WB00A", 21, "一、古人有方即有法，故取㩗自如，無投不利。後世之失，一失於測證無方，識證不真，再失於有方無法。本論於各方條下，必註明係用《內經》何法，俾學者知先識證而後有治病之法，先知有治病之法而後擇用何方。有法同而方異者，有方似同而法異者，稍有不真，即不見效，不可不詳察也。"⟩,
      ⟨"WB00A", 22, "一、大匠誨人，必以規矩，學者亦必以規矩。是書有鑒於唐宋以來，人自為規，而不合乎大中至正之規，以致後學宗張者非劉，宗朱者非李，未識醫道之全體，故遠追《玉函經》，補前人之未備，尤必詳立規矩，使學者有階可升至神明變化，出乎規矩之外，而仍不離乎規矩之中，所謂從心所欲不踰矩，是所望於後之達士賢人，補其不逮，誠不敢自謂盡善又盡美也。"⟩]
    premises := [
      "先后用三个时点，法同方异按同法有两个不同方的存在句解释。方似同限于相似，不把它作为相同方名。",
      "凡例中诸家评价、推尊仲景、九分一分的木工比喻和立规矩的自述均归吴瑭，未用来判定历史功过。"]
    result := "识证先于择方与同法多方相容。给定同法异方的见证已能反驳一法一方。湿退热存属后续阶段，不能只据先前兼湿延续原限制。"
    status := .refuted
    proofs := [``principlesChecked, ``principlesModels, ``answers_iff, ``missing_evidence, ``same_method, ``stage_order]
    data := describeAll principlesTable },
  { id := "WB00A.measure"
    question := "十衰其六至九是在规定方中药量吗？"
    evidence := [
      ⟨"WB00A", 17, "一、方中所定分量，宜多宜少，不過大概而已，尚須臨證者自行斟酌。蓋藥必中病而後可，病重藥輕，見病不愈，反生疑惑。若病輕藥重，傷及無辜，又係醫者之大戒。夫古人治病，胸有定見，目無全牛，故於攻伐之劑，每用多備少服法。於調補之劑，病輕者日再服，重者日三服，甚則日三夜一服。後人治病，多係捉風補影，往往病東藥西，敗事甚多。因拘於約方之說，每用藥多者二、三錢，少則三、五分為率，遂成痼疾。吾見大江南北，用甘草必三五分。夫甘草之性最為和平，有國老之稱，坐鎮有餘，施為不足；設不假之以重權，烏能為功？即此一端，殊属可笑。醫並甘草而不能用，尚望其用他藥哉？不能用甘草之醫，尚足以言醫哉？又見北方兒科於小兒痘症，自一二朝，用大黃，日加一、二錢，甚至三、五錢，加至十三四朝，成數兩之多，其勢必咬牙寒戰，灰白塌陷，猶曰「此毒未淨也，仍須下之」，有是理乎？經曰：「大毒治病，十衰其六；中毒治病，十衰其七，小毒治病，十衰其八；無毒治病，十衰其九」。食養盡之，勿使過劑。醫者全在善測病情，宜多宜少，胸有確見，然後依經訓約之，庶無過差也。"⟩]
    premises := [
      "把十衰其几暂按病势十份中已衰的份数，方中用量另设正整数变量。没有补入剂量与病势的换算。",
      "甘草用量和儿科痘证逐日加药是作者批评的例子。十份是本段的文本模型，不能当作疗效统计。"]
    result := "依引文顺序，十份中所余依次为四、三、二、一。任一给定程度都能配两个不同的量值，故单凭引文不能确定方量。"
    status := .insufficient
    proofs := [``measureChecked, ``measureModels, ``answers_iff, ``missing_evidence, ``ordered, ``free_amount]
    data := Json.obj [("readings",describeAll measureTable),("reduced",.array (progress.map Json.num)),("remaining",.array (progress.map fun n => .num (10-n)))] },
  { id := "WB00B.climate"
    question := "按语能否只凭岁气预期判定温病必盛或必微？"
    evidence := [
      ⟨"WB00B", 26, "一、《六元正紀大論》曰：辰戌之歲，初之氣，民厲溫病。卯酉之歲，二之氣，厲大至，民善暴死，終之氣，其病溫。寅申之歲，初之氣，溫病乃起。丑未之歲，二之氣，溫厲大行，遠近咸若。子午之歲，五之氣，其病溫。己亥之歲，終之氣，其病溫厲。"⟩,
      ⟨"WB00B", 27, "敘氣運，原溫病之始也。每歲之溫，有早暮微盛不等，司天在泉，主氣客氣，相加臨而然也。細考《素問》注自知，茲不多贅。按吳又可謂溫病非傷寒，溫病多而傷寒少，甚通。謂非其時而有其氣，未免有顧此失彼之誚。蓋時和歲稔，天氣以寧，民氣以和，雖當盛之歲亦微；至於凶荒兵火之後，雖應微之歲亦盛，理數自然之道，無足怪者。"⟩,
      ⟨"WB00B", 30, "細考宋元以來諸名家，皆不知溫病傷寒之辨。如龐安常之《卒病論》，朱肱之《活人書》，韓祇和之《微旨》，王實之《證治》，劉守真之《傷寒醫鑒》、《傷寒直格》，張子和之《傷寒心鏡》等書，非以治傷寒之法治溫病，即將溫暑認作傷寒，而疑麻桂之法不可用，遂別立防風通聖、雙解通聖、九味羌活等湯，甚至於辛溫藥中加苦寒，王安道《溯洄集》中辨之最詳，茲不再辯。論溫病之最詳者，莫過張景岳、吳又可、喻嘉言三家。時醫所宗者，三家為多，請略陳之：按張景岳、喻嘉言皆著講寒字，並未理會本文上有「故曰」二字，上文有「重陰必陽、重陽必陰」二句，張氏立論出方，悉與傷寒混，謂溫病即傷寒，襲前人之舊，全無實得，固無足論。喻氏立論，雖有分析，中篇亦混入傷寒少陰、厥陰證，出方亦不能外辛溫發表、辛熱溫裏，為害實甚。以苦心力學之士，尚不免智者千慮之失，尚何怪後人之無從取法，隨手殺人哉！甚矣學問之難也！吳又可實能識得寒溫二字，所見之證，實無取乎辛溫辛熱甘溫，又不明伏氣為病之理，以為何者為即病之傷寒，何者為不即病待春而發之溫病，遂直斷溫熱之原非風寒所中，不責己之不明，反責經言之謬。瑭推原三子之偏，各自有說：張氏混引經文，將論傷寒之文，引證溫熱，以傷寒化熱之後，經亦稱熱病故也，張氏不能分析，遂將溫病認作傷寒。喻氏立論，開口言春溫，當初春之際，所見之病，多有寒證，遂將傷寒認作溫病。吳氏當崇禎凶荒兵火之際，滿眼溫疫，遂直闢經文「冬傷於寒、春必病溫」之文。蓋皆各執己見，不能融會貫通也。瑭按伏氣為病，如春溫、冬咳、溫瘧，《內經》已明言之矣。亦有不因伏氣，乃司天時令現行之氣，如前列《六元正紀》所云是也。此二者，皆理數之常者也。更有非其時而有其氣，如又可所云戾氣，間亦有之，乃其變也。惟在司命者善察其常變而補救之。"⟩,
      ⟨"WB00B", 32, "《易》曰：履霜堅冰至，聖人恆示戒於早，必謹於微。記曰：凡事豫則立。經曰：上工不治已病治未病，聖人不治已亂治未亂。此一節當與月令參看，與上條冬傷於寒互看，蓋謂冬傷寒則春病溫，惟藏精者足以避之。故《素問》首章《上古天真論》，即言男女陰精之所以生，所以長，所以枯之理；次章緊椄《四氣調神大論》，示人春養生以為夏奉長之地，夏養長以為秋奉收之地，秋養收以為冬奉藏之地，冬養藏以為春奉生之地。蓋能藏精者一切病患皆可卻，豈獨溫病為然哉！《金匱》謂五臟元真通暢，人即安和是也。何喻氏不明此理，將冬傷於寒作一大扇文字，將不藏精又作一大扇文字，將不藏精而傷於寒，又總作一大扇文字，勉強割裂《傷寒論》原文以實之，未免有過慮則鑿之弊。不藏精三字須活看，不專主房勞說，一切人事之能搖動其精者皆是，即冬日天氣應寒而陽不潛藏，如春日之發泄，甚至桃李反花之類亦是。"⟩]
    premises := [
      "盛微预期与实际分设两个布尔量，时和岁稔包括本句天气宁、民气和的合并情形。两句虽字各给一个反向实例，不取充要关系。",
      "岁气沿用原字己亥。第三条以《易》、记、经引出预防之意，四时奉养与天时不藏分层。藏精避春温的读法沿用 WB00B，不将其扩为所有病皆避免。"]
    result := "应盛而微、应微而盛都相容，预期不能决定实际。吴瑭所举天时例也未要求房劳。诸家批评记录说话人，未校定被引诸书的原意。"
    status := .refuted
    proofs := [``climateChecked, ``climateModels, ``answers_iff, ``missing_evidence, ``reversals, ``outside_labor, ``WB00B.compatible]
    data := describeAll climateTable },
  { id := "WB00B.needling"
    question := "老人、婴儿的腹满是否也须达到腹满甚？九禁能否一律推出绝无可生者？"
    evidence := [
      ⟨"WB00B", 42, "八、《熱病篇》曰：熱病三日，而氣口靜人迎躁者，取之諸陽五十九刺，以瀉其熱而出其汗，實其陰以補其不足者。身熱甚，陰陽皆靜者，勿刺也；其可刺者，急取之，不汗出則泄。所謂勿刺者，有死徵也。熱病七日八日動喘而弦者，急刺之，汗且自出，淺刺手大指間。熱病七日八日脈微小，病者溲血，口中乾，一日半而死，脈代者一日死。熱病已得汗出而脈尚躁，喘，且復熱，勿刺膚，喘甚者死。熱病七日八日脈不躁，躁不散數，後三日中有汗，三日不汗四日死；未曾汗者，勿腠刺之。"⟩,
      ⟨"WB00B", 44, "熱病已得汗而脈尚躁盛，此陰脈之極也，死；其得汗而脈靜者，生。熱病者，脈尚躁盛而不得汗者，此陽脈之極也，死（陽脈之極，雖云死徵，較前陰陽俱靜有差，此證猶可大劑急急救陰，亦有活者。蓋已得汗而陽脈躁甚，邪強正弱，正尚能與邪爭，若留得一分正氣，便有一分生理，只在留之得法耳。至陰陽俱靜，邪氣深入下焦陰分，正無捍邪之意，直聽邪之所為，不死何待）。脈盛躁，得汗靜者生。"⟩,
      ⟨"WB00B", 45, "熱病不可刺者有九：一曰汗不出，大顴發赤，噦者死。二曰泄而腹滿甚者死。三曰目不明，熱不已者死。四曰老人嬰兒，熱而腹滿者死。五曰汗大出，嘔。下血者死。六曰舌本爛，熱不已者死。七曰咳而衄汗不出，出不至足者死。八曰髓熱者死。九曰熱而痙者死，腰折、瘛瘲、齒噤齘也。凡此九者不可刺也。"⟩,
      ⟨"WB00B", 57, "汗不出而顴赤，邪盛不得解也；噦，脾陰病也。陰陽齊病，治陽礙陰，治陰礙陽，故曰死也。泄而腹滿甚，脾陰病重也，亦系陰陽皆病。目不明，精散而氣脫也。經曰：精散視岐，又曰氣脫者目不明。熱猶未已，仍鑠其精而傷其氣，不死得乎！老人嬰兒，一則孤陽已衰，一則稚陽未足，既得溫熱之陽病，又加腹滿之陰病，不必至於滿甚，而已有死道焉。汗不出為邪陽盛，嘔為正陽衰；下血者，熱邪深入不得外出，必逼迫陰絡之血下注，亦為陰陽兩傷也。舌本爛，腎脈膽脈心脈皆循喉嚨系舌本，陽邪深入，則一陰一陽之火結於血分，腎水不得上濟，熱退猶可生，熱仍不止，故曰死也。咳而衄，邪閉肺絡，上行清道，汗出邪泄可生，不然則化源絕矣。髓熱者，邪入至深至於腎部也。熱而痙，邪入至深至於肝部也。以上九條，雖皆不可刺，後文亦間立治法，亦有可生者。太陽之脈色榮顴骨為熱病者，按手太陽之脈，由目內眥斜絡於顴，而與足太陽交，是顴者兩太陽交處也，太陽屬水，水受火沸，故色榮赤為熱病也；與厥陰脈爭見，厥陰，木也，水受火之反克，金不來生木反生火，水無容足之地，故死速也。少陽之脈色榮頰前為熱病者，按手少陽之脈，出耳前，過客主人前（足少陽穴），交頰至目銳眥而交足少陽，是頰前兩少陽交處也，少陽屬相火，火色現於二經交會之處，故為熱病也；與少陰脈爭見，少陰屬君火，二火相熾，水難為受，故亦不出三日而死也。"⟩]
    premises := [
      "复用 WB00B 九禁表。第二禁泄而腹满甚，第四禁老幼热而腹满。两者不相互补条件。",
      "禁刺为规范，生死为另一个判断。可生指原文容许，未解释为必生。脉代承七八日支，脉不躁或虽躁不散数分列。第五禁刺原引与校读分开，见 X16。"]
    result := "老幼支有只给腹满而不加甚的见证，泄支不足。即使给所有对象禁刺，也容有可生者。从禁刺推广到无一可生会排斥按语明留的情形。"
    status := .refuted
    proofs := [``needlingChecked, ``needlingModels, ``answers_iff, ``missing_evidence, ``no_degree, ``separate_outcomes, ``WB00B.nine]
    data := describeAll needlingTable },
  { id := "WB00C.recurrence"
    question := "少愈后食肉与多食的后果能互换吗？"
    evidence := [
      ⟨"WB00C", 59, "人所以汗出者，皆生於穀，穀生於精。今邪氣交爭於骨肉而得汗者，是邪卻而精勝也。精勝則當能食而不復熱。復熱者，邪氣也，汗者，精氣也。今汗出而輒復熱者，邪氣勝也；不能食者，精無俾也；病而留者，其壽可立而傾也。且夫《熱論》曰：汗出而脈尚躁盛者死。今脈不與汗相應，此不勝其病也，其死明矣。狂言者，是失志，失志者死。今見三死，不見一生，雖愈必死也。"⟩,
      ⟨"WB00C", 74, "十六、《熱論篇》：帝曰：熱病已愈，時有所遺者，何也？岐伯曰：諸遺者，熱甚而強食之，故有所遺也。若此者，皆病已衰而熱有所藏，因其穀氣相薄，兩熱相合，故有所遺也。帝曰：治遺奈何？岐伯曰：視其虛實，調其逆從，可使必已也。帝曰：病熱當何禁之？岐伯曰：病熱少愈，食肉則復，多食則遺，此其禁也。"⟩,
      ⟨"WB00C", 82, "呼吸俱三動，是六、七至脈矣，而氣象又急躁，若尺部肌肉熱，則為病溫。蓋溫病必傷金水二臟之津液，尺之脈屬腎，尺之穴屬肺也，此處肌肉熱，故知為病溫。其不熱而脈兼滑者，則為病風，風之傷人也，陽光受之，尺為陰，故不熱也。如脈動躁而兼澀，是氣有餘而血不足，病則為痹矣。"⟩]
    premises := [
      "复用原病篇第十六条问答表，复与遗分开。第九条引文中的三死为叙事判断，不由此计为三名死者。第十九条保留兼涩这一项。"]
    result := "少愈后食肉和多食各有独立依据。只给其中一项时不能替另一项，二者若兼见则两条依据可并存。"
    status := .proved
    proofs := [``recurrenceChecked, ``recurrenceModels, ``answers_iff, ``missing_evidence, ``after_food, ``WB00C.trials]
    data := describeAll recurrenceTable }]

end MedicalHarness.Studies.WBPassagesOrigin
