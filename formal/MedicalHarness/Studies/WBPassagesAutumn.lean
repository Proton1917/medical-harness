import MedicalHarness.Studies.WBMoreLogic
import MedicalHarness.Studies.WBMoreRecipes1
import MedicalHarness.Studies.WB01F

namespace MedicalHarness.Studies.WBPassagesAutumn
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.WBCore
open MedicalHarness.Studies.WBMoreLogic MedicalHarness.Evidence

def choiceTable : List Path := [
  ⟨296, ["本条湿温","长夏深秋冬日"], ["同法、三仁汤"]⟩,
  ⟨302, ["经络湿温","误作伤寒而汗"], ["作者视为邪入心包经过"]⟩,
  ⟨302, ["清宫汤本支"], ["银花赤豆清湿中热"]⟩,
  ⟨302, ["至宝丹"], ["去秽浊复神明"]⟩,
  ⟨302, ["本条心包支","无至宝"], ["以紫雪代之"]⟩,
  ⟨327, ["寒湿表阳经络证"], ["姜附温中白术燥温桂枝通行表阳"]⟩]

theorem choiceChecked : valid choiceTable = true := by decide

theorem choiceModels (p : Path) (member : p ∈ choiceTable) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  checked_row choiceChecked p member

def between (available : Option Bool) :=
  if available == some false then ["紫雪丹"] else if available == some true then ["至宝丹"] else []

theorem first_available :
    answers WB01F.paths[5] WB01F.paths[5].needs =
      ["清宫汤去莲心麦冬加银花赤小豆皮送至宝丹","同方送紫雪丹"] ∧
    between (some true) = ["至宝丹"] ∧ between (some false) = ["紫雪丹"] ∧ between none = [] := by decide

theorem substitution (v : Option Bool) (h : "紫雪丹" ∈ between v) : v = some false := by
  cases v with
  | none => contradiction
  | some b => cases b <;> first | rfl | simp [between] at h


def assistantTable : List Path := [
  ⟨335, ["但热不寒"], ["阴气先伤、阳气独发"]⟩,
  ⟨335, ["白虎加桂枝汤中白虎"], ["保肺清金泻阳明热"]⟩,
  ⟨335, ["白虎加桂枝汤中桂枝"], ["领邪外出作向导"]⟩,
  ⟨335, ["本条奇偶复方解释"], ["引奇治不治则偶治之"]⟩]

theorem assistantChecked : valid assistantTable = true := by decide

theorem assistantModels (p : Path) (member : p ∈ assistantTable) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  checked_row assistantChecked p member

open MedicalHarness.Studies.WBMoreCore

theorem guide :
    (names WBMoreRecipes1.form01G[0]).length = 5 ∧
    (names WBMoreRecipes1.form01G[0]).count "桂枝木" = 1 ∧
    "知母" ∈ names WBMoreRecipes1.form01G[0] ∧
    "桂枝" ∉ names WBMoreRecipes1.form01G[0] := by decide


def omittedDrugsTable : List Path := [
  ⟨377, ["喻氏论清燥救肺汤"], ["大约以胃气为主"]⟩,
  ⟨377, ["喻氏论天门冬"], ["虽能保肺而苦滞恐伤胃阻痰故不用"]⟩,
  ⟨377, ["喻氏论知母"], ["能滋肾水清肺金亦以苦不用"]⟩,
  ⟨377, ["喻氏批评古今治喘"], ["鲜能切中肺燥"]⟩,
  ⟨377, ["喻氏论秋燥"], ["提出脱误说"]⟩]

theorem omittedDrugsChecked : valid omittedDrugsTable = true := by decide

theorem omittedDrugsModels (p : Path) (member : p ∈ omittedDrugsTable) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  checked_row omittedDrugsChecked p member

def discussed := ["天門冬","知母"]
theorem not_in_recipe :
    discussed.all (fun name => !(names WBMoreRecipes1.form01H[3]).contains name) = true ∧
    "麥冬" ∈ names WBMoreRecipes1.form01H[3] := by decide

theorem different_roles (x : String) (h : x ∈ discussed) :
    x ∉ names WBMoreRecipes1.form01H[3] := by
  simpa using List.all_eq_true.mp not_in_recipe.1 x h


def victoryTable : List Path := [
  ⟨384, ["吴氏回顾前三焦秋燥"], ["原列复气标气"]⟩,
  ⟨384, ["吴氏述喻氏"], ["甘润微寒"]⟩,
  ⟨384, ["吴氏述叶氏"], ["辛凉甘润"]⟩,
  ⟨384, ["吴举寒胜气正化本病"], ["麻桂姜附"]⟩,
  ⟨384, ["吴举寒复气对化标病"], ["白虎承气"]⟩,
  ⟨385, ["沈氏论外感燥令"], ["秋分以后小雪以前、清凉次寒"]⟩,
  ⟨385, ["沈氏论清燥救肺汤","火热刑金肺气受热"], ["宜"]⟩,
  ⟨385, ["沈氏论清燥救肺汤","外感凉燥"], ["以凉投凉反剧"]⟩,
  ⟨385, ["沈氏论燥淫所胜"], ["苦温辛温解表异于冬寒"]⟩,
  ⟨385, ["沈氏据阴阳分治"], ["风热火为阳、湿燥寒为阴而药有异"]⟩,
  ⟨386, ["吴氏回应沈说","胜气"], ["不取清燥救肺汤"]⟩,
  ⟨386, ["吴氏回应沈说","复气"], ["可取清燥救肺汤"]⟩,
  ⟨386, ["吴氏论所举诸证"], ["除内伤亦有外感余邪在络转热"]⟩,
  ⟨386, ["吴氏述伤寒治法"], ["初辛温甘热继辛凉苦寒终甘润"]⟩,
  ⟨386, ["吴氏辨伤寒论宗旨"], ["不主张遍包一切外感"]⟩]

theorem victoryChecked : valid victoryTable = true := by decide

theorem victoryModels (p : Path) (member : p ∈ victoryTable) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  checked_row victoryChecked p member

structure Reading where
  fits : Bool → Prop
  internal : Bool → Prop
  residual : Bool → Prop

/-- true 表示燥之复气，false 表示胜气。只要求两类病因各有见证。 -/
def Follows (r : Reading) :=
  r.fits true ∧ ¬r.fits false ∧ (∃ i, r.internal i) ∧
    (∃ i, r.residual i ∧ ¬r.internal i)

theorem divergence :
    ∃ r, Follows r :=
  ⟨⟨(· = true),(· = false),(· = true)⟩,rfl,by decide,⟨false,rfl⟩,⟨true,rfl,by decide⟩⟩

theorem scope_limits {r} (h : Follows r) :
    ¬ (∀ i, r.fits i) ∧ ¬ (∀ i, ¬r.fits i) ∧ ¬ (∀ i, r.internal i) := by
  obtain ⟨w,s,_,i,_,n⟩ := h
  exact ⟨fun all => s (all false),fun none => none true w,fun all => n (all i)⟩


def coldSignsTable : List Path := [
  ⟨435, ["寒轻"], ["不可多服"]⟩,
  ⟨435, ["寒重"], ["不可少服"]⟩,
  ⟨435, ["非实在纯受湿燥寒三气阴邪"], ["不可服"]⟩,
  ⟨438, ["风火暑阳邪","参秽浊异气"], ["温疠"]⟩,
  ⟨438, ["湿燥寒阴邪","参秽浊异气"], ["寒疠"]⟩,
  ⟨438, ["本证转筋入腹"], ["作者列死征"]⟩,
  ⟨438, ["既吐且泻"], ["作者归阴阳逆乱"]⟩,
  ⟨438, ["本证渴思凉饮"], ["作者引少阴虚说"]⟩,
  ⟨438, ["本证头面赤"], ["作者释戴阳"]⟩,
  ⟨438, ["本证周身恶热喜凉"], ["作者释阴邪在内阳气欲散"]⟩,
  ⟨438, ["本证诸阳证毕现","当脐痛甚","拒按"], ["方论辨阳中见纯阴"]⟩,
  ⟨438, ["作者追述初刻"], ["缺胜气寒证而仅有化火证"]⟩,
  ⟨438, ["作者述秋燥脱误"], ["据多篇平列六气反驳燥不为病"]⟩]

theorem coldSignsChecked : valid coldSignsTable = true := by decide

theorem coldSignsModels (p : Path) (member : p ∈ coldSignsTable) :
    (∃ m, Valid (isolated p) p.needs m) ∧ answers p p.needs ≠ [] ∧
    ∀ o ∈ p.options, ∀ m, Valid (isolated p) p.needs m → m o :=
  checked_row coldSignsChecked p member

def FitsCold (yang pain refuses clear : Prop) :=
  (yang → clear → pain ∧ refuses)

theorem cold_examples :
    FitsCold True True True True ∧ FitsCold True False False False ∧
    FitsCold True True True False :=
  ⟨fun _ _ => ⟨trivial,trivial⟩,fun _ => False.elim,fun _ => False.elim⟩

theorem cannot_drop {a p r c} (h : FitsCold a p r c) (yes : a) (no : ¬p ∨ ¬r) : ¬c := by
  intro hc
  rcases no with np | nr
  · exact np (h yes hc).1
  · exact nr (h yes hc).2


def findings : List Finding := [
  { id := "WB01F.choice"
    question := "至宝丹与紫雪丹在条文和注文中是同一种选择关系吗？"
    evidence := [
      ⟨"WB01F", 296, "四三、頭痛惡寒，身重疼痛，舌白不渴，脈弦細而濡，面色淡黃，胸悶不飢，午後身熱，狀若陰虛，病難速已，名曰濕溫。汗之則神昏耳聾，甚則目瞑不欲言，下之則洞泄，潤之則病深不解，長夏深秋冬日同法，三仁湯主之。"⟩,
      ⟨"WB01F", 301, "四四、濕溫邪入心包，神昏肢逆，清宮湯去蓮心、麥冬，加銀花、赤小豆皮，煎送至寶丹，或紫雪丹亦可。"⟩,
      ⟨"WB01F", 302, "濕溫著於經絡，多身痛身熱之候，醫者誤以為傷寒而汗之，遂成是證。仲景謂濕家忌發汗，發汗則病痙。濕熱相搏，循經入絡，故以清宮湯清包中之熱邪，加銀花、赤豆以清濕中之熱，而又能直入手厥陰也。至寶丹去穢濁復神明，若無至寶，即以紫雪代之。"⟩,
      ⟨"WB01F", 327, "載寒濕，所以互證濕溫也。按寒濕傷表陽中經絡之證，《金匱》論之甚詳，茲不備錄。獨採葉案一條，以見濕寒、濕溫不可混也。形寒脈緩，舌白不渴，而經絡拘束，全系寒證，故以姜附溫中，白朮燥溫，桂枝通行表陽也。"⟩]
    premises := [
      "条文或紫雪丹亦可沿用 WB01F 的并列读法。另在注文语境试作至宝优先，缺至宝时替代。未知只表示优先顺序尚不能执行。",
      "第四十三条同法承接所列湿温证候。第四十九条节引叶案，姜附、白术和桂枝所述作用分开。"]
    result := "条文两方并列，注文优先模型下紫雪须另有无至宝的前提。未知时不能据优先顺序选定一方，也未由此推出条文禁止紫雪。"
    status := .proved
    proofs := [``choiceChecked, ``choiceModels, ``answers_iff, ``missing_evidence, ``first_available, ``substitution, ``WB01F.trials]
    data := describeAll choiceTable },
  { id := "WB01G.assistant"
    question := "温疟方论单以桂枝一味是说全方只有桂枝吗？"
    evidence := [
      ⟨"WB01G", 334, "五十、骨節疼煩，時嘔，其脈如平，但熱不寒，名曰溫瘧，白虎加桂枝湯主之。"⟩,
      ⟨"WB01G", 335, "陰氣先傷，陽氣獨發，故但熱不寒，令人消爍肌肉，與伏暑相似，亦溫病之類也。彼此實足以相混，故附於此，可以參觀而並見。治以白虎加桂枝湯者，以白虎保肺清金，峻瀉陽明獨勝之熱，使不消爍肌肉，單以桂枝一味，領邪外出，作嚮導之官，得熱因熱用之妙。經云：「奇治之不治，則偶治之，偶治之不治，則求其屬以衰之」，是也，又謂之複方。"⟩,
      ⟨"WB01G", 336, "白虎加桂枝湯方（辛涼苦甘復辛溫法）"⟩,
      ⟨"WB01G", 337, "知母（六錢）　生石膏（一兩六錢）　粳米（一合）　桂枝木（三錢）　炙甘草（二錢）"⟩]
    premises := [
      "单以桂枝一味就领邪外出这一角色解释。方论作桂枝，药行作桂枝木，限该方对照，不在全书做同义替换。",
      "奇偶语按本段援引的复方法意记录，不据此强制把药味数读为偶数。"]
    result := "药行实列五项，其中桂枝木一项且另有知母等。单以一味不支持全方仅一味的读法。"
    status := .refuted
    proofs := [``assistantChecked, ``assistantModels, ``answers_iff, ``missing_evidence, ``guide]
    data := describeAll assistantTable },
  { id := "WB01H.omittedDrugs"
    question := "喻氏承认某味能保肺或清肺，是否代表清燥救肺汤必用此味？"
    evidence := [
      ⟨"WB01H", 376, "五八、諸氣膹郁，諸痿喘嘔之因於燥者，喻氏清燥救肺湯主之。"⟩,
      ⟨"WB01H", 377, "喻氏云：諸氣膹郁之屬於肺者，屬於肺之燥也，而古今治氣鬱之方，用辛香行氣，絕無一方治肺之燥者。諸痿喘嘔之屬於上者，亦屬於肺之燥也，而古今治法以痿嘔屬陽明，以喘屬肺，是則嘔與痿屬之中下，而惟喘屬之上矣，所以千百方中亦無一方及於肺之燥也。即喘之屬於肺者，非表即下，非行氣即瀉氣，間有一、二用潤劑者，又不得其肯綮。總之，《內經》六氣，脫誤秋傷於燥一氣，指長夏之濕為秋之燥。後人不敢更端其說，置此一氣於不理，即或明知理燥，而用藥夾雜，如弋獲飛蟲，茫無定法示人也。今擬此方，命名清燥救肺湯，大約以胃氣為主，胃土為肺金之母也。其天門冬雖能保肺，然味苦而氣滯，恐反傷胃阻痰，故不用也；其知母能滋腎水清肺金，亦以苦而不用；至於病寒降火正治之藥，尤在所忌，蓋肺金自至於燥，所存陰氣不過一線耳，倘更以苦寒下其氣，傷其胃，其人尚有生理乎？誠仿此增損以救肺燥變生諸證。如沃焦救焚，不厭其頻，庶克有濟耳。"⟩,
      ⟨"WB01H", 378, "清燥救肺湯方（辛涼甘潤法）"⟩,
      ⟨"WB01H", 379, "石膏（二錢五分）　甘草（一錢）　霜桑葉（三錢）　人參（七分）　杏仁（泥，七分）　胡麻仁（炒研，一錢）　阿膠（八分）　麥冬（不去心，二錢）　枇杷葉（去淨毛，炙，六分）"⟩]
    premises := [
      "只把本段明确说不用的天门冬、知母与紧接的主列对照。正文所述功效、方中入选及未用理由三个层次分开。",
      "天门冬和麦冬不因同有冬字相并。喻氏脱误之说不作为校改依据。"]
    result := "所述两味均未入该方实列，另有麦冬。方论肯定某项作用不足以推出该方一定选它。"
    status := .refuted
    proofs := [``omittedDrugsChecked, ``omittedDrugsModels, ``answers_iff, ``missing_evidence, ``not_in_recipe, ``different_roles]
    data := describeAll omittedDrugsTable },
  { id := "WB01I.victory"
    question := "沈目南与吴瑭对清燥救肺汤的分歧，能否概括为燥证一概不适用？"
    evidence := [
      ⟨"WB01H", 377, "喻氏云：諸氣膹郁之屬於肺者，屬於肺之燥也，而古今治氣鬱之方，用辛香行氣，絕無一方治肺之燥者。諸痿喘嘔之屬於上者，亦屬於肺之燥也，而古今治法以痿嘔屬陽明，以喘屬肺，是則嘔與痿屬之中下，而惟喘屬之上矣，所以千百方中亦無一方及於肺之燥也。即喘之屬於肺者，非表即下，非行氣即瀉氣，間有一、二用潤劑者，又不得其肯綮。總之，《內經》六氣，脫誤秋傷於燥一氣，指長夏之濕為秋之燥。後人不敢更端其說，置此一氣於不理，即或明知理燥，而用藥夾雜，如弋獲飛蟲，茫無定法示人也。今擬此方，命名清燥救肺湯，大約以胃氣為主，胃土為肺金之母也。其天門冬雖能保肺，然味苦而氣滯，恐反傷胃阻痰，故不用也；其知母能滋腎水清肺金，亦以苦而不用；至於病寒降火正治之藥，尤在所忌，蓋肺金自至於燥，所存陰氣不過一線耳，倘更以苦寒下其氣，傷其胃，其人尚有生理乎？誠仿此增損以救肺燥變生諸證。如沃焦救焚，不厭其頻，庶克有濟耳。"⟩,
      ⟨"WB01I", 384, "按前所序之秋燥方論，乃燥之復氣也，標氣也。蓋燥屬金而剋木，木之子，少陽相火也，火氣來復，故現燥熱乾燥之證。又《靈樞》謂：丙丁為手之兩陽合明，辰巳為足之兩陽合明，陽明本燥，標陽也。前人謂燥氣化火，經謂燥金之下，火氣承之，皆謂是也。案古方書，無秋燥之病。近代以來，惟喻氏始補燥氣論，其方用甘潤微寒；葉氏亦有燥氣化火之論，其方用辛涼甘潤；乃《素問》所謂燥化於天，熱反勝之，治以辛涼，佐以苦甘法也。瑭襲前人之舊，故但敘燥證復氣如前。書已告成，竊思與《素問》燥淫所勝不合，故雜說篇中，特著燥論一條，詳言正化、對化、勝氣、復氣以補之。其於燥病勝氣之現於三焦者，究未出方論，乃不全之書，心終不安。嗣得沈目南先生《醫徵》溫熱病論，內有秋燥一篇，議論通達正大，茲採而錄之於後，間有偏勝不園之處，又詳辨之，並特補燥證勝氣治法如下。再按勝復之理，與正化對化，從本從標之道，近代以來，多不深求，註釋之家，亦不甚考。如仲景《傷寒論》中之麻桂、姜附，治寒之勝氣也，治寒之正化也，治寒之本病也。白虎、承氣，治寒之復氣也，治寒之對化也，治寒之標病也。餘氣俱可從此類推。（太陽本寒標熱，對化為火，蓋水勝必剋火。故經載太陽司天，心病為多。末總結之曰：病本於心，心火受病必剋金。白虎所以救金也。金受病，則堅剛牢固，滯塞不通，復氣為土，土性壅塞，反來克本身之真水。承氣，所以泄金與土而救水也。再經謂：寒淫所勝，以咸瀉之。從來註釋家，不過隨文釋義，其所以用方之故，究未達出。本論不能遍注傷寒，偶舉一端，以例其餘。明者得此門經，熟玩《內經》，自可迎刃而解；能解傷寒，其於本論，自無難解者矣。由是推之，六氣皆然耳）。"⟩,
      ⟨"WB01I", 385, "沈目南《燥病論》曰：《天元紀大論》云：天以六為節，地以五為制。蓋六乃風寒暑濕燥火為節，五即木火土金水為制。然天氣主外，而一氣司六十日有奇；地運主內，而一運主七十二日有奇。故五運六氣合行而終一歲，乃天然不易之道也。《內經》失去長夏傷於濕、秋傷於燥，所以燥證湮沒，至今不明。先哲雖有言之，皆是內傷津血乾枯之證，非謂外感清涼時氣之燥。然燥氣起於秋分以後，小雪以前，陽明燥金涼氣司令。經云：陽明之勝，清發於中，左胠脅痛，溏泄，內為嗌塞，外發㿗疝。大涼肅殺，華英改容，毛蟲乃殃。胸中不便，嗌塞而咳。據此經文，燥令必有涼氣感人，肝木受邪而為燥也。惟近代喻嘉言昂然表出，可為後世蒼生之幸；奈以諸氣膹郁，諸痿喘嘔，咳不止而出白血死，謂之燥病，此乃傷於內者而言，誠與外感燥證不相及也。更自制清燥救肺湯，皆以滋陰清涼之品，施於火熱刑金，肺氣受熱者宜之。若治燥病，則以涼投涼，必反增病劇。殊不知燥病屬涼，謂之次寒，病與感寒同類。經以寒淫所勝，治以甘熱，此但燥淫所勝，平以苦溫，乃外用苦溫辛溫解表，與冬月寒冷而用麻桂姜附，其法不同，其和中攻裡則一，故不立方。蓋《內經》六氣，但分陰陽主治，以風熱火三氣屬陽同治，但藥有辛涼苦寒鹹寒之異；濕燥寒三氣屬陰同治，但藥有苦熱苦溫甘熱之不同。仲景所以立傷寒溫病二論為大綱也。蓋《性理大全》謂燥屬次寒，奈後賢悉謂屬熱，大相徑庭。如盛夏暑熱熏蒸，則人身汗出濈濈，肌肉潮潤而不燥也；冬月寒凝肅殺，而人身乾槁燥冽。故深秋燥令氣行，人體肺金應之，肌膚亦燥，乃火令無權，故燥屬涼，前人謂熱非矣。"⟩,
      ⟨"WB01I", 386, "按先生此論，可謂獨具隻眼，不為流俗所汩沒者。其責喻氏補燥論用甘寒滋陰之品，殊失燥淫所勝，平以苦溫之法，亦甚有理。但謂諸氣膹郁，諸痿喘嘔，咳不止出白血，盡屬內傷，則於理欠園。蓋因內傷而致此證者固多，由外感餘邪在絡，轉化轉熱而致此證者，亦復不少。瑭前於風溫咳嗽條下，駁杏蘇散，補桑菊飲，方論內極言咳久留邪致損之故，與此證同一理也。謂清燥救肺湯治燥之復氣，斷非治燥之勝氣，喻氏自無從致辨；若謂竟與燥不相及，未免各就一邊談理。蓋喻氏之清燥救肺湯，即《傷寒論》中後半截之復脈湯也。傷寒必兼母氣之燥，故初用辛溫甘熱，繼用辛涼苦寒，終用甘潤，因其氣化之所至而然也。至謂仲景立傷寒溫病二大綱，如《素問》所云，寒暑六入，暑統風火，寒統燥濕，一切外感，皆包於內，其說尤不盡然，蓋尊信仲景太過而失之矣。若然，則仲景之書，當名六氣論，或外感論矣，何以獨名傷寒論哉！蓋仲景當日著書，原為傷寒而設，並未遍著外感，其論溫、論暑、論濕，偶一及之也。即先生亦補《醫徵》溫熱病論，若系全書，何容又補哉！瑭非好辨，恐後學眉目不清，尊信前輩太過，反將一切外感，總混入《傷寒論》中，此近代以來之大弊，禍未消滅，尚敢如此立論哉！"⟩]
    premises := [
      "沈氏外感凉燥之说与吴瑭回应分列。按吴说试分胜气与复气，另把由外感余邪转热读作可有不以内伤为起因的病例。",
      "清燥救肺汤即复脉汤之说先取治法比拟，不作两方组成等同。脱简、古人原意、寒暑纲领均为作者间争论。"]
    result := "同一读法下，复气可用与胜气不用能够并存，故一概适用和一概无关都不成立。外感余邪的例子也限制了尽属内伤的说法。"
    status := .proved
    proofs := [``victoryChecked, ``victoryModels, ``answers_iff, ``missing_evidence, ``divergence, ``scope_limits]
    data := describeAll victoryTable },
  { id := "WB01I.coldSigns"
    question := "霹雳散方论的恶热、思凉能否单独确定真阴之证并解除禁例？"
    evidence := [
      ⟨"WB01I", 434, "霹靂散方"⟩,
      ⟨"WB01I", 435, "主治中燥吐瀉腹痛，甚則四肢厥逆，轉筋，腿痛、肢麻，起臥不安，煩躁不寧，甚則六脈全無，陰毒發斑，疝瘕等證，並一切凝寒痼冷積聚。寒輕者，不可多服；寒重者，不可少服，以愈為度。非實在純受濕燥寒三氣陰邪者，不可服。"⟩,
      ⟨"WB01I", 437, "上藥共為細末，開水和服。大人每服三錢，病重者五錢；小人減半。再病重者，連服數次，以痛止厥回，或瀉止筋不轉為度。"⟩,
      ⟨"WB01I", 438, "〔方論〕按《內經》有五疫之稱，五行偏勝之極。皆可致疫。雖癘氣之至，多見火證，而燥金寒濕之疫，亦復時有。蓋風火暑三者為陽邪，與穢濁異氣相參，則為溫癘，濕燥寒三者為陰邪，與穢濁異氣相參，則為寒癘。現在見證，多有肢麻轉筋，手足厥逆，吐瀉腹痛，脅肋疼痛，甚至反惡熱而大渴思涼者。經謂霧傷於上，濕傷於下。此證乃燥金寒濕之氣（經謂陽明之上，中見太陰；又謂陽明從中治也），直犯筋經，由大絡別絡，內傷三陰臟真，所以轉筋入腹即死也。既吐且瀉者，陰陽逆亂也。諸痛者，燥金濕土之氣所搏也。其渴思涼飲者，少陰篇謂自利而渴者，屬少陰虛，故飲水求救也。其頭面赤者，陰邪上逼，陽不能降，所謂戴陽也。其周身惡熱喜涼者，陰邪盤踞於內，陽氣無附欲散也。陰病反見陽證，所謂水極似火，其受陰邪尤重也。諸陽證畢現，然必當臍痛甚拒按者，方為陽中見純陰，乃為真陰之證，此處斷不可誤。故立方會萃溫三陰經剛燥苦熱之品，急溫臟真，保住陽氣。又重用芳香，急驅穢濁。一面由臟真而別絡大絡，外出筋經經絡以達皮毛；一面由臟絡腑絡以通六腑，外達九竅。俾穢濁陰邪，一齊立解。大抵皆扶陽抑陰，所謂離照當空群陰退避也。再此證自唐宋以後，醫者皆不識系燥氣所幹，凡見前證，俗名曰痧。近時竟有著痧證書者，捉風捕影，雜亂無章，害人不淺。即以痧論，未有不幹天地之氣，而漫然成痧者。究竟所感何氣，不能確切指出，故立方毫無準的。其誤皆在前人謂燥不為病，又有燥氣化火之說。瑭亦為其所誤，故初刻書時，再三疑慮，辨難見於雜說篇中，而正文只有化氣之火證，無勝氣之寒證。其燥不為病之誤，誤在《陰陽應象大論》篇中，脫秋傷於燥一條；長夏傷於濕，又錯秋傷於濕，以為竟無燥證矣。不知《天元紀》，《氣交變》，《五運行》，《五常政》，《六微旨》諸篇，平列六氣，燥氣之為病，與諸氣同，何嘗燥不為病哉！經云：風為百病之長。按風屬木，主仁。《大易》曰：元者善之長也，得生生之機，開生化之源，尚且為病多端，況金為殺厲之氣。歐陽氏曰；商者傷也，主義主收，主刑主殺。其傷人也，最速而暴，竟有不終日而死者。瑭目擊神傷，故再三致意云。"⟩]
    premises := [
      "方论中必当脐痛甚拒按者方为，先作诸阳证已具时的必要条件，不将这一句倒转为充分条件。",
      "主治末尾禁例另立。未证纯受与明确非纯受不合并。阴阳、寒疠、温疠均按作者表述，不据单一症状套用。"]
    result := "即使诸阳证齐见，缺任一明确必要条件也不能成立该读法。即便两项都给，仍有真阴判断相反的模型。主治所列禁例没有因此取消。"
    status := .insufficient
    proofs := [``coldSignsChecked, ``coldSignsModels, ``answers_iff, ``missing_evidence, ``cold_examples, ``cannot_drop]
    data := describeAll coldSignsTable }]

end MedicalHarness.Studies.WBPassagesAutumn
