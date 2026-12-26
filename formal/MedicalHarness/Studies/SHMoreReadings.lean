import MedicalHarness.Research
import MedicalHarness.Studies.SH04
import MedicalHarness.Studies.SH17

namespace MedicalHarness.Studies.SHMoreReadings
open MedicalHarness.Research MedicalHarness.Export Json
open MedicalHarness.Studies

/-- 第四篇，同是太阳发热。汗出与恶寒均保留未知。 -/
def rigid (s c : Option Bool) := s == some false && c == some true
def soft (source : Bool) (s c : Option Bool) := s == some true && c == some source

theorem spasmCases : rigid false true ∧ soft false true false ∧
    soft true true true ∧ ¬soft true true none ∧ ¬soft false true none := by decide

theorem distinct (b : Bool) (s c : Option Bool) :
    ¬(rigid s c ∧ soft b s c) := by simp [rigid,soft]; grind

theorem incompatibleReadings (s c : Option Bool) :
    ¬(soft false s c ∧ soft true s c) := by simp [soft]; grind

/-- 两个抄本可以各自命名。把两段的症候强行按同次事实合并才矛盾。 -/
theorem separateEpisodes : ∃ c d : Option Bool, soft false true c ∧ soft true true d :=
  ⟨false,true,spasmCases.2.1,spasmCases.2.2.1⟩

def spasmData := rows <| [some false,some true,none].flatMap fun s =>
  [some false,some true,none].map fun c =>
    obj [("sweat",optional flag s),("chills",optional flag c),
      ("rigid",flag (rigid s c)),("soft",flag (soft false s c)),
      ("other_soft",flag (soft true s c))]

/-- 太阳病关节疼痛而烦。异读范围可局限于细字，也可包括沉而细三字。 -/
def damp (variant broad deep fine slow : Bool) :=
  if variant then (broad || deep) && slow else deep && fine

def continued (assigned alternative bridge difficult quick : Bool) :=
  assigned && (!alternative || bridge) && difficult && quick

theorem dampExamples :
    damp false false true true false ∧ ¬damp true false true true false ∧
    damp true false true false true ∧ ¬damp false false true false true ∧
    damp true true false false true ∧ ¬damp true false false false true := by decide

theorem distinctionScope (d f s : Bool) :
    (damp true true d f s ∧ ¬damp true false d f s) ↔ s ∧ ¬d := by
  simp [damp]; grind

theorem bothPulseReadings : damp false false true true true ∧
    damp true false true true true := by decide

theorem nameBridge (a b u q : Bool) :
    continued a true b u q ↔ a ∧ b ∧ u ∧ q := by simp [continued,and_assoc]

theorem withAndWithout : continued true false false true true ∧
    continued true true true true true ∧ ¬continued true true false true true := by decide

def dampData := rows <| [false,true].flatMap fun d =>
  [false,true].flatMap fun f => [false,true].map fun s =>
    obj [("deep",flag d),("fine",flag f),("relaxed",flag s),
      ("primary",flag (damp false false d f s)),("local",flag (damp true false d f s)),
      ("whole_phrase",flag (damp true true d f s))]

/-- 湿家下早，比较“胸满”以下是否承接下早。 -/
def thirst (narrow early full difficult coated wants unable : Bool) :=
  (!narrow || early) && full && difficult && coated && wants && unable

theorem dryCases : thirst true true true true true true true ∧
    thirst false false true true true true true ∧
    ¬thirst true false true true true true true ∧
    ¬thirst false true true true true true false := by decide

theorem dryNarrow (e f d c w u : Bool) :
    thirst true e f d c w u ↔ e ∧ thirst false e f d c w u := by
  simp [thirst,and_assoc]

/-- 仅把问答中明确说出的风去、湿去及未愈抽出。 -/
def wind (large slight windGone dampGone well : Prop) :=
  (large → windGone ∧ ¬dampGone ∧ ¬well) ∧ (slight → windGone ∧ dampGone)

theorem windExamples :
    wind True False True False False ∧
    wind False True True True False ∧ wind False True True True True :=
  ⟨⟨fun _ => ⟨trivial,id,id⟩,False.elim⟩,
    ⟨False.elim,fun _ => ⟨trivial,trivial⟩⟩,⟨False.elim,fun _ => ⟨trivial,trivial⟩⟩⟩

theorem forceBoth {l s w d r : Prop} (h : wind l s w d r) (a : l) (b : s) : False :=
  (h.1 a).2.1 (h.2 b).2

/-- 第十八篇只给卷内范围和数目。划分为候选的语义依据，未确认哪一项确为回指。 -/
structure Candidate where
  clause : Nat
  line : Nat
  role : String
  units : List String

def candidates : List Candidate := [
  ⟨23,230,"直接限制",["脉微恶寒不可更吐"]⟩,
  ⟨120,556,"追记不良经过",["一二日吐之","三四日吐之"]⟩,
  ⟨121,558,"追记不良经过",["吐后内烦"]⟩,
  ⟨166,711,"特定方禁忌",["亡血","虚家"]⟩]

/-- 是否广收追记、是否拆分第120条两段、是否纳入方禁、是否拆分方禁的对象。 -/
def index (history days formula subjects : Bool) : List (Nat × Nat) :=
  [(23,0)] ++
  (if history then (if days then [(120,1),(120,2)] else [(120,0)]) ++ [(121,0)] else []) ++
  (if formula then (if subjects then [(166,1),(166,2)] else [(166,0)]) else [])

theorem direct : index false false false false = [(23,0)] := by decide

theorem four : (index true true false false).length = 4 ∧
    (index true false true false).length = 4 ∧
    (166,0) ∉ index true true false false ∧ (166,0) ∈ index true false true false := by decide

theorem whenFour (h d f s : Bool) :
    (index h d f s).length = 4 ↔ h ∧ ((d ∧ ¬f) ∨ (¬d ∧ f ∧ ¬s)) := by
  cases h <;> cases d <;> cases f <;> cases s <;> decide

theorem scope (h d f s : Bool) : (index h d f s).all fun x =>
    candidates.any fun c => c.clause == x.1 := by
  cases h <;> cases d <;> cases f <;> cases s <;> decide

/-- 对两种对象的瓜蒂散禁令，未指定其他吐法。 -/
def formulaBan (banned : Bool → Bool → Prop) :=
  ∀ lostBlood, banned lostBlood true

theorem noGeneralBan :
    (∃ ban, formulaBan ban ∧ ∀ b x, ban b x) ∧
    (∃ ban, formulaBan ban ∧ ¬∀ b x, ban b x) :=
  ⟨⟨fun _ _ => True,fun _ => trivial,fun _ _ => trivial⟩,
   ⟨fun _ x => x = true,fun _ => rfl,fun h => Bool.false_ne_true (h true false)⟩⟩

def inventory := obj [
  ("display",str "太阳篇不可吐候选"),
  ("candidate_only",rows <| candidates.map fun c => obj [
    ("clause",num c.clause),("line",num c.line),("role",str c.role),("units",strings c.units)]),
  ("readings",rows <| [false,true].flatMap fun h => [false,true].flatMap fun d =>
    [false,true].flatMap fun f => [false,true].map fun s =>
      let found := index h d f s
      obj [("with_history",flag h),("split_days",flag d),("with_formula",flag f),
        ("split_subjects",flag s),("count",num found.length),("units",array (found.map fun x =>
          array [num x.1,num x.2]))])]

def windData := rows <| [false,true].flatMap fun large =>
  [false,true].flatMap fun slight => [false,true].flatMap fun dampGone =>
    [false,true].map fun well =>
      obj [("large",flag large),("slight",flag slight),("wind_gone",flag true),
        ("damp_gone",flag dampGone),("well",flag well),
        ("compatible",flag (@decide (wind large slight True dampGone well)
           (by unfold wind; infer_instance)))]

def findings : List Finding := [
  ⟨"SH04.soft", "《病源》异读改变柔痓的哪一个条件，刚柔还能否区分？",
   [⟨"SH04", 151, "辨痓濕暍脈證第四（痓，音熾，又作痓，巨郢切，下同。）"⟩,
    ⟨"SH04", 153, "太陽病，發熱無汗，反惡寒者，名曰剛痓。"⟩,
    ⟨"SH04", 154, "太陽病，發熱汗出，而不惡寒（病源云惡寒），名曰柔痓。"⟩,
    ⟨"SH04", 155, "太陽病，發熱，脈沈而細者，名曰痓。"⟩],
   ["共同前件为太阳病发热。主文柔痓要求汗出而不恶寒，引《病源》改为汗出而恶寒。刚痓取无汗反恶寒。",
    "分开两段各自见证。只在另假定两读描述同次、同一恶寒观察且两读同时满足时讨论冲突。"],
   "两读下刚柔仍以汗有无区分。柔痓两读各自可实现，同次强行满足两读则恶寒正反冲突。未记恶寒时均无完整依据。",
   .conflict, [``spasmCases, ``distinct, ``incompatibleReadings, ``separateEpisodes],
   obj [("display",str "刚痓与柔痓"),("models",spasmData)]⟩,
  ⟨"SH04.scope", "脉沉而细一作缓，改字范围和病名异说可否合并？",
   [⟨"SH04", 158, "太陽病，關節疼痛而煩，脈沈而細（一作緩）者，此名濕痹（一云中濕）。濕痹之候，其人小便不利，大便反快，但當利其小便。"⟩],
   ["固定太阳病关节疼痛而烦。主文取沉且细。异读一只改细为缓，异读二试把沉而细整组换为缓。缓和细分别给证，未设互斥。",
    "一云中湿另作用名选择。若要由中湿续用湿痹之候，须另给局部对应，且保留小便不利、大便反快。"],
   "仅给缓而未给沉时，宽读独自触发。沉细缓齐备时两种脉读法可同触发。名称换为中湿后，未给对应就不能据后句续推。",
   .proved, [``dampExamples, ``distinctionScope, ``bothPulseReadings, ``nameBridge, ``withAndWithout],
   obj [("display",str "湿痹与中湿"),("pulses",dampData),("bridge",array ([false,true].map fun b => flag (continued true true b true true)))]⟩,
  ⟨"SH04.thirst", "湿家下早是否一直管到口燥烦？",
   [⟨"SH04", 160, "濕家，其人但頭汗出，背強，欲得被覆向火。若下之早則噦，胸滿，小便不利，舌上如胎者，以丹田有熱，胸中有寒，渴欲得水而不能飲，則口燥煩也。"⟩],
   ["湿家但头汗、背强、欲被覆向火为共同语境。哕承接下早，另比较胸满以下是否也承接。",
    "胸满、小便不利、舌上如胎、渴欲得水、不能饮并取。丹田热与胸寒保留为解释，不据此单独倒推下早。"],
   "窄读等于宽读加下早。缺此依据会使两读分开，去掉不能饮则即使下早亦不足。",
   .proved, [``dryCases, ``dryNarrow],
   obj [("display",str "湿家口燥烦"),("early_missing",array ([true,false].map fun n => flag (thirst n false true true true true true)))]⟩,
  ⟨"SH04.wind", "风湿俱去可否在没有额外前提时直接推成病已愈？",
   [⟨"SH04", 162, "問曰：風濕相摶，一身盡疼痛，法當汗出而解，值天陰雨不止，醫云此可發汗，汗之病不愈者，何也？答曰：發其汗，汗大出者，但風氣去，濕氣在，是故不愈也。若治風濕者，發其汗，但微微似欲汗出者，風濕俱去也。"⟩],
   ["风湿相搏且已发汗。大汗支明说风去、湿在、不愈。微似欲汗支只记风湿俱去。问句法当汗出而解作预期。",
    "本题只以答句约束转归。同一次若强令大汗、微似欲汗两支都适用，检验对湿去留的要求。"],
   "微似欲汗一支下，已愈与未愈两种模型均可。另令两支重合才会对湿是否已去产生冲突。",
   .insufficient, [``windExamples, ``forceBoth],
   obj [("display",str "风湿去留"),("cases",windData)]⟩,
  ⟨"SH17.references", "“合四证”回指太阳篇，哪些候选划分能得到四？",
   [⟨"SH17", 1372, "辨不可吐第十八"⟩,
    ⟨"SH17", 1373, "合四證，已具太陽篇中。"⟩,
    ⟨"SH05B", 230, "脈微而惡寒者，此陰陽俱虛，不可更發汗、更下、更吐也"⟩,
    ⟨"SH06D", 556, "〔120〕太陽病，當惡寒發熱，今自汗出，反不惡寒發熱，關上脈細數者，以醫吐之過也。一二日吐之者，腹中飢，口不能食；三四日吐之者，不喜糜粥，欲食冷食，朝食暮吐，以醫吐之所致也，此為小逆。"⟩,
    ⟨"SH06D", 558, "〔121〕太陽病吐之，但太陽病當惡寒，今反不惡寒，不欲近衣，此為吐之內煩也。"⟩,
    ⟨"SH07B", 708, "〔166〕病如桂枝證，頭不痛，項不強，寸脈微浮，胸中痞鞕，氣上衝喉咽不得息者，此為胸有寒也，當吐之，宜瓜蒂散。"⟩,
    ⟨"SH07B", 711, "諸亡血、虛家，不可與瓜蒂散。"⟩],
   ["只验一组有文献依据的候选。第23条明禁再吐。第120、121条追述吐后变化，是否收入及按日期拆分另设选择。",
    "第166条方后禁瓜蒂散，另验是否收作候选及是否按亡血、虚家分两项。局部禁一方不自动推广到一切吐法。",
    "每个编号后第二位零为整段，一、二对应所列两项。第120、121条同收同舍。未假定这些候选穷尽太阳篇。"],
   "只收明禁再吐得一项。加两条追述后，拆第120条而不收方禁，或不拆第120条而收方禁为一项，均得四。两组在是否收入方禁上不同，具体回指仍待考。",
   .insufficient, [``direct, ``four, ``whenFour, ``scope, ``noGeneralBan],
   inventory⟩]

end MedicalHarness.Studies.SHMoreReadings
