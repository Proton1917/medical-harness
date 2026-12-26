import MedicalHarness.Research
import MedicalHarness.Evidence
import MedicalHarness.Studies.SH11B

namespace MedicalHarness.Studies.SHMoreSteps
open MedicalHarness.Research MedicalHarness.Export Json
open MedicalHarness.Studies

open MedicalHarness.Evidence

/-- 方后文逐支考察。只在本支内按位置取证，不跨方移植规定。
阶段、动作和症候各自占位。未取到的依据不可补为反面。 -/
structure Note where
  line : Nat
  name : String
  requires : List String
  thenText : String

def rule (r : Note) : Rule Nat String :=
  ⟨List.range r.requires.length,r.thenText⟩

def given (r : Note) := (rule r).requires

def triggered (r : Note) (facts : List Nat) := derive [rule r] facts

theorem exact (r : Note) (facts : List Nat) :
    r.thenText ∈ triggered r facts ↔ ∀ i, i < r.requires.length → i ∈ facts := by
  by_cases h : applies (rule r) facts
  · have hs := (applies_iff _ _).mp h
    simp [triggered,derive,h,rule] at *
    simpa [Supported] using hs
  · have hs := mt (applies_iff _ _).mpr h
    simp [triggered,derive,h]
    simpa [Supported,rule] using hs

theorem full (r : Note) : r.thenText ∈ triggered r (given r) := by
  apply (exact _ _).mpr
  intro i hi
  exact List.mem_range.mpr hi

theorem withdrawal (r : Note) (i : Nat) (h : i < r.requires.length) :
    r.thenText ∉ triggered r ((given r).filter (· != i)) := by
  intro y
  have bad := (exact _ _).mp y i h
  simp at bad

theorem openAfterWithdrawal (r : Note) (i : Nat) (h : i < r.requires.length) :
    ∃ m n, Valid [rule r] ((given r).filter (· != i)) m ∧
      Valid [rule r] ((given r).filter (· != i)) n ∧ m r.thenText ∧ ¬n r.thenText ∧
      ∀ x, x ≠ r.thenText → (m x ↔ n x) :=
  no_derivation_open (withdrawal r i h)

def encode (r : Note) : Json := obj [
  ("line",num r.line),("display",str r.name),("requires",strings r.requires),
  ("result",str r.thenText),("full",strings (triggered r (given r))),
  ("drop_one",array ((given r).map fun i =>
    strings (triggered r ((given r).filter (· != i)))))]

/-- 桂枝汤和大青龙汤均限一服后，比较停后服所需的不同依据。 -/
def stopOnce (guizhi : Bool) (sweat : Option Bool) (better : Bool) :=
  sweat == some true && (!guizhi || better)

def repeatOnce (sweat : Option Bool) := sweat == some false

theorem onceModels :
    stopOnce true true true ∧ stopOnce false true false ∧
    ¬stopOnce true true false ∧ repeatOnce false := by decide

theorem gap (s : Option Bool) (b : Bool) :
    (stopOnce false s b ∧ ¬stopOnce true s b) ↔ s = some true ∧ ¬b := by
  simp [stopOnce]; grind

theorem silence (b : Bool) : ¬stopOnce true none b ∧ ¬repeatOnce none := by
  simp [stopOnce, repeatOnce]

/-- 第174条方后两法似乎相反。分别检查四组明载二值与未知。 -/
def adjust (stool urine : Option Bool) :=
  (stool == some true && urine == some true,
   stool == some false && urine == some false)

theorem bothCases :
    adjust true true = (true,false) ∧ adjust false false = (false,true) ∧
    adjust true false = (false,false) ∧ adjust false true = (false,false) ∧
    adjust none none = (false,false) := by decide

theorem noDouble (s u : Option Bool) : ¬((adjust s u).1 ∧ (adjust s u).2) := by
  simp [adjust]; grind

/-- 第313条散法正文与末注。若解释为同人、同时、同一服法的相反约束，才冲突。 -/
def passages (powder caution : Prop) := powder ∧ ¬caution

theorem separate : passages True False := ⟨trivial,id⟩

theorem together {powder caution : Prop} (h : passages powder caution)
    (same : powder → caution) : False := h.2 (same h.1)

/-- 第317条加减关系。检查被去的药是否已在原列或先前的加法中。 -/
def prune (xs : List String) (x : String) (y : String) : Option (List String) :=
  if x ∈ xs then some (y :: xs.erase x) else none

def initial := ((SH11B.formulas[13]?.map (·.drugs)).getD []).map (·.raw)

def chained := do
  let a ← prune ("蔥" :: initial) "蔥" "芍藥"
  let b ← prune a "芍藥" "桔梗"
  prune b "桔梗" "人參"

theorem editPaths :
    initial = ["甘草","附子","乾薑"] ∧
    prune initial "蔥" "芍藥" = none ∧
    prune initial "芍藥" "桔梗" = none ∧
    prune initial "桔梗" "人參" = none ∧
    chained = some ("人參" :: initial) := by decide

theorem needsEarlier (xs : List String) (x y : String) :
    (prune xs x y).isSome ↔ x ∈ xs := by
  by_cases h : x ∈ xs <;> simp [prune,h]

def notes13 : List Note := [
  ⟨1299, "理中丸", ["腹中未热"], "益至三四丸，原文另论汤法"⟩,
  ⟨1299, "理中丸", ["服汤后","如食顷"], "热粥、微温、勿发揭衣被"⟩,
  ⟨1310, "通脉四逆加猪胆汁汤", ["服后"], "脉即来"⟩,
  ⟨1310, "通脉四逆加猪胆汁汤", ["无猪胆"], "以羊胆代"⟩]

theorem nonempty13 : notes13.all (fun r => 0 < r.requires.length) := by decide

def notes14 : List Note := [
  ⟨1319, "烧裈散", ["小便即利","阴头微肿"], "此为愈"⟩,
  ⟨1319, "烧裈散", ["妇人病"], "所取另记"⟩,
  ⟨1324, "枳实栀子豉汤", ["有宿食"], "另入大黄"⟩,
  ⟨1331, "牡蛎泽泻散", ["小便利"], "止后服"⟩]

theorem nonempty14 : notes14.all (fun r => 0 < r.requires.length) := by decide

def notes22 : List Note := [
  ⟨1429, "桂枝加葛根汤", ["覆取微似汗"], "不须啜粥，余如桂枝法"⟩,
  ⟨1447, "桂枝去桂加茯苓白术汤", ["小便利"], "愈"⟩,
  ⟨1454, "栀子甘草豉汤", ["得吐"], "止后服"⟩,
  ⟨1456, "栀子生姜豉汤", ["得吐"], "止后服"⟩,
  ⟨1458, "柴胡加芒硝汤", ["服不解"], "更服"⟩,
  ⟨1489, "四逆加猪胆汁汤", ["无猪胆"], "以羊胆代"⟩]

theorem nonempty22 : notes22.all (fun r => 0 < r.requires.length) := by decide

def notes05B : List Note := [
  ⟨196, "桂枝汤", ["初服","汗出","病差"], "停后服"⟩,
  ⟨196, "桂枝汤", ["初服","不汗"], "更服依前法"⟩,
  ⟨196, "桂枝汤", ["初服不汗","再服又不汗"], "后服小促其间，半日许三服尽"⟩,
  ⟨196, "桂枝汤", ["病重","一剂尽","病证犹在"], "更作服"⟩,
  ⟨196, "桂枝汤", ["病重","仍不汗"], "记二三剂"⟩,
  ⟨196, "桂枝汤", ["遍身微似有汗"], "益佳"⟩,
  ⟨196, "桂枝汤", ["汗如水流"], "病必不除"⟩,
  ⟨203, "桂枝加葛根汤", ["覆取微似汗"], "不须啜粥，其余将息及禁忌如桂枝法"⟩,
  ⟨255, "桂枝去桂加茯苓白术汤", ["服后","小便利"], "愈"⟩,
  ⟨269, "四逆汤", ["强人"], "附子大小与干姜量另记"⟩]

theorem nonempty05B : notes05B.all (fun r => 0 < r.requires.length) := by decide

def notes06A : List Note := [
  ⟨280, "葛根汤", ["覆取微似汗"], "余如桂枝法将息及禁忌"⟩,
  ⟨297, "麻黄汤", ["覆取微似汗"], "不须啜粥，其余将息如桂枝法"⟩,
  ⟨306, "大青龙汤", ["汗出多"], "温粉扑之"⟩,
  ⟨306, "大青龙汤", ["一服","汗"], "停后服"⟩,
  ⟨306, "大青龙汤", ["一服汗","再服"], "汗多亡阳、恶风烦躁、不得眠"⟩]

theorem nonempty06A : notes06A.all (fun r => 0 < r.requires.length) := by decide

def notes06B : List Note := [
  ⟨409, "五苓散", ["多饮暖水","汗出"], "愈"⟩,
  ⟨425, "栀子豉汤", ["温进一服","得吐"], "止后服"⟩,
  ⟨428, "栀子甘草豉汤", ["温进一服","得吐"], "止后服"⟩,
  ⟨431, "栀子生姜豉汤", ["温进一服","得吐"], "止后服"⟩]

theorem nonempty06B : notes06B.all (fun r => 0 < r.requires.length) := by decide

def notes06C : List Note := [
  ⟨440, "栀子厚朴汤", ["温进一服","得吐"], "止后服"⟩,
  ⟨445, "栀子干姜汤", ["温进一服","得吐"], "止后服"⟩,
  ⟨484, "小柴胡汤", ["不渴","外微热","依本支加减","温服","微汗"], "愈"⟩,
  ⟨495, "小建中汤", ["呕家"], "不可用，归因为甜"⟩]

theorem nonempty06C : notes06C.all (fun r => 0 < r.requires.length) := by decide

def notes06D : List Note := [
  ⟨509, "柴胡加芒硝汤", ["分温再服","不解"], "更作"⟩,
  ⟨516, "桃核承气汤", ["先食温服"], "当微利"⟩,
  ⟨567, "抵当汤", ["服后","不下"], "更服"⟩,
  ⟨574, "抵当丸", ["服后","晬时"], "当下血"⟩,
  ⟨574, "抵当丸", ["晬时","不下"], "更服"⟩]

theorem nonempty06D : notes06D.all (fun r => 0 < r.requires.length) := by decide

def notes07A : List Note := [
  ⟨591, "大陷胸丸", ["顿服","一宿"], "乃下"⟩,
  ⟨591, "大陷胸丸", ["一宿","不下"], "更服"⟩,
  ⟨600, "大陷胸汤", ["得快利"], "止后服"⟩,
  ⟨624, "三物白散", ["强人"], "主量"⟩,
  ⟨624, "三物白散", ["羸者"], "减之"⟩,
  ⟨624, "三物白散", ["病在膈上"], "必吐"⟩,
  ⟨624, "三物白散", ["病在膈下"], "必利"⟩,
  ⟨624, "三物白散", ["不利"], "进热粥"⟩,
  ⟨624, "三物白散", ["利过不止"], "进冷粥"⟩,
  ⟨642, "柴胡桂枝干姜汤", ["初服"], "微烦"⟩,
  ⟨642, "柴胡桂枝干姜汤", ["复服","汗出"], "便愈"⟩]

theorem nonempty07A : notes07A.all (fun r => 0 < r.requires.length) := by decide

def notes07B : List Note := [
  ⟨658, "十枣汤", ["强人"], "一钱匕"⟩,
  ⟨658, "十枣汤", ["羸人"], "半钱"⟩,
  ⟨658, "十枣汤", ["下后","病不除"], "明日更服加半钱"⟩,
  ⟨658, "十枣汤", ["快下利后"], "糜粥自养"⟩,
  ⟨711, "瓜蒂散", ["不吐"], "少少加"⟩,
  ⟨711, "瓜蒂散", ["得快吐"], "乃止"⟩,
  ⟨711, "瓜蒂散", ["亡血"], "不可与"⟩,
  ⟨711, "瓜蒂散", ["虚家"], "不可与"⟩]

theorem nonempty07B : notes07B.all (fun r => 0 < r.requires.length) := by decide

def notes07C : List Note := [
  ⟨742, "去桂加白术汤", ["初一服"], "身如痹"⟩,
  ⟨742, "去桂加白术汤", ["半日许复服","三服尽"], "如冒状"⟩,
  ⟨742, "去桂加白术汤", ["大便硬","小便自利"], "去桂"⟩,
  ⟨742, "去桂加白术汤", ["大便不硬","小便不利"], "当加桂"⟩,
  ⟨742, "去桂加白术汤", ["虚弱家"], "宜减服"⟩,
  ⟨742, "去桂加白术汤", ["产妇"], "宜减服"⟩,
  ⟨747, "甘草附子汤", ["初得微汗"], "解"⟩,
  ⟨747, "甘草附子汤", ["能食","汗止","复烦"], "文中另记五合"⟩,
  ⟨747, "甘草附子汤", ["恐一升多"], "另记六七合为始"⟩]

theorem nonempty07C : notes07C.all (fun r => 0 < r.requires.length) := by decide

def notes08C : List Note := [
  ⟨826, "大承气汤", ["得下"], "余勿服"⟩,
  ⟨829, "小承气汤", ["初服"], "当更衣"⟩,
  ⟨829, "小承气汤", ["初服","未更衣"], "尽饮之"⟩,
  ⟨829, "小承气汤", ["初服","更衣"], "勿服之"⟩]

theorem nonempty08C : notes08C.all (fun r => 0 < r.requires.length) := by decide

def notes08E : List Note := [
  ⟨898, "茵陈蒿汤", ["服后"], "小便当利，尿如皂荚汁状色正赤"⟩,
  ⟨898, "茵陈蒿汤", ["一宿"], "腹减，黄从小便去"⟩,
  ⟨926, "麻子仁丸", ["渐加"], "以知为度"⟩]

theorem nonempty08E : notes08E.all (fun r => 0 < r.requires.length) := by decide

def notes11B : List Note := [
  ⟨1079, "桃花汤", ["一服","愈"], "余勿服"⟩,
  ⟨1103, "苦酒汤", ["服后","不差"], "更作三剂"⟩,
  ⟨1108, "半夏散及汤", ["不能散服"], "另列煎法"⟩,
  ⟨1108, "半夏散及汤", ["方后末注","半夏有毒"], "不当散服"⟩,
  ⟨1118, "白通加猪胆汁汤", ["无胆"], "亦可用"⟩,
  ⟨1128, "通脉四逆汤", ["脉即出"], "愈"⟩,
  ⟨1128, "通脉四逆汤", ["病皆与方相应"], "乃服之"⟩,
  ⟨1133, "四逆散", ["咳","加五味子干姜"], "原文另记并主下利"⟩]

theorem nonempty11B : notes11B.all (fun r => 0 < r.requires.length) := by decide

def notes12A : List Note := [
  ⟨1178, "乌梅丸", ["稍加"], "底本止于“二十九”"⟩]

theorem nonempty12A : notes12A.all (fun r => 0 < r.requires.length) := by decide

def notes12B : List Note := [
  ⟨1225, "麻黄升麻汤", ["分温三服","汗出"], "愈"⟩,
  ⟨1259, "白头翁汤", ["不愈"], "更服"⟩]

theorem nonempty12B : notes12B.all (fun r => 0 < r.requires.length) := by decide

def powderData := rows <| [false,true].flatMap fun p => [false,true].map fun c =>
  obj [("text",flag p),("note",flag c),("compatible",flag
    (@decide (passages p c) (by unfold passages; infer_instance)))]

def findings : List Finding := [
  ⟨"SH05B.stopOnce", "桂枝汤“一服汗出病差”能否删去病差，照搬大青龙汤的停服条件？",
   [⟨"SH05B", 196, "若一服汗出病差，停後服，不必盡劑。若不汗，更服依前法"⟩,
    ⟨"SH06A", 306, "一服汗者，停後服。"⟩],
   ["只比较一服后的明文停服依据。不汗、已汗和未记区分，病差一项取有无依据。"],
   "一服汗出未给病差，只符合大青龙汤停后服的原句。桂枝汤汗况未记时，不能由本句推停也不能推更服。",
   .refuted, [``onceModels, ``gap, ``silence],
   rows ([some true,some false,none].flatMap fun s => [true,false].map fun b => obj [("sweat",optional flag s),("better",flag b),("guizhi_stop",flag (stopOnce true s b)),("daqinglong_stop",flag (stopOnce false s b)),("again",flag (repeatOnce s))])⟩,
  ⟨"SH07C.twoMethods", "一方二法能否靠一项便况决定去桂或加桂？",
   [⟨"SH07C", 736, "〔174〕傷寒八九日，風濕相摶，身體疼煩，不能自轉側，不嘔不渴，脈浮虛而濇者，桂枝附子湯主之。若其人大便鞕，小便自利者，去桂加白朮湯主之。"⟩,
    ⟨"SH07C", 742, "此本一方二法：以大便鞕、小便自利，去桂也；以大便不鞕、小便不利，當加桂。"⟩],
   ["限定本条风湿病程。大便硬与明确不硬、小便自利与明确不利各有正反值。未记以空值保留。"],
   "硬且自利、明确不硬且不利分别触发。交叉组合和缺一项均不能在两支间择定，亦无一组同触发两支。",
   .refuted, [``bothCases, ``noDouble],
   rows ([some true,some false,none].flatMap fun s => [some true,some false,none].map fun u => obj [("hard",optional flag s),("free",optional flag u),("remove",flag (adjust s u).1),("add",flag (adjust s u).2)])⟩,
  ⟨"SH11B.powder", "半夏散及汤的散法和末注是否必然矛盾？",
   [⟨"SH11B", 1105, "〔313〕少陰病，咽中痛，半夏散及湯主之。"⟩,
    ⟨"SH11B", 1108, "右三味，等分，各別搗篩已，合治之。白飲和，服方寸匕，日三服。若不能散服者，以水一升，煎七沸，內散兩方寸匕，更煮三沸，下火，令小冷，少少咽之。半夏有毒，不當散服。"⟩],
   ["以正文散法为一层，以末句不当散服为另一层。不能散服者的煎法不改作已经服散。",
    "只有把前层给出的许可强加到后层同一对象、同一时点、同一用法，才要求一处许可推出另一处许可。"],
   "分层存录相容。增加许可在两层间传递的假设，则与后层不当散服冲突。未据此判哪个文本层次应优先。",
   .conflict, [``separate, ``together],
   obj [("display",str "散服"),("cases",powderData)]⟩,
  ⟨"SH11B.inherited", "通脉四逆汤方后的三个去药动作能否全都直接作用于原列三味？",
   [⟨"SH11B", 1125, "〔317〕少陰病，下利清穀，裏寒外熱，手足厥逆，脈微欲絕，身反不惡寒。其人面色赤，或腹痛，或乾嘔，或咽痛，或利止脈不出者，通脈四逆湯主之。"⟩,
    ⟨"SH11B", 1127, "甘草（二兩，炙）　附子（大者一枚，生用，去皮，破八片）　乾薑（三兩，強人可四兩）"⟩,
    ⟨"SH11B", 1128, "右三味，以水三升，煮取一升二合，去滓，分溫再服。其脈即出者愈。面色赤者，加蔥九莖；腹中痛者，去蔥，加芍藥二兩；嘔者，加生薑二兩；咽痛者，去芍藥，加桔梗一兩；利止、脈不出者，去桔梗，加人參二兩。病皆與方相應者，乃服之。"⟩],
   ["只检验药名编辑。去药先要求名录中有该药。分别试从原列直接去葱、芍药、桔梗，以及先列加葱再分次替换的读法。",
    "名录说明加减的可行次序。未假定同一病程中面赤、腹痛、咽痛、利止脉不出全部同时出现。"],
   "原列三味均无待去药。三个直接去法都欠前提，若承接早先加法则可完成连续替换。尚不能据此裁定原文当作连续操作。",
   .refuted, [``editPaths, ``needsEarlier],
   obj [("display",str "通脉四逆汤方后"),("listed",strings initial),("chain",optional strings chained)]⟩,
  ⟨"SH13.afterword", "理中丸等方后所记的阶段、兼症或例外，逐项撤去会怎样？",
   [⟨"SH13", 1299, "右四味，搗篩，蜜和為丸，如雞子黃許大。以沸湯數合和一丸，研碎，溫服之，日三四、夜二服。腹中未熱，益至三四丸，然不及湯。湯法：以四物依兩數切，用水八升，煮取三升，去滓，溫服一升，日三服。若臍上築者，腎氣動也，去朮，加桂四兩；吐多者，去朮，加生薑三兩，下多者，還用朮；悸者，加茯苓二兩；渴欲得水者，加朮，足前成四兩半；腹中痛者，加人參，足前成四兩半；寒者，加乾薑，足前成四兩半；腹滿者，去朮，加附子一枚。服湯後，如食頃，飲熱粥一升許，微自溫，勿發揭衣被。"⟩,
    ⟨"SH13", 1310, "右四味，用水三升，煮取一升二合，去滓，內豬膽汁，分溫再服，其脈即來。無豬膽，以羊膽代之。"⟩],
   ["每条按所在方后文字单独取证，同一行可分多支。全取输入时仅核验给定条件能否支持相应说法。",
    "分支内各条件按次序列明。撤去其一后构造两个满足剩余前提的模型，分别保留和不保留结论。不否定其他条文有另外的依据。"],
   "所列 4 支各自可满足。任撤一项，单据此支均不再能定其结论。原文用量和服法限于底本校读。",
   .proved, [``nonempty13, ``exact, ``full, ``withdrawal, ``openAfterWithdrawal, ``MedicalHarness.Evidence.applies_iff, ``MedicalHarness.Evidence.no_derivation_open],
   rows (notes13.map encode)⟩,
  ⟨"SH14.afterword", "烧裈散等方后所记的阶段、兼症或例外，逐项撤去会怎样？",
   [⟨"SH14", 1319, "右一味，水服方寸匕。日三服。小便即利，陰頭微腫，此為愈矣。婦人病，取男子褌燒服。"⟩,
    ⟨"SH14", 1324, "右三味，以清漿水七升，空煮取四升，內枳實、梔子，煮取二升，下豉，更煮五六沸，去滓，溫分再服。覆令微似汗。若有宿食者，內大黃如博棋子大五六枚，服之愈。"⟩,
    ⟨"SH14", 1331, "右七味，異搗，下篩為散，更於臼中治之，白飲和，服方寸匕，日三服。小便利，止後服。"⟩],
   ["每条按所在方后文字单独取证，同一行可分多支。全取输入时仅核验给定条件能否支持相应说法。",
    "分支内各条件按次序列明。撤去其一后构造两个满足剩余前提的模型，分别保留和不保留结论。不否定其他条文有另外的依据。"],
   "所列 4 支各自可满足。任撤一项，单据此支均不再能定其结论。原文用量和服法限于底本校读。",
   .proved, [``nonempty14, ``exact, ``full, ``withdrawal, ``openAfterWithdrawal, ``MedicalHarness.Evidence.applies_iff, ``MedicalHarness.Evidence.no_derivation_open],
   rows (notes14.map encode)⟩,
  ⟨"SH22.afterword", "桂枝加葛根汤等方后所记的阶段、兼症或例外，逐项撤去会怎样？",
   [⟨"SH22", 1429, "右七味，以水一斗，先煮麻黃、葛根，減二升，去上沫，內諸藥，煮取三升，去滓，溫服一升，覆取微似汗，不須啜粥，餘如桂枝法。"⟩,
    ⟨"SH22", 1447, "於桂枝湯方內，去桂枝，加茯苓、白朮各三兩，餘依前法煎服。小便利則愈。"⟩,
    ⟨"SH22", 1454, "於梔子豉湯方內，加入甘草二兩，餘依前法。得吐，止後服。"⟩,
    ⟨"SH22", 1456, "於梔子豉湯方內，加生薑五兩，餘依前法。得吐，止後服。"⟩,
    ⟨"SH22", 1458, "於小柴胡湯方內，加芒硝六兩，餘依前法。服不解，更服。"⟩,
    ⟨"SH22", 1489, "於四逆湯方內，加入豬膽汁半合，餘依前法服；如無豬膽，以羊膽代之。"⟩],
   ["每条按所在方后文字单独取证，同一行可分多支。全取输入时仅核验给定条件能否支持相应说法。",
    "分支内各条件按次序列明。撤去其一后构造两个满足剩余前提的模型，分别保留和不保留结论。不否定其他条文有另外的依据。"],
   "所列 6 支各自可满足。任撤一项，单据此支均不再能定其结论。原文用量和服法限于底本校读。",
   .proved, [``nonempty22, ``exact, ``full, ``withdrawal, ``openAfterWithdrawal, ``MedicalHarness.Evidence.applies_iff, ``MedicalHarness.Evidence.no_derivation_open],
   rows (notes22.map encode)⟩,
  ⟨"SH05B.afterword", "桂枝汤等方后所记的阶段、兼症或例外，逐项撤去会怎样？",
   [⟨"SH05B", 196, "右五味，㕮咀三味，以水七升，微火煮取三升，去滓，適寒溫，服一升。服已須臾，歠熱稀粥一升餘，以助藥力。溫覆令一時許，遍身漐漐微似有汗者益佳，不可令如水流漓，病必不除。若一服汗出病差，停後服，不必盡劑。若不汗，更服依前法。又不汗，後服小促其間，半日許令三服盡。若病重者，一日一夜服，周時觀之，服一劑盡，病證猶在者，更作服，若不汗出，乃服至二、三劑。禁生冷、黏滑、肉麵、五辛、酒酪、臭惡等物。"⟩,
    ⟨"SH05B", 203, "右七味，以水一斗，先煮麻黃、葛根，減二升，去上沫，內諸藥，煮取三升，去滓。溫服一升。覆取微似汗，不須啜粥，餘如桂枝法將息及禁忌。"⟩,
    ⟨"SH05B", 255, "右六味，以水八升，煮取三升，去滓，溫服一升。小便利則愈。本云：桂枝湯，今去桂枝加茯苓、白朮。"⟩,
    ⟨"SH05B", 269, "右三味，以水三升，煮取一升二合，去滓，分溫再服。強人可大附子一枚、乾薑三兩。"⟩],
   ["每条按所在方后文字单独取证，同一行可分多支。全取输入时仅核验给定条件能否支持相应说法。",
    "分支内各条件按次序列明。撤去其一后构造两个满足剩余前提的模型，分别保留和不保留结论。不否定其他条文有另外的依据。"],
   "所列 10 支各自可满足。任撤一项，单据此支均不再能定其结论。原文用量和服法限于底本校读。",
   .proved, [``nonempty05B, ``exact, ``full, ``withdrawal, ``openAfterWithdrawal, ``MedicalHarness.Evidence.applies_iff, ``MedicalHarness.Evidence.no_derivation_open],
   rows (notes05B.map encode)⟩,
  ⟨"SH06A.afterword", "葛根汤等方后所记的阶段、兼症或例外，逐项撤去会怎样？",
   [⟨"SH06A", 280, "右七味，以水一斗，先煮麻黃、葛根，減二升，去白沫，內諸藥，煮取三升，去滓，溫服一升。覆取微似汗。餘如桂枝法將息及禁忌，諸湯皆仿此。"⟩,
    ⟨"SH06A", 297, "右四味，以水九升，先煮麻黃，減二升，去上沫，內諸藥，煮取二升半，去滓，溫服八合。覆取微似汗，不須啜粥。餘如桂枝法將息。"⟩,
    ⟨"SH06A", 306, "右七味，以水九升，先煮麻黃，減二升，去上沫，內諸藥，煮取三升，去滓，溫服一升，取微似汗。汗出多者，溫粉撲之。一服汗者，停後服。若復服，汗多亡陽，遂虛，惡風、煩躁、不得眠也。"⟩],
   ["每条按所在方后文字单独取证，同一行可分多支。全取输入时仅核验给定条件能否支持相应说法。",
    "分支内各条件按次序列明。撤去其一后构造两个满足剩余前提的模型，分别保留和不保留结论。不否定其他条文有另外的依据。"],
   "所列 5 支各自可满足。任撤一项，单据此支均不再能定其结论。原文用量和服法限于底本校读。",
   .proved, [``nonempty06A, ``exact, ``full, ``withdrawal, ``openAfterWithdrawal, ``MedicalHarness.Evidence.applies_iff, ``MedicalHarness.Evidence.no_derivation_open],
   rows (notes06A.map encode)⟩,
  ⟨"SH06B.afterword", "五苓散等方后所记的阶段、兼症或例外，逐项撤去会怎样？",
   [⟨"SH06B", 409, "右五味，搗為散，以白飲和服方寸匕，日三服。多飲暖水，汗出愈。如法將息。"⟩,
    ⟨"SH06B", 425, "右二味，以水四升，先煮梔子得二升半，內豉，煮取一升半，去滓，分為二服，溫進一服。得吐者，止後服。"⟩,
    ⟨"SH06B", 428, "右三味，以水四升，先煮梔子、甘草取二升半，內豉，煮取一升半，去滓，分二服，溫進一服。得吐者，止後服。"⟩,
    ⟨"SH06B", 431, "右三味，以水四升，先煮梔子、生薑取二升半，內豉，煮取一升半，去滓，分二服，溫進一服。得吐者，止後服。"⟩],
   ["每条按所在方后文字单独取证，同一行可分多支。全取输入时仅核验给定条件能否支持相应说法。",
    "分支内各条件按次序列明。撤去其一后构造两个满足剩余前提的模型，分别保留和不保留结论。不否定其他条文有另外的依据。"],
   "所列 4 支各自可满足。任撤一项，单据此支均不再能定其结论。原文用量和服法限于底本校读。",
   .proved, [``nonempty06B, ``exact, ``full, ``withdrawal, ``openAfterWithdrawal, ``MedicalHarness.Evidence.applies_iff, ``MedicalHarness.Evidence.no_derivation_open],
   rows (notes06B.map encode)⟩,
  ⟨"SH06C.afterword", "栀子厚朴汤等方后所记的阶段、兼症或例外，逐项撤去会怎样？",
   [⟨"SH06C", 440, "右三味，以水三升半，煮取一升半，去滓，分二服，溫進一服。得吐者，止後服。"⟩,
    ⟨"SH06C", 445, "右二味，以水三升半，煮取一升半，去滓，分二服，溫進一服。得吐者，止後服。"⟩,
    ⟨"SH06C", 484, "右七味，以水一斗二升，煮取六升，去滓，再煎取三升，溫服一升，日三服。若胸中煩而不嘔者，去半夏、人參，加栝蔞實一枚。若渴，去半夏，加人參合前成四兩半、栝蔞根四兩。若腹中痛者，去黃芩，加芍藥三兩。若脇下痞鞕，去大棗，加牡蠣四兩。若心下悸、小便不利者，去黃芩，加茯苓四兩。若不渴、外有微熱者，去人參，加桂枝三兩，溫服微汗愈。若欬者，去人參、大棗、生薑，加五味子半升、乾薑二兩。"⟩,
    ⟨"SH06C", 495, "右六味，以水七升，煮取三升，去滓，內飴，更上微火消解，溫服一升，日三服。嘔家不可用建中湯，以甜故也。"⟩],
   ["每条按所在方后文字单独取证，同一行可分多支。全取输入时仅核验给定条件能否支持相应说法。",
    "分支内各条件按次序列明。撤去其一后构造两个满足剩余前提的模型，分别保留和不保留结论。不否定其他条文有另外的依据。"],
   "所列 4 支各自可满足。任撤一项，单据此支均不再能定其结论。原文用量和服法限于底本校读。",
   .proved, [``nonempty06C, ``exact, ``full, ``withdrawal, ``openAfterWithdrawal, ``MedicalHarness.Evidence.applies_iff, ``MedicalHarness.Evidence.no_derivation_open],
   rows (notes06C.map encode)⟩,
  ⟨"SH06D.afterword", "柴胡加芒硝汤等方后所记的阶段、兼症或例外，逐项撤去会怎样？",
   [⟨"SH06D", 509, "右八味，以水四升，煮取二升，去滓，內芒硝，更煮微沸，分溫再服。不解，更作。"⟩,
    ⟨"SH06D", 516, "右五味，以水七升，煮取二升半，去滓，內芒硝，更上火微沸，下火，先食溫服五合，日三服，當微利。"⟩,
    ⟨"SH06D", 567, "右四味，以水五升，煮取三升，去滓，溫服一升。不下，更服。"⟩,
    ⟨"SH06D", 574, "右四味，搗分四丸，以水一升煮一丸，取七合服之。晬時當下血，若不下者，更服。"⟩],
   ["每条按所在方后文字单独取证，同一行可分多支。全取输入时仅核验给定条件能否支持相应说法。",
    "分支内各条件按次序列明。撤去其一后构造两个满足剩余前提的模型，分别保留和不保留结论。不否定其他条文有另外的依据。"],
   "所列 5 支各自可满足。任撤一项，单据此支均不再能定其结论。原文用量和服法限于底本校读。",
   .proved, [``nonempty06D, ``exact, ``full, ``withdrawal, ``openAfterWithdrawal, ``MedicalHarness.Evidence.applies_iff, ``MedicalHarness.Evidence.no_derivation_open],
   rows (notes06D.map encode)⟩,
  ⟨"SH07A.afterword", "大陷胸丸等方后所记的阶段、兼症或例外，逐项撤去会怎样？",
   [⟨"SH07A", 591, "右四味，搗篩二味，內杏仁、芒硝，合研如脂，和散，取如彈丸一枚；別搗甘遂末一錢匕，白蜜二合，水二升，煮取一升，溫，頓服之。一宿乃下。如不下，更服，取下為效。禁如藥法。"⟩,
    ⟨"SH07A", 600, "右三味，以水六升，先煮大黃，取二升，去滓，內芒硝，煮一兩沸，內甘遂末，溫服一升。得快利，止後服。"⟩,
    ⟨"SH07A", 624, "右三味，為散，內巴豆更於臼中杵之，以白飲和服。強人半錢匕，羸者減之。病在膈上必吐，在膈下必利。不利，進熱粥一杯；利過不止，進冷粥一杯。"⟩,
    ⟨"SH07A", 642, "右七味，以水一斗二升，煮取六升，去滓，再煎取三升，溫服一升，日三服。初服微煩，復服，汗出便愈。"⟩],
   ["每条按所在方后文字单独取证，同一行可分多支。全取输入时仅核验给定条件能否支持相应说法。",
    "分支内各条件按次序列明。撤去其一后构造两个满足剩余前提的模型，分别保留和不保留结论。不否定其他条文有另外的依据。"],
   "所列 11 支各自可满足。任撤一项，单据此支均不再能定其结论。原文用量和服法限于底本校读。",
   .proved, [``nonempty07A, ``exact, ``full, ``withdrawal, ``openAfterWithdrawal, ``MedicalHarness.Evidence.applies_iff, ``MedicalHarness.Evidence.no_derivation_open],
   rows (notes07A.map encode)⟩,
  ⟨"SH07B.afterword", "十枣汤等方后所记的阶段、兼症或例外，逐项撤去会怎样？",
   [⟨"SH07B", 658, "右三味，等分，各別搗為散，以水一升半，先煮大棗肥者十枚，取八合，去滓，內藥末。強人服一錢匕，羸人服半錢。溫服之，平旦服。若下後病不除者，明日更服加半錢，得快下利後，糜粥自養。"⟩,
    ⟨"SH07B", 711, "右二味，各別搗篩，為散已，合治之，取一錢匕。以香豉一合，用熱湯七合，煮作稀糜，去滓。取汁合散，溫，頓服之。不吐者，少少加；得快吐，乃止。諸亡血、虛家，不可與瓜蒂散。"⟩],
   ["每条按所在方后文字单独取证，同一行可分多支。全取输入时仅核验给定条件能否支持相应说法。",
    "分支内各条件按次序列明。撤去其一后构造两个满足剩余前提的模型，分别保留和不保留结论。不否定其他条文有另外的依据。"],
   "所列 8 支各自可满足。任撤一项，单据此支均不再能定其结论。原文用量和服法限于底本校读。",
   .proved, [``nonempty07B, ``exact, ``full, ``withdrawal, ``openAfterWithdrawal, ``MedicalHarness.Evidence.applies_iff, ``MedicalHarness.Evidence.no_derivation_open],
   rows (notes07B.map encode)⟩,
  ⟨"SH07C.afterword", "去桂加白术汤等方后所记的阶段、兼症或例外，逐项撤去会怎样？",
   [⟨"SH07C", 742, "右五味，以水六升，煮取兩升，去滓，分溫三服。初一服，其人身如痹，半日許復服之，三服都盡，其人如冒狀，勿怪。此以附子、朮並走皮內，逐水氣未得除，故使之耳，法當加桂四兩。此本一方二法：以大便鞕、小便自利，去桂也；以大便不鞕、小便不利，當加桂。附子三枚，恐多也。虛弱家及產婦，宜減服之。"⟩,
    ⟨"SH07C", 747, "右四味，以水六升，煮取三升，去滓，溫服一升，日三服。初取得微汗則解。能食汗止復煩者，將服五合，恐一升多者，宜服六七合為始。"⟩],
   ["每条按所在方后文字单独取证，同一行可分多支。全取输入时仅核验给定条件能否支持相应说法。",
    "分支内各条件按次序列明。撤去其一后构造两个满足剩余前提的模型，分别保留和不保留结论。不否定其他条文有另外的依据。"],
   "所列 9 支各自可满足。任撤一项，单据此支均不再能定其结论。原文用量和服法限于底本校读。",
   .proved, [``nonempty07C, ``exact, ``full, ``withdrawal, ``openAfterWithdrawal, ``MedicalHarness.Evidence.applies_iff, ``MedicalHarness.Evidence.no_derivation_open],
   rows (notes07C.map encode)⟩,
  ⟨"SH08C.afterword", "大承气汤等方后所记的阶段、兼症或例外，逐项撤去会怎样？",
   [⟨"SH08C", 826, "右四味，以水一斗，先煮二物，取五升，去滓，內大黃，更煮取二升，去滓，內芒硝，更上微火一兩沸，分溫再服。得下，餘勿服。"⟩,
    ⟨"SH08C", 829, "右三味，以水四升，煮取一升二合，去滓，分溫二服。初服當更衣，不爾者盡飲之，若更衣者，勿服之。"⟩],
   ["每条按所在方后文字单独取证，同一行可分多支。全取输入时仅核验给定条件能否支持相应说法。",
    "分支内各条件按次序列明。撤去其一后构造两个满足剩余前提的模型，分别保留和不保留结论。不否定其他条文有另外的依据。"],
   "所列 4 支各自可满足。任撤一项，单据此支均不再能定其结论。原文用量和服法限于底本校读。",
   .proved, [``nonempty08C, ``exact, ``full, ``withdrawal, ``openAfterWithdrawal, ``MedicalHarness.Evidence.applies_iff, ``MedicalHarness.Evidence.no_derivation_open],
   rows (notes08C.map encode)⟩,
  ⟨"SH08E.afterword", "茵陈蒿汤等方后所记的阶段、兼症或例外，逐项撤去会怎样？",
   [⟨"SH08E", 898, "右三味，以水一斗二升，先煮茵陳，減六升，內二味，煮取三升，去滓，分三服。小便當利，尿如皂莢汁狀，色正赤，一宿腹減，黃從小便去也。"⟩,
    ⟨"SH08E", 926, "右六味，蜜和丸，如梧桐子大，飲服十丸，日三服，漸加，以知為度。"⟩],
   ["每条按所在方后文字单独取证，同一行可分多支。全取输入时仅核验给定条件能否支持相应说法。",
    "分支内各条件按次序列明。撤去其一后构造两个满足剩余前提的模型，分别保留和不保留结论。不否定其他条文有另外的依据。"],
   "所列 3 支各自可满足。任撤一项，单据此支均不再能定其结论。原文用量和服法限于底本校读。",
   .proved, [``nonempty08E, ``exact, ``full, ``withdrawal, ``openAfterWithdrawal, ``MedicalHarness.Evidence.applies_iff, ``MedicalHarness.Evidence.no_derivation_open],
   rows (notes08E.map encode)⟩,
  ⟨"SH11B.afterword", "桃花汤等方后所记的阶段、兼症或例外，逐项撤去会怎样？",
   [⟨"SH11B", 1079, "右三味，以水七升，煮米令熟，去滓，溫服七合，內赤石脂末方寸匕，日三服。若一服愈，餘勿服。"⟩,
    ⟨"SH11B", 1103, "右二味，內半夏苦酒中，以雞子殼置刀環中，安火上，令三沸，去滓，少少含咽之。不差，更作三劑。"⟩,
    ⟨"SH11B", 1108, "右三味，等分，各別搗篩已，合治之。白飲和，服方寸匕，日三服。若不能散服者，以水一升，煎七沸，內散兩方寸匕，更煮三沸，下火，令小冷，少少咽之。半夏有毒，不當散服。"⟩,
    ⟨"SH11B", 1118, "右五味，以水三升，煮取一升，去滓，內膽汁、人尿，和令相得，分溫再服。若無膽，亦可用。"⟩,
    ⟨"SH11B", 1128, "右三味，以水三升，煮取一升二合，去滓，分溫再服。其脈即出者愈。面色赤者，加蔥九莖；腹中痛者，去蔥，加芍藥二兩；嘔者，加生薑二兩；咽痛者，去芍藥，加桔梗一兩；利止、脈不出者，去桔梗，加人參二兩。病皆與方相應者，乃服之。"⟩,
    ⟨"SH11B", 1133, "右四味，各十分，搗篩，白飲和，服方寸匕，日三服。欬者，加五味子、乾薑各五分，並主下利；悸者，加桂枝五分；小便不利者，加茯苓五分；腹中痛者，加附子一枚，炮令坼；泄利下重者，先以水五升，煮薤白三升，煮取三升，去滓，以散三方寸匕，內湯中，煮取一升半，分溫再服。"⟩],
   ["每条按所在方后文字单独取证，同一行可分多支。全取输入时仅核验给定条件能否支持相应说法。",
    "分支内各条件按次序列明。撤去其一后构造两个满足剩余前提的模型，分别保留和不保留结论。不否定其他条文有另外的依据。"],
   "所列 8 支各自可满足。任撤一项，单据此支均不再能定其结论。原文用量和服法限于底本校读。",
   .proved, [``nonempty11B, ``exact, ``full, ``withdrawal, ``openAfterWithdrawal, ``MedicalHarness.Evidence.applies_iff, ``MedicalHarness.Evidence.no_derivation_open],
   rows (notes11B.map encode)⟩,
  ⟨"SH12A.afterword", "乌梅丸等方后所记的阶段、兼症或例外，逐项撤去会怎样？",
   [⟨"SH12A", 1178, "右十味，異搗篩，合治之，以苦酒漬烏梅一宿，去核，蒸之五斗米下，飯熟搗成泥，和藥令相得，內臼中，與蜜，杵二千下，丸如梧桐子大。先食飲服十丸，日三服，稍加至二十九。禁生冷、滑物、臭食等。"⟩],
   ["每条按所在方后文字单独取证，同一行可分多支。全取输入时仅核验给定条件能否支持相应说法。",
    "分支内各条件按次序列明。撤去其一后构造两个满足剩余前提的模型，分别保留和不保留结论。不否定其他条文有另外的依据。"],
   "所列 1 支各自可满足。任撤一项，单据此支均不再能定其结论。原文用量和服法限于底本校读。",
   .proved, [``nonempty12A, ``exact, ``full, ``withdrawal, ``openAfterWithdrawal, ``MedicalHarness.Evidence.applies_iff, ``MedicalHarness.Evidence.no_derivation_open],
   rows (notes12A.map encode)⟩,
  ⟨"SH12B.afterword", "麻黄升麻汤等方后所记的阶段、兼症或例外，逐项撤去会怎样？",
   [⟨"SH12B", 1225, "右十四味，以水一斗，先煮麻黃一兩沸，去上沫，內諸藥，煮取三升，去滓，分溫三服。相去如炊三斗米頃，令盡，汗出愈。"⟩,
    ⟨"SH12B", 1259, "右四味，以水七升，煮取二升，去滓，溫服一升。不愈，更服一升。"⟩],
   ["每条按所在方后文字单独取证，同一行可分多支。全取输入时仅核验给定条件能否支持相应说法。",
    "分支内各条件按次序列明。撤去其一后构造两个满足剩余前提的模型，分别保留和不保留结论。不否定其他条文有另外的依据。"],
   "所列 2 支各自可满足。任撤一项，单据此支均不再能定其结论。原文用量和服法限于底本校读。",
   .proved, [``nonempty12B, ``exact, ``full, ``withdrawal, ``openAfterWithdrawal, ``MedicalHarness.Evidence.applies_iff, ``MedicalHarness.Evidence.no_derivation_open],
   rows (notes12B.map encode)⟩]

end MedicalHarness.Studies.SHMoreSteps
