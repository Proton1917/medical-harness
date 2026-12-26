import MedicalHarness.Studies.JG23
import MedicalHarness.Studies.JG24
import MedicalHarness.Studies.JG25

/-! 本次核读针对未编号的方后语和附注。只比较文本的接续、归属、条件与
    论述角色，保留原有引文定位。原书效果陈述不能当作观察结果。 -/
namespace MedicalHarness.Studies.Appendix
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.JGCore

structure Note where
  source : Quote
  reading : String
  paragraph : String

/-- 保留原问题中的短引，方后语的先后和或然限定仍须整段回查。 -/
def Note.whole (n : Note) : Quote := {n.source with fragment := n.paragraph}

def related (bs : List Branch) (xs : List Note) :=
  xs.all fun n => bs.any fun b => b.source.line == n.source.line

theorem located {bs : List Branch} {xs : List Note} (h : related bs xs = true)
    {n : Note} (member : n ∈ xs) :
    ∃ b ∈ bs, b.source.line = n.source.line := by
  simpa [related, List.all_eq_true, List.any_eq_true] using
    (List.all_eq_true.mp h n member)

def encode (xs : List Note) := Json.array <| xs.map fun n =>
  Json.obj [("line",.num n.source.line),("anchor",.str n.source.fragment),("reading",.str n.reading)]

def j23 : List Note := [
  ⟨JG23.q3001,"方题后为他书引述，括内另列剂型，不能增计为本篇另一主方。","三物備急丸方：（見《千金》司空裴秀為散用亦可。先和成汁，乃傾口中，令從齒間得入，至良驗。）"⟩,
  ⟨JG23.q3003,"按先后、若、未差等词切开。初次、追述未差和追加三者有依赖，保存条件另列。","右藥各須精新，先搗大黃、乾薑為末，研巴豆內中，合治一千杵，用為散，蜜和丸亦佳，密器中貯之，莫令歇。主心腹諸卒暴百病，若中惡客忤，心腹脹滿，卒痛如錐刺，氣急口噤，停尸卒死者，以煖水苦酒服大豆許三四丸，或不下，捧頭起，灌令下咽，須臾當差，如未差，更與三丸，當腹中鳴，即吐下便差。若口噤，亦須折齒灌之。"⟩,
  ⟨JG23.q3008,"前承独立方题，只有当前短句，后面的又方另起。","薤搗汁，灌鼻中。"⟩,
  ⟨JG23.q3010,"承接又方，与下一行的主语不同。","雄雞冠，割取血，管吹內鼻中。"⟩,
  ⟨JG23.q3011,"同一标题下另换材料和量词，不能合入前一行的数量。","豬脂如雞子大，苦酒一升，煮沸灌喉中。"⟩,
  ⟨JG23.q3012,"末句为原文结果声称，不充作见证。","雞肝及血，塗面上，以灰圍四旁，立起。"⟩,
  ⟨JG23.q3013,"二七为一处计数，不能直接读作二十七。","大豆二七粒，以雞子白并酒和，盡以吞之。"⟩,
  ⟨JG23.q3015,"两种单位的数量与末端程度限制分开。","礬石半斤，以水一斗半煮消，以漬腳，令沒踝。"⟩,
  ⟨JG23.q3017,"题中的对象限定与句尾效果语各自保留。","騎牛臨面，搗薤汁灌耳中，吹皂莢末鼻中，立效。"⟩,
  ⟨JG23.q3019,"顺序词在先，括注另述判断，不能归为同一层。","灸手足兩爪後十四壯了，飲以五毒諸膏散。（有巴豆者。）"⟩,
  ⟨JG23.q3021,"多段并述，量词各有对象，末字为原文后果。","馬屎一升，水三斗，煮取二斗以洗之，又取牛洞（稀糞也）一升，溫酒灌口中。灸心下一寸，臍上三寸，臍下四寸，各一百壯，差。"⟩,
  ⟨JG23.q3023,"分号前后两层，保留后句限定。","狗屎一丸，絞取汁以灌之；無濕者，水煮乾者，取汁。"⟩,
  ⟨JG23.q3025,"另有明确动作主体，不合并成单一事件。","菖蒲屑，內鼻兩孔中吹之，令人以桂屑著舌下。"⟩,
  ⟨JG23.q3027,"承前一个又方，位置量词与结果语不同。","剔取左角髮方寸，燒末，酒和，灌令入喉立起。"⟩,
  ⟨JG23.q3028,"括注列有或然条件和后续分支，未出现的条件不补否定。","救卒死，客忤死，還魂湯主之方：（《千金方》云：主卒忤鬼擊飛尸，諸奄忽氣絕，無復覺，或已無脈，口噤拗不開，去齒下湯。湯下口不下者，分病人髮左右，捉帱肩引之。藥下復增取一升，須臾立蘇。）"⟩,
  ⟨JG23.q3035,"区分多人叙述、特定条件和时间次序。原文末尾的全称断语不构成独立事实。","徐徐抱解，不得截繩，上下安被臥之，一人以腳踏其兩肩，手少挽其髮，常弦弦勿縱之；一人以手按據胸上，數動之；一人摩捋臂脛，屈伸之。若已僵，但漸漸強屈之，并按其腹，如此一炊頃，氣從口出，呼吸眼開，而猶引按莫置，亦勿苦勞之，須臾，可少與桂枝湯及粥清，含與之，令濡喉，漸漸能嚥，及稍止，若向令兩人以管吹其兩耳朵，此法最善，無不活也。"⟩,
  ⟨JG23.q3036,"另起一段，否定词限制的对象与下句的转折分开。","凡中暍死，不可使得冷，得冷便死，療之方："⟩,
  ⟨JG23.q3037,"一般限制、原因解释和有条件的亦可分开。把亦可扩成无条件会改变所支持的情形。","屈草帶，繞暍人臍，使三兩人溺其中，令溫。亦可用熱泥和屈草，亦可扣瓦碗底，按及車缸，以著暍人，取令溺須得流去，此謂道路窮，卒無湯當令溺其中，欲使多人溺，取令溫，若湯，便可與之，不可泥及車缸，恐此物冷，暍既在夏月，得熱泥土，暖車缸，亦可用也。"⟩,
  ⟨JG23.q3039,"仅承接当前题，首尾范围和下句例外分开。","取灶中灰兩石餘，以埋人，從頭至足，水出七孔，即活。"⟩,
  ⟨JG23.q3043,"右七味回指前一行，先字回叙较早事件，结果词另外记录。","右七味，以童子小便，量多少，煎成湯，內酒一大盞，次下大黃，去滓，分溫三服，先剉敗蒲席半領，煎湯浴，衣被蓋覆，斯須，通利數行，痛楚立差，利及浴水赤，勿怪，即瘀血也。"⟩]

def j24 : List Note := [
  ⟨JG24.q3068,"承接前方题，保留原量单位。","黃蘗屑，搗服方寸匕。"⟩,
  ⟨JG24.q3070,"亦良与亦得分别收束，不能据并列断定合用。","燒犬屎，酒服方寸匕，每服人乳汁亦良。飲生韭汁三升，亦得。"⟩,
  ⟨JG24.q3072,"数为约数，即解为原文的声称，另有后续文字。","大豆濃煮汁，飲數升即解，亦治狸肉漏脯等毒。"⟩,
  ⟨JG24.q3074,"长度、起量、余量和分取量不能相加。","掘地深三尺，取其下土三升，以水五升，煮數沸，澄清汁，飲一升即愈。"⟩,
  ⟨JG24.q3076,"处理次序与数升和愈的陈述分别定位。","水浸豆豉，絞取汁，服數升愈。"⟩,
  ⟨JG24.q3087,"二七的计数和每日次数为不同量，括注另有选择依据。","雄鼠屎二七粒，末之，水和服，日再服。（屎尖者是。）"⟩,
  ⟨JG24.q3088,"又方另述，不能承上句括注。","又方：人垢取方寸匕，服之佳。"⟩,
  ⟨JG24.q3092,"后一个又方仍按当下题名定位。","又方：煮蘆根汁，飲之良。"⟩,
  ⟨JG24.q3100,"立愈为所称结果，仅保留原文层次。","飲人乳汁一升，立愈。"⟩,
  ⟨JG24.q3102,"后句省略主语，保持承接待核。","以泔洗頭，飲一升，愈。"⟩,
  ⟨JG24.q3103,"起量和余量分别定位，不替换前一行的对象。","牛肚細切，以水一斗，煮取一升，暖飲之，大汗出者愈。"⟩,
  ⟨JG24.q3105,"即解为所称结果，原行无句号，同样有独立边界。","甘草煮汁，飲之即解"⟩,
  ⟨JG24.q3123,"右一味只指前列，另有分次与原文评价。","右一味，以沸湯三升和取汁，分三服，利下肉方，大驗。"⟩,
  ⟨JG24.q3138,"条件限定原文中鸟兽的一种情形，不能扩大到全部鸟兽。","鳥獸有中毒箭死者，其肉有毒，解之方："⟩,
  ⟨JG24.q3139,"及连接两项，区别于上一段条件和结果。","大豆煮汁，及鹽汁，服之解。"⟩,
  ⟨JG24.q3162,"右三味与大小升的区别单列，未假定两升同量。","右三味，以水一大升，煮至小升，頓服即消。"⟩,
  ⟨JG24.q3170,"即解与方名分层，不作现代事实。","蘆根煮汁，服之即解。"⟩,
  ⟨JG24.q3176,"前后两项以亦可相联，保留形式差异。","冬瓜汁，飲二升，食冬瓜亦可。"⟩]

def j25 : List Note := [
  ⟨JG25.q3202,"一二区间和并列各项分开。并解暂读为分别声称，不作同时必要。","人糞汁飲一升，土漿飲一二升，大豆濃煎汁飲之。服諸吐利藥，并解。"⟩,
  ⟨JG25.q3206,"本段先列两项，后两行的或句另列候选。","肉桂，煎汁飲之，飲冷水一二升。"⟩,
  ⟨JG25.q3207,"第一个和第二个或句并列。","或食蒜，或飲地漿。"⟩,
  ⟨JG25.q3208,"第三个或句与前行平行，另以并解收束。","或濃煮豉汁飲之。並解。"⟩,
  ⟨JG25.q3246,"短句承接方题，原文未给确切量。","豉濃煮汁飲之。"⟩,
  ⟨JG25.q3249,"右一味、起量、所余和分次各用本身的单位。","右一味，水六升，煮取二升，分溫二服。鉤吻生地傍無他草，其莖有毛者，以此別之。"⟩,
  ⟨JG25.q3251,"即解是陈述者断言，不能推出其他分支同样有效。","甘草煮汁，服之即解。"⟩,
  ⟨JG25.q3254,"每日次数和所述形态数量分开，保留比拟。","右一味，日兩度，服之，吐出如蜥蜴三五枚，差。"⟩,
  ⟨JG25.q3256,"数次不精确化为固定整数。","黎穰煮汁，數服之解。"⟩,
  ⟨JG25.q3280,"亦佳为又一分支，前项的限定不能自动转给此项。","犀角湯亦佳。"⟩,
  ⟨JG25.q3285,"原载后果附着于本句条件，不得抽为无条件结论。","商陸，以水服，殺人。"⟩,
  ⟨JG25.q3286,"按原句保留前置情形及中间过程，不能只按名称检索断定后果。","葶藶子，傅頭瘡，藥成入腦，殺人。"⟩,
  ⟨JG25.q3287,"并举人和六畜，量词与末句更换对象的可能性分别保留。","水銀入人耳及六畜等，皆死。以金銀著耳邊，水銀則吐。"⟩,
  ⟨JG25.q3289,"多字没有给确定比例，末句另有前提，不能将两项合为全称保证。","凡諸毒，多是假毒以投，無知時宜煮甘草薺苨汁飲之，通除諸毒藥。"⟩]

#guard (j23 ++ j24 ++ j25).all (fun n => n.paragraph.contains n.source.fragment)

theorem sources23 : related JG23.branches j23 = true ∧ j23.length = 20 := by decide
theorem sources24 : related JG24.branches j24 = true ∧ j24.length = 18 := by decide
theorem sources25 : related JG25.branches j25 = true ∧ j25.length = 14 := by decide

def Conditional (p q specific : Prop) := (p ∧ ¬specific → ¬q) ∧ (p ∧ specific → q)
theorem compatible : Conditional True True True ∧ Conditional True False False := by simp [Conditional]
theorem losingScope {p q r : Prop} (h : Conditional p q r) (base : p) (special : r)
    (unconditional : p → ¬q) : False := unconditional base (h.2 ⟨base,special⟩)

def Alternatives (a b pickedA pickedB : Prop) :=
  a ∧ b ∧ (pickedA ∨ pickedB) ∧ (pickedA → a) ∧ (pickedB → b)
theorem eitherOne :
    Alternatives True True True False ∧ Alternatives True True False True := by simp [Alternatives]
theorem notJoint : ¬ ∀ a b x y, Alternatives a b x y → x ∧ y :=
  fun h => (h _ _ _ _ eitherOne.1).2

def orWords (a b c : Bool) := a || b || c
def combos := [false,true].flatMap fun a => [false,true].flatMap fun b =>
  [false,true].map fun c => (a,b,c)
theorem distinction :
    combos.length = 8 ∧ (combos.countP fun (a,b,c) => orWords a b c) = 7 ∧
    (combos.countP fun (a,b,c) => a && b && c) = 1 := by decide

def findings : List Finding := [
  ⟨"JG23.turn","先有限制、后见亦可时，若忽略后句的特殊条件，会出现什么差异？",
    j23.map Note.whole,
    ["第 3037 行按带有例外的限制读。在同一对象和前情下，另设具体情形决定例外是否适用。未定所指时只给条件结论。",
     "附带回看此篇方下的时间、另起、引述与评价。所列 20 处限于重点语句。"],
    "适用与不适用例外各有相容模型。若保留例外中的许可，同时把一般限制加强为一律禁止，才在该情形冲突。",.proved,
    [``located,``sources23,``compatible,``losingScope],encode j23⟩,
  ⟨"JG24.also","本篇又方文字两次称可，能否推出两项必须同时采用？",
    j24.map Note.whole,["按文本并列许可理解。为检验能否推出必须合用，额外假设至少取其中一项。"],
    "即使要求至少取一项，仍有只取各自一项的两个模型。另有条件不能从同一个题名直接继承。",.refuted,
    [``located,``sources24,``eitherOne,``notJoint],encode j24⟩,
  ⟨"JG25.orScope","第 3207、3208 行的三个或句，若读成至少一项，与读成三项皆备是否相同？",
    j25.map Note.whole,["只对连续三处或句设三个真假输入，前行和末句的管辖范围另议。"],
    "八种取值下，至少一项有七种，三项皆备只有一种。这个对照不裁定并解的实际所指。",
    .refuted,[``located,``sources25,``distinction],.obj [("逐段",encode j25),
      ("对照",.array (combos.map fun (a,b,c) => .array [.flag a,.flag b,.flag c,.flag (orWords a b c),.flag (a&&b&&c)]))]⟩]

end MedicalHarness.Studies.Appendix
