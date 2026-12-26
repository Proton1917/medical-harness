import MedicalHarness.Studies.WBMoreNotes4

/-! 有上下文根据才接续因果解释。所证是给定读法内的蕴涵。 -/
namespace MedicalHarness.Studies.WBMoreMechanisms
open MedicalHarness.Research MedicalHarness.Export

/-- 《疳疾论》“汗多而营血愈虚，血虚故肢体日瘦”。
    是否用“营血愈虚”满足下句“血虚”，作为另一个条件。 -/
structure Gan where
  center : Prop
  failed : Prop
  weak : Prop
  sweaty : Prop
  depleted : Prop
  blood : Prop
  wasting : Prop

def Steps (x : Gan) :=
  (x.center → x.failed → x.weak) ∧ (x.weak → x.sweaty) ∧
  (x.sweaty → x.depleted) ∧ (x.blood → x.wasting)
def Bridge (x : Gan) := x.depleted → x.blood

def full : Gan := ⟨True,True,True,True,True,True,True⟩
def gap : Gan := { full with blood := False, wasting := False }

theorem consistent : Steps full ∧ Bridge full ∧ full.center ∧ full.failed ∧ full.wasting :=
  ⟨⟨fun _ => id,id,id,id⟩,id,trivial,trivial,trivial⟩

theorem connect {x : Gan} (s : Steps x) (b : Bridge x) (c : x.center) (f : x.failed) :
    x.weak ∧ x.sweaty ∧ x.depleted ∧ x.wasting :=
  let first := s.1 c f
  let second := s.2.1 first
  let third := s.2.2.1 second
  ⟨first,second,third,s.2.2.2 (b third)⟩

theorem broken : Steps gap ∧ gap.center ∧ gap.failed ∧ gap.depleted ∧
    ¬Bridge gap ∧ ¬gap.wasting :=
  ⟨⟨fun _ => id,id,id,id⟩,trivial,trivial,trivial,fun b => b trivial,id⟩

/-- 暑温大纲与第二十八条注中，“不兼湿”的时间和对象是否相同。 -/
structure Summer where
  summer : Prop
  cough : Prop
  dampOrigin : Prop
  dampInCough : Prop

def Read (s : Summer) :=
  (s.summer → s.dampOrigin) ∧ (s.summer → s.cough → ¬s.dampInCough)

def localCase : Summer := ⟨True,True,True,False⟩

theorem distinct : Read localCase ∧ localCase.summer ∧ localCase.cough :=
  ⟨⟨id,fun _ _ => id⟩,trivial,trivial⟩

theorem merge_conflict {s : Summer} (h : Read s) (a : s.summer) (b : s.cough)
    (carry : s.dampOrigin → s.dampInCough) : False :=
  h.2 a b (carry (h.1 a))

/-- 痰饮篇的“十有八九”与“一二”仅按定性多数和保留例外试读。 -/
def Cases (warm clear : Nat) := 0 < clear ∧ clear < warm

theorem nonuniform :
    Cases 8 1 ∧ Cases 9 2 ∧ ∀ a b, Cases a b → a < a + b :=
  ⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩,fun _ _ h => Nat.lt_add_of_pos_right h.1⟩

/-- 五苓散加减的作者治验与所引仲景条件分开。 -/
def attribution : List (Nat × String × String) :=
  [(676,"理中汤分量加减","称照录"),
   (681,"五苓散格阳加干姜","作者治验"),
   (1202,"饮家阴吹","作者治验")]

theorem labels :
    (attribution.filter (fun x => x.2.2 == "作者治验")).map Prod.fst = [681,1202] ∧
    (attribution.filter (fun x => x.2.2 == "称照录")).map Prod.fst = [676] := by decide

def findings : List Finding := [
  { id := "WB06C.gan"
    question := "仅沿疳疾论所述中焦受伤、无以行悍气一支，何时可接到肢体日瘦？"
    evidence := [
      ⟨"WB06C", 1584, "疳者，干也，人所共知。不知干生於濕，濕生於土虛，土虛生於飲食不節，飲食不節，生於兒之父母愛其子，惟恐其兒之飢渴也。蓋小兒之臟腑薄弱，能化一合者，與一合有半，即不能化，而脾氣鬱矣。再小兒初能飲食，見食即愛，不擇精粗，不知滿足，及脾氣已鬱而不舒，有拘急之象，兒之父母，猶認為飢渴而強與之。日復一日，脾因鬱而水穀之氣不化。水穀之氣不化而脾愈郁，不為胃行津液，濕斯停矣。土惡濕，濕停而脾胃俱病矣。中焦受氣，取汁變化而赤，是謂血，中焦不受水穀之氣，無以生血而血乾矣。再水穀之精氣，內入五臟，為五臟之汁；水穀之悍氣，循太陽外出，捍衛外侮之邪而為衛氣。中焦受傷，無以散精氣，則五臟之汁亦干；無以行悍氣，而衛氣亦餒，衛氣餒故多汗，汗多而營血愈虛，血虛故肢體日瘦，中焦濕聚不化而腹滿，腹日滿而肢愈瘦，故曰干生於濕也。醫者誠能識得干生於濕，濕生於土虛，且扶土之不暇，猶敢恣用苦寒，峻傷其胃氣，重泄其脾氣哉！治法允推東垣、錢氏、陳氏、薛氏、葉氏，誠得仲景之心法者也。疏補中焦，第一妙法；升降胃氣，第二妙法；升陷下之脾陽，第三妙法；甘淡養胃，第四妙法；調和營衛，第五妙法；食後擊鼓，以鼓動脾陽，第六妙法（即古者以樂侑食之義，鼓盪陽氣，使之運用也）；《難經》謂傷其脾胃者，調其飲食，第七妙法；如果生有疳蟲，再少用苦寒酸辛，如蘆薈、胡黃連、烏梅、使君、川椒之類，此第八妙法；若見疳即與苦寒殺蟲便誤矣，考潔古、東垣，每用丸藥緩運脾陽，緩宣胃氣，蓋有取乎渣質有形，與湯藥異岐，亦第九妙法也。"⟩]
    premises := ["仅取卫气馁、多汗、营血愈虚、血虚致瘦这一方向。另以同段相接为据，试加营血愈虚足以满足下句血虚，不设全书同义。","初始给定中焦受伤、无以行悍气。比较允许与不允许接续的两个读法。"]
    result := "加接续条件后，由前两项可依次推出卫气馁、多汗、营血愈虚和日瘦。撤去接续条件后，即便前三个中间判断均成立，日瘦也可不成立。"
    status := .proved
    proofs := [``consistent,``connect,``broken]
    data := Json.obj [("sequence",.strings ["中焦受伤且无以行悍气","卫气馁","多汗","营血愈虚","血虚","肢体日瘦"]),
      ("conditional_link",.strings ["营血愈虚","血虚"])] },
  { id := "WB01D.damp"
    question := "暑必兼湿与咳声清高一支偏火不兼湿，何种读法下会发生冲突？"
    evidence := [
      ⟨"WB01D", 210, "此標暑溫之大綱也。按溫者熱之漸，熱者溫之極也。溫盛為熱，木生火也。熱極濕動，火生土也。上熱下濕，人居其中而暑成矣。若純熱不兼濕者，仍歸前條溫熱例，不得混入暑也。形似傷寒者，謂頭痛、身痛、發熱惡寒也。水火極不同性，各造其偏之極，反相同也。故經謂水極而似火也，火極而似水也。傷寒，傷於水氣之寒，故先惡寒而後發熱，寒鬱人身衛陽之氣而為熱也，故仲景《傷寒論》中，有已發熱或未發熱之文。若傷暑則先發熱，熱極而後惡寒，蓋火盛必剋金，肺性本寒，而復惡寒也。然則傷暑之發熱惡寒雖與傷寒相似，其所以然之故實不同也，學者誠能究心於此，思過半矣。脈洪大而數，甚則芤，對傷寒之脈浮緊而言也。獨見於右手者，對傷寒之左脈大而言也，右手主上焦氣分，且火剋金也，暑從上而下，不比傷寒從下而上，左手主下焦血分也，故傷暑之左脈反小於右。口渴甚面赤者，對傷寒太陽證面不赤，口不渴而言也；火爍津液，故口渴，火甚未有不煩者，面赤者，煩也，煩字從火後頁，謂火現於面也。汗大出者，對傷寒汗不出而言也。首白虎例者，蓋白虎乃秋金之氣，所以退煩暑，白虎為暑溫之正例也。其源出自《金匱》，守先聖之成法也。"⟩,
      ⟨"WB01D", 219, "溫病最忌辛溫，暑病不忌者，以暑必兼濕，濕為陰邪，非溫不解，故此方香薷、厚朴用辛溫，而余則佐以辛涼云。下文濕溫論中，不惟不忌辛溫，且用辛熱也。"⟩,
      ⟨"WB01D", 238, "二八、手太陰暑溫，但咳無痰，咳聲清高者，清絡飲加甘草、桔梗，甜杏仁、麥冬、知母主之。"⟩,
      ⟨"WB01D", 239, "咳而無痰，不嗽可知，咳聲清高，金音清亮，久咳則啞，偏於火而不兼濕也。即用清絡飲，清肺絡中無形之熱，加甘、桔開提，甜杏仁利肺而不傷氣，麥冬、知母保肺陰而制火也。"⟩]
    premises := ["先将暑邪成因的兼湿与本支咳候所兼的湿分开，给定手太阴暑温但咳无痰、咳声清高。","再额外要求凡成因有湿，当前咳候也必兼湿。这一传递条件需另证。"]
    result := "分开对象有模型。若再加必然传递，咳候既兼湿又不兼湿，产生矛盾。不能据此直接裁定作者原意。"
    status := .conflict
    proofs := [``distinct,``merge_conflict]
    data := Json.obj [("origin",.flag true),("current",.flag false),("qualifiers",.strings ["但咳","无痰","咳声清高"])] },
  { id := "WB03F.exceptions"
    question := "饮病当温是否覆盖饮病的每一例？"
    evidence := [
      ⟨"WB03F", 1189, "四十八、喘咳息促，吐稀涎，脈洪數，右大於左，喉啞，是為熱飲，麻杏石甘湯主之。"⟩,
      ⟨"WB03F", 1190, "《金匱》謂病痰飲者，當以溫藥和之。蓋飲屬陰邪，非溫不化，故飲病當溫者，十有八、九，然當清者，亦有一、二。如此證息促，知在上焦；涎稀，知非勞傷之咳，亦非火邪之但咳無痰而喉啞者可比；右大於左，純然肺病，此乃飲邪隔拒，心氣壅遏，肺氣不能下達。音出於肺，金實不鳴。故以麻黃中空而達外，杏仁中實而降里，石膏辛淡性寒，質重而氣清輕，合麻杏而宣氣分之鬱熱，甘草之甘以緩急，補土以生金也。按此方，即大青龍之去桂枝、薑、棗者也。"⟩,
      ⟨"WB03F", 1200, "《金匱》謂乾薑、桂枝為熱藥也，服之當遂渴，今反不渴者，飲也。是以不渴定其為飲，人所易知也。又云：「水在肺，其人渴」，是飲家亦有渴症，人所不知。今人見渴投涼，輕則用花粉、冬、地，重則用石膏、知母，全然不識病情。蓋火咳無痰，勞咳膠痰，飲咳稀痰，兼風寒則難出」，不兼風寒則易出，深則難出，淺則易出。其在上焦也，郁遏肺氣，不能清肅下降，反挾心火上升爍咽，渴欲飲水，愈飲愈渴，飲後水不得行，則愈飲愈咳，愈咳愈渴，明知其為飲而渴也，用辛何妨，《內經》所謂辛能潤是也。以乾薑峻散肺中寒水之氣，而補肺金之體，使肺氣得宣，而渴止咳定矣。其在中焦也，水停心下，郁遏心氣不得下降，反來上爍咽喉，又格拒腎中真液，不得上潮於喉，故嗌乾而渴也。重用枳實急通幽門，使水得下行而臟氣各安其位，各司其事，不渴不咳矣。其在下焦也，水鬱膀胱，格拒真水不得外滋上潮，且邪水旺一分，真水反虧一分，藏真水者，腎也，腎惡燥，又腎脈入心，由心入肺，從肺繫上循喉嚨，平人之不渴者；全賴此脈之通調，開竅於舌下玉英、廉泉，今下焦水積而腎脈不得通調，故亦渴也。附子合生姜為真武法，補北方司水之神，使邪水暢流，而真水滋生矣。大抵飲家當惡水，不渴者其病猶輕，渴者其病必重。如溫熱應渴，渴者猶輕，不渴者甚重，反象也。所謂加者，於應用方中，重加之也。"⟩,
      ⟨"WB03F", 1202, "《金匱》謂陰吹正喧，豬膏發煎主之。蓋以胃中津液不足，大腸津液枯槁，氣不後行，逼走前陰，故重用潤法，俾津液充足流行，濁氣仍歸舊路矣。若飲家之陰吹，則大不然。蓋痰飲蟠踞中焦，必有不寐、不食、不飢、不便、惡水等證，脈不數而遲弦，其為非津液之枯槁，乃津液之積聚胃口可知。故用九竅不和，皆屬胃病例，峻通胃液下行，使大腸得胃中津液滋潤而病如失矣。此證系余治驗，故附錄於此，以開一條門徑。"⟩]
    premises := ["只在一个有限模型里把温与清暂作互斥两组。十有八九、亦有一二先按前组较多、后组非空作定性读法，示例数不作病例统计。"]
    result := "只要清法组非空，温法组数就严格少于合计。上焦热饮的讨论和饮家亦有渴证之说，不支持将温法读成没有例外。"
    status := .refuted
    proofs := [``nonuniform]
    data := Json.obj [("reading",.str "当温者多而当清者存在"), ("original",.strings ["十有八、九","亦有一、二"])] },
  { id := "WB02G.experience"
    question := "理中汤加减的照录声明能否覆盖后列五苓散格阳加味？"
    evidence := [
      ⟨"WB02G", 676, "理中湯方（甘熱微苦法，此方分量以及後加減法，悉照《金匱》原文，用者臨時斟酌）"⟩,
      ⟨"WB02G", 679, "〔加減法〕若臍上築者，腎氣動也，去朮加桂四兩。吐多者，去朮加生薑三兩。下多者還用術。悸者加茯苓二兩。渴欲飲水者，加朮足前成四兩半。腹中痛者，加人參足前成四兩半。寒者，加乾薑足前成四兩半。腹滿者，去朮加附子一枚。服湯後，如食頃，飲熱粥一升許，微自汗，勿發揭衣服。"⟩,
      ⟨"WB02G", 680, "五苓散（方見前）"⟩,
      ⟨"WB02G", 681, "〔加減法〕腹滿者，加厚朴、廣皮各一兩。渴甚面赤，脈大緊而急，扇扇不知涼，飲冰不知冷，腹痛甚，時時躁煩者，格陽也，加乾薑一兩五錢（此條非仲景原文，余治驗也）。"⟩,
      ⟨"WB03F", 1202, "《金匱》謂陰吹正喧，豬膏發煎主之。蓋以胃中津液不足，大腸津液枯槁，氣不後行，逼走前陰，故重用潤法，俾津液充足流行，濁氣仍歸舊路矣。若飲家之陰吹，則大不然。蓋痰飲蟠踞中焦，必有不寐、不食、不飢、不便、惡水等證，脈不數而遲弦，其為非津液之枯槁，乃津液之積聚胃口可知。故用九竅不和，皆屬胃病例，峻通胃液下行，使大腸得胃中津液滋潤而病如失矣。此證系余治驗，故附錄於此，以開一條門徑。"⟩]
    premises := ["限作者明言的归属。理中汤方题所称照录只管其分量和后加减。以非仲景原文、余治验也的自注确定格阳加味的层次。"]
    result := "五苓散格阳加干姜和饮家阴吹均属作者自称治验。照录声明不能跨方迁移。未据此确认前书底本逐字相同。"
    status := .proved
    proofs := [``labels]
    data := Json.rows (attribution.map fun (i,topic,role) =>
      .obj [("line",.num i), ("subject",.str topic),("role",.str role)]) }]

end MedicalHarness.Studies.WBMoreMechanisms
