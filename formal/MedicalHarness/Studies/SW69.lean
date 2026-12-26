import MedicalHarness.Research
import MedicalHarness.Studies.SWCore

namespace MedicalHarness.Studies.SW69
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.SWCore

def rules : List Rule := [
  ⟨1489, [⟨.subject, "木运"⟩, ⟨.degree, "太过"⟩], ⟨.effect, "风气流行"⟩⟩,
  ⟨1489, [⟨.subject, "木运"⟩, ⟨.degree, "太过"⟩], ⟨.relation, "脾受邪"⟩⟩,
  ⟨1495, [⟨.subject, "木运"⟩, ⟨.degree, "不及"⟩], ⟨.effect, "燥大行"⟩⟩,
  ⟨1495, [⟨.subject, "木运"⟩, ⟨.degree, "不及"⟩], ⟨.relation, "上应太白星"⟩⟩,
  ⟨1490, [⟨.subject, "火运"⟩, ⟨.degree, "太过"⟩], ⟨.effect, "炎暑流行"⟩⟩,
  ⟨1490, [⟨.subject, "火运"⟩, ⟨.degree, "太过"⟩], ⟨.relation, "肺受邪"⟩⟩,
  ⟨1496, [⟨.subject, "火运"⟩, ⟨.degree, "不及"⟩], ⟨.effect, "寒大行"⟩⟩,
  ⟨1496, [⟨.subject, "火运"⟩, ⟨.degree, "不及"⟩], ⟨.relation, "上应辰星"⟩⟩,
  ⟨1491, [⟨.subject, "土运"⟩, ⟨.degree, "太过"⟩], ⟨.effect, "雨湿流行"⟩⟩,
  ⟨1491, [⟨.subject, "土运"⟩, ⟨.degree, "太过"⟩], ⟨.relation, "肾受邪"⟩⟩,
  ⟨1497, [⟨.subject, "土运"⟩, ⟨.degree, "不及"⟩], ⟨.effect, "风大行"⟩⟩,
  ⟨1497, [⟨.subject, "土运"⟩, ⟨.degree, "不及"⟩], ⟨.relation, "上应岁星"⟩⟩,
  ⟨1492, [⟨.subject, "金运"⟩, ⟨.degree, "太过"⟩], ⟨.effect, "燥气流行"⟩⟩,
  ⟨1492, [⟨.subject, "金运"⟩, ⟨.degree, "太过"⟩], ⟨.relation, "肝受邪"⟩⟩,
  ⟨1498, [⟨.subject, "金运"⟩, ⟨.degree, "不及"⟩], ⟨.effect, "炎火行"⟩⟩,
  ⟨1498, [⟨.subject, "金运"⟩, ⟨.degree, "不及"⟩], ⟨.relation, "上应荧惑星"⟩⟩,
  ⟨1493, [⟨.subject, "水运"⟩, ⟨.degree, "太过"⟩], ⟨.effect, "寒气流行"⟩⟩,
  ⟨1493, [⟨.subject, "水运"⟩, ⟨.degree, "太过"⟩], ⟨.relation, "心受邪"⟩⟩,
  ⟨1499, [⟨.subject, "水运"⟩, ⟨.degree, "不及"⟩], ⟨.effect, "湿大行"⟩⟩,
  ⟨1499, [⟨.subject, "水运"⟩, ⟨.degree, "不及"⟩], ⟨.relation, "上应镇星"⟩⟩]

theorem excess0 :
    (∀ m, Valid rules [⟨.subject, "木运"⟩, ⟨.degree, "太过"⟩] m → m ⟨.effect, "风气流行"⟩) ∧
    OpenAt rules [⟨.subject, "木运"⟩, ⟨.degree, "不及"⟩] ⟨.effect, "风气流行"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem lack0 :
    (∀ m, Valid rules [⟨.subject, "木运"⟩, ⟨.degree, "不及"⟩] m → m ⟨.effect, "燥大行"⟩) ∧
    OpenAt rules [⟨.subject, "木运"⟩] ⟨.effect, "燥大行"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem excess1 :
    (∀ m, Valid rules [⟨.subject, "火运"⟩, ⟨.degree, "太过"⟩] m → m ⟨.effect, "炎暑流行"⟩) ∧
    OpenAt rules [⟨.subject, "火运"⟩, ⟨.degree, "不及"⟩] ⟨.effect, "炎暑流行"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem lack1 :
    (∀ m, Valid rules [⟨.subject, "火运"⟩, ⟨.degree, "不及"⟩] m → m ⟨.effect, "寒大行"⟩) ∧
    OpenAt rules [⟨.subject, "火运"⟩] ⟨.effect, "寒大行"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem excess2 :
    (∀ m, Valid rules [⟨.subject, "土运"⟩, ⟨.degree, "太过"⟩] m → m ⟨.effect, "雨湿流行"⟩) ∧
    OpenAt rules [⟨.subject, "土运"⟩, ⟨.degree, "不及"⟩] ⟨.effect, "雨湿流行"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem lack2 :
    (∀ m, Valid rules [⟨.subject, "土运"⟩, ⟨.degree, "不及"⟩] m → m ⟨.effect, "风大行"⟩) ∧
    OpenAt rules [⟨.subject, "土运"⟩] ⟨.effect, "风大行"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem excess3 :
    (∀ m, Valid rules [⟨.subject, "金运"⟩, ⟨.degree, "太过"⟩] m → m ⟨.effect, "燥气流行"⟩) ∧
    OpenAt rules [⟨.subject, "金运"⟩, ⟨.degree, "不及"⟩] ⟨.effect, "燥气流行"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem lack3 :
    (∀ m, Valid rules [⟨.subject, "金运"⟩, ⟨.degree, "不及"⟩] m → m ⟨.effect, "炎火行"⟩) ∧
    OpenAt rules [⟨.subject, "金运"⟩] ⟨.effect, "炎火行"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem excess4 :
    (∀ m, Valid rules [⟨.subject, "水运"⟩, ⟨.degree, "太过"⟩] m → m ⟨.effect, "寒气流行"⟩) ∧
    OpenAt rules [⟨.subject, "水运"⟩, ⟨.degree, "不及"⟩] ⟨.effect, "寒气流行"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem lack4 :
    (∀ m, Valid rules [⟨.subject, "水运"⟩, ⟨.degree, "不及"⟩] m → m ⟨.effect, "湿大行"⟩) ∧
    OpenAt rules [⟨.subject, "水运"⟩] ⟨.effect, "湿大行"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

def examples := records rules [
  [⟨.subject, "木运"⟩, ⟨.degree, "太过"⟩],
  [⟨.subject, "木运"⟩, ⟨.degree, "不及"⟩],
  [⟨.subject, "木运"⟩],
  [⟨.subject, "火运"⟩, ⟨.degree, "太过"⟩],
  [⟨.subject, "火运"⟩, ⟨.degree, "不及"⟩],
  [⟨.subject, "火运"⟩],
  [⟨.subject, "土运"⟩, ⟨.degree, "太过"⟩],
  [⟨.subject, "土运"⟩, ⟨.degree, "不及"⟩],
  [⟨.subject, "土运"⟩],
  [⟨.subject, "金运"⟩, ⟨.degree, "太过"⟩],
  [⟨.subject, "金运"⟩, ⟨.degree, "不及"⟩],
  [⟨.subject, "金运"⟩],
  [⟨.subject, "水运"⟩, ⟨.degree, "太过"⟩],
  [⟨.subject, "水运"⟩, ⟨.degree, "不及"⟩],
  [⟨.subject, "水运"⟩]]


structure Order where
  direction : String
  virtue : String
  change : String
  policy : String
  command : String
  variation : String
  disaster : String
def orders : List Order := [
  ⟨"东","敷和","生荣","舒启","风","振发","散落"⟩,
  ⟨"南","彰显","蕃茂","明曜","热","销烁","燔焫"⟩,
  ⟨"中央","溽蒸","丰备","安静","湿","骤注","霖溃"⟩,
  ⟨"西","清洁","紧敛","劲切","燥","肃杀","苍陨"⟩,
  ⟨"北","凄沧","清谧","凝肃","寒","凓冽","冰雪霜雹"⟩]
def fields (o : Order) := [o.virtue,o.change,o.policy,o.command,o.variation,o.disaster]
theorem distinct : (orders.map Order.direction).Nodup ∧
    orders.all (fun o => (fields o).eraseDups.length == 6) = true := by decide
def schedule := Json.obj (orders.map fun o => (o.direction, Json.strings (fields o)))

def findings : List Finding := [
  { id := "SW69.degree"
    question := "五运同名时能否将太过、不及两支无条件合用？"
    evidence := [⟨"SW69", 1489, "歧伯曰：「歲木太過，風氣流行，脾土受邪，民病飧泄，食減體重，煩寃腸鳴，腹支滿，上應歲星。甚則忽忽善怒，眩冒巔疾。化氣不政，生氣獨治，雲物飛動，草木不寧，甚而搖落，反脇痛而吐甚，衝陽絕者，死不治，上應太白星。"⟩,
      ⟨"SW69", 1490, "「歲火太過，炎暑流行，金肺受邪。民病瘧、少氣、欬喘、血溢、血泄、注下、嗌燥、耳聾、中熱、肩背熱。上應熒惑星。甚則胸中痛，脇支滿，脇痛，膺、背、肩胛間痛，兩臂內痛，身熱骨痛，而為浸淫。收氣不行，長氣獨明，雨水霜寒，上應辰星。上臨少陰，少陽火燔焫，冰泉涸，物焦槁，病反譫妄狂越，欬喘息鳴，下甚，血溢泄不已。太淵絕者死不治。上應熒惑星。"⟩,
      ⟨"SW69", 1491, "「歲土太過，雨濕流行，腎水受邪。民病腹痛，清厥、意不樂，體重煩寃，上應鎮星。甚則肌肉萎、足痿不收、行善瘈、腳下痛、飲發、中滿、食減、四支不舉。變生得位，藏氣伏化，氣獨治之，泉涌河衍，涸澤生魚，風雨大至，土崩潰，鱗見于陸，病腹滿、溏泄、腸鳴。反下甚而太谿絕者，死不治，上應歲星。"⟩,
      ⟨"SW69", 1492, "「歲金太過，燥氣流行，肝木受邪。民病兩脇下、少腹痛、目赤痛、眥瘍、耳無所聞。肅殺而甚，則體重煩寃、胸痛引背、兩脇滿，且痛引少腹，上應太白星。甚則喘欬逆氣、肩背痛、尻陰股膝髀腨䯒足皆病，上應熒惑星。收氣峻，生氣下，草木斂蒼，乾凋隕病，反暴痛，胠脇不可反側，欬逆甚而血溢。太衝絕者，死不治。上應太白星。"⟩,
      ⟨"SW69", 1493, "「歲水太過，寒氣流行，邪害心火。民病身熱、煩心、躁、悸、陰厥、上下中寒、譫妄、心痛、寒氣早至，上應辰星。甚則腹大、脛腫、喘欬、寖汗出、憎風。大雨至，埃霧朦鬱，上應鎮星。上臨太陽，雨冰雪霜不時降，濕氣變物，病反腹滿、腸鳴、溏泄、食不化，渴而妄冒。神門絕者，死不治。上應熒惑、辰星。」"⟩,
      ⟨"SW69", 1495, "歧伯曰：「悉乎哉問也！歲木不及，燥迺大行，生氣失應，草木晚榮，肅殺而甚，則剛木辟著，悉萎蒼乾，上應太白星。民病中清、胠脇痛、少腹痛、腸鳴、溏泄，涼雨時至，上應太白星，其穀蒼。上臨陽明，生氣失政，草木再榮，化氣迺急，上應太白、鎮星，其主蒼早。復則炎暑流火，濕性燥，柔脆草木焦槁，下體再生，華實齊化，病寒熱、瘡瘍、疿胗、癰痤，上應熒惑、太白，其穀白堅。白露早降，收殺氣行，寒雨害物，蟲食甘黃，脾土受邪，赤氣後化，心氣晚治，上勝肺金，白氣迺屈，其穀不成，欬而鼽，上應熒惑、太白星。"⟩,
      ⟨"SW69", 1496, "「歲火不及，寒迺大行，長政不用，物榮而下，凝慘而甚，則陽氣不化，迺折榮美，上應辰星。民病胸中痛，脇支滿，兩脇痛，膺背肩胛間及兩臂內痛。鬱冒朦昧，心痛暴瘖，胸腹大，脇下與腰背相引而痛。甚則屈不能伸，髖髀如別，上應熒惑、辰星，其穀丹。復則埃鬱，大雨且至，黑氣迺辱，病鶩溏、腹滿、食飲不下、寒中、腸鳴、泄注、腹痛、暴攣、痿痹、足不任身，上應鎮星、辰星，玄穀不成。"⟩,
      ⟨"SW69", 1497, "「歲土不及，風迺大行，化氣不令，草木茂榮，飄揚而甚，秀而不實，上應歲星。民病飧泄、霍亂、體重、腹痛、筋骨繇復、肌肉瞤酸、善怒，藏氣舉事，蟄蟲早附，咸病寒中，上應歲星、鎮星，其穀黅。復則收政嚴峻，名木蒼凋，胸脇暴痛，下引少腹，善大息，蟲食甘黃，氣客於脾，黅穀迺減，民食少失味，蒼穀迺損，上應太白、歲星。上臨厥陰，流水不冰，蟄蟲來見，藏氣不用，白迺不復，上應歲星，民迺康。"⟩,
      ⟨"SW69", 1498, "「歲金不及，炎火迺行，生氣迺用，長氣專勝，庶物以茂，燥爍以行，上應熒惑星。民病肩背瞀重、鼽嚏、血便、注下，收氣迺後，上應太白星，其穀堅芒。復則寒雨暴至，迺零冰雹霜雪殺物，陰厥且格，陽反上行，頭腦戶痛，延及囟頂，發熱，上應辰星。丹穀不成，民病口瘡，甚則心痛。"⟩,
      ⟨"SW69", 1499, "「歲水不及，濕迺大行，長氣反用，其化迺速，暑雨數至，上應鎮星。民病腹滿、身重、濡泄、寒瘍流水、腰股痛發、膕腨股膝不便、煩寃、足痿清厥、腳下痛，甚則跗腫。藏氣不政，腎氣不衡，上應辰星，其穀秬。上臨太陰，則大寒數舉，蟄蟲早藏，地積堅冰，陽光不治，民病寒疾於下，甚則腹滿、浮腫，上應鎮星，其主黅穀。復則大風暴發，草偃木零，生長不鮮，面色時變，筋骨併辟，肉膶瘛，目視䀮䀮，物疏璺，肌肉胗發，氣并鬲中，痛於心腹，黃氣迺損，其穀不登，上應歲星。」"⟩]
    premises := ["太过取流行之气和所伤，不及取行气和首见上应。后文另有复气，不移入首项。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "逐运将太过改不及均不能保留原流行判断。只给运名也不能锁定不及一支。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``excess0, ``lack0, ``excess1, ``lack1, ``excess2, ``lack2, ``excess3, ``lack3, ``excess4, ``lack4]
    data := examples },
  { id := "SW69.fields"
    question := "五方德化政令变灾可否省并为一个用语？"
    evidence := [⟨"SW69", 1504, "歧伯曰：「夫氣之動變，固不常在，而德化政令，災變不同，其候也。」"⟩,
      ⟨"SW69", 1506, "歧伯曰：「東方生風，風生木，其德敷和，其化生榮，其政舒啟，其令風，其變振發，其災散落。南方生熱，熱生火，其德彰顯，其化蕃茂，其政明曜，其令熱，其變銷爍，其災燔焫。中央生濕，濕生土，其德溽蒸，其化豐備，其政安靜，其令濕，其變驟注，其災霖潰。西方生燥，燥生金，其德清潔，其化緊斂，其政勁切，其令燥，其變肅殺，其災蒼隕。北方生寒，寒生水，其德淒滄，其化清謐，其政凝肅，其令寒，其變凓冽，其災冰雪霜雹。是以察其動也，有德有化，有政有令，有變有災，而物由之，而人應之也。」"⟩,
      ⟨"SW69", 1508, "歧伯曰：「承天而行之，故無妄動，無不應也。卒然而動者，氣之交變也，其不應焉，故曰：『應常不應卒。』此之謂也。」"⟩,
      ⟨"SW69", 1523, "歧伯曰：「德化者，氣之祥。政令者，氣之章。變易者，復之紀。災眚者，傷之始。氣相勝者和不相勝者，病重感於邪則甚也。」"⟩]
    premises := ["各方依德、化、政、令、变、灾顺序列六项，分开常、卒。"]
    result := "五方逐行各有六个不同原词的显示项。字面区分不裁定词义，常应不可据此扩为卒应。"
    status := .proved
    proofs := [``distinct]
    data := schedule }]

end MedicalHarness.Studies.SW69

