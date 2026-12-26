import MedicalHarness.Research
import MedicalHarness.Studies.SWCore

namespace MedicalHarness.Studies.SW74B
open MedicalHarness.Research MedicalHarness.Export

open MedicalHarness.Studies.SWCore

def rules : List Rule := [
  ⟨1864, [⟨.context, "在泉"⟩, ⟨.subject, "风淫于内"⟩], ⟨.advice, "辛凉"⟩⟩,
  ⟨1873, [⟨.context, "司天"⟩, ⟨.subject, "风淫所胜"⟩], ⟨.advice, "辛凉"⟩⟩,
  ⟨1875, [⟨.context, "风司地"⟩, ⟨.event, "清反胜"⟩], ⟨.advice, "酸温"⟩⟩,
  ⟨1877, [⟨.context, "风化天"⟩, ⟨.event, "清反胜"⟩], ⟨.advice, "酸温"⟩⟩,
  ⟨1886, [⟨.subject, "厥阴"⟩, ⟨.stage, "胜"⟩], ⟨.advice, "甘清"⟩⟩,
  ⟨1895, [⟨.subject, "厥阴"⟩, ⟨.stage, "复"⟩], ⟨.advice, "酸寒"⟩⟩,
  ⟨1879, [⟨.subject, "厥阴"⟩, ⟨.stage, "胜"⟩], ⟨.sign, "耳鸣"⟩⟩,
  ⟨1888, [⟨.subject, "厥阴"⟩, ⟨.stage, "复"⟩], ⟨.sign, "少腹坚满"⟩⟩,
  ⟨1864, [⟨.context, "在泉"⟩, ⟨.subject, "热淫于内"⟩], ⟨.advice, "咸寒"⟩⟩,
  ⟨1873, [⟨.context, "司天"⟩, ⟨.subject, "热淫所胜"⟩], ⟨.advice, "咸寒"⟩⟩,
  ⟨1875, [⟨.context, "热司地"⟩, ⟨.event, "寒反胜"⟩], ⟨.advice, "甘热"⟩⟩,
  ⟨1877, [⟨.context, "热化天"⟩, ⟨.event, "寒反胜"⟩], ⟨.advice, "甘温"⟩⟩,
  ⟨1886, [⟨.subject, "少阴"⟩, ⟨.stage, "胜"⟩], ⟨.advice, "辛寒"⟩⟩,
  ⟨1895, [⟨.subject, "少阴"⟩, ⟨.stage, "复"⟩], ⟨.advice, "咸寒"⟩⟩,
  ⟨1880, [⟨.subject, "少阴"⟩, ⟨.stage, "胜"⟩], ⟨.sign, "心下热"⟩⟩,
  ⟨1889, [⟨.subject, "少阴"⟩, ⟨.stage, "复"⟩], ⟨.sign, "燠热内作"⟩⟩,
  ⟨1864, [⟨.context, "在泉"⟩, ⟨.subject, "湿淫于内"⟩], ⟨.advice, "苦热"⟩⟩,
  ⟨1873, [⟨.context, "司天"⟩, ⟨.subject, "湿淫所胜"⟩], ⟨.advice, "苦热"⟩⟩,
  ⟨1875, [⟨.context, "湿司地"⟩, ⟨.event, "热反胜"⟩], ⟨.advice, "苦冷"⟩⟩,
  ⟨1877, [⟨.context, "湿化天"⟩, ⟨.event, "热反胜"⟩], ⟨.advice, "苦寒"⟩⟩,
  ⟨1886, [⟨.subject, "太阴"⟩, ⟨.stage, "胜"⟩], ⟨.advice, "咸热"⟩⟩,
  ⟨1895, [⟨.subject, "太阴"⟩, ⟨.stage, "复"⟩], ⟨.advice, "苦热"⟩⟩,
  ⟨1881, [⟨.subject, "太阴"⟩, ⟨.stage, "胜"⟩], ⟨.sign, "火气内郁"⟩⟩,
  ⟨1890, [⟨.subject, "太阴"⟩, ⟨.stage, "复"⟩], ⟨.sign, "湿变乃举"⟩⟩,
  ⟨1864, [⟨.context, "在泉"⟩, ⟨.subject, "火淫于内"⟩], ⟨.advice, "咸冷"⟩⟩,
  ⟨1873, [⟨.context, "司天"⟩, ⟨.subject, "火淫所胜"⟩], ⟨.advice, "酸冷"⟩⟩,
  ⟨1875, [⟨.context, "火司地"⟩, ⟨.event, "寒反胜"⟩], ⟨.advice, "甘热"⟩⟩,
  ⟨1877, [⟨.context, "火化天"⟩, ⟨.event, "寒反胜"⟩], ⟨.advice, "甘热"⟩⟩,
  ⟨1886, [⟨.subject, "少阳"⟩, ⟨.stage, "胜"⟩], ⟨.advice, "辛寒"⟩⟩,
  ⟨1895, [⟨.subject, "少阳"⟩, ⟨.stage, "复"⟩], ⟨.advice, "咸冷"⟩⟩,
  ⟨1882, [⟨.subject, "少阳"⟩, ⟨.stage, "胜"⟩], ⟨.sign, "热客于胃"⟩⟩,
  ⟨1891, [⟨.subject, "少阳"⟩, ⟨.stage, "复"⟩], ⟨.sign, "大热将至"⟩⟩,
  ⟨1864, [⟨.context, "在泉"⟩, ⟨.subject, "燥淫于内"⟩], ⟨.advice, "苦温"⟩⟩,
  ⟨1873, [⟨.context, "司天"⟩, ⟨.subject, "燥淫所胜"⟩], ⟨.advice, "苦湿"⟩⟩,
  ⟨1875, [⟨.context, "燥司地"⟩, ⟨.event, "热反胜"⟩], ⟨.advice, "平寒"⟩⟩,
  ⟨1877, [⟨.context, "燥化天"⟩, ⟨.event, "热反胜"⟩], ⟨.advice, "辛寒"⟩⟩,
  ⟨1886, [⟨.subject, "阳明"⟩, ⟨.stage, "胜"⟩], ⟨.advice, "酸温"⟩⟩,
  ⟨1895, [⟨.subject, "阳明"⟩, ⟨.stage, "复"⟩], ⟨.advice, "辛温"⟩⟩,
  ⟨1883, [⟨.subject, "阳明"⟩, ⟨.stage, "胜"⟩], ⟨.sign, "清发于中"⟩⟩,
  ⟨1892, [⟨.subject, "阳明"⟩, ⟨.stage, "复"⟩], ⟨.sign, "清气大举"⟩⟩,
  ⟨1864, [⟨.context, "在泉"⟩, ⟨.subject, "寒淫于内"⟩], ⟨.advice, "甘热"⟩⟩,
  ⟨1873, [⟨.context, "司天"⟩, ⟨.subject, "寒淫所胜"⟩], ⟨.advice, "辛热"⟩⟩,
  ⟨1875, [⟨.context, "寒司地"⟩, ⟨.event, "热反胜"⟩], ⟨.advice, "咸冷"⟩⟩,
  ⟨1877, [⟨.context, "寒化天"⟩, ⟨.event, "热反胜"⟩], ⟨.advice, "咸冷"⟩⟩,
  ⟨1886, [⟨.subject, "太阳"⟩, ⟨.stage, "胜"⟩], ⟨.advice, "甘热"⟩⟩,
  ⟨1895, [⟨.subject, "太阳"⟩, ⟨.stage, "复"⟩], ⟨.advice, "咸热"⟩⟩,
  ⟨1884, [⟨.subject, "太阳"⟩, ⟨.stage, "胜"⟩], ⟨.sign, "凝凓且至"⟩⟩,
  ⟨1893, [⟨.subject, "太阳"⟩, ⟨.stage, "复"⟩], ⟨.sign, "厥气上行"⟩⟩,
  ⟨1897, [⟨.context, "上胜"⟩, ⟨.sign, "下俱病"⟩], ⟨.relation, "以地名"⟩⟩,
  ⟨1897, [⟨.context, "下胜"⟩, ⟨.sign, "上俱病"⟩], ⟨.relation, "以天名"⟩⟩]

theorem stage0 :
    (∀ m, Valid rules [⟨.subject, "厥阴"⟩, ⟨.stage, "复"⟩] m → m ⟨.advice, "酸寒"⟩) ∧
    OpenAt rules [⟨.subject, "厥阴"⟩, ⟨.stage, "胜"⟩] ⟨.advice, "酸寒"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem stage1 :
    (∀ m, Valid rules [⟨.subject, "少阴"⟩, ⟨.stage, "复"⟩] m → m ⟨.advice, "咸寒"⟩) ∧
    OpenAt rules [⟨.subject, "少阴"⟩, ⟨.stage, "胜"⟩] ⟨.advice, "咸寒"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem stage2 :
    (∀ m, Valid rules [⟨.subject, "太阴"⟩, ⟨.stage, "复"⟩] m → m ⟨.advice, "苦热"⟩) ∧
    OpenAt rules [⟨.subject, "太阴"⟩, ⟨.stage, "胜"⟩] ⟨.advice, "苦热"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem stage3 :
    (∀ m, Valid rules [⟨.subject, "少阳"⟩, ⟨.stage, "复"⟩] m → m ⟨.advice, "咸冷"⟩) ∧
    OpenAt rules [⟨.subject, "少阳"⟩, ⟨.stage, "胜"⟩] ⟨.advice, "咸冷"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem stage4 :
    (∀ m, Valid rules [⟨.subject, "阳明"⟩, ⟨.stage, "复"⟩] m → m ⟨.advice, "辛温"⟩) ∧
    OpenAt rules [⟨.subject, "阳明"⟩, ⟨.stage, "胜"⟩] ⟨.advice, "辛温"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem stage5 :
    (∀ m, Valid rules [⟨.subject, "太阳"⟩, ⟨.stage, "复"⟩] m → m ⟨.advice, "咸热"⟩) ∧
    OpenAt rules [⟨.subject, "太阳"⟩, ⟨.stage, "胜"⟩] ⟨.advice, "咸热"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem unknown :
    (∀ m, Valid rules [⟨.subject, "厥阴"⟩, ⟨.stage, "复"⟩] m → m ⟨.sign, "少腹坚满"⟩) ∧
    OpenAt rules [⟨.subject, "厥阴"⟩] ⟨.sign, "少腹坚满"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem heat :
    (∀ m, Valid rules [⟨.context, "热司地"⟩, ⟨.event, "寒反胜"⟩] m → m ⟨.advice, "甘热"⟩) ∧
    OpenAt rules [⟨.context, "热化天"⟩, ⟨.event, "寒反胜"⟩] ⟨.advice, "甘热"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem flame :
    (∀ m, Valid rules [⟨.context, "在泉"⟩, ⟨.subject, "火淫于内"⟩] m → m ⟨.advice, "咸冷"⟩) ∧
    OpenAt rules [⟨.context, "司天"⟩, ⟨.subject, "火淫所胜"⟩] ⟨.advice, "咸冷"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

theorem both :
    (∀ m, Valid rules [⟨.context, "上胜"⟩, ⟨.sign, "下俱病"⟩] m → m ⟨.relation, "以地名"⟩) ∧
    OpenAt rules [⟨.context, "上胜"⟩] ⟨.relation, "以地名"⟩ := by
  exact ⟨entails.mpr (by decide), undecided (by decide)⟩

def examples := records rules [
  [⟨.subject, "厥阴"⟩, ⟨.stage, "复"⟩],
  [⟨.subject, "厥阴"⟩, ⟨.stage, "胜"⟩],
  [⟨.subject, "少阴"⟩, ⟨.stage, "复"⟩],
  [⟨.subject, "少阴"⟩, ⟨.stage, "胜"⟩],
  [⟨.subject, "太阴"⟩, ⟨.stage, "复"⟩],
  [⟨.subject, "太阴"⟩, ⟨.stage, "胜"⟩],
  [⟨.subject, "少阳"⟩, ⟨.stage, "复"⟩],
  [⟨.subject, "少阳"⟩, ⟨.stage, "胜"⟩],
  [⟨.subject, "阳明"⟩, ⟨.stage, "复"⟩],
  [⟨.subject, "阳明"⟩, ⟨.stage, "胜"⟩],
  [⟨.subject, "太阳"⟩, ⟨.stage, "复"⟩],
  [⟨.subject, "太阳"⟩, ⟨.stage, "胜"⟩],
  [⟨.subject, "厥阴"⟩],
  [⟨.context, "热司地"⟩, ⟨.event, "寒反胜"⟩],
  [⟨.context, "热化天"⟩, ⟨.event, "寒反胜"⟩],
  [⟨.context, "在泉"⟩, ⟨.subject, "火淫于内"⟩],
  [⟨.context, "司天"⟩, ⟨.subject, "火淫所胜"⟩],
  [⟨.context, "上胜"⟩, ⟨.sign, "下俱病"⟩],
  [⟨.context, "上胜"⟩]]

def findings : List Finding := [
  { id := "SW74B.contrast"
    question := "内淫、司天所胜和邪反胜可否按同气取同一所宜？"
    evidence := [⟨"SW74B", 1864, "歧伯曰：「諸氣在泉，風淫于內，治以辛涼，佐以苦，以甘緩之，以辛散之。熱淫于內，治以鹹寒，佐以甘苦，以酸收之，以苦發之。濕淫于內，治以苦熱，佐以酸淡，以苦燥之，以淡泄之。火淫于內治以鹹冷，佐以苦辛，以酸收之，以苦發之。燥淫于內，治以苦溫，佐以甘辛，以苦下之。寒淫于內，治以甘熱，佐以苦辛，以鹹寫之，以辛潤之，以苦堅之。」"⟩,
      ⟨"SW74B", 1873, "歧伯曰：「司天之氣，風淫所勝，平以辛涼，佐以苦甘，以甘緩之，以酸寫之。熱淫所勝，平以鹹寒，佐以苦甘，以酸收之。濕淫所勝，平以苦熱，佐以酸辛，以苦燥之，以淡泄之。濕上甚而熱，治以苦溫，佐以甘辛，以汗為故而止。火淫所勝，平以酸冷，佐以苦甘，以酸收之，以苦發之，以酸復之，熱淫同。燥淫所勝，平以苦濕，佐以酸辛，以苦下之。寒淫所勝，平以辛熱，佐以甘苦，以鹹寫之。」"⟩,
      ⟨"SW74B", 1875, "歧伯曰：「風司于地，清反勝之，治以酸溫，佐以苦甘，以辛平之。熱司于地，寒反勝之，治以甘熱，佐以苦辛，以鹹平之。濕司于地，熱反勝之，治以苦冷，佐以鹹甘，以苦平之。火司于地，寒反勝之，治以甘熱，佐以苦辛，以鹹平之。燥司于地，熱反勝之，治以平寒，佐以苦甘，以酸平之，以和為利。寒司于地，熱反勝之，治以鹹冷，佐以甘辛，以苦平之。」"⟩,
      ⟨"SW74B", 1877, "歧伯曰：「風化於天，清反勝之，治以酸溫，佐以甘苦。熱化於天，寒反勝之，治以甘溫，佐以苦酸辛。濕化於天，熱反勝之，治以苦寒，佐以苦酸。火化於天，寒反勝之，治以甘熱，佐以苦辛。燥化於天，熱反勝之，治以辛寒，佐以苦甘。寒化於天，熱反勝之，治以鹹冷，佐以苦辛。」"⟩]
    premises := ["逐项只取治以或平以后的首项，不把佐法、甚则例外并入。司天燥淫苦湿照底本，不订为苦温。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "火淫于内列咸冷，火淫司天列酸冷。寒反胜时热司地与热化天也分甘热、甘温。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``heat, ``flame]
    data := examples },
  { id := "SW74B.stages"
    question := "仅有气名或已有胜，能否替代复的明据？"
    evidence := [⟨"SW74B", 1879, "歧伯曰：「厥陰之勝，耳鳴，頭眩，憒憒欲吐，胃鬲如寒，大風數舉。倮蟲不滋，胠脇氣并，化而為熱，小便黃赤，胃脘當心而痛，上支兩脇，腸鳴飧泄，少腹痛，注下赤白，甚則嘔吐，鬲咽不通。"⟩,
      ⟨"SW74B", 1880, "少陰之勝，心下熱，善饑，齊下反動，氣遊三焦，炎暑至，木迺津，草迺萎，嘔逆躁煩，腹滿痛，溏泄，傳為赤沃。"⟩,
      ⟨"SW74B", 1881, "太陰之勝，火氣內鬱，瘡瘍於中，流散於外，病在胠脇，甚則心痛，熱格、頭痛、喉痹、項強，獨勝則濕氣內鬱，寒迫下焦，痛留頂，互引眉間，胃滿。雨數至，燥化迺見，少腹滿，腰脽重強，內不便，善注泄，足下溫，頭重，足脛胕腫，飲發於中，胕腫於上。"⟩,
      ⟨"SW74B", 1882, "少陽之勝，熱客於胃，煩心，心痛，目赤，欲嘔，嘔酸，善饑，耳痛，溺赤，善驚，譫妄，暴熱，消爍，草萎水涸，介蟲迺屈，少腹痛、下沃赤白。"⟩,
      ⟨"SW74B", 1883, "陽明之勝，清發於中，左胠脇痛，溏泄，內為嗌塞，外發頹疝，大涼肅殺，華英改容，毛蟲迺殃，胸中不便，嗌塞而欬。"⟩,
      ⟨"SW74B", 1884, "太陽之勝，凝凓且至，非時水冰，羽迺後化，痔瘧發，寒厥入胃，則內生心痛，陰中迺瘍，隱曲不利，互引陰股，筋肉拘苛，血脈凝泣，絡滿色變或為血泄皮膚，否腫，腹滿，食減，熱反上行，頭項囟頂腦戶中痛，目如脫，寒入下焦，傳為濡寫。」"⟩,
      ⟨"SW74B", 1886, "歧伯曰：「厥陰之勝，治以甘清，佐以苦辛，以酸寫之。少陰之勝，治以辛寒，佐以苦鹹，以甘寫之。太陰之勝，治以鹹熱，佐以辛甘，以苦寫之。少陽之勝，治以辛寒，佐以甘鹹，以甘寫之。陽明之勝，治以酸溫，佐以辛甘，以苦泄之。太陽之勝，治以甘熱，佐以辛酸，以鹹寫之。」"⟩,
      ⟨"SW74B", 1888, "歧伯曰：「悉乎哉問也！厥陰之復，少腹堅滿，裏急，暴痛，偃木飛沙，倮蟲不榮，厥心痛，汗發，嘔吐，飲食不入，入而復出，筋骨掉眩、清厥，甚則入脾，食痹而吐。衝陽絕，死不治。"⟩,
      ⟨"SW74B", 1889, "少陰之復，燠熱內作，煩躁，鼽嚏，少腹絞痛，火見燔焫，嗌燥、分注時止，氣動於左，上行於右，欬、皮膚痛、暴瘖、心痛、鬱冒不知人，迺洒淅惡寒，振慄，譫妄，寒已而熱，渴而欲飲，少氣，骨痿，隔腸不便，外為浮腫、噦、噫，赤氣後化，流水不冰，熱氣大行，介蟲不復，病疿、胗、瘡、瘍、癰、疽、痤、痔，甚則入肺欬而鼻淵。天府絕，死不治。"⟩,
      ⟨"SW74B", 1890, "太陰之復，濕變迺舉，體重、中滿、食飲不化，陰氣上厥，胸中不便，飲發於中，欬喘有聲，大雨時行，鱗見於陸，頭頂痛重而掉瘛尤甚，嘔而密默，唾吐清液，甚則入腎竅，寫無度。太谿絕，死不治。"⟩,
      ⟨"SW74B", 1891, "少陽之復，大熱將至，枯燥燔爇，介蟲迺耗，驚、瘛、欬、衂、心熱、煩躁、便數、憎風，厥氣上行，面如浮埃，目乃瞤瘛，火氣內發，上為口糜、嘔逆、血溢、血泄，發而為瘧，惡寒，鼓慄，寒極反熱，嗌絡焦槁，渴引水漿，色變黃赤，少氣脈萎，化而為水，傳為胕腫，甚則入肺，欬而血泄。尺澤絕，死不治。"⟩,
      ⟨"SW74B", 1892, "陽明之復，清氣大舉，森木蒼乾，毛蟲迺厲，病生胠脇，氣歸於左，善太息，甚則心痛，否滿，腹脹而泄，嘔苦，欬，噦，煩心，病在鬲中，頭痛，甚則入肝，驚駭，筋攣。太衝絕，死不治。"⟩,
      ⟨"SW74B", 1893, "太陽之復，厥氣上行，水凝雨冰，羽蟲迺死，心胃生寒，胸膈不利，心痛，否滿，頭痛，善悲，時眩仆，食減，腰脽反痛，屈伸不便，地裂，冰堅，陽光不治，少腹控睪引腰脊，上衝心，唾出清水及為噦、噫，甚則入心，善忘，善悲。神門絕，死不治。"⟩,
      ⟨"SW74B", 1895, "歧伯曰：「厥陰之復，治以酸寒，佐以甘辛，以酸寫之，以甘緩之。少陰之復，治以鹹寒，佐以苦辛，以甘寫之，以酸收之，辛苦發之，以鹹耎之。太陰之復，治以苦熱，佐以酸辛，以苦寫之、燥之、泄之。少陽之復，治以鹹冷，佐以苦辛，以鹹耎之，以酸收之，辛苦發之，發不遠熱，無犯溫涼，少陰同法。陽明之復，治以辛溫，佐以苦甘，以苦泄之，以苦下之，以酸補之。太陽之復，治以鹹熱，佐以甘辛，以苦堅之。治諸勝復，寒者熱之，熱者寒之，溫者清之，清者溫之，散者收之，抑者散之，燥者潤之，急者緩之，堅者耎之，脆者堅之，衰者補之，強者寫之，各安其氣，必清必靜，則病氣衰去，歸其所宗，此治之大體也。」"⟩,
      ⟨"SW74B", 1897, "歧伯曰：「身半以上，其氣三矣。天之分也，天氣主之。身半以下，其氣三矣，地之分也，地氣主之。以名命氣，以氣命處，而言其病半，所謂天樞也。故上勝而下俱病者，以地名之。下勝而上俱病者，以天名之。所謂勝至，報氣屈伏而未發也。復至則不以天地異名，皆如復氣為法也。」"⟩]
    premises := ["六气分别取胜和复的首候、首项治法。此处只核同一时点，后续复另依时序讨论。",
      "同一项的条件须全部满足。只作单向判断，缺项时允许目标成立或不成立。"]
    result := "六组换为胜后均不能保留复的首项所宜。未载阶段时，厥阴本身不确定复候少腹坚满。上胜以下俱病为以地名的附加条件。"
    status := .proved
    proofs := [``SWCore.coherent, ``SWCore.entails, ``stage0, ``stage1, ``stage2, ``stage3, ``stage4, ``stage5, ``unknown, ``both]
    data := examples }]

end MedicalHarness.Studies.SW74B

