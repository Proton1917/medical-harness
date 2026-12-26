import MedicalHarness.Studies.BCCore

namespace MedicalHarness.Studies.BC305
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.MateriaMedica
open MedicalHarness.Studies.BCCore

def rows : List Drug := [
  ⟨305, 958, "三〇五", "桃核仁",
    "桃核仁　味苦，平，無毒。治瘀血，血閉瘕，邪氣，殺小蟲。桃花。殺疰惡鬼，令人好顏色。桃梟。在樹不落，微溫，主殺百鬼精物。桃毛，平，主下血瘕，寒熱，積聚，無子。桃蠹，殺鬼，辟邪惡不祥。生川谷。",
    ⟨.main, "桃核仁", [
      ⟨.name, "", "", "桃核仁", "桃核仁　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "瘀血", "治瘀血，"⟩,
      ⟨.indication, "", "", "血閉瘕", "血閉瘕，"⟩,
      ⟨.indication, "", "", "邪氣", "邪氣，"⟩,
      ⟨.effect, "", "殺", "小蟲", "殺小蟲。"⟩]⟩,
    [⟨.part, "桃花", [
      ⟨.name, "", "", "桃花", "桃花。"⟩,
      ⟨.effect, "", "殺", "疰惡鬼", "殺疰惡鬼，"⟩,
      ⟨.effect, "", "令人", "好顏色", "令人好顏色。"⟩]⟩,
    ⟨.added, "桃梟", [
      ⟨.name, "", "", "桃梟", "桃梟。"⟩,
      ⟨.description, "", "", "在樹不落", "在樹不落，"⟩,
      ⟨.nature, "", "", "微溫", "微溫，"⟩,
      ⟨.effect, "", "殺", "百鬼精物", "主殺百鬼精物。"⟩]⟩,
    ⟨.part, "桃毛", [
      ⟨.name, "", "", "桃毛", "桃毛，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.indication, "", "", "下血瘕", "主下血瘕，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.indication, "", "", "積聚", "積聚，"⟩,
      ⟨.indication, "", "", "無子", "無子。"⟩]⟩,
    ⟨.added, "桃蠹", [
      ⟨.name, "", "", "桃蠹", "桃蠹，"⟩,
      ⟨.effect, "", "殺", "鬼", "殺鬼，"⟩,
      ⟨.effect, "", "辟", "邪惡不祥", "辟邪惡不祥。"⟩]⟩,
    ⟨.context, "桃核仁", [
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩]⟩,
  ⟨306, 961, "三〇六", "杏核仁",
    "杏核仁　味甘，溫，有毒。治欬逆上氣，腸中雷鳴，喉痹，下氣，產乳，金瘡，寒心，賁豚。生川谷。",
    ⟨.main, "杏核仁", [
      ⟨.name, "", "", "杏核仁", "杏核仁　"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "欬逆上氣", "治欬逆上氣，"⟩,
      ⟨.indication, "", "", "腸中雷鳴", "腸中雷鳴，"⟩,
      ⟨.indication, "", "", "喉痹", "喉痹，"⟩,
      ⟨.effect, "", "下", "氣", "下氣，"⟩,
      ⟨.indication, "", "", "產乳", "產乳，"⟩,
      ⟨.indication, "", "", "金瘡", "金瘡，"⟩,
      ⟨.indication, "", "", "寒心", "寒心，"⟩,
      ⟨.indication, "", "", "賁豚", "賁豚。"⟩,
      ⟨.habitat, "", "", "川谷", "生川谷。"⟩]⟩,
    []⟩,
  ⟨307, 964, "三〇七", "假蘇",
    "假蘇　一名鼠蓂。味辛，溫，無毒。治寒熱，鼠瘻，瘰癧生瘡，破結聚氣，下瘀血，除濕痹，生川澤。",
    ⟨.main, "假蘇", [
      ⟨.name, "", "", "假蘇", "假蘇　"⟩,
      ⟨.alias, "", "", "鼠蓂", "一名鼠蓂。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "溫", "溫，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "寒熱", "治寒熱，"⟩,
      ⟨.indication, "", "", "鼠瘻", "鼠瘻，"⟩,
      ⟨.indication, "", "", "瘰癧生瘡", "瘰癧生瘡，"⟩,
      ⟨.effect, "", "破", "結聚氣", "破結聚氣，"⟩,
      ⟨.effect, "", "下", "瘀血", "下瘀血，"⟩,
      ⟨.effect, "", "除", "濕痹", "除濕痹，"⟩,
      ⟨.habitat, "", "", "川澤", "生川澤。"⟩]⟩,
    []⟩,
  ⟨308, 967, "三〇八", "苦瓠",
    "苦瓠　味苦，寒，有毒。治大水，面目四肢浮腫，下水，令人吐。生川澤。",
    ⟨.main, "苦瓠", [
      ⟨.name, "", "", "苦瓠", "苦瓠　"⟩,
      ⟨.taste, "", "", "苦", "味苦，"⟩,
      ⟨.nature, "", "", "寒", "寒，"⟩,
      ⟨.toxicity, "", "", "有毒", "有毒。"⟩,
      ⟨.indication, "", "", "大水", "治大水，"⟩,
      ⟨.indication, "", "", "面目四肢浮腫", "面目四肢浮腫，"⟩,
      ⟨.effect, "", "下", "水", "下水，"⟩,
      ⟨.effect, "", "令人", "吐", "令人吐。"⟩,
      ⟨.habitat, "", "", "川澤", "生川澤。"⟩]⟩,
    []⟩,
  ⟨309, 970, "三〇九", "大豆黃卷",
    "大豆黃卷　味甘，平，無毒。治濕痹，筋攣，膝痛。生大豆。平。塗癰腫，煮汁飲，殺鬼毒。止痛。赤小豆，平。主下水，排癰腫膿血。生平澤。",
    ⟨.main, "大豆黃卷", [
      ⟨.name, "", "", "大豆黃卷", "大豆黃卷　"⟩,
      ⟨.taste, "", "", "甘", "味甘，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "濕痹", "治濕痹，"⟩,
      ⟨.indication, "", "", "筋攣", "筋攣，"⟩,
      ⟨.indication, "", "", "膝痛", "膝痛。"⟩]⟩,
    [⟨.added, "生大豆", [
      ⟨.name, "", "", "生大豆", "生大豆。"⟩,
      ⟨.nature, "", "", "平", "平。"⟩,
      ⟨.preparation, "", "", "塗癰腫", "塗癰腫，"⟩,
      ⟨.preparation, "", "", "煮汁飲", "煮汁飲，"⟩,
      ⟨.effect, "煮汁飲", "殺", "鬼毒", "殺鬼毒。"⟩,
      ⟨.effect, "煮汁飲", "止", "痛", "止痛。"⟩]⟩,
    ⟨.added, "赤小豆", [
      ⟨.name, "", "", "赤小豆", "赤小豆，"⟩,
      ⟨.nature, "", "", "平", "平。"⟩,
      ⟨.effect, "", "下", "水", "主下水，"⟩,
      ⟨.effect, "", "排", "癰腫膿血", "排癰腫膿血。"⟩]⟩,
    ⟨.context, "大豆黃卷", [
      ⟨.habitat, "", "", "平澤", "生平澤。"⟩]⟩]⟩,
  ⟨310, 973, "三一〇", "腐",
    "婢腐婢　小豆花也。味辛，平，無毒。治痎瘧，寒熱，邪氣，泄利，陰不起，病酒頭痛。",
    ⟨.main, "婢腐婢", [
      ⟨.name, "", "", "婢腐婢", "婢腐婢　"⟩,
      ⟨.description, "", "", "小豆花也", "小豆花也。"⟩,
      ⟨.taste, "", "", "辛", "味辛，"⟩,
      ⟨.nature, "", "", "平", "平，"⟩,
      ⟨.toxicity, "", "", "無毒", "無毒。"⟩,
      ⟨.indication, "", "", "痎瘧", "治痎瘧，"⟩,
      ⟨.indication, "", "", "寒熱", "寒熱，"⟩,
      ⟨.indication, "", "", "邪氣", "邪氣，"⟩,
      ⟨.indication, "", "", "泄利", "泄利，"⟩,
      ⟨.indication, "", "", "陰不起", "陰不起，"⟩,
      ⟨.indication, "", "", "病酒頭痛", "病酒頭痛。"⟩]⟩,
    []⟩]

#guard rows.all Drug.wellFormed

theorem ordered : rows.map Drug.number = List.range' 305 6 ∧
    rows.map Drug.line = List.range' 958 6 3 := ⟨rfl, rfl⟩

theorem consistent : ∃ m, Fits rows m := ⟨_, compatible rows⟩

set_option maxRecDepth 4000 in
theorem bridge : rows.map projection = ((entries.drop 64).take 6).map prior := rfl

set_option maxRecDepth 4000 in
theorem variants : rows[5]?.map Drug.title = some "腐" ∧
    rows[5]?.map (·.main.name) = some "婢腐婢" ∧ BC000.slots[309]? = some "腐婢" :=
  ⟨rfl, rfl, rfl⟩

theorem beansRecorded1 : has rows ⟨309, .main, "大豆黃卷", .indication, "", "", "濕痹"⟩ = true := by decide

theorem beansRecorded1InModel : ∀ m, Fits rows m → m ⟨309, .main, "大豆黃卷", .indication, "", "", "濕痹"⟩ :=
  entails rows _ beansRecorded1

theorem beansRecorded2 : has rows ⟨309, .added, "生大豆", .preparation, "", "", "煮汁飲"⟩ = true := by decide

theorem beansRecorded2InModel : ∀ m, Fits rows m → m ⟨309, .added, "生大豆", .preparation, "", "", "煮汁飲"⟩ :=
  entails rows _ beansRecorded2

theorem beansRecorded3 : has rows ⟨309, .added, "赤小豆", .effect, "", "下", "水"⟩ = true := by decide

theorem beansRecorded3InModel : ∀ m, Fits rows m → m ⟨309, .added, "赤小豆", .effect, "", "下", "水"⟩ :=
  entails rows _ beansRecorded3

theorem beansRecorded4 : has rows ⟨309, .added, "赤小豆", .effect, "", "排", "癰腫膿血"⟩ = true := by decide

theorem beansRecorded4InModel : ∀ m, Fits rows m → m ⟨309, .added, "赤小豆", .effect, "", "排", "癰腫膿血"⟩ :=
  entails rows _ beansRecorded4

theorem beansMissing1 : has rows ⟨309, .main, "大豆黃卷", .preparation, "", "", "煮汁飲"⟩ = false := by decide

theorem beansOpen1 :
    (∃ m, Fits rows m ∧ m ⟨309, .main, "大豆黃卷", .preparation, "", "", "煮汁飲"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨309, .main, "大豆黃卷", .preparation, "", "", "煮汁飲"⟩) :=
  blocked rows _ beansMissing1

theorem beansMissing2 : has rows ⟨309, .main, "大豆黃卷", .effect, "", "下", "水"⟩ = false := by decide

theorem beansOpen2 :
    (∃ m, Fits rows m ∧ m ⟨309, .main, "大豆黃卷", .effect, "", "下", "水"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨309, .main, "大豆黃卷", .effect, "", "下", "水"⟩) :=
  blocked rows _ beansMissing2

theorem beansMissing3 : has rows ⟨309, .main, "大豆黃卷", .effect, "", "排", "癰腫膿血"⟩ = false := by decide

theorem beansOpen3 :
    (∃ m, Fits rows m ∧ m ⟨309, .main, "大豆黃卷", .effect, "", "排", "癰腫膿血"⟩) ∧
    (∃ m, Fits rows m ∧ ¬m ⟨309, .main, "大豆黃卷", .effect, "", "排", "癰腫膿血"⟩) :=
  blocked rows _ beansMissing3

theorem shortTitleRecorded1 : has rows ⟨310, .main, "婢腐婢", .name, "", "", "婢腐婢"⟩ = true := by decide

theorem shortTitleRecorded1InModel : ∀ m, Fits rows m → m ⟨310, .main, "婢腐婢", .name, "", "", "婢腐婢"⟩ :=
  entails rows _ shortTitleRecorded1

theorem shortTitleRecorded2 : has rows ⟨310, .main, "婢腐婢", .description, "", "", "小豆花也"⟩ = true := by decide

theorem shortTitleRecorded2InModel : ∀ m, Fits rows m → m ⟨310, .main, "婢腐婢", .description, "", "", "小豆花也"⟩ :=
  entails rows _ shortTitleRecorded2

theorem shortTitleRecorded3 : has rows ⟨310, .main, "婢腐婢", .toxicity, "", "", "無毒"⟩ = true := by decide

theorem shortTitleRecorded3InModel : ∀ m, Fits rows m → m ⟨310, .main, "婢腐婢", .toxicity, "", "", "無毒"⟩ :=
  entails rows _ shortTitleRecorded3

def findings : List Finding := [
  table "BC305" rows [``consistent, ``ordered, ``bridge, ``MedicalHarness.MateriaMedica.majority_stable, ``MedicalHarness.MateriaMedica.dahuang_refutes_every_completion, ``MedicalHarness.MateriaMedica.exact_endpoints, ``variants]
    "桃核仁下四个附载对象各取所在段。生大豆的止痛暂承接煮汁饮。第 310 条题头、正文首称、目录依底本分别保留。 按下品主条与原表逐一核对编号、题名、行号和毒性，原表疑点及两种计数读法保留。",
  { id := "BC305.beans"
    question := "大豆黄卷能否直接承接生大豆、赤小豆的记载？"
    evidence := [⟨"BC305", 971, "大豆黃卷　味甘，平，無毒。治濕痹，筋攣，膝痛。生大豆。平。塗癰腫，煮汁飲，殺鬼毒。止痛。赤小豆，平。主下水，排癰腫膿血。生平澤。"⟩]
    premises := ["三个名称分段，生大豆和赤小豆不增加主条数。"]
    result := "大豆黄卷治湿痹等。生大豆段有煮汁饮，赤小豆段有下水、排痈肿脓血。主条未因此增得这些陈述。"
    status := .insufficient
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``beansRecorded1InModel, ``beansRecorded1, ``beansRecorded2InModel, ``beansRecorded2, ``beansRecorded3InModel, ``beansRecorded3, ``beansRecorded4InModel, ``beansRecorded4, ``beansOpen1, ``beansMissing1, ``beansOpen2, ``beansMissing2, ``beansOpen3, ``beansMissing3]
    data := Json.obj [("check1", checkClaim rows ⟨309, .main, "大豆黃卷", .indication, "", "", "濕痹"⟩), ("check2", checkClaim rows ⟨309, .added, "生大豆", .preparation, "", "", "煮汁飲"⟩), ("check3", checkClaim rows ⟨309, .added, "赤小豆", .effect, "", "下", "水"⟩), ("check4", checkClaim rows ⟨309, .added, "赤小豆", .effect, "", "排", "癰腫膿血"⟩), ("check5", checkClaim rows ⟨309, .main, "大豆黃卷", .preparation, "", "", "煮汁飲"⟩), ("check6", checkClaim rows ⟨309, .main, "大豆黃卷", .effect, "", "下", "水"⟩), ("check7", checkClaim rows ⟨309, .main, "大豆黃卷", .effect, "", "排", "癰腫膿血"⟩)] },
  { id := "BC305.shortTitle"
    question := "第 310 条能否保留三处名称与小豆花的说明？"
    evidence := [⟨"BC305", 973, "三一〇　腐"⟩, ⟨"BC305", 974, "婢腐婢　小豆花也。味辛，平，無毒"⟩]
    premises := ["题头、正文和目录只在序位上对应，未校改成同一词。"]
    result := "题头作腐，正文首称婢腐婢，目录作腐婢。小豆花也按说明列项。保留原表需复核的标记。"
    status := .proved
    proofs := [``consistent, ``has_iff, ``strict_iff, ``entails, ``shortTitleRecorded1InModel, ``shortTitleRecorded1, ``shortTitleRecorded2InModel, ``shortTitleRecorded2, ``shortTitleRecorded3InModel, ``shortTitleRecorded3, ``variants]
    data := Json.obj [("check1", checkClaim rows ⟨310, .main, "婢腐婢", .name, "", "", "婢腐婢"⟩), ("check2", checkClaim rows ⟨310, .main, "婢腐婢", .description, "", "", "小豆花也"⟩), ("check3", checkClaim rows ⟨310, .main, "婢腐婢", .toxicity, "", "", "無毒"⟩)] }]

end MedicalHarness.Studies.BC305
