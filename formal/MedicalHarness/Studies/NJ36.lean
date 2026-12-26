import MedicalHarness.Research
import MedicalHarness.Studies.NJCore

namespace MedicalHarness.Studies.NJ36
open MedicalHarness.Research MedicalHarness.Export
open MedicalHarness.Studies.NJCore

def sides : Table := [
  (["左"], ["肾"]),
  (["右"], ["命门","诸神精之所舍","原气所系"]),
  (["右","男"], ["藏精"]),
  (["右","女"], ["系胞"])]

theorem sides_cases :
    applyTable sides ["左"] = ["肾"] ∧
    applyTable sides ["右"] = ["命门","诸神精之所舍","原气所系"] ∧
    applyTable sides ["右","男"] = ["命门","诸神精之所舍","原气所系","藏精"] ∧
    applyTable sides ["右","女"] = ["命门","诸神精之所舍","原气所系","系胞"] := by decide

def openings : Table := [
  (["肺气"], ["通鼻"]),
  (["肝气"], ["通目"]),
  (["脾气"], ["通口"]),
  (["心气"], ["通舌"]),
  (["肾气"], ["通耳"]),
  (["鼻和"], ["知香臭"]),
  (["目和"], ["知黑白"]),
  (["口和"], ["知谷味"]),
  (["舌和"], ["知五味"]),
  (["耳和"], ["知五音"]),
  (["五脏不和","七窍读"], ["七窍不通"]),
  (["五脏不和","九窍读"], ["九窍不通"]),
  (["六腑不和"], ["留结为痈"]),
  (["邪在六腑"], ["阳脉不和","气留","阳脉盛"]),
  (["邪在五脏"], ["阴脉不和","血留","阴脉盛"]),
  (["阴气太盛","正文"], ["关"]),
  (["阳气太盛","正文"], ["格"]),
  (["阴气太盛","对调"], ["格"]),
  (["阳气太盛","对调"], ["关"]),
  (["阴阳俱盛","不得相营"], ["关格","不得尽命"]),
  (["阴脉"], ["营五脏"]),
  (["阳脉"], ["营六腑"]),
  (["人气"], ["内温脏腑","外濡腠理"])]

theorem openings_cases :
    applyTable openings ["阴气太盛","正文"] = ["关"] ∧
    applyTable openings ["阴气太盛","对调"] = ["格"] ∧
    applyTable openings ["阴阳俱盛","不得相营","对调"] = ["关格","不得尽命"] ∧
    applyTable openings ["邪在六腑","正文"] = ["阳脉不和","气留","阳脉盛"] := by decide

def six : Table := [
  (["三焦"], ["原气之别","主持诸气","有名无形","手少阳","外腑"])]

theorem six_cases :
    applyTable six ["三焦"] = ["原气之别","主持诸气","有名无形","手少阳","外腑"] := by decide

def paired : Table := [
  (["命门"], ["精神之所舍","气与肾通"]),
  (["命门","男子"], ["藏精"]),
  (["命门","女子"], ["系胞"]),
  (["三焦"], ["是腑","不属五脏"])]

theorem paired_cases :
    applyTable paired ["命门","男子"] = ["精神之所舍","气与肾通","藏精"] ∧
    applyTable paired ["三焦"] = ["是腑","不属五脏"] := by decide

def organs : Table := [
  (["肝"], ["主色"]),
  (["心"], ["主臭"]),
  (["脾"], ["主味"]),
  (["肺"], ["主声"]),
  (["肾"], ["主液"]),
  (["鼻"], ["肺之候","西方金生于巳","南方火心","知香臭"]),
  (["耳"], ["肾之候","北方水生于申","西方金肺","闻声"])]

theorem organs_cases :
    applyTable organs ["肺"] = ["主声"] ∧
    applyTable organs ["鼻"] = ["肺之候","西方金生于巳","南方火心","知香臭"] ∧
    applyTable organs ["耳"] = ["肾之候","北方水生于申","西方金肺","闻声"] := by decide

def leaves : Table := [
  (["肝"], ["东方木","春","两叶"]),
  (["春"], ["始生幼小"]),
  (["去太阴尚近","离太阳不远"], ["犹有两心"])]

theorem leaves_cases :
    applyTable leaves ["肝"] = ["东方木","春","两叶"] ∧
    applyTable leaves ["春"] = ["始生幼小"] := by decide


def viscera := ["肝","心","脾","肺","肾"]
def related := ["胆","小肠","胃","大肠","膀胱"]
def laterZang := viscera ++ ["命门"]
def broadFu := related ++ ["三焦"]
theorem counted :
    (["肾","命门"].count "肾") = 1 ∧
    (viscera.length, broadFu.length) = (5,6) ∧
    (laterZang.length, related.length) = (6,5) ∧
    laterZang.Nodup ∧ broadFu.Nodup ∧ "三焦" ∉ related := by decide
theorem fixed (z f : Nat) (earlier : (z,f) = (5,6)) (later : (z,f) = (6,5)) : False := by
  rw [earlier] at later
  cases later
theorem oneLiver :
    laterZang.count "肝" = 1 ∧ "两叶" ∈ applyTable leaves ["肝"] := by decide
def countData := Json.obj [("三十八难脏", .strings viscera), ("三十八难腑", .strings broadFu),
  ("三十九难脏",.strings laterZang), ("三十九难所配腑",.strings related)]

def findings : List Finding := [
  { id := "NJ36.sides"
    question := "三十六难肾有两处与肾有一如何并存？"
    evidence := [⟨"NJ36", 218, "三十六難曰：藏各有一耳，腎獨有兩者，何也？"⟩,
      ⟨"NJ36", 219, "然，腎兩者，非皆腎也。其左者為腎，右者為命門。命門者，諸神精之所舍，原氣之所繫也，男子以藏精，女子以繫胞。故知腎有一也。"⟩]
    premises := ["按左右两处和名为肾的个数分别数。右为命门，男子女子另加条件。"]
    result := "两处之中只有左方名肾。右方命门所系原气，男子藏精和女子系胞均限于各自条件。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``sides_cases, ``counted]
    data := tableData sides [["左"],["右"],["右","男"],["右","女"]] },
  { id := "NJ36.openings"
    question := "三十七难七窍、九窍和关格异文改变哪些对应？"
    evidence := [⟨"NJ36", 222, "三十七難曰：五藏之氣，於何發起？通於何許？可曉以不？"⟩,
      ⟨"NJ36", 223, "然，五藏者，當上關於七（或作「九」，下同。）竅也，故肺氣通於鼻，鼻和則知香臭矣；肝氣通於目，目和則知黑白矣；脾氣通於口，口和則知穀味矣；心氣通於舌，舌和則知五味矣；腎氣通於耳，耳和則知五音矣。五藏不和，則七（或作「九」。）竅不通，六腑不和，則留結為癰。"⟩,
      ⟨"NJ36", 224, "邪在六府，則陽脈不和；陽脈不和，則氣留之；氣留之，則陽脈盛矣。邪在五藏，則陰脈不和；陰脈不和，則血留之；血留之，則陰脈盛矣。陰氣太盛，則陽氣不得相營也，故曰關（或作「格」，與下「關」字倒。）。陽氣太盛，則陰氣不得相榮也，故曰格（或作「關」。）。陰陽俱盛，不得相營也，故曰關格。關格者，不得盡其命而死矣。"⟩,
      ⟨"NJ36", 225, "經言氣獨行於五藏，不營於六府者，何也？"⟩,
      ⟨"NJ36", 226, "然，氣之所行也，如水之流，不得息也。故陰脈營於五藏，陽脈營於六府，如環之無端，莫知其紀，終而復始，其不覆溢。人氣內溫於藏府，外濡於腠理。"⟩]
    premises := ["通窍和窍和分开。七九异文只改总称。阴阳过盛照正文与对调两读。","经言独行是问辞，答辞同时保留阴脉营五脏、阳脉营六腑。"]
    result := "五处通窍关系不依赖总称。单侧太盛的关、格名随读法交换，俱盛合称不变。盛不直接升级为太盛。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``openings_cases]
    data := tableData openings [["阴气太盛","正文"],["阴气太盛","对调"],["阴阳俱盛","不得相营","对调"],["邪在六腑","正文"]] },
  { id := "NJ36.six"
    question := "三十八难五脏之外为何有六腑？"
    evidence := [⟨"NJ36", 229, "三十八難曰：藏唯有五，府獨有六者，何也？"⟩,
      ⟨"NJ36", 230, "然，所以府有六者，謂三焦也。有原氣之別焉，主持諸氣，有名而無形，其經屬手少陽，此外府也，故言府有六焉。"⟩]
    premises := ["五个相配之腑加三焦。手少阳只记其经，不额外计腑。"]
    result := "三焦按外腑计入，五加一得六。有名无形并不排除计入。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``six_cases, ``counted]
    data := Json.obj [("判断",tableData six [["三焦"]]),("计数",countData)] },
  { id := "NJ36.paired"
    question := "三十九难六脏五腑是否必与三十八难冲突？"
    evidence := [⟨"NJ36", 233, "三十九難曰：經言府有五，藏有六者，何也？"⟩,
      ⟨"NJ36", 234, "然，六府者，正有五府也，然五藏亦有六藏者，謂腎有兩藏也。其左為腎，右為命門，命門者，精神之所舍也，男子以藏精，女子以繫胞，其氣與腎通，故言藏有六也。"⟩,
      ⟨"NJ36", 235, "府有五者，何也？"⟩,
      ⟨"NJ36", 236, "然，五藏各一府，三焦亦是一府，然不屬於五藏，故言府有五焉。"⟩]
    premises := ["脏计命门为第六。腑只数各属五脏者，三焦仍是腑。","额外固定同一计数时，要求同一对数同时满足五六和六五。"]
    result := "分别计数可以同时满足两段。只有强令两段使用同一对计数，才由五与六不等得到矛盾。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``paired_cases, ``counted, ``fixed]
    data := Json.obj [("判断",tableData paired [["命门","男子"],["三焦"]]),("计数",countData)] },
  { id := "NJ36.organs"
    question := "四十难鼻属肺、耳属肾是否改写心主臭、肺主声？"
    evidence := [⟨"NJ36", 239, "四十難曰：經言肝主色，心主臭，脾主味，肺主聲，腎主液。鼻者，肺之候，而反知香臭；耳者，腎之候，而反聞聲，其意何也？"⟩,
      ⟨"NJ36", 240, "然，肺者，西方金也，金生於巳，巳者南方火也。火者心，心主臭，故令鼻知香臭。腎者，北方水也。水生於申，申者西方金，金者肺，肺主聲，故令耳聞聲。"⟩]
    premises := ["分别记录经言的主、候和答辞生于巳、申的解释链。"]
    result := "鼻候肺而知香臭，耳候肾而闻声。一个对象可同时承接不同关系，不能因鼻知臭就改肺主声为肺主臭。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``organs_cases]
    data := tableData organs [["肺"],["鼻"],["耳"]] },
  { id := "NJ36.leaves"
    question := "四十一难肝两叶应木能推出两个肝吗？"
    evidence := [⟨"NJ36", 243, "四十一難曰：肝獨有兩葉，以何應也？"⟩,
      ⟨"NJ36", 244, "然，肝者東方木也，木者春也。萬物始生，其尚幼小，意無所親，去太陰尚近，離太陽不遠，猶有兩心，故有兩葉，亦應木葉也。"⟩]
    premises := ["以东方木、春始生、去太阴尚近离太阳不远为取象背景。按叶计数而脏按名计。"]
    result := "本模型肝只计一次，叶按二计。两心、木叶均保留为比喻。"
    status := .refuted
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``leaves_cases, ``oneLiver]
    data := tableData leaves [["肝"],["春"]] }]

end MedicalHarness.Studies.NJ36
