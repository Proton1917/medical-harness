import MedicalHarness.Research
import MedicalHarness.Studies.NJCore

namespace MedicalHarness.Studies.NJ22
open MedicalHarness.Research MedicalHarness.Export
open MedicalHarness.Studies.NJCore

def order : Table := [
  (["邪在气"], ["是动"]),
  (["邪在血"], ["所生病"]),
  (["气"], ["主呴"]),
  (["血"], ["主濡"]),
  (["气留不行"], ["气先病"]),
  (["血壅不濡"], ["血后病"]),
  (["气留不行","血壅不濡"], ["先是动后所生病"])]

theorem order_cases :
    applyTable order ["邪在气"] = ["是动"] ∧
    applyTable order ["气留不行","血壅不濡"] = ["气先病","血后病","先是动后所生病"] := by decide

def ends : Table := [
  (["经脉"], ["行血气","通阴阳","荣身"]),
  (["别络十五"], ["各因其原","朝寸口人迎"]),
  (["寸口人迎","阴阳相通","如环无端"], ["始"]),
  (["三阴三阳脉绝"], ["终","经言死"])]

theorem ends_cases :
    applyTable ends ["三阴三阳脉绝"] = ["终","经言死"] ∧
    applyTable ends ["如环无端"] = [] := by decide

def signs : Table := [
  (["足少阴气绝"], ["骨枯","齿长发无润","骨先死","戊笃","己死"]),
  (["足太阴气绝"], ["口唇不荣","唇反","肉先死","甲笃","乙死"]),
  (["足厥阴气绝"], ["筋缩","舌卷卵缩","筋先死","庚笃","辛死"]),
  (["手太阴气绝"], ["皮毛焦","皮枯毛折","毛先死","丙笃","丁死"]),
  (["手少阴气绝"], ["脉不通","面黑","血先死","壬笃","癸死"]),
  (["三阴俱绝"], ["目眩转","目瞑","失志","志先死"]),
  (["六阳俱绝"], ["阴阳相离","腠理泄","绝汗","气先死"]),
  (["六阳俱绝","旦占"], ["夕死"]),
  (["六阳俱绝","夕占"], ["旦死"])]

theorem signs_cases :
    applyTable signs ["六阳俱绝","旦占"] = ["阴阳相离","腠理泄","绝汗","气先死","夕死"] ∧
    applyTable signs ["六阳俱绝","夕占"] = ["阴阳相离","腠理泄","绝汗","气先死","旦死"] ∧
    applyTable signs ["三阴俱绝"] = ["目眩转","目瞑","失志","志先死"] := by decide


/-- 名称、每段寸数、条数。一丈十尺，一尺十寸。 -/
def parts : List (String × Nat × Nat) := [
  ("手三阳",50,6),("手三阴",35,6),("足三阳",80,6),
  ("足三阴",65,6),("两足蹻",75,2),("督任",45,2)]
def subtotal (r : String × Nat × Nat) := r.2.1 * r.2.2
def loopPath := ["手太阴","手阳明","足阳明","足太阴","手少阴","手太阳",
  "足太阳","足少阴","手心主","手少阳","足少阳","足厥阴","手太阴"]
def additional := ["阳蹻之络","阴蹻之络","脾之大络"]

theorem total : parts.map subtotal = [300,210,480,390,150,90] ∧
    (parts.map subtotal).sum = 16 * 100 + 2 * 10 ∧
    ((parts.take 4).map subtotal).sum = 1380 := by decide

theorem ring : loopPath.head? = loopPath.getLast? ∧ (loopPath.take 12).Nodup ∧
    loopPath.length = 13 := by decide

theorem distinctDays :
    ((signs.take 5).map fun r => r.2.drop 3).Nodup ∧
    ((signs.take 5).all fun r => r.2.length == 5) = true := by decide

theorem counts : 5 + 6 + 1 = (loopPath.take 12).length ∧
    (loopPath.take 12).length + additional.length = 15 ∧ additional.Nodup := by decide

theorem mismatch {organs channels : Nat} (o : organs = 5+6) (c : channels = 12)
    (same : organs = channels) : False := by omega

def distances := Json.array (parts.map fun r =>
  .obj [("组",.str r.1),("每段寸",.num r.2.1),("段数",.num r.2.2),("小计寸",.num (subtotal r))])

def findings : List Finding := [
  { id := "NJ22.order"
    question := "二十二难一脉二病如何区分先后？"
    evidence := [⟨"NJ22", 144, "二十二難曰：經言脈有是動，有所生病。一脈輒（或無「輒」字。）變為二病者，何也？"⟩,
      ⟨"NJ22", 145, "然，經言是動者，氣也；所生病者，血也。邪在氣，氣為是動；邪在血，血為所生病。氣主呴之，血主濡之。氣留而不行者，為氣先病也；血壅而不濡者，為血後病也。故先為是動，後所生病（或無「病」字。）也。"⟩]
    premises := ["经言的气血分属与答辞的留、壅条件分别记。辄和病字省文不另增次数或病种。"]
    result := "气留不行、血壅不濡分别对应先、后。两者同具时按原文次序排列，单有气分病不推出血分病已经发生。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``order_cases]
    data := tableData order [["邪在气"],["气留不行","血壅不濡"]] },
  { id := "NJ22.ends"
    question := "二十三难经脉从何始、如何复还，终与始同义吗？"
    evidence := [⟨"NJ22", 150, "經脈十二，絡脈十五，何始何窮也？"⟩,
      ⟨"NJ22", 151, "然，經脈者，行血氣，通陰陽，以榮於身者也。其始從中焦，注手太陰、陽明；陽明注足陽明、太陰；太陰注手少陰、太陽；太陽注足太陽、少陰；少陰注手心主、少陽；少陽注足少陽、厥陰；厥陰復還注手太陰。別絡十五，皆因其原，如環無端，轉相灌溉，朝於寸口、人迎，以處百病，而决死生也。"⟩,
      ⟨"NJ22", 152, "經云：明知終始，陰陽定矣，何謂也？"⟩,
      ⟨"NJ22", 153, "然，終始者，脈之紀也。寸口、人迎，陰陽之氣，通於朝使，如環無端，故曰始也。終者，三陰三陽之脈絕，絕則死，死各有形，故曰終也。"⟩]
    premises := ["中焦作起处。按手足及经名顺序记录，末项复注首项。终按三阴三阳脉绝另读。"]
    result := "循环列十二个不同经名，首尾同为手太阴。别络十五另计，不能把复还解释成脉绝。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``ends_cases, ``ring]
    data := Json.obj [("判断",tableData ends [["三阴三阳脉绝"],["如环无端"]]),("中焦后次序",.strings loopPath)] },
  { id := "NJ22.signs"
    question := "二十四难各气绝所述先死者和日次能否互换？"
    evidence := [⟨"NJ22", 156, "二十四難曰：手足三陰三陽氣已絕，何以為候，可知其吉凶不？"⟩,
      ⟨"NJ22", 157, "然，足少陰氣絕，即骨枯，少陰者，腎（或作「冬」。）脈也，伏行而溫於骨髓。故骨髓不溫，即肉不著骨，骨肉不相親，即肉濡而卻，肉濡而卻，故齒長而枯，髮無潤澤，無潤澤者，骨先死。戊日篤，己日死。"⟩,
      ⟨"NJ22", 158, "足太陰氣絕，則脈不榮其口唇。口唇者，肌肉之本也。脈不榮，則肌肉不滑澤，肌肉不滑澤，則肉滿，肉滿則唇反，唇反則肉先死。甲日篤，乙日死。"⟩,
      ⟨"NJ22", 159, "足厥陰氣絕，即筋縮引卵與舌卷。厥陰者，肝脈也。肝者，筋之合也。筋者，聚於陰器而絡於舌本。故脈不榮，則筋縮急，筋縮急即引卵與舌，故舌捲卵縮，此筋先死。庚日篤，辛日死。"⟩,
      ⟨"NJ22", 160, "手太陰氣絕，即皮毛焦。太陰者，肺也，行氣溫於皮毛者也。氣弗榮，則皮毛焦，皮毛焦則津液去，津液去即皮節傷，皮節傷則皮枯毛折，毛折者則毛先死。丙日篤，丁日死。"⟩,
      ⟨"NJ22", 161, "手少陰氣絕，則脈不通，脈不通則血不流，血不流則色澤去，故面黑如梨（或作「黧」。），此血先死。壬日篤，癸日死。"⟩,
      ⟨"NJ22", 162, "三陰氣俱絕者，則目眩轉，目瞑；目瞑者為失志，失志者則志先死，死即目瞑也。"⟩,
      ⟨"NJ22", 163, "六陽氣俱絕者，則陰與陽相離。陰陽相離則腠理泄（或作「腠理發泄」。），絕汗乃出，大如貫珠，轉出不流，即氣先死。旦占夕死，夕占旦死。"⟩]
    premises := ["五支按所列终候和日干记录，三阴俱绝及六阳俱绝另列。肾冬、梨黧及腠理发泄异文不用于推算日干。"]
    result := "五支日干对各异。六阳俱绝另分旦夕，不可把一支的日干移给俱绝。未从这些文内次序推断临床死亡时间。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``signs_cases, ``distinctDays]
    data := tableData signs [["六阳俱绝","旦占"],["六阳俱绝","夕占"],["三阴俱绝"]] },
  { id := "NJ22.length"
    question := "二十三难总长是否只需手足三阴三阳四项？"
    evidence := [⟨"NJ22", 148, "二十三難曰：手足三陰三陽脈之度數，可曉以不？"⟩,
      ⟨"NJ22", 149, "然，手三陽之脈，從手至頭，長五尺，五六合三丈。手三陰之脈，從手至胸中，長三尺五寸，三六一丈八尺，五六三尺，合二丈一尺。足三陽之脈，從足至頭，長八尺，六八四丈八尺。足三陰之脈，從足至胸，長六尺五寸，六六三丈六尺，五六三尺，合三丈九尺。人兩足蹻脈，從足至目，長七尺五寸，二七一丈四尺，二五一尺，合一丈五尺。督脈、任脈各長四尺五寸，二四八尺，二五一尺，合九尺。凡脈長一十六丈二尺。此所謂十二經脈長短之數也。"⟩]
    premises := ["一丈十尺，一尺十寸。手足各组照原乘六，蹻与督任分别乘二。"]
    result := "前四项共一千三百八十寸。加两足蹻一百五十寸和督任九十寸，合十六丈二尺。"
    status := .proved
    proofs := [``total]
    data := distances },
  { id := "NJ22.extra"
    question := "二十五难十一脏腑与十二经可以强定等数吗？"
    evidence := [⟨"NJ22", 166, "二十五難曰：有十二經，五藏六府十一耳，其一經者，何等經也？"⟩,
      ⟨"NJ22", 167, "然，一經者，手少陰與心主別脈也，心主與三焦為表裏，俱有名而無形，故言經有十二也。"⟩]
    premises := ["依答辞把手少阴与心主别脉之别作为所余一经的解释。心主与三焦为表里、有名无形另记。"]
    result := "五加六再加一可合十二。额外要求五脏六腑和十二经等数才与原计数冲突。"
    status := .proved
    proofs := [``ring, ``counts, ``mismatch]
    data := Json.obj [("脏腑",.num (5+6)), ("经",.num (loopPath.take 12).length),("所余",.str "手少阴与心主别脉")] },
  { id := "NJ22.luo"
    question := "二十六难所余三络如何构成十五络？"
    evidence := [⟨"NJ22", 170, "二十六難曰：經有十二，絡有十五，餘三絡者，是何等絡也？"⟩,
      ⟨"NJ22", 171, "然，有陽絡，有陰絡，有脾之大絡。陽絡者，陽蹻之絡也；陰絡者，陰蹻之絡也。故絡有十五焉。"⟩]
    premises := ["阳络、阴络分别由阳蹻之络、阴蹻之络指称，不重复加入。"]
    result := "十二加三个不同的余项合十五。计数单位是络，未与路径长度相加。"
    status := .proved
    proofs := [``counts]
    data := Json.obj [("余络",.strings additional), ("络数",.num (12 + additional.length))] }]

end MedicalHarness.Studies.NJ22
