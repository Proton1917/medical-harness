import MedicalHarness.Research
import MedicalHarness.Studies.NJCore

namespace MedicalHarness.Studies.NJ62
open MedicalHarness.Research MedicalHarness.Export
open MedicalHarness.Studies.NJCore

def additional : Table := [
  (["腑","三焦行诸阳"], ["别置一俞名原"])]

theorem additional_cases :
    applyTable additional ["腑","三焦行诸阳"] = ["别置一俞名原"] ∧
    applyTable additional ["脏","三焦行诸阳"] = [] := by decide

def first : Table := [
  (["岁数"], ["春"]),
  (["日数"], ["甲"]),
  (["穴序"], ["井"]),
  (["井穴"], ["东方春","始生"])]

theorem first_cases :
    applyTable first ["岁数"] = ["春"] ∧
    applyTable first ["日数"] = ["甲"] ∧
    applyTable first ["穴序"] = ["井"] ∧
    applyTable first ["井"] = [] := by decide

def pairs : Table := [
  (["阴","井"], ["木"]),
  (["阴","荥"], ["火"]),
  (["阴","俞"], ["土"]),
  (["阴","经"], ["金"]),
  (["阴","合"], ["水"]),
  (["阳","井"], ["金"]),
  (["阳","荥"], ["水"]),
  (["阳","俞"], ["木"]),
  (["阳","经"], ["火"]),
  (["阳","合"], ["土"])]

theorem pairs_cases :
    applyTable pairs ["阴","井"] = ["木"] ∧
    applyTable pairs ["阳","井"] = ["金"] ∧
    applyTable pairs ["井"] = [] := by decide

def direction : Table := [
  (["穴类","所出"], ["井","东方春","始生"]),
  (["穴类","所入"], ["合","北方冬","阳气入藏"])]

theorem direction_cases :
    applyTable direction ["穴类","所出"] = ["井","东方春","始生"] ∧
    applyTable direction ["穴类","所入"] = ["合","北方冬","阳气入藏"] ∧
    applyTable direction ["出"] = [] := by decide

def sources : Table := [
  (["肺"], ["太渊"]),
  (["心"], ["太陵"]),
  (["肝"], ["太冲"]),
  (["脾"], ["太白"]),
  (["肾"], ["太溪"]),
  (["少阴"], ["兑骨"]),
  (["胆"], ["丘墟"]),
  (["胃"], ["冲阳"]),
  (["三焦"], ["阳池"]),
  (["膀胱"], ["京骨"]),
  (["大肠"], ["合谷"]),
  (["小肠"], ["腕骨"]),
  (["五脏俞"], ["三焦所行","气所留止"]),
  (["肾间动气"], ["生命","十二经根本","名原"]),
  (["三焦之职"], ["原气别使","通行三气","经历五脏六腑"]),
  (["三焦所止"], ["为原"]),
  (["五脏六腑有病"], ["取其原"])]

theorem sources_cases :
    applyTable sources ["心"] = ["太陵"] ∧
    applyTable sources ["少阴"] = ["兑骨"] ∧
    applyTable sources ["肾间动气"] = ["生命","十二经根本","名原"] ∧
    applyTable sources ["原"] = [] := by decide

def locations : Table := [
  (["五脏募"], ["在阴"]),
  (["五脏俞"], ["在阳"]),
  (["阴病"], ["行阳"]),
  (["阳病"], ["行阴"])]

theorem locations_cases :
    applyTable locations ["五脏俞"] = ["在阳"] ∧
    applyTable locations ["阴病"] = ["行阳"] ∧
    applyTable locations ["在阳"] = [] := by decide

def roles : Table := [
  (["穴类","井"], ["所出","心下满"]),
  (["穴类","荥"], ["所流","身热"]),
  (["穴类","俞"], ["所注","体重节痛"]),
  (["穴类","经"], ["所行","喘咳寒热"]),
  (["穴类","合"], ["所入","逆气而泄"])]

theorem roles_cases :
    applyTable roles ["穴类","经"] = ["所行","喘咳寒热"] ∧
    applyTable roles ["经"] = [] ∧
    applyTable roles ["穴类","原"] = [] ∧
    applyTable roles ["身热"] = [] := by decide


def five := ["井","荥","俞","经","合"]
def six := five ++ ["原"]
theorem totals : five.Nodup ∧ six.Nodup ∧ five.length = 5 ∧ six.length = 6 ∧
    5 * five.length = 25 ∧ 6 * six.length = 36 := by decide
theorem allDiffer : (five.all fun k =>
    (applyTable pairs ["阴",k]).length == 1 && (applyTable pairs ["阳",k]).length == 1 &&
    applyTable pairs ["阴",k] != applyTable pairs ["阳",k]) = true := by decide
theorem twelve : (sources.take 12).length = 12 ∧ ((sources.take 12).map Prod.fst).Nodup ∧
    ((sources.take 12).flatMap Prod.snd).Nodup := by decide
theorem scope_check : (five.all fun k =>
    applyTable roles [k] == [] && (applyTable roles ["穴类",k]).length == 2) = true := by decide

def findings : List Finding := [
  { id := "NJ62.additional"
    question := "六十二难脏五腑六所多的是什么？"
    evidence := [⟨"NJ62", 355, "六十二難曰：藏井滎有五，府獨有六者，何謂也？"⟩,
      ⟨"NJ62", 356, "然，府者陽也，三焦行於諸陽，故置一俞，名曰原。府有六者，亦與三焦共一氣也。"⟩]
    premises := ["以井荥俞经合计五类，腑别置原。此处按类别计数，不据称原再给每脏添一类。"]
    result := "脏五腑六。若分别按五脏六腑逐项展开，为二十五和三十六个配对，仅指类别配对。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``additional_cases, ``totals]
    data := Json.obj [("判断",tableData additional [["腑","三焦行诸阳"],["脏","三焦行诸阳"]]),("类别",.obj [("脏",.strings five),("腑",.strings six)])] },
  { id := "NJ62.first"
    question := "六十三难为何以井为始？"
    evidence := [⟨"NJ62", 359, "六十三難曰：《十變》言，五藏六府滎合，皆以井為始者，何也？"⟩,
      ⟨"NJ62", 360, "然，井者，東方春也。萬物之始生，諸蚑行喘息，蜎飛蠕動，當生之物，莫不以春而生。故歲數始於春，日數始於甲，故以井為始也。"⟩]
    premises := ["十变问穴序，答辞以东方、春始生和日始于甲作比。分别标记岁、日与穴类。"]
    result := "三个序列分别以春、甲、井为始。共有始的关系不使三者同义。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``first_cases]
    data := tableData first [["岁数"],["日数"],["穴序"],["井"]] },
  { id := "NJ62.pairs"
    question := "六十四难阴阳同类的五行配属有几项相同？"
    evidence := [⟨"NJ62", 363, "六十四難曰：《十變》又言，陰井木，陽井金；陰滎火，陽滎水；陰俞土，陽俞木；陰經金，陽經火；陰合水，陽合土。陰陽皆不同，其意何也？"⟩,
      ⟨"NJ62", 364, "然，是剛柔之事也。陰井乙木，陽井庚金。陽井庚，庚者乙之剛也；陰井乙，乙者庚之柔也。乙為木，故言陰井木也；庚為金，故言陽井金也。餘皆放（或作「倣」。）此。"⟩]
    premises := ["按十变所列五组。乙柔庚刚只据井例，放或仿不作为添写其余天干的依据。"]
    result := "五组同类的阴阳五行逐项皆异。阴井木和阳井金不能互换。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``pairs_cases, ``allDiffer]
    data := tableData pairs [["阴","井"],["阳","井"],["井"]] },
  { id := "NJ62.direction"
    question := "六十五难井与合在出入上如何分别？"
    evidence := [⟨"NJ62", 367, "六十五難曰：經言所出為井，所入為合，其法奈何？"⟩,
      ⟨"NJ62", 368, "然，所出為井，井者東方春也，萬物之始生，故言所出為井也。所入為合，合者北方冬也，陽氣入藏，故言所入為合也。"⟩]
    premises := ["在穴类语境下把所出所入与春生冬藏并列。"]
    result := "所出为井，所入为合。只给日常词出、入不触发。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``direction_cases]
    data := tableData direction [["穴类","所出"],["穴类","所入"],["出"]] },
  { id := "NJ62.sources"
    question := "六十六难原穴名录、肾间动气与三焦尊号如何分开？"
    evidence := [⟨"NJ62", 371, "六十六難曰：經言肺之原出於太淵，心之原出於太陵，肝之原出於太衝，脾之原出於太白，腎之原出於太谿，少陰之原出於兌骨，膽之原出於丘墟，胃之原出於衝陽，三焦之原出於陽池，膀胱之原出於京骨，大腸之原出於合谷，小腸之原出於腕骨。十二經皆以俞為原者，何也？"⟩,
      ⟨"NJ62", 372, "然，五藏俞者，三焦之所行，氣之所留止也。"⟩,
      ⟨"NJ62", 373, "三焦所行之俞為原者，何也？"⟩,
      ⟨"NJ62", 374, "然，齊下腎間動氣者，人之生命也，十二經之根本也，故名曰原。三焦者，原氣之別使也，主通行三氣，經歷於五藏六府。原者，三焦之尊號也，故所止輒為原。五藏六府之有病者，皆取其原也。"⟩]
    premises := ["先录经言十二项。心、少阴在本表各保原名。再按答辞分俞为原的条件、原气别使和有病取原。"]
    result := "十二项各有名，少阴没有并入心。肾间动气为根本及原为三焦尊号另记，不能凭原字增加穴名。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``sources_cases, ``twelve]
    data := tableData sources [["心"],["少阴"],["肾间动气"],["原"]] },
  { id := "NJ62.locations"
    question := "六十七难募俞所在和阴阳病的行向如何分记？"
    evidence := [⟨"NJ62", 377, "六十七難曰：五藏募皆在陰，而俞在陽者，何謂也？"⟩,
      ⟨"NJ62", 378, "然，陰病行陽，陽病行陰，故令募在陰，俞在陽。"⟩]
    premises := ["五脏募俞的所在和阴阳病所行分作两种关系，不直接移入五输配属。"]
    result := "募在阴，俞在阳。病行的方向另记，不能由在阳反查为哪一类病。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``locations_cases]
    data := tableData locations [["五脏俞"],["阴病"],["在阳"]] },
  { id := "NJ62.roles"
    question := "六十八难五类所主如何避免把经、井等普通字当成穴类？"
    evidence := [⟨"NJ62", 381, "六十八難曰：五藏六府，各（或作「皆」。）有井、滎、俞、經、合，皆何所主？"⟩,
      ⟨"NJ62", 382, "然，經言所出為井，所流為滎，所注為俞，所行為經，所入為合。井主心下滿，滎主身熱，俞主體重節痛，經主喘咳寒熱，合主逆氣而泄，此五藏六府其（或無「其」字。）井、滎、俞、經、合所主病也。"⟩]
    premises := ["各或皆两读均保留五项。以穴类为上下文，所主不作从病名到疗效的逆推。"]
    result := "五类各有一组流注关系和所主。裸词经、原均无此表所主。"
    status := .proved
    proofs := [``compatible_table, ``exact_inputs, ``forward, ``roles_cases, ``scope_check]
    data := tableData roles [["穴类","经"],["经"],["穴类","原"],["身热"]] }]

end MedicalHarness.Studies.NJ62
