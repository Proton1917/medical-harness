import MedicalHarness.Studies.BCMoreReadings
import MedicalHarness.Studies.BCMoreTerms

/-! 目录、题名和正文首称按原位对读。只报告可由本底本核实的差别，
不据本表校改任何一行，不用简体化后的同形字作标识。 -/
namespace MedicalHarness.Studies.BCMore
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.BCCore

private def digit (n : Nat) : String :=
  ["〇","一","二","三","四","五","六","七","八","九"][n]?.getD ""

def expectedOrdinal (n : Nat) : String :=
  if n < 10 then digit n
  else if n < 100 then
    (if n < 20 then "" else digit (n / 10)) ++ "十" ++
      (if n % 10 == 0 then "" else digit (n % 10))
  else digit (n / 100) ++ digit ((n / 10) % 10) ++ digit (n % 10)

def numbered (d : Drug) := expectedOrdinal d.number == d.ordinal
#guard BC346.allRows.all numbered

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
theorem allOrdinals : BC346.allRows.all numbered = true := by decide

theorem atBoundaries :
    expectedOrdinal 10 = "十" ∧ expectedOrdinal 99 = "九十九" ∧
    expectedOrdinal 100 = "一〇〇" ∧ expectedOrdinal 200 = "二〇〇" ∧
    expectedOrdinal 365 = "三六五" := by decide

def directoryName (d : Drug) : String :=
  let text := BC000.slots[d.number - 1]?.getD ""
  (text.splitOn "（附：").headD text

def differentNames := BC346.allRows.filter fun d =>
  d.title != d.main.name || directoryName d != d.title

def spellingNotes : List (Nat × String) := [
  (40, "目录与题文的首字有别，仍按同一位置对照。"),
  (43, "题末肉字接下一条首称可以解释相邻差异。蒺字后的字形仍有异。"),
  (44, "目录与正文都有首字肉，题头少此字。与前条并查，不改原分界。"),
  (93, "题名与正文的钟字有别，简化后同形。"),
  (124, "题文多根字，查主治时保留部位。"),
  (143, "苑、菀有别，别名青菀不能单独裁决题名。"),
  (146, "题头有皮，正文首称无皮，不向整株推广。"),
  (154, "题名保留组字，正文薇衔只作对读，不指定标准字。"),
  (183, "题头有柏字括注，正文、目录未带此注。"),
  (255, "目录常山、题文恒山，未以同一位置推成全书通用别名。"),
  (285, "目录、题头为荩草，正文蓝草。毒性记录仍按编号，沿用待核标记。"),
  (310, "题尾与正文开头拼接为目录名，正文随后再次出现目录名，保留待核。"),
  (315, "题尾与正文开头拼接为目录名，正文随后再次出现目录名，保留待核。"),
  (331, "题名及目录括注鼯，正文省括注，未补毒性。"),
  (342, "目录含异体括注，题文一致，不能按两个主条计数。"),
  (344, "题与正文末字不同，别名蛣蜣另存。"),
  (351, "题与目录有猫字括注，正文无此括注。"),
  (360, "正文首称有两个字形的括注，原题不带括注。")]

#guard differentNames.map Drug.number == spellingNotes.map Prod.fst
#guard (differentNames.map Drug.number).eraseDups.length == 18

theorem joinAcross :
    BC031.rows[12].title ++ BC031.rows[13].title =
      BC031.rows[12].main.name ++ BC031.rows[13].main.name ∧
    BC031.rows[12].title ≠ BC031.rows[12].main.name ∧
    BC031.rows[13].title ≠ BC031.rows[13].main.name := by decide

set_option maxRecDepth 3500 in
theorem repeatedName :
    BC000.slots[309]? = some "腐婢" ∧ BC000.slots[314]? = some "膚青" ∧
    BC305.rows[5].title ++ "婢" = "腐婢" ∧ BC305.rows[5].main.name = "婢" ++ "腐婢" ∧
    BC311.rows[4].title ++ "青" = "膚青" ∧ BC311.rows[4].main.name = "青" ++ "膚青" :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def spellingJson (p : Drug × (Nat × String)) : Json :=
  let d := p.1
  .obj [("number", .num d.number), ("ordinal", .str d.ordinal), ("titleLine", .num d.line),
    ("directory", .str (directoryName d)), ("heading", .str d.title),
    ("bodyName", .str d.main.name), ("headingDisplay", .str (Display.herbLabel d.number d.title)),
    ("bodyDisplay", .str (Display.herbLabel d.number d.main.name)), ("reading", .str p.2.2)]

/-- 同一写法只作反查，保留别名的地域限定。主名取正文首称，不取目录括注。 -/
def nameClaims : List Claim := BC346.allRows.flatMap fun d =>
  d.claims.filter (fun c => c.kind == .alias || (c.kind == .name && c.scope == .main))

def sharing (name : String) := nameClaims.filter (·.term == name)
def collisions := (nameClaims.map Claim.term).eraseDups.filter fun t =>
  ((sharing t).map Claim.number).eraseDups.length > 1

#guard collisions.length == 11
#guard (sharing "王孫").map Claim.number == [166,166]
#guard (sharing "王孫").map Claim.guardText == ["","楚"]
#guard (sharing "立制石").map Claim.number == [220,323]

def mineral := [BC216.rows[4],BC311.rows[12]]
def sameAlias (d : Drug) : Claim := ⟨d.number,.main,d.main.name,.alias,"","","立制石"⟩

theorem sharedMineral :
    has mineral (sameAlias BC216.rows[4]) = true ∧
    has mineral (sameAlias BC311.rows[12]) = true ∧
    BC216.rows[4].main.tox.assertion = some false ∧
    BC311.rows[12].main.tox.assertion = some true := by decide

theorem cannotCollapse :
    ¬∃ value, BC216.rows[4].main.tox.assertion = value ∧
      BC311.rows[12].main.tox.assertion = value := by
  rintro ⟨v,h,k⟩
  have conflict := h.trans k.symm
  rw [sharedMineral.2.2.1,sharedMineral.2.2.2] at conflict
  contradiction

def spelling : List Finding := [
  { id := "BC031.boundaries"
    question := "目录、药条题头及正文首称能否靠字面连缀确定唯一分界？"
    evidence := [⟨"BC000",20,"蒺藜子　肉蓯蓉"⟩,⟨"BC031",168,"四十三　蒺䔧子肉"⟩,
      ⟨"BC031",169,"蒺䔧子　一名旁通"⟩,⟨"BC031",171,"四十四　蓯蓉"⟩,
      ⟨"BC031",172,"肉蓯蓉　味甘"⟩,⟨"BC000",36,"腐婢"⟩,
      ⟨"BC305",973,"三一〇　腐"⟩,⟨"BC305",974,"婢腐婢"⟩,⟨"BC000",37,"膚青"⟩,
      ⟨"BC311",988,"三一五　膚"⟩,⟨"BC311",989,"青膚青"⟩]
    premises := ["按序号比较三处原字。目录只去附名标记后的附载文字，不去普通括注。前九十九条依十进位汉字写法，百起按位读〇。",
      "连缀只检查相邻字符，不作为移字或合并依据。"]
    status := .refuted
    result := "365 个原序号逐项对上，18 处目录主名、题头、首称不完全相同。第 43、44 条两种连缀的总字串相同，分界却不同。第 310、315 条又有正文首字接题头后复见全名的现象。可增设同号三处并查，校字仍待底本。"
    proofs := [``BC346.coverage,``BC346.uniqueNumbers,``allOrdinals,``atBoundaries,``joinAcross,``repeatedName]
    data := .obj [("ordinalsChecked", .num (BC346.allRows.countP numbered)),
      ("different",.rows ((differentNames.zip spellingNotes).map spellingJson))] },
  { id := "BC216.sharedNames"
    question := "跨条共用一个别名时，能否以该别名为唯一键存放毒性？"
    evidence := [⟨"BC216",702,"理石　一名立制石。味辛，寒，無毒。"⟩,
      ⟨"BC311",1013,"礜石　一名青分石，一名立制石，一名固羊石。味辛，大熱，有毒。"⟩,
      ⟨"BC161",540,"楚名王孫"⟩]
    premises := ["按正文主名和别名原字反查，保留条号和地域条件。只统计至少跨两个编号的写法。"]
    status := .refuted
    result := "共 11 种写法跨号复现。理石、礜石都称立制石，主条毒性肯否相反，不可能用一个值同时保留两条。王孙同条的地域称谓不计作跨号。"
    proofs := [``sharedMineral,``cannotCollapse]
    data := .rows (collisions.map fun t => .obj [("name",.str t),("uses",.array ((sharing t).map encode))]) }]

def findings : List Finding := questions ++ lexical ++ spelling

end MedicalHarness.Studies.BCMore
