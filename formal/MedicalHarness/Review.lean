import MedicalHarness.Evidence
import MedicalHarness.Export.Exceptions
import MedicalHarness.Vocabulary
import MedicalHarness.Studies.BCMore
import MedicalHarness.SemanticRecords
import MedicalHarness.SemanticAudit

/-! 引文、读法、定理及可计算记录之间的联接。文件读取不参与证明。 -/
namespace MedicalHarness.Review
open Inventory Research Sources Export Display
abbrev Group := String × List Finding

/-- 校勘对象与采用的计算记录分开。一个旧问题可有两种计数口径。 -/
structure Revision where
  topic : String
  basis : String
  original : List String
  reading : String

def revisions : List Revision := [
  ⟨"大半的分数", "校注释值",["X15.annotation"],"X15.fraction"⟩,
  ⟨"肠胃容量", "采用校数",["X15.capacity","LS30.capacity","NJ42.volume"],"X15.emended"⟩,
  ⟨"小肠水量", "采用异文",["NJ42.rearWater"],"NJ42.parallelWater"⟩,
  ⟨"小肠长度", "采用异文",["X15.length","LS30.length"],"LS30.parallel"⟩,
  ⟨"周天日行", "分制复算",["LS15.solar","LS15.counts"],"LS15.reckoning"⟩,
  ⟨"卫气行余分", "区分分项和合计",["LS74.cycles"],"LS74.remainders"⟩,
  ⟨"七传计数", "按位置计七，另存异说",["NJ53.steps","NJ53.successive","NJ53.explicitLimit","NJ53.reinjury"],"NJ53.seventh"⟩,
  ⟨"素问五十九俞", "补读脱文",["SW60.heat"],"SW60.parallel"⟩,
  ⟨"灵枢五十九刺", "采用分读",["LS19.marks"],"LS19.margin"⟩,
  ⟨"九宫居日", "原数可保留",["LS77.stays"],"LS77.calendar"⟩,
  ⟨"六元正纪六十岁", "据两本补读",["SW71B.years"],"SW71B.restored"⟩,
  ⟨"气府名数", "并列两说",["SW56.counts"],"SW56.duplicated"⟩,
  ⟨"气穴前文四名", "仍待校",["SW56.counts"],"SW56.preceding"⟩]

/-- 条件表可以在数个结论间复用。单书有明确的所属分书，跨书表须给同一行的分书引证。 -/
def tableLinks (idx : Index) (r : Finding) : Except String (List String) := do
  let mut links := #[]
  for n in r.data.sourceLines.eraseDups do
    let b ← match bookOf r.id with
      | some book => pure book
      | none => do
        let candidates := ((r.evidence.filter (·.line == n)).filterMap
          (fun q => (bookOf q.batch).map bookCode)).eraseDups
        let [code] := candidates | throw s!"{r.id} 表内第 {n} 行所指不唯一"
        let some book := bookOf code | throw s!"无此分书 {code}"
        pure book
    let some loc := idx.at? b n | throw s!"{r.id} 表内第 {n} 行未登记"
    if !(r.evidence.any fun q => q.line == n && q.batch == loc.batch) then
      links := links.push loc.key
  return links.toList

def checkOne (idx : Index) (batch : String) (r : Finding) : Except String Unit := do
  unless r.id.startsWith (batch ++ ".") && r.id.length > batch.length + 1 &&
      !r.question.trimAscii.isEmpty && !r.result.trimAscii.isEmpty do
    throw s!"问题标识或结论缺失 {r.id}"
  if r.evidence.isEmpty || r.premises.isEmpty || r.premises.any (·.trimAscii.isEmpty) then
    throw s!"未给出处或读法 {r.id}"
  if r.status != .pending && (r.proofs.isEmpty || r.data.encoded == "null") then
    throw s!"缺少定理或数据 {r.id}"
  unless batch.startsWith "X" || r.evidence.any (·.batch == batch) do
    throw s!"没有本组证据 {r.id}"
  for q in r.evidence do
    let _ ← idx.resolve q
  let _ ← tableLinks idx r

def check (idx : Index) (groups : List Group) : Except String Unit := do
  let mut ids : Std.HashSet String := {}
  let mut codes : Std.HashSet String := {}
  for (batch, claims) in groups do
    if codes.contains batch || claims.isEmpty then throw s!"空批次或重号 {batch}"
    codes := codes.insert batch
    for c in claims do
      if ids.contains c.id then throw s!"命题重号 {c.id}"
      ids := ids.insert c.id
      checkOne idx batch c
  for revision in revisions do
    for name in revision.reading :: revision.original do
      unless ids.contains name do throw s!"校勘引用不存在 {name}"

open Json
open MedicalHarness.Exceptions in
def fourth : Json :=
  array (Evidence.Fourth.readings.map fun (k,scope) =>
    let original := Export.Exceptions.title k
    obj [("term",str original), ("display",str (simplified original)),
      ("roster",str "wb1"), ("rule",str "wb4"), ("stated", optional flag scope),
      ("reading",str (match scope with | some true => "明文纳入" | some false => "明文排除" | none => "本条未提")),
      ("proofs", proofs ([``Evidence.Fourth.audited, ``Evidence.Fourth.every_kind,
        ``stated_scope_iff] ++
        match scope with
        | some false => [``Evidence.Fourth.excluded_at, ``excluded_policy_models]
        | some true => [``named_guizhi, ``named_yinqiao]
        | none => [``Evidence.Fourth.silent_is_distinct, ``autumn_models]))])

abbrev Links := Std.HashMap String (List String)

private def addLink (m : Links) (key id : String) : Links :=
  let previous := m.getD key []
  if previous.contains id then m else m.insert key (id :: previous)

def backLinks (idx : Index) (groups : List Group) : Except String (Links × Links) := do
  let mut direct : Links := {}
  let mut tables : Links := {}
  for (_,claims) in groups do
    for c in claims do
      for q in c.evidence do
        let loc ← idx.resolve q
        direct := addLink direct loc.key c.id
      for key in ← tableLinks idx c do
        tables := addLink tables key c.id
  for loc in idx.locations do
    unless ["篇题","章题","附方题"].contains loc.role || direct.contains loc.key do
      throw s!"非标题行没有直接引文 {loc.key}"
  return (direct,tables)

/-- 保存首轮原读的提取状态，便于比较。校读层不改动旧研究的条件与反例。 -/
private def initialScope (p : Location) : String :=
  if ["篇题","章题","附方题"].contains p.role then "结构定位"
  else if p.role == "药名" || p.role == "药文" then
    let n := ((p.clause.getD "").toNat?).getD 0
    if Studies.BCMore.spellingNotes.any (·.1 == n) ||
       (p.role == "药文" && Studies.BCMore.required.any (·.1 == n))
    then "待辨析" else "分项已核"
  else "部分提取"

def encodeLocation (direct tables : Links) (notes : SemanticRecords.Tables) (p : Location) : Json :=
  obj [("key",str p.key), ("batch",str p.batch), ("book",str (simplified p.book.title)),
       ("line",num p.line), ("chapter_line",num p.chapterLine),
       ("chapter",str (simplified p.chapter)), ("clause",optional str p.clause),
       ("role",str p.role), ("text",str p.text), ("initial_scope",str (initialScope p)),
       ("scope",str (SemanticRecords.scope notes p)),
       ("items",SemanticRecords.encodeEntries notes p),
       ("readings",strings (notes.links.getD p.key #[]).toList),
       ("findings",strings (direct.getD p.key []).reverse),
       ("table_uses",strings (tables.getD p.key []).reverse)]

/-- 专门比较校读后果的问题。其余共用同一底本行的题目可由行号反查，
不据同一行推断其依赖该项校读。 -/
def studiesOfReadings : List (String × List String) := [
  ("SW08.cycles",["SW.191.ref"]), ("SW46.rest",["SW.960.rest"]),
  ("LS66.exception",["LS.2746.early"]), ("NJ16.patterns",["NJ.106.signs"]),
  ("NJ14.ability",["NJ.70.2"]), ("NJ30.burners",["NJ.193.1"]),
  ("SH07A.sixth",["SH.617.2"]), ("SH07C.inherit",["SH.723.1"]),
  ("SH08A.lesser",["SH.765.1"]), ("JG06.injuries",["JG.1848.causes"]),
  ("WB01D.substitute",["WB.213.omission"]), ("WB02F.orScope",["WB.669.scope"]),
  ("WB03E.newDrink",["WB.1151.apricot"]), ("WB02L.recipes",["WBB.licorice","WBB.milk"]),
  ("SW71B.restored",["SWB.1727.a"]), ("SW74C.order",["SW.1925.order"]),
  ("LS19.margin",["LSA.2416.f"]), ("NJ57.attachment",["NJ.336.1","NJ.336.2"]),
  ("NJ75.adopted",["NJ.414.1"]), ("NJ75.outcome",["NJ.414.1"]),
  ("NJ75.minimum",["NJ.414.1"]), ("NJ42.weight",["NJ.249.1"]),
  ("JG01A.near",["JGA.1503.1"]), ("JG01A.far",["JGA.1503.1"]),
  ("JG01B.tallies",["JGA.1529.3"]), ("JG12A.coughReading",["JG12.2184.1"]),
  ("JG12B.exception",["JG12.2298.1"]), ("WB01E.equalMix",["WBA.268.a"]),
  ("WB01I.count",["WBA.409.a"]), ("WB01I.minimum",["WBA.395.a"]),
  ("WB02B.fiveCauses",["WBC.ref10"]), ("WB02B.pulseReading",["WBC.agitation","WBC.pulse"]),
  ("WB06C.displacement",["WBBEnd.displaced"]), ("BC000.otherwise",["BC.intro.compatibility"]),
  ("X01.reference",["JGA.1503.1"]), ("X12.citation",["WBA.98.a"]),
  ("X12.timing",["WBA.97.a"]), ("X16.minimum",["WBA.45.a","LSA.2416.d"]),
  ("X16.adopted",["WBA.45.a","LSA.2416.d"]), ("X17.branches",["SWB.1675.a","WBA.26.a"]),
  ("X18.days",["SW.1325.gastric"]), ("X18.hours",["LSA.2546.a","SW.1325.gastric"]),
  ("X19.conflict",["SW.518.amounts","LSC.2733.1","LSC.2849.1"]),
  ("X19.selection",["LS.2733.shaoyin"]), ("X20.measures",["JG12.2220.1","JG12.2220.2"])]

def checkReadingStudies (idx : Index) (groups : List Group) (notes : SemanticRecords.Tables) :
    Except String Unit := do
  let byId := Std.HashMap.ofList ((groups.flatMap Prod.snd).map fun f => (f.id,f))
  unless (studiesOfReadings.map Prod.fst).Nodup do throw "校读专题重复"
  for (name,ids) in studiesOfReadings do
    let some f := byId[name]? | throw s!"校读专题失联 {name}"
    let keys ← f.evidence.mapM fun q => (idx.resolve q).map (·.key)
    unless ids.Nodup do throw s!"校读重复 {name}"
    for id in ids do
      let some c := notes.cases[id]? | throw s!"专题未找到校读 {name} {id}"
      unless c.keys.any keys.contains do throw s!"校读与题目出处不相交 {name} {id}"

def encodeClaim (idx : Index) (r : Finding) : Except String Json := do
  let refs ← r.evidence.mapM fun q => do
    let loc ← idx.resolve q
    return obj [("key",str loc.key),("quote",str q.fragment)]
  let linked ← tableLinks idx r
  return obj [("id",str r.id),("question",str r.question),("evidence",array refs),
     ("table_sources",strings linked),
     ("reading_cases",strings ((studiesOfReadings.lookup r.id).getD [])),
     ("premises",strings r.premises),("result",str r.result),("status",str r.status.label),
     ("proofs", proofs r.proofs),("data",r.data)]

def encode (idx : Index) (groups : List Group) (notes : SemanticRecords.Tables) : Except String Json := do
  check idx groups
  SemanticRecords.validate idx notes
  SemanticAudit.checkEntries idx notes
  checkReadingStudies idx groups notes
  let readings ← SemanticRecords.encodeReadings idx notes
  let (direct,tables) ← backLinks idx groups
  let groupsJson ← groups.mapM fun (batch,rs) => do
    let cs ← rs.mapM (encodeClaim idx)
    return Json.obj [("batch",Json.str batch),("findings",Json.rows cs)]
  return Json.obj [("checked_scope",fourth), ("terminology",Vocabulary.exportData),
    ("arithmetic",Json.array (revisions.map fun r =>
      .obj [("topic",.str r.topic),("decision",.str r.basis),
            ("originals",.strings r.original),("reading",.str r.reading)])),
    ("semantics",SemanticRecords.evidenceIndex), ("readings",readings),
    ("contrasts",Json.obj [
      ("proofs",proofs [``SemanticAudit.modes_active,``SemanticAudit.joint_iff,
        ``SemanticAudit.coactivation_iff,``SemanticAudit.no_transfer]),
      ("pairs",Json.rows (SemanticAudit.contrastRows idx notes).toList)]),
    ("locations",Json.rows (idx.locations.toList.map (encodeLocation direct tables notes))),("studies",Json.rows groupsJson)]

def testControls (idx : Index) : IO Unit := do
  let valid : Quote := ⟨"WB01A",97,"溫毒、暑溫、濕溫、溫瘧，不在此例"⟩
  unless (idx.resolve valid).isOk &&
    !(idx.resolve {valid with batch := "WB02A"}).isOk &&
    !(idx.resolve {valid with line := 95}).isOk &&
    !(idx.resolve ⟨"BC181",620,"猪苓"⟩).isOk &&
    (idx.resolve ⟨"BC181",620,"豬苓"⟩).isOk &&
    !(idx.checkCitation ⟨"bad",.wenbing,"卷一·上焦篇",some "4",459,459⟩).isOk do
    throw (IO.userError "错卷、错行或原字替换对照失败")

def audit (groups : List Group) : IO Unit := do
  let idx ← Inventory.load
  IO.ofExcept (idx.checkLegacy (← Sources.load))
  IO.ofExcept (check idx groups)
  let notes ← SemanticRecords.load idx
  IO.ofExcept (SemanticAudit.checkEntries idx notes)
  IO.ofExcept (checkReadingStudies idx groups notes)
  Global.Legacy.audit idx notes
  IO.println s!"逐书语义对照通过，反向语气配对 {(SemanticAudit.contrastRows idx notes).size} 组。"
  IO.println s!"逐项表 {notes.entries.size} 行，书证裁决 {notes.order.size} 案。"
  testControls idx
  IO.println s!"登记 {idx.locations.size} 处。逐项回查 {groups.length} 批，{(groups.map (·.2.length)).sum} 项问题。"

end MedicalHarness.Review
