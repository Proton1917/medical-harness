import MedicalHarness.SemanticBridge

/-! 逐项表与校读表的读入、精确回指、分支验证及导出。
同一位置允许若干独立判断。文字层与语气由逐段标注给出，不从标点推定。 -/
namespace MedicalHarness.SemanticRecords
open Inventory Sources Export Semantics

structure Entry where
  start : Nat
  stop : Nat
  item : Item
  note : String
  deriving DecidableEq

structure Source where
  book : String
  sectionName : String
  excerpt : String
  url : String
  evidence : String
  deriving DecidableEq

structure Reading where
  id : String
  keys : List String
  anchor : String
  issue : String
  decision : String
  preferred : String
  other : String
  reason : String
  deriving DecidableEq

structure Tables where
  entries : Std.HashMap String (Array Entry) := {}
  cases : Std.HashMap String Reading := {}
  evidence : Std.HashMap String (Array Source) := {}
  links : Std.HashMap String (Array String) := {}
  order : Array String := #[]
  deriving Inhabited

def heading (p : Location) := ["篇题","章题","附方题"].contains p.role

def layers := ["正文","序跋","注文","引文","校语","方文","目录","图表"]

def tags (s : String) : List String :=
  if s.isEmpty then [] else (s.splitOn "&").map fun t => t.trimAscii.toString

def locate (idx : Index) (b : Book) (n : String) : Except String Location := do
  let some k := n.toNat? | throw s!"不是行号 {n}"
  let some p := idx.at? b k | throw s!"分书 {bookCode b} 缺第 {n} 行"
  if heading p then throw s!"题名当作正文 {p.key}"
  return p

def parseEntry (idx : Index) (book : Book) (row : List String) :
    Except String (Location × Entry) := do
  let [n,a,b,layer,speaker,subject,rel,value,m,c,x,t,note] := row
    | throw "分项需要 13 栏"
  let p ← locate idx book n
  let some start := a.toNat? | throw s!"无效起点 {a}"
  let some stop := b.toNat? | throw s!"无效终点 {b}"
  let some mode := Mode.parse m | throw s!"未知语气 {m}"
  unless start < stop && stop ≤ p.text.length do throw s!"引文越界 {p.key} {start}–{stop}"
  unless layers.contains layer && ![speaker,subject,rel,value].any String.isEmpty &&
      (!["待考","异文","语境"].contains m || !note.isEmpty) do
    throw s!"缺少语义角色或读法说明 {p.key}"
  let g : Semantics.Evidence := ⟨tags c,tags x⟩
  unless !(g.present ++ g.absent).any String.isEmpty do throw s!"空条件 {p.key}"
  let item : Item := ⟨⟨p.key,layer,speaker,subject,t⟩,⟨rel,value,mode⟩,g⟩
  if h : test item = true then
    -- 读入值有相容模型；实际是否适用还取决于查询的前提和语境。
    have _ : ∃ w, Fits w item.guard := tested_world h
    return (p, ⟨start,stop,item,note⟩)
  else throw s!"条件、例外、换语境或撤前提未通过 {p.key} {start} {subject} {rel} {value}"

def parseReading (idx : Index) (book : Book) (row : List String) :
    Except String (Reading × Source) := do
  let [id,nums,anchor,issue,decision,preferred,other,why,name,chapter,q,url,kind] := row
    | throw "校读需要 13 栏"
  let locs ← (nums.splitOn ",").mapM (locate idx book)
  let some first := locs.head? | throw s!"校读无出处 {id}"
  let keys := locs.map (·.key)
  unless id.startsWith (bookCode book) && first.text.contains anchor &&
      decide keys.Nodup && ![anchor,issue,other,why,name,chapter,q].any String.isEmpty &&
      (url.startsWith "https://" || url.startsWith "http://") &&
      ["传本","注释","校记","研究","摘要","本文"].contains kind &&
      ((decision == "采用" && !preferred.isEmpty) || (decision == "未决" && preferred.isEmpty)) do
    throw s!"校读字段不完整、题引不符或裁决无效 {id}"
  return (⟨id,keys,anchor,issue,decision,preferred,other,why⟩,⟨name,chapter,q,url,kind⟩)

def readTable (idx : Index) (t : Tables) (book : Book) (isReading : Bool)
    (text : String) : Except String Tables := do
  let mut entries := t.entries
  let mut cases := t.cases
  let mut sources := t.evidence
  let mut order := t.order
  let mut links := t.links
  let mut previous := (0,0)
  for line in text.splitOn "\n" do
    if line.isEmpty then continue
    let fields := line.splitOn "\t"
    if fields.any (fun s => s.trimAscii.toString != s) then throw s!"字段边缘存在空白 {line}"
    if isReading then
      let (r,w) ← parseReading idx book fields
      if let some orig := cases[r.id]? then
        unless orig = r do throw s!"同案裁决不一致 {r.id}"
      else
        cases := cases.insert r.id r
        order := order.push r.id
        for k in r.keys do
          links := links.insert k ((links.getD k #[]).push r.id)
      let ws := sources.getD r.id #[]
      if ws.any (fun s => decide (s = w)) then throw s!"同案重复引注 {r.id}"
      sources := sources.insert r.id (ws.push w)
    else
      let (p,a) ← parseEntry idx book fields
      unless previous.1 < p.line || (previous.1 == p.line && previous.2 ≤ a.start) do
        throw s!"底本次序不符 {p.key} {a.start}"
      previous := (p.line,a.start)
      let xs := entries.getD p.key #[]
      if xs.any (fun b => decide (b = a)) then throw s!"重复分项 {p.key} {a.start}"
      -- 一行可由方内、方后等不同文件补入。等起点保持先文件、再表内的顺序。
      let next := if xs.back?.any (·.start > a.start) then
        ((xs.toList ++ [a]).mergeSort (fun x y => x.start ≤ y.start)).toArray
        else xs.push a
      entries := entries.insert p.key next
  return ⟨entries,cases,sources,links,order⟩

def Tables.pending (t : Tables) (p : Location) : Bool :=
  (t.links.getD p.key #[]).any fun id => (t.cases[id]?.map (·.decision)) == some "未决"

/-- 标点、排版空白可不单列。汉字、组字符、数字、条号不能在分项时丢失。 -/
def separator (c : Char) :=
  "　 \t，。；：「」『』（）〔〕【】《》？！、…—·︰〈〉﹒﹑﹐,.!?;:（）()“”‘’[]＊".toList.contains c

def validateLine (p : Location) (xs : Array Entry) (pending : Bool) : Except String Unit := do
  if heading p then
    unless xs.isEmpty do throw s!"结构行混入正文 {p.key}"
    return
  if xs.isEmpty then throw s!"未作逐项登记 {p.key}"
  let cs := p.text.toList.toArray
  let mut stop := 0
  for entry in xs do
    if entry.item.claim.mode == .unresolved && !pending then
      throw s!"未决分项缺少书证 {p.key} {entry.start}"
    for i in [stop:entry.start] do
      if let some c := cs[i]? then
        unless separator c do throw s!"分项漏字 {p.key} {i} {c}"
    stop := max stop entry.stop
  for i in [stop:cs.size] do
    if let some c := cs[i]? then
      unless separator c do throw s!"行尾漏字 {p.key} {i} {c}"

def validate (idx : Index) (t : Tables) : Except String Unit := do
  for id in t.order do
    unless (t.evidence.getD id #[]).any (·.evidence != "本文") do throw s!"缺外部书证 {id}"
  for p in idx.locations do
    validateLine p (t.entries.getD p.key #[]) (t.pending p)

def readFiles (idx : Index) : IO Tables := do
  let mut t : Tables := {}
  for dir in ["semantics","readings"] do
    let entries ← (System.FilePath.mk dir).readDir
    let names := (entries.map (·.fileName)).filter (·.endsWith ".tsv")
    for name in names.qsort (· < ·) do
      let some book := bookOf name | throw (IO.userError s!"分项文件缺少分书代码 {name}")
      let raw ← IO.FS.readFile (dir ++ "/" ++ name)
      match readTable idx t book (dir == "readings") raw with
      | .ok next => t := next
      | .error msg => throw (IO.userError s!"{dir}/{name} {msg}")
  return t

def load (idx : Index) : IO Tables := do
  let t ← readFiles idx
  IO.ofExcept (validate idx t)
  return t

def scope (t : Tables) (p : Location) : String :=
  if heading p then "结构定位"
  else if t.pending p then "分项有未决"
  else if (t.entries.getD p.key #[]).all
    (fun e => [.question,.context].contains e.item.claim.mode) then "语境已核"
  else "分项已核"

open Json

def encodeEntry (key : String) (cs : Array Char) (e : Entry) (i : Nat) : Json :=
  let r := e.item
  let g := r.guard
  let a := r.claim.mode.assertive
  let one := evaluate r r.frame
  let raw := String.ofList (cs.extract e.start e.stop).toList
  obj [("id",str s!"{key}@{i+1}"),("start",num e.start),("end",num e.stop),
       ("quote",str raw),("layer",str r.frame.layer),("speaker",str r.frame.speaker),
       ("subject",str r.frame.subject),("relation",str r.claim.relation),("object",str r.claim.value),
       ("mode",str r.claim.mode.label),("conditions",strings g.present),("exceptions",strings g.absent),
       ("time",str r.frame.time),("note",str e.note),
       ("test",obj [("full",str (if one g == .supported then "本项适用" else "仅供回查")),
         ("omissions",num (if a then (omissions g).countP (fun e => one e == .unknown) else 0)),
         ("reversals",num (if a then (reversals g).countP (fun e => one e == .blocked) else 0)),
         ("context_changes",num ((changes r.frame).countP
           (fun f => evaluate r f g == .otherContext)))])]

def encodeEntries (t : Tables) (p : Location) : Json :=
  let cs := p.text.toList.toArray
  let xs := t.entries.getD p.key #[]
  array ((xs.mapIdx fun i x => encodeEntry p.key cs x i).toList)

def encodeSource (w : Source) := obj [("book",str w.book),("section",str w.sectionName),
  ("quote",str w.excerpt),("url",str w.url),("evidence",str w.evidence)]

/-- 同一短引可在正文与校语中重复。列出每次命中及与之相交的全部引文，
不把文字相交当作该分项采用了某项解释。 -/
def anchorHits (p : Location) (xs : Array Entry) (anchor : String) : Array Json := Id.run do
  let cs := p.text.toList.toArray
  let q := anchor.toList.toArray
  let mut hits := #[]
  for a in [:cs.size+1-q.size] do
    let b := a + q.size
    if cs[a]? != q[0]? || cs.extract a b != q then continue
    let mut ids := #[]
    for h : i in [:xs.size] do
      if xs[i].start < b && xs[i].stop > a then ids := ids.push s!"{p.key}@{i+1}"
    hits := hits.push (obj [("start",num a),("end",num b),("items",strings ids.toList)])
  return hits

def encodeReadings (idx : Index) (t : Tables) : Except String Json := do
  let byKey := Std.HashMap.ofList (idx.locations.toList.map fun p => (p.key,p))
  let mut out := #[]
  for id in t.order do
    let some r := t.cases[id]? | throw s!"无此校读 {id}"
    let some p := r.keys.head?.bind (fun k => byKey[k]?) | throw s!"校读无首行 {id}"
    let hits := anchorHits p (t.entries.getD p.key #[]) r.anchor
    if hits.isEmpty then throw s!"校读短引无着 {id}"
    out := out.push (obj [("id",str id),("keys",strings r.keys),("anchor",str r.anchor),
      ("anchor_hits",array hits.toList),
      ("issue",str r.issue),("decision",str r.decision),("preferred",str r.preferred),
      ("other",str r.other),("rationale",str r.reason),
      ("sources",array ((t.evidence.getD id #[]).toList.map encodeSource))])
  return rows out.toList

def evidenceIndex := obj [
  ("unit",str "原文行内的 Unicode 码点，左闭右开，从零计。"),
  ("scope",str "本行、文本层、说话人、主体和时点均需相同。例外须有明确排除依据。"),
  ("modes",strings ((modes.filter Mode.assertive).map Mode.label)),
  ("proofs",proofs [``parse_label,``tested_coherent,``tested_world,``tested_assertion,
    ``applies_iff,``preserves_claim,``missing_is_underdetermined,``blocked_excludes,``missing_required,
    ``no_closed_world,``reference_not_asserted,``preserved_by_extension,``conclude_iff,
    ``all_models,``silence_models])]

end MedicalHarness.SemanticRecords
