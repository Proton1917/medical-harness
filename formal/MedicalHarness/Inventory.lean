import MedicalHarness.Sources
import MedicalHarness.Research
import MedicalHarness.Display

/-! 一条出处对应一个底本位置。同一出处可供多个判断使用。
定位表只提供边界、题号和行首短句，正文由本次运行重新读取。 -/
namespace MedicalHarness.Inventory
open Research Sources Export

structure Location where
  key : String
  batch : String
  book : Book
  line : Nat
  chapterLine : Nat
  chapter : String
  clause : Option String
  role : String
  text : String

def bookCode : Book → String
  | .suwen => "SW" | .lingshu => "LS" | .nanjing => "NJ"
  | .shanghan => "SH" | .jingui => "JG" | .wenbing => "WB" | .bencao => "BC"

def books : List Book := [.suwen, .lingshu, .nanjing, .shanghan, .jingui, .wenbing, .bencao]
def bookOf (batch : String) : Option Book := books.find? fun b => batch.startsWith (bookCode b)

structure Index where
  locations : Array Location
  byLine : Std.HashMap (String × Nat) Nat

def Index.at? (idx : Index) (b : Book) (n : Nat) : Option Location := do
  let i ← idx.byLine[(bookCode b, n)]?
  idx.locations[i]?

def Index.resolve (idx : Index) (q : Quote) : Except String Location := do
  let some b := bookOf q.batch | throw s!"未知分书 {q.batch}"
  let some loc := idx.at? b q.line | throw s!"原文缺失 {q.batch} 第 {q.line} 行"
  unless loc.batch == q.batch && !q.fragment.trimAscii.isEmpty && loc.text.contains q.fragment do
    throw s!"引文与批次不符 {q.batch} 第 {q.line} 行「{q.fragment}」"
  return loc

def Index.checkCitation (idx : Index) (c : Citation) : Except String Unit := do
  unless c.first > 0 && c.last >= c.first do throw s!"无效行区间 {c.id}"
  for n in [c.first:c.last+1] do
    let some p := idx.at? c.book n | throw s!"缺少定位 {c.id} 第 {n} 行"
    unless p.chapter == c.chapter && p.clause == c.clause do
      throw s!"错篇或错条 {c.id} 第 {n} 行，实际为 {p.chapter} {repr p.clause}"

/-- 题号与正文可跨行。核对取值时不靠同名、同词或同一篇名曾经出现过。 -/
def load : IO Index := do
  let mut texts : Std.HashMap String (Array String) := {}
  let mut total := 0
  for b in books do
    unless texts.contains b.file do
      let file ← IO.FS.readFile ("../" ++ b.file)
      let lines := (file.splitOn "\n").toArray
      total := total + (lines.filter fun t => !t.trimAscii.isEmpty).size
      texts := texts.insert b.file lines
  let mut locations := #[]
  let mut byLine := ∅
  let mut lastHeading : Std.HashMap String Nat := {}
  let mut previous : Std.HashMap String Nat := {}
  let mut order : Std.HashMap String Nat := {}
  let input ← IO.FS.readFile "outline.tsv"
  for row in input.splitOn "\n" do
    if row.isEmpty then continue
    let [key, batch, num, chapterNum, clause, role, anchor] := row.splitOn "\t"
      | throw (IO.userError s!"定位表格式不符 {row}")
    let some book := bookOf batch | throw (IO.userError s!"未知批次 {batch}")
    let some n := num.toNat? | throw (IO.userError s!"无效行号 {key}")
    let some h := chapterNum.toNat? | throw (IO.userError s!"无效篇号 {key}")
    let code := bookCode book
    let lines := texts.getD book.file #[]
    let some text := lines[n-1]? | throw (IO.userError s!"超出文本范围 {key}")
    let some chapter := lines[h-1]? | throw (IO.userError s!"超出篇章范围 {key}")
    let ordinal := order.getD batch 0 + 1
    unless key == s!"{batch}.{ordinal}" && n > previous.getD book.file 0 &&
           !anchor.isEmpty && text.startsWith anchor && !text.trimAscii.isEmpty do
      throw (IO.userError s!"条序或原句改变 {key} 第 {n} 行")
    if role == "篇题" then
      unless text == anchor do throw (IO.userError s!"篇题改变 {key}")
      lastHeading := lastHeading.insert code n
    unless h > 0 && h == lastHeading.getD code 0 do
      throw (IO.userError s!"篇章越界 {key}")
    previous := previous.insert book.file n
    order := order.insert batch ordinal
    let label := if clause == "-" then none else some clause
    byLine := byLine.insert (code, n) locations.size
    locations := locations.push (⟨key,batch,book,n,h,chapter,label,role,text⟩ : Location)
  unless total == locations.size && order.size == 213 do
    throw (IO.userError s!"覆盖不完整。底本非空 {total} 行，登记 {locations.size} 行，{order.size} 批")
  return ⟨locations, byLine⟩

def Index.checkLegacy (idx : Index) (corpus : Corpus) : Except String Unit := do
  for p in corpus.excerpts do idx.checkCitation p.cite
  for d in corpus.drugs do idx.checkCitation (drugCitation d.entry)

end MedicalHarness.Inventory
