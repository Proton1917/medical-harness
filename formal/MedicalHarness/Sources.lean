import MedicalHarness.MateriaMedica

/-! 读入原文只用于核对位置及导出。机器证明直接使用已经审阅的条目表。 -/
namespace MedicalHarness.Sources

open MateriaMedica

inductive Book where
  | shanghan | suwen | lingshu | nanjing | jingui | wenbing | bencao
  deriving BEq

def Book.title : Book → String
  | .shanghan => "傷寒論"
  | .suwen => "素問"
  | .lingshu => "靈樞"
  | .nanjing => "難經"
  | .jingui => "金匱要略"
  | .wenbing => "溫病條辨"
  | .bencao => "神農本草經"

def Book.file : Book → String
  | .shanghan | .jingui => "corpus/伤寒杂病论.txt"
  | .suwen | .lingshu => "corpus/黄帝内经.txt"
  | .nanjing => "corpus/难经.txt"
  | .wenbing => "corpus/温病条辨.txt"
  | .bencao => "corpus/神农本草经.txt"

structure Citation where
  id : String
  book : Book
  chapter : String
  clause : Option String
  first : Nat
  last : Nat

/-- 同一条可被多题引用。短句用于提早发现行号漂移。 -/
structure Passage where
  cite : Citation
  anchors : List String

private def shanghan (n line : Nat) (anchor : String) : Passage :=
  ⟨⟨s!"sh{n}", .shanghan, "辨陽明病脈證並治第八", some (toString n), line, line⟩,
    [s!"〔{n}〕", anchor]⟩

private def wenbing (n line : Nat) (anchor : String) : Passage :=
  ⟨⟨s!"wb{n}", .wenbing, "卷一·上焦篇", some (toString n), line, line⟩, [anchor]⟩

def passages : List Passage := [
  shanghan 179 765 "正陽陽明者，胃家實是也",
  shanghan 180 767 "陽明之為病，胃家實是也",
  shanghan 181 769 "因轉屬陽明",
  shanghan 182 771 "身熱，汗自出，不惡寒，反惡熱也",
  shanghan 183 773 "不發熱而惡寒者，何也？答曰：雖得之一日，惡寒將自罷，即自汗出而惡熱也",
  shanghan 184 775 "始雖惡寒，二日自止",
  shanghan 185 777 "本太陽",
  ⟨⟨"sw2", .suwen, "四氣調神大論篇第二", none, 56, 56⟩, ["聖人不治已病，治未病"]⟩,
  ⟨⟨"ls55", .lingshu, "逆順第五十五", none, 2648, 2648⟩,
    ["上工，刺其未病者也", "上工治未病，不治已病"]⟩,
  ⟨⟨"nj77", .nanjing, "七十七難", some "77", 421, 422⟩, ["先實其脾氣", "無令得受肝之邪"]⟩,
  ⟨⟨"jg1.1", .jingui, "臟腑經絡先後病脈證第一", some "1.1", 1502, 1504⟩,
    ["〔1.1〕", "當先實脾", "四季脾旺不受邪，即勿補之", "肝虛則用此法"]⟩,
  wenbing 1 88 "一、溫病者",
  wenbing 2 92 "二、凡病溫者，始於上焦，在手太陰",
  wenbing 3 95 "三、太陰之為病",
  wenbing 4 97 "四、太陰風溫、溫熱、溫疫、冬溫，初起惡風寒者，桂枝湯主之；但熱不惡寒而渴者，辛涼平劑銀翹散主之。溫毒、暑溫、濕溫、溫瘧，不在此例。",
  ⟨⟨"bcPreface", .bencao, "神農本草經卷一序錄", none, 5, 8⟩, ["下藥一百二十五種", "多毒，不可久服"]⟩
]

def drugCitation (e : Entry) : Citation :=
  ⟨s!"bc{e.number}", .bencao, "神農本草經卷四下藥（下品）", some (toString e.number),
    e.line, e.line + 1⟩

structure SourceText where
  cite : Citation
  text : String

structure DrugText where
  entry : Entry
  heading : String
  body : String
  bodyName : String

structure Corpus where
  excerpts : List SourceText
  drugs : List DrugText

private def readLines (b : Book) : IO (Array String) := do
  let txt ← IO.FS.readFile ("../" ++ b.file)
  return (txt.splitOn "\n").toArray

private def lineAt (lines : Array String) (n : Nat) : IO String := do
  if n == 0 then throw (IO.userError "原文行号须从 1 开始")
  let some row := lines[n - 1]? | throw (IO.userError s!"原文缺少第 {n} 行")
  return row

private def readPassage (lines : Array String) (p : Passage) : IO SourceText := do
  let c := p.cite
  unless (lines.extract 0 (c.first - 1)).contains c.chapter do
    throw (IO.userError s!"未在 {c.id} 前找到篇名 {c.chapter}")
  let parts ← (List.range' c.first (c.last + 1 - c.first)).mapM (lineAt lines)
  let raw := String.intercalate "\n" parts
  unless p.anchors.all (fun a => raw.contains a) do
    throw (IO.userError s!"原文定位不符，检查 {c.id} 第 {c.first} 行")
  return ⟨c, raw⟩

private def digits (n : Nat) : String :=
  String.ofList ((Nat.toDigits 10 n).map fun c =>
    "〇一二三四五六七八九".toList.getD (c.toNat - '0'.toNat) '？')

/-- 核对题名、正文、药性短句、同条多次出现的标记以及需要辨析的情况。
附药不单列。若毒性标记出现新组合，留给人工复核。 -/
def checkDrug (e : Entry) (heading body : String) : Except String DrugText := do
  let problem := fun s => s!"卷四第 {e.number} 条（第 {e.line} 行）{s}"
  unless heading == digits e.number ++ "　" ++ e.title do
    throw (problem "编号或题名不符")
  unless body.contains e.evidence do throw (problem "找不到所录原句")
  let name := (body.splitToList (fun c => c == '　' || c == '。')).headD ""
  let words : List Mark := [.toxic, .high, .slight, .nonToxic]
  let matched := words.filter (fun m => body.contains m.wording)
  let expected := if e.mark == .unrecorded then [] else [e.mark]
  unless matched == expected do throw (problem "毒性用语不符")
  if e.mark != .unrecorded then
    let beforeTaste := (body.splitOn "味").headD ""
    unless e.evidence.startsWith "味" && body.startsWith (beforeTaste ++ e.evidence) &&
        e.evidence.endsWith ("，" ++ e.mark.wording ++ "。") do
      throw (problem "毒性标记没有落在主条性味原句中")
  let repeated := matched.any (fun m => (body.splitOn m.wording).length > 2)
  let review := if name != e.title then Review.differentName else
    if repeated then Review.multipleMentions else Review.regular
  unless review == e.review do throw (problem "辨析标记不符")
  return ⟨e, heading, body, name⟩

/-- 每次验收和导出都从本地五个 TXT 重读，不使用历史缓存。 -/
def load : IO Corpus := do
  let sh ← readLines .shanghan
  let nei ← readLines .suwen
  let nan ← readLines .nanjing
  let wen ← readLines .wenbing
  let ben ← readLines .bencao
  let excerpts ← passages.mapM fun p => do
    let lines := match p.cite.book with
      | .shanghan | .jingui => sh
      | .suwen | .lingshu => nei
      | .nanjing => nan
      | .wenbing => wen
      | .bencao => ben
    readPassage lines p
  unless (← lineAt ben 764) == "神農本草經卷四下藥（下品）" do
    throw (IO.userError "下品卷首不符")
  let drugs ← entries.mapM fun e => do
    let heading ← lineAt ben e.line
    let body ← lineAt ben (e.line + 1)
    unless (← lineAt ben (e.line - 1)).isEmpty do
      throw (IO.userError s!"第 {e.number} 条前的分段有变")
    IO.ofExcept (checkDrug e heading body)
  unless (ben.extract 1139 ben.size).all (·.isEmpty) do
    throw (IO.userError "第 365 条后出现未核对的内容")
  return ⟨excerpts, drugs⟩

end MedicalHarness.Sources
