import MedicalHarness.Studies.JGCore
import MedicalHarness.Studies.SHFormulaCore
import MedicalHarness.Display

/-! 《金匮要略》方文分层。沿用《伤寒论》的药名、原文和计数检查。
次数是本底本中的出现位置。不同称谓、附方、服法中的用物和异方不自动并入基本名录。 -/
namespace MedicalHarness.Studies.JGMore
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Studies.JGCore
open MedicalHarness.Display
open SHFormula (Drug Formula)

/-- 同一句中各、等分等共用的修饰语用序位区间指回。两端从一数起。
括内的异说、制法与古制量词保留原片段，不折算。 -/
structure Form where
  heading : Quote
  title : String
  layer : String
  context : Option Quote
  listSource : Quote
  drugs : List Drug
  shared : List (Nat × Nat)
  tailText : Option Quote
  stated : Option Nat
  splitCount : Option Nat
  note : String

def item (name original : String) : Drug := ⟨name, simplified name, original⟩

def Form.sources (f : Form) : List Quote :=
  f.context.toList ++ [f.heading, f.listSource] ++ f.tailText.toList

def Form.compare (f : Form) (stated : Nat) : Formula :=
  ⟨f.heading.line, f.title, simplified f.title, stated, f.drugs,
    (f.tailText.map Quote.fragment).getD ""⟩

/-- 无原载味数就不作计数判断。右二物一类按其原列单位数，不穿透组成方。 -/
def Form.matched (f : Form) : Option Bool :=
  f.stated.map fun n => SHFormula.counts (f.compare n)

theorem recorded (f : Form) (n : Nat) (s : f.stated = some n) :
    f.matched = some true ↔ f.drugs.length = n := by
  simp [Form.matched, s, SHFormula.counts, Form.compare]

theorem noCount (f : Form) (s : f.stated = none) :
    f.matched = none := by simp [Form.matched, s]

theorem omission (f : Form) (n : Nat) (s : f.stated = some n)
    (h : f.matched = some true) (p : 0 < n) :
    ({f with drugs := f.drugs.tail} : Form).matched = some false := by
  have ok := (recorded f n s).mp h
  have hcount : SHFormula.counts (f.compare n) :=
    (SHFormula.countRule _).mpr ok
  have fail := SHFormula.shortList (f.compare n) hcount p
  simp only [Form.matched, s, Option.map_some]
  exact congrArg some (Bool.eq_false_iff.mpr fail)

def Form.consistent (f : Form) :=
  f.matched != some false && !f.drugs.isEmpty &&
  f.shared.all fun (a, b) => 0 < a && a < b && b ≤ f.drugs.length

def Form.traceable (f : Form) :=
  f.heading.fragment.contains f.title &&
  f.drugs.all fun d => !d.raw.isEmpty && d.wording.contains d.raw &&
    f.listSource.fragment.contains d.wording

def Form.json (f : Form) : Json :=
  Json.obj [("line", .num f.heading.line), ("name", .str f.title),
    ("display", .str (simplified f.title)), ("layer", .str f.layer),
    ("contextLine", .optional Json.num (f.context.map Quote.line)),
    ("listLine", .num f.listSource.line), ("stated", .optional Json.num f.stated),
    ("observed", .num f.drugs.length), ("matches", .optional Json.flag f.matched),
    ("otherReadingCount", .optional Json.num f.splitCount), ("reading", .str f.note),
    ("sharedWording", .array (f.shared.map fun (a,b) => .array [.num a, .num b])),
    ("items", .array (f.drugs.map fun d =>
      .obj [("name", .str d.raw), ("display", .str d.display), ("wording", .str d.wording)])),
    ("postLine", .optional Json.num (f.tailText.map Quote.line))]

/-- 方见、加减、同名对读与缺方分开。目标是定位候选，不会为当前条补写组成。 -/
structure Pointer where
  source : Quote
  name : String
  relation : String
  targets : List Nat
  note : String

def Pointer.json (r : Pointer) : Json :=
  Json.obj [("line", .num r.source.line), ("name", .str r.name),
    ("display", .str (simplified r.name)), ("relation", .str r.relation),
    ("targets", .array (r.targets.map Json.num)), ("reading", .str r.note)]

def localList (fs : List Form) (line : Nat) :=
  (fs.find? (fun f => f.heading.line == line)).map Form.drugs

theorem referenceOnly (fs : List Form) (r : Pointer)
    (absent : ∀ f ∈ fs, f.heading.line ≠ r.source.line) :
    localList fs r.source.line = none := by
  have miss : fs.find? (fun f => f.heading.line == r.source.line) = none := by
    simpa [List.find?_eq_none] using absent
  simp [localList, miss]

def evidenceOf (fs : List Form) (rs : List Pointer) (bs : List Branch) :=
  (fs.flatMap Form.sources ++ rs.map Pointer.source ++ bs.map Branch.source).eraseDups

/-- 将分读的统计对象、引文、相应定理和反例放在同一批次。 -/
def study (code : String) (fs : List Form) (rs : List Pointer) (bs : List Branch)
    (proofs : List Lean.Name) (note : String) : Finding :=
  let n := fs.countP (·.matched == some true)
  let silent := fs.countP (·.stated.isNone)
  let disputed := fs.countP (·.splitCount.isSome)
  { id := code ++ ".formulae"
    question := "本批哪些方另有名录，哪些位置只有回指、另说或条件？原列数能否复核？"
    evidence := evidenceOf fs rs bs
    premises := ["每个方题单独定位。仅数该处基本名录，方后另提、异本、附说不自动加进名录。题下若未明写味数，计数吻合栏留空。",
      "古制与夹注保留原字。共用量词按一开始的首末序位标出，修治语仍归所在片段。分读有疑的另列备选计数。回指只列候选行，不替换本条条件。",
      "方后分支只核对所取条件和文字层次。涉及方文的叙述仅供校读，不作现代处方、剂量换算或疗效结论。", note]
    result := s!"列有 {fs.length} 处方文名录。按所列分读，{n} 处与明载数吻合，{silent} 处未另记总数，{disputed} 处保留另一种计数。另列 {rs.length} 处指代、异说或缺载记录，{bs.length} 个条件或层次分支。"
    status := .proved
    proofs := [``recorded, ``noCount, ``omission, ``SHFormula.countRule, ``SHFormula.shortList,
      ``witness, ``withdraw, ``exact_select] ++ proofs
    data := Json.obj [("forms", .rows (fs.map Form.json)),
      ("references", .rows (rs.map Pointer.json)),
      ("branches", .rows (bs.map rowJson))] }

end MedicalHarness.Studies.JGMore
