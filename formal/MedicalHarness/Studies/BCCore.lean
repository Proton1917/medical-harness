import MedicalHarness.Studies.BC000
import MedicalHarness.MateriaMedica
import MedicalHarness.Display

/-! 〈本草〉逐条记录。共用结构只分陈述角色、主体范围和条件，不以功效词造类型。
主药用本条编号定位，部位或附药还需在同一条内给出其原称。
明确的动作可和对象分读，词义未定时整词保留。 -/
namespace MedicalHarness.Studies.BCCore
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.MateriaMedica

inductive Kind where
  | name | alias | taste | nature | toxicity | indication | effect | preparation
  | pairing | condition | habitat | description | uncertain
  deriving BEq, DecidableEq

def Kind.label : Kind → String
  | .name => "原称" | .alias => "别名" | .taste => "味" | .nature => "性" | .toxicity => "毒性"
  | .indication => "主治" | .effect => "功效" | .preparation => "制法与用法"
  | .pairing => "配伍" | .condition => "条件" | .habitat => "产地与环境"
  | .description => "性状及其他" | .uncertain => "待辨析"

/-- 附名不一定是主药别名，生者与主名的性也可能有别。 -/
inductive Scope where
  | main | part | added | state | collective | context
  deriving BEq, DecidableEq

def Scope.label : Scope → String
  | .main => "主药" | .part => "部位或所取物" | .added => "附载对象"
  | .context => "条内未细分归属" | .state => "状态限定" | .collective => "合称"

structure Cell where
  kind : Kind
  guardText : String
  verb : String
  term : String
  raw : String

structure Subject where
  scope : Scope
  name : String
  cells : List Cell

structure Drug where
  number : Nat
  line : Nat
  ordinal : String
  title : String
  body : String
  main : Subject
  other : List Subject

def Drug.all (d : Drug) := d.main :: d.other

/-- 同一主名在两条中出现时也不能串换。引文和简体显示均不进入推理键。 -/
structure Claim where
  number : Nat
  scope : Scope
  subject : String
  kind : Kind
  guardText : String
  verb : String
  term : String
  deriving DecidableEq

def Drug.claims (d : Drug) : List Claim :=
  d.all.flatMap fun s => s.cells.map fun c =>
    ⟨d.number, s.scope, s.name, c.kind, c.guardText, c.verb, c.term⟩

def Records (rows : List Drug) (q : Claim) : Prop :=
  ∃ d ∈ rows, q ∈ d.claims

def Fits (rows : List Drug) (model : Claim → Prop) := ∀ q, Records rows q → model q

theorem compatible (rows : List Drug) : Fits rows (Records rows) := fun _ h => h

/-- 任何一行的某个主体的分项，严格按原判读保留下来。
待辨析项也只保留“待辨析”这一层，不能从本引理得到一个功效判断。 -/
theorem everyCell {rs : List Drug} {d : Drug} {s : Subject} {c : Cell}
    (hd : d ∈ rs) (hs : s ∈ d.all) (hc : c ∈ s.cells)
    (model : Claim → Prop) (fit : Fits rs model) :
    model ⟨d.number, s.scope, s.name, c.kind, c.guardText, c.verb, c.term⟩ := by
  apply fit
  exact ⟨d, hd, List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨c, hc, rfl⟩⟩⟩

/-- 明载即所有扩充模型共有的判断。候选近义词不提供新前提。 -/
theorem strict_iff (rows : List Drug) (q : Claim) :
    (∀ model, Fits rows model → model q) ↔ Records rows q :=
  ⟨fun h => h _ (compatible rows), fun h _ fit => fit q h⟩

theorem undecided (rows : List Drug) (q : Claim) (silent : ¬Records rows q) :
    (∃ m, Fits rows m ∧ m q) ∧ (∃ m, Fits rows m ∧ ¬m q) :=
  ⟨⟨fun _ => True, fun _ _ => trivial, trivial⟩, ⟨_, compatible rows, silent⟩⟩

def has (rows : List Drug) (q : Claim) : Bool :=
  rows.any fun d => d.number == q.number && d.claims.any fun c => decide (c = q)

theorem has_iff (rows : List Drug) (q : Claim) :
    has rows q = true ↔ Records rows q := by
  simp only [has, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨d, hd, _, c, hc, rfl⟩
    exact ⟨d, hd, hc⟩
  · rintro ⟨d, hd, hc⟩
    refine ⟨d, hd, ?_, q, hc, rfl⟩
    simp only [Drug.claims, List.mem_flatMap, List.mem_map] at hc
    obtain ⟨s, _, c, _, rfl⟩ := hc
    rfl

theorem entails (rows : List Drug) (q : Claim) (hit : has rows q = true) :
    ∀ m, Fits rows m → m q :=
  (strict_iff rows q).mpr ((has_iff rows q).mp hit)

/-- 检索由调用者给出候选，是否明载仍按整项判断。 -/
def checkClaim (rows : List Drug) (q : Claim) : Json :=
  Json.obj [("number", Json.num q.number), ("scope", Json.str q.scope.label),
    ("name", Json.str q.subject), ("role", Json.str q.kind.label),
    ("condition", Json.str q.guardText), ("action", Json.str q.verb),
    ("term", Json.str q.term), ("display", Json.str (Display.herbLabel q.number (q.verb ++ q.term))),
    ("recorded", Json.flag (has rows q))]

theorem blocked (rows : List Drug) (q : Claim) (miss : has rows q = false) :
    (∃ m, Fits rows m ∧ m q) ∧ (∃ m, Fits rows m ∧ ¬m q) :=
  undecided rows q (fun h => Bool.false_ne_true (miss.symm.trans ((has_iff rows q).mpr h)))

def Subject.tox (s : Subject) : Mark :=
  match (s.cells.find? (·.kind == .toxicity)).map (·.term) with
  | some "有大毒" => .high
  | some "有小毒" => .slight
  | some "有毒" => .toxic
  | some "無毒" => .nonToxic
  | _ => .unrecorded

def projection (d : Drug) := (d.number, d.title, d.line, d.main.tox)
def prior (e : Entry) := (e.number, e.title, e.line, e.mark)

def Subject.wellFormed (s : Subject) : Bool :=
  let marks := (s.cells.filter (·.kind == .toxicity)).map (·.term)
  !s.name.isEmpty && !s.cells.isEmpty &&
    (marks == (if s.tox == .unrecorded then [] else [s.tox.wording])) &&
    s.cells.all (fun c => !c.term.isEmpty && c.raw.contains c.term &&
      (c.verb.isEmpty || c.raw.contains c.verb))

def Drug.wellFormed (d : Drug) : Bool :=
  d.main.scope == .main && d.other.all (·.scope != .main) &&
    d.all.all (fun s => s.wellFormed && d.body.contains s.name &&
      s.cells.all (fun c => c.guardText.isEmpty || d.body.contains c.guardText)) &&
    String.join (d.all.flatMap fun s => s.cells.map (·.raw)) == d.body

def Drug.quotes (d : Drug) (batch : String) : List Quote :=
  [⟨batch, d.line, d.ordinal ++ "　" ++ d.title⟩, ⟨batch, d.line + 1, d.body⟩]

def Subject.json (s : Subject) (number : Nat) : Json :=
  Json.obj [("scope", Json.str s.scope.label), ("name", Json.str s.name), ("display", Json.str (Display.herbLabel number s.name)),
    ("toxicity", Json.optional Json.flag s.tox.assertion),
    ("degree", Json.optional Json.str s.tox.degree),
    ("claims", Json.array <| s.cells.map fun c =>
      Json.obj [("role", Json.str c.kind.label),
        ("condition", if c.guardText.isEmpty then Json.null else Json.str c.guardText),
        ("action", if c.verb.isEmpty then Json.null else Json.str c.verb),
        ("display_condition", if c.guardText.isEmpty then Json.null else Json.str (Display.simplified c.guardText)),
        ("display_action", if c.verb.isEmpty then Json.null else Json.str (Display.simplified c.verb)),
        ("term", Json.str c.term), ("display", Json.str (Display.herbLabel number (c.verb ++ c.term))), ("source", Json.str c.raw)])]

def Drug.json (d : Drug) : Json :=
  Json.obj [("number", Json.num d.number), ("ordinal", Json.str d.ordinal),
    ("line", Json.num d.line), ("title", Json.str d.title), ("display", Json.str (Display.herbLabel d.number d.title)),
    ("directory", Json.optional Json.str (BC000.slots[d.number - 1]?)),
    ("main", d.main.json d.number), ("others", Json.array <| (d.other.filter (·.scope != .context)).map (·.json d.number)),
    ("unassigned", Json.array <| (d.other.filter (·.scope == .context)).map (·.json d.number))]

def table (batch : String) (rows : List Drug) (proofs : List Lean.Name)
    (notes : String) : Finding :=
  let cells := rows.flatMap fun d => d.all.flatMap Subject.cells
  let n := rows.length
  let first := (rows.head?.map Drug.number).getD 0
  let last := first + n - 1
  let others := (rows.flatMap Drug.other).countP (·.scope != .context)
  let openCount := cells.countP (·.kind == .uncertain)
  { id := batch ++ ".table"
    question := s!"第 {first} 至 {last} 条的判断分别属于哪些药、部位或状态？"
    evidence := rows.flatMap (·.quotes batch)
    premises := ["按题号定主条。条内另列部位、状态与附名，未定的承接不转给主药。原文逐段保留，先后次序以正文为准。",
      "主治列病证，功效列述及的作用。省称或连读可疑处保留整词。条件栏为空仅表示该项未另标条件。本条未列的性味、制法或配伍不从总论补入。",
      "严格推论须同时匹配条号、主体范围、原称、陈述角色、条件、动作和对象。简体仅供显示。扩充模型检验某一读法是否必须保留原项，不判定现实药效。", notes]
    result := s!"共 {n} 个主条，另列 {others} 个部位、状态或附载对象。表内 {cells.length} 项含名称、条件和原词等，其中 {openCount} 项标为待辨析。已核对条序和严格推论的模型条件，文字分读仍可复核。"
    status := .proved
    proofs := [``compatible, ``everyCell, ``strict_iff, ``has_iff, ``blocked] ++ proofs
    data := Json.rows (rows.map Drug.json) }

end MedicalHarness.Studies.BCCore
