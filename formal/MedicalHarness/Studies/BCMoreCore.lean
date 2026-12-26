import MedicalHarness.Studies.BC346
import MedicalHarness.Evidence

/-! 《神农本草经》释读比较。旧表中的疑词、未细分归属段一直保留。
读法只针对一个编号、一处引文。候选断句和主体归属都不是全书通用的改写规则。 -/
namespace MedicalHarness.Studies.BCMore
open MedicalHarness.Research MedicalHarness.Export MedicalHarness.Evidence
open MedicalHarness.Studies.BCCore

/-- 以条号、正文内原段定位。每个待辨析项独列，未细分主体的一整段保留在一起。 -/
def unresolved (d : Drug) : List (Nat × String) :=
  d.all.flatMap fun s =>
    if s.scope == .context then [(d.number, String.join (s.cells.map Cell.raw))]
    else (s.cells.filter (·.kind == .uncertain)).map fun c => (d.number, c.raw)

structure Trial where
  drug : Drug
  fragment : String
  sources : List Claim
  left : List Claim
  right : List Claim
  probe : Claim
  reading : String
  prior : List Claim

def Trial.key (x : Trial) := (x.drug.number, x.fragment)

/-- 保留整条原判断。同一处候选读法的推论以该段全部原项为条件。 -/
def rules (x : Trial) (extra : List Claim) : List (Rule Claim Claim) :=
  x.drug.claims.map (fun c => ⟨[], c⟩) ++ extra.map (fun c => ⟨x.sources ++ x.prior, c⟩)

def supported (x : Trial) (extra : List Claim) : List Claim :=
  derive (rules x extra) x.drug.claims

theorem compatible (x : Trial) (extra : List Claim) :
    Valid (rules x extra) x.drug.claims (· ∈ supported x extra) :=
  witness _ _

theorem faithful (x : Trial) (extra : List Claim) {m : Claim → Prop}
    (h : Valid (rules x extra) x.drug.claims m) : Fits [x.drug] m := by
  rintro q ⟨d, hd, hq⟩
  obtain rfl := List.mem_singleton.mp hd
  exact h ⟨[], q⟩ (List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩))
    (by simp [Supported])

def separates (x : Trial) : Bool :=
  !x.sources.isEmpty && decide (x.sources ++ x.prior ⊆ x.drug.claims) &&
  decide (x.probe ∈ supported x x.left) && decide (x.probe ∉ supported x x.right)

/-- 词义承接需要原词本身和所承的前文。删去其中任何一项，
该读法不再支持额外结论，明载的其他事实仍保留。 -/
theorem requiresContext (x : Trial) (extra : List Claim) (target : Claim)
    (newFact : target ∉ x.drug.claims) (facts : List Claim) (key : Claim)
    (needed : key ∈ x.sources ++ x.prior) (absent : key ∉ facts) :
    target ∉ derive (rules x extra) facts := by
  intro h
  obtain ⟨rule,hr,he⟩ := List.mem_map.mp h
  obtain ⟨membership,enabled⟩ := List.mem_filter.mp hr
  rcases List.mem_append.mp membership with base | added
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp base
    exact newFact (he ▸ hc)
  · obtain ⟨c,_,rfl⟩ := List.mem_map.mp added
    exact absent ((applies_iff _ _).mp enabled key needed)

theorem alternative (x : Trial) (h : separates x = true) :
    (∀ m, Valid (rules x x.left) x.drug.claims m → m x.probe) ∧
    (∃ m n, Valid (rules x x.right) x.drug.claims m ∧
      Valid (rules x x.right) x.drug.claims n ∧ Fits [x.drug] m ∧ Fits [x.drug] n ∧
      m x.probe ∧ ¬n x.probe ∧ ∀ c, c ≠ x.probe → (m c ↔ n c)) := by
  simp only [separates, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨m, n, hm, hn, yes, no, rest⟩ := no_derivation_open (rs := rules x x.right)
    (facts := x.drug.claims) (target := x.probe) h.2
  exact ⟨(derives_iff _ _ _).mp h.1.2,
    m, n, hm, hn, faithful _ _ hm, faithful _ _ hn, yes, no, rest⟩

/-- 甲读给出有别于乙读的判断，因此原表本身不会已强制该判断。 -/
theorem stillOpen (x : Trial) (h : separates x = true) :
    ¬ Records [x.drug] x.probe := by
  obtain ⟨_, _, _, _, _, hn, _, miss, _⟩ := (alternative x h).2
  exact fun hit => miss (hn _ hit)

def rowCheck (xs : List Trial) : Bool := xs.all separates

theorem eachReading {xs : List Trial} (h : rowCheck xs = true) {x : Trial} (mem : x ∈ xs) :
    (∀ m, Valid (rules x x.left) x.drug.claims m → m x.probe) ∧ ¬Records [x.drug] x.probe := by
  have ok := List.all_eq_true.mp h x mem
  exact ⟨(alternative x ok).1, stillOpen x ok⟩

def replaceOwner (d : Drug) (s : Subject) (c : Cell) : Claim :=
  ⟨d.number, s.scope, s.name, c.kind, c.guardText, c.verb, c.term⟩

/-- 采用哪种读法只改主体，仍要保留条件和动作等原字段。 -/
theorem retain (d : Drug) (s : Subject) (c : Cell) :
    let t := replaceOwner d s c
    t.number = d.number ∧ t.kind = c.kind ∧ t.guardText = c.guardText ∧
    t.verb = c.verb ∧ t.term = c.term := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 近接者取明确列出的前一部位、状态或附名。产地从所指材料的来源读，
不把枝叶、器官或汁液本身说成能独立生长。 -/
def ownership (d : Drug) (s near : Subject) (first : Cell) (note : String) : Trial :=
  let cs := s.cells
  let asMain := cs.map (replaceOwner d d.main)
  ⟨d, String.join (cs.map Cell.raw), cs.map (replaceOwner d s),
    asMain, cs.map (replaceOwner d near),
    replaceOwner d d.main first, note, []⟩

def interpret (d : Drug) (s : Subject) (c : Cell)
    (primary : Kind × String × String × String)
    (second : Option (Kind × String × String × String)) (note : String)
    (prior : List Cell := []) : Trial :=
  let atClause := fun ((k,g,v,t) : Kind × String × String × String) =>
    (⟨d.number,s.scope,s.name,k,g,v,t⟩ : Claim)
  let first := atClause primary
  ⟨d,c.raw,[replaceOwner d s c],[first],second.toList.map atClause,first,note,prior.map (replaceOwner d d.main)⟩

def encode (q : Claim) : Json :=
  .obj [("number", .num q.number), ("scope", .str q.scope.label),
    ("name", .str q.subject), ("display", .str (Display.herbLabel q.number q.subject)),
    ("role", .str q.kind.label), ("condition", .str q.guardText),
    ("action", .str q.verb), ("term", .str q.term),
    ("displayTerm", .str (Display.herbLabel q.number (q.verb ++ q.term)))]

def Trial.json (x : Trial) : Json :=
  .obj [("number", .num x.drug.number), ("line", .num (x.drug.line + 1)),
    ("raw", .str x.fragment), ("reading", .str x.reading),
    ("original", .array (x.sources.map encode)), ("prior", .array (x.prior.map encode)), ("first", .array (x.left.map encode)),
    ("second", .array (x.right.map encode)), ("probe", encode x.probe),
    ("requiredFirst", .flag (decide (x.probe ∈ supported x x.left))),
    ("requiredSecond", .flag (decide (x.probe ∈ supported x x.right))),
    ("recorded", .flag (has [x.drug] x.probe))]

def issue (code : String) (xs : List Trial) (thms : List Lean.Name) : Finding :=
  let entries := (xs.map (·.drug.number)).eraseDups
  { id := code ++ ".readings"
    question := s!"第 {String.intercalate "、" (entries.map toString)} 条的疑义，采用不同断句或主体时哪些结论会改变？"
    evidence := (xs.map fun x => (⟨code, x.drug.line+1, x.drug.body⟩ : Quote)).eraseDups
    premises := ["逐项比较甲、乙读法，两者都保留同一条原记录。甲读的首项作区分问题。乙读为空表示仅保留原文，不作进一步解释。",
      "未分主体的段落，甲读回接主药，乙读就近承接。地名只指药材或材料来源。未另标条件与明说不受条件限制分开。",
      "每次只试所列的一处替换。能由模型区分不意味着可以据此定本、判同义或证明药效。"]
    result := s!"共 {xs.length} 处。甲读能推出各自的区分项。乙读容许该项成立或不成立，两种模型在其他项上相同。现有文字未单独确定应选哪一读。"
    status := .insufficient
    proofs := [``compatible, ``faithful, ``requiresContext, ``alternative, ``stillOpen, ``eachReading, ``retain,
      ``MedicalHarness.Evidence.derives_iff, ``MedicalHarness.Evidence.no_derivation_open] ++ thms
    data := .rows (xs.map Trial.json) }

end MedicalHarness.Studies.BCMore
