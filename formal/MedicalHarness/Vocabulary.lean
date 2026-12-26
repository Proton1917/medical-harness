import MedicalHarness.Concordance

/-! 跨条复用“角色、动作、对象”。证据匹配还要求主体、范围和限定完全一致。
简体仅用于展示与检索，全文检索匹配不参加规则推理。 -/
namespace MedicalHarness.Vocabulary
open MedicalHarness.Studies MedicalHarness.Studies.BCCore
open MedicalHarness.Export MedicalHarness.Display

structure Meaning where
  kind : Kind
  action : String
  object : String
  deriving DecidableEq

structure Context where
  drug : Nat
  scope : Scope
  subject : String
  condition : String
  deriving DecidableEq

def meaning (q : Claim) : Meaning := ⟨q.kind,q.verb,q.term⟩
def context (q : Claim) : Context := ⟨q.number,q.scope,q.subject,q.guardText⟩

theorem precise {x y : Claim} :
    x = y ↔ meaning x = meaning y ∧ context x = context y := by
  cases x; cases y; simp [meaning,context,and_assoc,and_left_comm,and_comm]

def exactHits (wanted : Claim) (xs : List Claim) :=
  xs.filter fun x => decide (meaning x = meaning wanted ∧ context x = context wanted)

/-- 允许增加任意近义检索候选，但再按相同语义与上下文过滤必须与全库精确结果相同。 -/
theorem search_invariant (xs : List Claim) (near : Claim → Bool) (q : Claim) :
    exactHits q (BC346.retrieve near q xs) = exactHits q xs := by
  unfold exactHits BC346.retrieve
  rw [List.filter_filter]
  apply congrArg (fun f => xs.filter f)
  funext a
  simp only [← precise]
  by_cases ha : a = q <;> simp [ha]

/-- 换成主药或省去部位不是字形变换。 -/
theorem no_scope_change {x y : Claim} (diff : x.scope ≠ y.scope) : x ≠ y :=
  fun h => diff (congrArg Claim.scope h)
theorem no_role_change {x y : Claim} (diff : x.kind ≠ y.kind) : x ≠ y :=
  fun h => diff (congrArg Claim.kind h)

def overlaps (term : String) :=
  ["利小便","利水道","通水道","逐水","小便不利"].any (term.contains ·)

def sample : List Claim :=
  (BC346.allRows.flatMap Drug.claims).filter fun c => overlaps (c.verb ++ c.term)

def cohort (verb object : String) : List Nat := (sample.filter fun c =>
   decide (c.scope = .main ∧ c.kind = .effect ∧ c.guardText = "" ∧ c.verb = verb ∧ c.term = object)).map (·.number)

def strictFacts : List Claim := sample.filter fun c => c.kind == .effect && c.scope == .main

/-- 运行核对与一般定理分开。清单取自主条复核，防止只比总数。 -/
def check : IO Unit := do
  unless sample.map (·.number) ==
    [16,33,46,50,53,54,56,61,70,71,85,97,125,130,134,139,140,142,144,
     147,163,193,213,221,224,238,240,245,248,266,295,296,332,348,357,358,359,364] do
    throw (IO.userError "本草语义样本的主条范围改变")
  unless cohort "利" "小便" == [46,50,56,70,85,97,130,134,139,142,221,332] &&
         cohort "利" "水道" == [33,54,71,147,193,245,266,358,359,364] &&
         cohort "通" "水道" == [144] && cohort "通利" "水道" == [248] &&
         strictFacts.length == 33 do
    throw (IO.userError "检索组越过角色、对象或部位边界")
  unless BC346.uniqueClaims do throw (IO.userError "本草主条内有重复的完整判断")
  let exceptionRows := sample.filter fun c => c.kind != .effect || c.scope != .main
  unless exceptionRows.map (fun c => (c.number,c.scope,c.kind)) ==
    [(53,.part,.effect),(61,.main,.indication),(213,.state,.effect),
     (348,.part,.effect),(357,.main,.indication)] do
    throw (IO.userError "未保留主治、根、肉或陈粟限定")
  for c in exceptionRows do
    let rewritten := {c with scope := .main, kind := .effect}
    if !(exactHits rewritten sample).isEmpty then
      throw (IO.userError s!"未经支持的药性扩大到主条 {c.number}")
  IO.println s!"本草重读 {sample.length} 条，{strictFacts.length} 项主药功效，独立保留三项限定、两项主治。"

def exportData : Json :=
  Json.obj [("matches",Json.array (sample.map fun q =>
    Json.obj [("number",.num q.number),("scope",.str q.scope.label),
      ("subject",.str (simplified q.subject)),("raw_subject",.str q.subject),
      ("role",.str q.kind.label),("condition",.str (simplified q.guardText)),
      ("action",.str (simplified q.verb)),("object",.str (simplified q.term))])),
    ("exact_main",.array ([("利","小便"),("利","水道"),("通","水道"),("通利","水道")].map fun (v,o) =>
      .obj [("action",.str v),("object",.str o),("numbers",.array ((cohort v o).map Json.num))])),
    ("proofs",Json.proofs [``precise,``search_invariant,``no_scope_change,``no_role_change])]

end MedicalHarness.Vocabulary
